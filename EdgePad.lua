-- EdgePad v1.2 - Hardened text & code editor for TX16S (EdgeTX 2.12.6)
-- High-contrast colors, pixel-calibrated labels, 1-char marquee everywhere, folder picker with delete

local MEM_RESERVE     = 49152   -- 48 KB free heap reserve for LVGL keyboard & UI
local LUA_OVERHEAD    = 2.5     -- Lua string/table overhead multiplier per byte of raw text
local WIN_EDIT_LEN    = 80      -- 80B window inside 120B textEdit buffer -> 40B safe insertion headroom
local TEXT_EDIT_MAX   = 120     -- Safe ceiling inside EdgeTX 128-byte LVGL textEdit buffer
local WIN_STEP        = 36      -- Horizontal scroll step
local VISIBLE_LINES   = 6       -- Fixed viewport lines in editor (avoids LVGL modal focus lock)
local PAGE_SIZE       = 12      -- Lines jumped when pressing PAGE> / PAGE< in editor
local SPLIT_PAGE_STEP = 25      -- Characters jumped when pressing PAGE> / PAGE< in Split screen
local TITLE_MAX_CHARS = 18      -- Max chars shown on editor header before marquee scroll
local TITLE_TICK_CS   = 25      -- Marquee tick interval in centiseconds (0.25s = 4 chars/s)
local TITLE_STEP_CH   = 1       -- Marquee advance: 1 char per tick (smooth scroll)
local MAX_UNDO        = 20      -- Multi-level Undo/Redo stack depth
local FALLBACK_MAX_FILE   = 65536    -- 64 KB file cap used only if the radio gives no usable memory API
local FALLBACK_HEAP_BYTES = 1572864  -- assumed Lua heap ceiling (1.5 MB) used only for that fallback
local UNDO_MAX_BYTES      = 65536    -- total text kept by the Undo/Redo history (oldest steps dropped first)
local RESCUE_INTERVAL_CS  = 3000     -- unsaved edits are mirrored to a .rescue.tmp file at most every 30 s
local RESCUE_MAX_BYTES    = 131072   -- no periodic mirror above 128 KB (SD write time); manual save still applies

-- Dynamic colors bound to active EdgeTX theme (high contrast on both light & dark themes)
local COL_TITLE      = COLOR_THEME_SECONDARY1
local COL_TEXT       = COLOR_THEME_PRIMARY1 or COLOR_BLACK
local COL_LINE_UNSEL = COLOR_WHITE
local COL_MENU_ITEM  = COLOR_WHITE
local COL_DISABLED   = COLOR_THEME_DISABLED or COLOR_GREY
local COL_FOCUS      = COLOR_THEME_FOCUS
local COL_WARN       = COLOR_THEME_WARNING
local COL_OK         = COLOR_THEME_ACTIVE

local ALLOWED_EXT = {
  txt = true, lua = true, yml = true, yaml = true,
  json = true, csv = true, ini = true, cfg = true,
  conf = true, log = true, md = true, xml = true,
  py = true, sh = true, tsv = true
}

-- System root folders protected against accidental rename/delete
local PROTECTED_ROOT_DIRS = {
  ["/SCRIPTS"] = true,
  ["/RADIO"]   = true,
  ["/MODELS"]  = true,
  ["/WIDGETS"] = true,
  ["/THEMES"]  = true,
  ["/SOUNDS"]  = true,
  ["/IMAGES"]  = true,
  ["/FIRMWARE"]= true,
  ["/LOGS"]    = true,
  ["/EEPROM"]  = true
}

-- Simulator detection (the ONLY place the simulator is special-cased).
-- getVersion() returns the radio id as 2nd value; Companion's simulator appends "-simu" (e.g. "tx16s-simu").
-- A real radio never reports that suffix. If detection fails, the real-radio path is used (fail-safe).
local IS_SIMU = false
if type(getVersion) == "function" then
  local okV, _, radioId = pcall(getVersion)
  if okV and type(radioId) == "string" and string.find(string.lower(radioId), "-simu", 1, true) then
    IS_SIMU = true
  end
end

-- /RADIO and /MODELS (whole trees) are READ-ONLY: no save, rename, delete, create, Save As destination.
local READONLY_ROOT_DIRS = { RADIO = true, MODELS = true }

-- FAT is case-insensitive and ignores leading/trailing spaces and trailing dots in names; ".." fails closed.
local function isReadOnlyPath(path)
  if type(path) ~= "string" then return false end
  if string.find(path, "..", 1, true) then return true end
  for seg in string.gmatch(path, "[^/\\]+") do
    local name = string.match(seg, "^%s*(.-)[%s%.]*$")
    if name ~= "" then
      return READONLY_ROOT_DIRS[string.upper(name)] == true
    end
  end
  return false
end

local state = {
  screen = "browser",
  targetEntry = nil,
  renameInput = "",
  newDirInput = "",
  curDir = "/",
  entries = {},
  filePath = "",
  fileName = "",
  lines = { "" },
  lineEOL = { "" },
  defaultEOL = "\n",
  hasBOM = false,
  topLine = 1,
  selLine = 1,
  colOffset = 1,
  splitPos = 1,
  modified = false,
  originalBackedUp = false,
  statusMsg = "",
  statusColor = COL_TEXT,
  statusExpire = 0,
  titleScrollPos = 1,
  titleScrollPause = 2,
  lastTitleTick = 0,
  fileConfirmMode = nil,
  saveDir = "/",
  saveName = "new.txt",
  saveAsTargetPath = "",
  saveAsTargetDir = "/",
  saveAsReturnScreen = "filemenu",
  dirPickerDir = "/",
  newDirReturnScreen = "browser",
  delReturnScreen = "browser",
  hasOpenFile = false,
  readOnlyFile = false,
  rescuePath = "",
  editSeq = 0,
  rescueSeq = 0,
  lastRescue = 0,
  undoStack = {},
  redoStack = {},
  jumpInput = "1",
  searchQuery = "",
  lastMatchCol = 0,
  pendingAction = nil,
  exitAfterSave = false,
  needRefresh = false,
  needSearchRefresh = false
}

local uiRefs = {}

-- FatFs AM_DIR flag check (bit 0x10)
local function isDirEntry(info)
  if not info or not info.attrib then return false end
  return (math.floor(info.attrib / 16) % 2) == 1
end

-- Returns free heap (bytes) and max safe file size (bytes).
-- In the Companion simulator ONLY (IS_SIMU) all values are nil and the memory guards are off.
-- On a real radio the guards are always active: real API if usable, otherwise fixed conservative limits.
local function getMemoryStats()
  if IS_SIMU then return nil, nil end
  if type(getAvailableMemory) == "function" then
    local ok, mem = pcall(getAvailableMemory)
    if ok and type(mem) == "number" and mem > 0 then
      local usable = math.max(0, mem - MEM_RESERVE)
      return mem, math.floor(usable / LUA_OVERHEAD)
    end
  end
  local used = collectgarbage("count") * 1024
  local mem = math.max(0, FALLBACK_HEAP_BYTES - used)
  local usable = math.max(0, mem - MEM_RESERVE)
  return mem, math.min(FALLBACK_MAX_FILE, math.floor(usable / LUA_OVERHEAD))
end

local function hasEnoughMemory()
  local freeMem = getMemoryStats()
  if freeMem then
    return freeMem > MEM_RESERVE, freeMem
  end
  return true, -1
end

local function setStatus(msg, color, durationCentisec)
  state.statusMsg = msg or ""
  state.statusColor = color or COL_TEXT
  if durationCentisec and durationCentisec > 0 and type(getTime) == "function" then
    state.statusExpire = getTime() + durationCentisec
  else
    state.statusExpire = 0
  end
end

local function resetTitleScroll()
  state.titleScrollPos = 1
  state.titleScrollPause = 2
  state.lastTitleTick = (type(getTime) == "function") and getTime() or 0
end

local function isAllowedBrowserEntry(name)
  if type(name) ~= "string" or #name == 0 or #name > 128 then return false end
  if name == "." or name == ".." then return false end
  if string.sub(name, 1, 1) == "." then return false end
  local lower = string.lower(name)
  if string.sub(lower, -4) == ".tmp" then return true end
  if string.sub(lower, -4) == ".bak" then return true end
  local ext = string.match(lower, "%.([^%.]+)$")
  if not ext then return true end
  return ALLOWED_EXT[ext] == true
end

local function isValidSaveFileName(name)
  if type(name) ~= "string" or #name == 0 or #name > 128 then return false end
  if name == "." or name == ".." then return false end
  if string.sub(name, 1, 1) == "." then return false end
  if string.find(name, "[/\\]") then return false end
  if string.find(name, "[%z\1-\31\127]") then return false end
  local lower = string.lower(name)
  if string.sub(lower, -4) == ".tmp" or string.sub(lower, -4) == ".bak" then
    return false
  end
  local ext = string.match(lower, "%.([^%.]+)$")
  if not ext then return true end
  return ALLOWED_EXT[ext] == true
end

local function isValidDirName(name)
  if type(name) ~= "string" or #name == 0 or #name > 64 then return false end
  if name == "." or name == ".." then return false end
  if string.sub(name, 1, 1) == "." then return false end
  if string.find(name, "[/\\:*?\"<>|]") then return false end
  if string.find(name, "[%z\1-\31\127]") then return false end
  return true
end

local function isProtectedSystemDir(fullPath)
  local up = string.upper(fullPath)
  return PROTECTED_ROOT_DIRS[up] == true
end

local function normalizeAndCheckDir(dirPath)
  if type(dirPath) ~= "string" or dirPath == "" then return nil end
  if string.find(dirPath, "[%z\1-\31\127]") then return nil end
  if string.find(dirPath, "..", 1, true) then return nil end

  local d = dirPath
  d = string.gsub(d, "\\", "/")
  d = string.gsub(d, "/+", "/")
  if string.sub(d, 1, 1) ~= "/" then d = "/" .. d end
  if d ~= "/" and string.sub(d, -1) == "/" then
    d = string.sub(d, 1, -2)
  end
  if d == "/" then return "/" end

  local info = fstat(d)
  if not isDirEntry(info) then
    return nil
  end
  return d
end

-- Block all ASCII control chars except TAB (9), including stray CR (13)
local function hasDangerousControlChars(str)
  return string.find(str, "[%z\1-\8\10-\31\127]") ~= nil
end

local function isValidUtf8(str)
  local i, len = 1, #str
  while i <= len do
    local c = string.byte(str, i)
    if c < 128 then
      i = i + 1
    elseif c >= 194 and c <= 223 then
      local c2 = string.byte(str, i + 1)
      if not c2 or c2 < 128 or c2 > 191 then return false end
      i = i + 2
    elseif c >= 224 and c <= 239 then
      local c2, c3 = string.byte(str, i + 1), string.byte(str, i + 2)
      if not c2 or not c3 or c2 < 128 or c2 > 191 or c3 < 128 or c3 > 191 then return false end
      i = i + 3
    elseif c >= 240 and c <= 244 then
      local c2, c3, c4 = string.byte(str, i + 1), string.byte(str, i + 2), string.byte(str, i + 3)
      if not c2 or not c3 or not c4 or c2 < 128 or c2 > 191 or c3 < 128 or c3 > 191 or c4 < 128 or c4 > 191 then return false end
      i = i + 4
    else
      return false
    end
  end
  return true
end

local function utf8SafeSlice(str, startByte, maxBytes)
  local len = #str
  if startByte > len then return "", startByte end
local s = startByte
local back = 0
while s > 1 and back < 3 do
local b = string.byte(str, s)
if b >= 128 and b <= 191 then
s = s - 1
back = back + 1
else
break
end
end
local e = math.min(len, s + maxBytes - 1)
if e < len then
local nextB = string.byte(str, e + 1)
if nextB >= 128 and nextB <= 191 then
local endBack = 0
while e >= s and endBack < 3 do
local b = string.byte(str, e)
e = e - 1
endBack = endBack + 1
if b >= 192 then break end
end
end
end
if e < s then return "", s end
return string.sub(str, s, e), s
end
local function utf8AdvanceChars(str, startByte, targetChars)
local len = #str
local pos = startByte
local count = 0
while pos <= len and count < targetChars do
local b = string.byte(str, pos)
if b < 128 then
pos = pos + 1
elseif b >= 192 and b <= 223 then
pos = pos + 2
elseif b >= 224 and b <= 239 then
pos = pos + 3
elseif b >= 240 and b <= 247 then
pos = pos + 4
else
pos = pos + 1
end
count = count + 1
end
return math.min(len + 1, pos)
end
local function utf8RetreatChars(str, startByte, targetChars)
local pos = startByte
local count = 0
while pos > 1 and count < targetChars do
pos = pos - 1
local back = 0
while pos > 1 and back < 3 do
local b = string.byte(str, pos)
if b >= 128 and b <= 191 then
pos = pos - 1
back = back + 1
else
break
end
end
count = count + 1
end
return math.max(1, pos)
end
local function utf8Len(str)
local count = 0
local pos = 1
local len = #str
while pos <= len do
local b = string.byte(str, pos)
if b < 128 then
pos = pos + 1
elseif b >= 192 and b <= 223 then
pos = pos + 2
elseif b >= 224 and b <= 239 then
pos = pos + 3
elseif b >= 240 and b <= 247 then
pos = pos + 4
else
pos = pos + 1
end
count = count + 1
end
return count
end
local function utf8SubChars(str, startChar, numChars)
local sByte = utf8AdvanceChars(str, 1, startChar - 1)
local eByte = utf8AdvanceChars(str, sByte, numChars) - 1
if eByte < sByte then return "" end
return string.sub(str, sByte, eByte)
end
local function shortFileName(name, maxLen)
if utf8Len(name) <= maxLen then return name end
return utf8SubChars(name, 1, maxLen - 2) .. ".."
end
-- Estimates pixel width per UTF-8 glyph in EdgeTX standard font (conservative ceiling -> 0 clipping)
local function getGlyphPixelWidth(b)
if b == 9 then return 18 end                              -- TAB rendered as ">>"
if b == 32 or b == 44 or b == 46 or b == 58 or b == 59 or b == 39 or b == 105 or b == 108 or b == 124 or b == 33 then
return 5                                                -- narrow: space, , . : ; ' i l | !
elseif (b >= 48 and b <= 57) or b == 45 or b == 43 or b == 61 or b == 40 or b == 41 or b == 47 then
return 9                                                -- digits & medium punctuation: 0-9 - + = ( ) /
elseif b == 77 or b == 87 or b == 109 or b == 119 or b == 64 or b == 37 or b == 38 then
return 11                                               -- extra wide: M W m w @ % &
elseif b >= 65 and b <= 90 then
return 10                                               -- uppercase A-Z
elseif b >= 128 then
return 10                                               -- UTF-8 multibyte glyphs
else
return 8                                                -- standard lowercase a-z & symbols
end
end
-- Fits maximum characters from startByte within maxPx width
local function fitSnippetToPixels(str, startByte, maxPx)
local len = #str
if startByte > len then return "", false end
local pos = startByte
local usedPx = 0
local reserveEllipsisPx = 12 -- space for ".."
while pos <= len do
local b = string.byte(str, pos)
local step = 1
if b >= 192 and b <= 223 then step = 2
elseif b >= 224 and b <= 239 then step = 3
elseif b >= 240 and b <= 247 then step = 4
end
local w = getGlyphPixelWidth(b)
local hasMoreAfter = (pos + step <= len)
local limit = hasMoreAfter and (maxPx - reserveEllipsisPx) or maxPx
if usedPx + w > limit then
return string.sub(str, startByte, pos - 1), true
end
usedPx = usedPx + w
pos = pos + step
end
return string.sub(str, startByte, len), false
end
-- Smart middle-ellipsis calibrated in pixels for 446px browser/dirpicker buttons (426px usable)
local function formatBrowserLabel(text, maxPx)
maxPx = maxPx or 412
local len = #text
local widths, starts, ends = {}, {}, {}
local totalPx = 0
local pos = 1
while pos <= len do
local b = string.byte(text, pos)
local step = 1
if b >= 192 and b <= 223 then step = 2
elseif b >= 224 and b <= 239 then step = 3
elseif b >= 240 and b <= 247 then step = 4
end
local w = getGlyphPixelWidth(b)
local idx = #widths + 1
widths[idx] = w
starts[idx] = pos
ends[idx] = math.min(len, pos + step - 1)
totalPx = totalPx + w
pos = pos + step
end
if totalPx <= maxPx then
return text
end
local ellipsisPx = 12 -- ".."
local budgetPx = maxPx - ellipsisPx
local headBudget = math.floor(budgetPx * 0.65)
local tailBudget = budgetPx - headBudget
local headIdx = 0
local usedHead = 0
for i = 1, #widths do
if usedHead + widths[i] > headBudget then break end
usedHead = usedHead + widths[i]
headIdx = i
end
local tailIdx = #widths + 1
local usedTail = 0
for i = #widths, headIdx + 1, -1 do
if usedTail + widths[i] > tailBudget then break end
usedTail = usedTail + widths[i]
tailIdx = i
end
while headIdx + 1 < tailIdx and (usedHead + usedTail + widths[headIdx + 1]) <= budgetPx do
headIdx = headIdx + 1
usedHead = usedHead + widths[headIdx]
end
local headStr = (headIdx >= 1) and string.sub(text, 1, ends[headIdx]) or ""
local tailStr = (tailIdx <= #widths) and string.sub(text, starts[tailIdx], len) or ""
return headStr .. ".." .. tailStr
end
-- Computes visible text with automatic marquee scroll when text exceeds maxChars
local function getMarqueeText(fullText, maxChars)
fullText = fullText or ""
local totalChars = utf8Len(fullText)
if totalChars <= maxChars then
return fullText
end
local maxStart = math.max(1, totalChars - maxChars + 1)
local pos = math.max(1, math.min(maxStart, state.titleScrollPos))
return utf8SubChars(fullText, pos, maxChars)
end
local function formatColIndicator(fullLine, safeStart, sliceStr)
local totalChars = utf8Len(fullLine)
if totalChars == 0 then
return "C0-0/0"
end
local startChar = utf8Len(string.sub(fullLine, 1, safeStart - 1)) + 1
local sliceChars = utf8Len(sliceStr)
if sliceChars == 0 then
return string.format("C%d(End)/%d", startChar, totalChars)
else
return string.format("C%d-%d/%d", startChar, startChar + sliceChars - 1, totalChars)
end
end
-- Computes total lines and exact byte/KB size for File menu header
local function getDocumentStatsText()
local totalLines = #state.lines
local totalBytes = state.hasBOM and 3 or 0
for i = 1, totalLines do
totalBytes = totalBytes + #(state.lines[i] or "") + #(state.lineEOL[i] or "")
end
local sizeStr
if totalBytes < 1024 then
sizeStr = string.format("%d B", totalBytes)
else
sizeStr = string.format("%.1f KB", totalBytes / 1024)
end
local lineWord = (totalLines == 1) and "line" or "lines"
return string.format("%d %s | %s", totalLines, lineWord, sizeStr)
end
local function clearHistory()
state.undoStack = {}
state.redoStack = {}
end
local function undoEntryBytes(a)
return #(a.oldL1 or "") + #(a.newL1 or "") + #(a.oldL2 or "") + #(a.newL2 or "") + #(a.text or "")
end
local function pushUndo(action)
local memOk = hasEnoughMemory()
if not memOk then
while #state.undoStack > 2 do
table.remove(state.undoStack, 1)
end
collectgarbage("collect")
end
if #state.undoStack >= MAX_UNDO then
table.remove(state.undoStack, 1)
end
state.undoStack[#state.undoStack + 1] = action
state.redoStack = {}
state.editSeq = state.editSeq + 1
local undoBytes = 0
for i = 1, #state.undoStack do undoBytes = undoBytes + undoEntryBytes(state.undoStack[i]) end
while undoBytes > UNDO_MAX_BYTES and #state.undoStack > 1 do
undoBytes = undoBytes - undoEntryBytes(table.remove(state.undoStack, 1))
end
end
-- Checks if a directory contains zero entries (including hidden/.bak/.tmp files)
local function isDirCompletelyEmpty(dirPath)
local iter = dir(dirPath)
if not iter then return false end
for fname in iter do
if fname ~= "." and fname ~= ".." then
return false
end
end
return true
end
local function copyFile(src, dst)
local fi = io.open(src, "r")
if not fi then return false end
local fo = io.open(dst, "w")
if not fo then
io.close(fi)
return false
end
local writeOk = true
while true do
local c = io.read(fi, 2048)
if not c or #c == 0 then break end
if not io.write(fo, c) then
writeOk = false
break
end
end
local c1 = io.close(fi)
local c2 = io.close(fo)
if not writeOk or c1 == false or c2 == false then
return false
end
local a, b = fstat(src), fstat(dst)
return a ~= nil and b ~= nil and a.size == b.size
end
-- Dynamic directory scanner bounded solely by real-time available heap
local function scanDir(path)
state.entries = nil
collectgarbage("collect")
local entries = {}
if path ~= "/" then
entries[1] = { name = "..", isDir = true, isParent = true }
end
local dirs, files = {}, {}
local iter = dir(path)
local scanCount = 0
local tmpCount = 0
local ramLimited = false
if iter then
for fname in iter do
scanCount = scanCount + 1
if (scanCount % 25) == 0 then
if not hasEnoughMemory() then
ramLimited = true
break
end
end
if type(fname) == "string" and fname ~= "." and fname ~= ".." and string.sub(fname, 1, 1) ~= "." then
local lowerName = string.lower(fname)
if lowerName ~= "system volume information" and lowerName ~= "$recycle.bin" then
local fullPath = (path == "/" and "/" or path .. "/") .. fname
local info = fstat(fullPath)
if info then
if isDirEntry(info) then
dirs[#dirs + 1] = { name = fname, isDir = true, size = 0 }
elseif isAllowedBrowserEntry(fname) then
files[#files + 1] = { name = fname, isDir = false, size = info.size or 0 }
if string.sub(lowerName, -4) == ".tmp" then tmpCount = tmpCount + 1 end
end
end
end
end
end
end
table.sort(dirs, function(a, b) return string.lower(a.name) < string.lower(b.name) end)
table.sort(files, function(a, b) return string.lower(a.name) < string.lower(b.name) end)
for i = 1, #dirs do entries[#entries + 1] = dirs[i] end
for i = 1, #files do entries[#entries + 1] = files[i] end
dirs = nil
files = nil
state.entries = entries
collectgarbage("collect")
if ramLimited and state.statusMsg == "" then
setStatus("Scan stopped (RAM reserve)", COL_WARN)
end
if tmpCount > 0 and state.statusMsg == "" then
setStatus(string.format("Found %d .tmp file(s): unsaved data?", tmpCount), COL_WARN)
end
end
-- A failed load has already freed the previous buffer: drop the stale file identity so that the
-- empty buffer can never be saved over the file that used to be open.
local function resetOpenFileState()
state.lines = { "" }
state.lineEOL = { "" }
state.filePath = ""
state.fileName = ""
state.hasOpenFile = false
state.readOnlyFile = false
state.modified = false
state.originalBackedUp = false
state.topLine = 1
state.selLine = 1
state.colOffset = 1
state.lastMatchCol = 0
clearHistory()
end
local function loadFile(fullPath, fName)
local info = fstat(fullPath)
if not info or isDirEntry(info) then
setStatus("Err: file not found", COL_WARN)
return false
end
state.lines = nil
state.lineEOL = nil
clearHistory()
collectgarbage("collect")
local fileSize = info.size or 0
local _, maxSafeBytes = getMemoryStats()
if maxSafeBytes and fileSize > maxSafeBytes then
local fileKb = math.ceil(fileSize / 1024)
local maxKb = math.floor(maxSafeBytes / 1024)
resetOpenFileState()
setStatus(string.format("Err: too big (%dK > Max %dK)", fileKb, maxKb), COL_WARN)
return false
end
local f = io.open(fullPath, "r")
if not f then
resetOpenFileState()
setStatus("Err: open failed", COL_WARN)
return false
end
local ok, status, resLines, resEOL, resDefEOL, resBOM = pcall(function()
local newLines = {}
local newEOL = {}
local leftover = ""
local detectedBOM = false
local firstChunk = true
local crlfCount, lfCount = 0, 0
local CR = string.char(13)
local LF = string.char(10)
local CRLF = CR .. LF
local chunkCount = 0
while true do
chunkCount = chunkCount + 1
if (chunkCount % 4) == 0 then
local memOk, freeMem = hasEnoughMemory()
if not memOk then
return false, "Err: low RAM (" .. math.floor(freeMem / 1024) .. "K left)"
end
end
local chunk = io.read(f, 4096)
if not chunk or #chunk == 0 then break end
if string.find(chunk, "\0", 1, true) then
return false, "Err: binary file"
end
if firstChunk then
firstChunk = false
if string.sub(chunk, 1, 3) == "\239\187\191" then
detectedBOM = true
chunk = string.sub(chunk, 4)
end
end
local data = leftover .. chunk
local startPos = 1
while true do
local nlPos = string.find(data, LF, startPos, true)
if not nlPos then
leftover = string.sub(data, startPos)
break
end
local rawLine = string.sub(data, startPos, nlPos - 1)
if string.sub(rawLine, -1) == CR then
newLines[#newLines + 1] = string.sub(rawLine, 1, -2)
newEOL[#newEOL + 1] = CRLF
crlfCount = crlfCount + 1
else
newLines[#newLines + 1] = rawLine
newEOL[#newEOL + 1] = LF
lfCount = lfCount + 1
end
startPos = nlPos + 1
end
end
if #leftover > 0 or #newLines == 0 then
newLines[#newLines + 1] = leftover
newEOL[#newEOL + 1] = ""
end
local defEOL = (crlfCount > lfCount) and CRLF or LF
return true, newLines, newEOL, defEOL, detectedBOM
end)
io.close(f)
collectgarbage("collect")
if not ok or not status then
resetOpenFileState()
setStatus((ok and resLines) or "Err: load failed (OOM)", COL_WARN)
return false
end
state.lines = resLines
state.lineEOL = resEOL
state.defaultEOL = resDefEOL
state.hasBOM = resBOM
state.filePath = fullPath
state.fileName = fName
state.topLine = 1
state.selLine = 1
state.colOffset = 1
state.lastMatchCol = 0
state.modified = false
state.originalBackedUp = false
state.hasOpenFile = true
state.readOnlyFile = isReadOnlyPath(fullPath)
resetTitleScroll()
if state.readOnlyFile then
setStatus("Read-only", COL_WARN)
elseif fstat(fullPath .. ".rescue.tmp") then
setStatus("Rescue found", COL_WARN)
else
setStatus("", COL_TEXT)
end
return true
end
-- ---- Forced-kill / crash protection ---------------------------------------------------------------
local function rescueTargetPath()
  if state.filePath ~= "" then return state.filePath .. ".rescue.tmp" end
  return "/EdgePad.newfile.rescue.tmp"
end

local function removeRescue()
  local p = state.rescuePath
  if p ~= "" then
    if fstat(p) then del(p) end
    state.rescuePath = ""
  end
end

local function writeRescue(force)
  if not state.hasOpenFile or not state.modified then return false end
  local path = rescueTargetPath()
  if isReadOnlyPath(path) then return false end
  local total = #state.lines
  local bytes = state.hasBOM and 3 or 0
  for i = 1, total do
    bytes = bytes + #(state.lines[i] or "") + #(state.lineEOL[i] or "")
  end
  if bytes > RESCUE_MAX_BYTES and not force then return false end
  if state.rescuePath ~= "" and state.rescuePath ~= path and fstat(state.rescuePath) then
    del(state.rescuePath)
  end
  local f = io.open(path, "w")
  if not f then return false end
  if state.hasBOM then io.write(f, "\239\187\191") end
  local step = 100
  for i = 1, total, step do
    local last = math.min(i + step - 1, total)
    local buf = {}
    for k = i, last do
      buf[#buf + 1] = state.lines[k] .. (state.lineEOL[k] or "")
    end
    local block = table.concat(buf)
    if #block > 0 then io.write(f, block) end
  end
  io.close(f)
  local info = fstat(path)
  state.rescuePath = path
  return info ~= nil and (info.size or -1) == bytes
end

local function emergencyRescue(where, err)
  pcall(function()
    writeRescue(true)
    local f = io.open("/EdgePad.err.txt", "w")
    if f then
      io.write(f, tostring(where) .. ": " .. tostring(err) .. "\n")
      io.close(f)
    end
  end)
end

-- Wraps a UI callback: on a Lua error, mirror the buffer, then ask the main loop to exit cleanly.
local function guard(fn, where)
  if type(fn) ~= "function" then return fn end
  return function(...)
    local ok, res = pcall(fn, ...)
    if ok then return res end
    emergencyRescue(where, res)
    state.pendingAction = "force_exit"
    return nil
  end
end

local UI = {}
function UI.button(p)
  p.press = guard(p.press, "press")
  p.longpress = guard(p.longpress, "longpress")
  return lvgl.button(p)
end
function UI.boxButton(box, p)
  p.press = guard(p.press, "press")
  p.longpress = guard(p.longpress, "longpress")
  return box:button(p)
end
function UI.textEdit(p)
  p.set = guard(p.set, "set")
  return lvgl.textEdit(p)
end

-- Atomic & self-healing save with session-immutable original .bak
local function saveFile(targetPath)
  if isReadOnlyPath(targetPath) then
    setStatus("Err: read-only", COL_WARN)
    return false
  end
  local total = #state.lines
  local expectedBytes = state.hasBOM and 3 or 0
  for i = 1, total do
    expectedBytes = expectedBytes + #(state.lines[i] or "") + #(state.lineEOL[i] or "")
  end
  local destInfo = fstat(targetPath)
  if isDirEntry(destInfo) then
    setStatus("Err: is a dir", COL_WARN)
    return false
  end
  local isNewTarget = (targetPath ~= state.filePath)
  if isNewTarget then
    state.originalBackedUp = false
  end
  local tmpPath    = targetPath .. ".tmp"
  local bakPath    = targetPath .. ".bak"
  local bakTmpPath = targetPath .. ".bak.tmp"
  if fstat(tmpPath) then del(tmpPath) end
  local f = io.open(tmpPath, "w")
  if not f then
    setStatus("Err: .tmp open", COL_WARN)
    return false
  end
  local writeFailed = false
  if state.hasBOM then
    if not io.write(f, "\239\187\191") then writeFailed = true end
  end
  if not writeFailed then
    local step = 100
    for i = 1, total, step do
      local last = math.min(i + step - 1, total)
      local buf = {}
      for k = i, last do
        buf[#buf + 1] = state.lines[k] .. (state.lineEOL[k] or "")
      end
      local block = table.concat(buf)
      if #block > 0 then
        if not io.write(f, block) then
          writeFailed = true
          break
        end
      end
    end
  end
  local cOk = io.close(f)
  if writeFailed or cOk == false then
    if fstat(tmpPath) then del(tmpPath) end
    setStatus("Err: SD write", COL_WARN)
    return false
  end
  local tmpInfo = fstat(tmpPath)
  if not tmpInfo or (tmpInfo.size or -1) ~= expectedBytes then
    if tmpInfo then del(tmpPath) end
    setStatus("Err: size check", COL_WARN)
    return false
  end
  if destInfo ~= nil and not state.originalBackedUp then
    if fstat(bakTmpPath) then del(bakTmpPath) end
    if not copyFile(targetPath, bakTmpPath) then
      if fstat(bakTmpPath) then del(bakTmpPath) end
      del(tmpPath)
      setStatus("Err: backup fail", COL_WARN)
      return false
    end
    if not copyFile(bakTmpPath, bakPath) then
      del(bakTmpPath)
      del(tmpPath)
      setStatus("Err: .bak write", COL_WARN)
      return false
    end
    del(bakTmpPath)
    state.originalBackedUp = true
  end
  if not copyFile(tmpPath, targetPath) then
    if destInfo ~= nil and fstat(bakPath) and copyFile(bakPath, targetPath) then
      setStatus("Err: write (.tmp kept)", COL_WARN)
    else
      setStatus("Err: copy (.tmp kept)", COL_WARN)
    end
    return false
  end
  del(tmpPath)
  state.filePath = targetPath
  local newFName = string.match(targetPath, "([^/]+)$") or targetPath
  if newFName ~= state.fileName then
    state.fileName = newFName
    resetTitleScroll()
  end
  state.modified = false
  state.readOnlyFile = false
  removeRescue()
  setStatus("Saved", COL_OK, 250)
  return true
end

local buildUI
local function switchScreen(scr)
  state.screen = scr
  buildUI()
end

local function selectLine(idx, keepCol)
  state.selLine = math.max(1, math.min(#state.lines, idx))
  if not keepCol then
    state.colOffset = 1
    state.lastMatchCol = 0
  else
    local maxCol = #(state.lines[state.selLine] or "") + 1
    state.colOffset = math.max(1, math.min(maxCol, state.colOffset))
  end
  if state.selLine < state.topLine then
    state.topLine = state.selLine
  elseif state.selLine >= state.topLine + VISIBLE_LINES then
    state.topLine = state.selLine - VISIBLE_LINES + 1
  end
end

local function findNext(fromStart, wrapAround)
  local q = state.searchQuery
  if not q or q == "" then
    setStatus("Empty text", COL_WARN)
    return false
  end
  local qLower = string.lower(q)
  local total = #state.lines
  local startLine = fromStart and 1 or state.selLine
  local startCol = fromStart and 1 or (state.lastMatchCol > 0 and (state.lastMatchCol + 1) or state.colOffset)
  local maxPass = (not fromStart and wrapAround) and 2 or 1
  for pass = 1, maxPass do
    local firstL = (pass == 1) and startLine or 1
    local lastL  = (pass == 1) and total or startLine
    for l = firstL, lastL do
      local cInit = (pass == 1 and l == startLine) and startCol or 1
      local lineStr = state.lines[l]
      if #lineStr >= cInit then
        local foundPos = string.find(string.lower(lineStr), qLower, cInit, true)
        if foundPos then
          selectLine(l, true)
          state.lastMatchCol = foundPos
          if foundPos < state.colOffset or foundPos > state.colOffset + WIN_EDIT_LEN - #q then
            state.colOffset = utf8RetreatChars(lineStr, foundPos, 10)
          end
          setStatus((pass == 2) and "Wrapped" or "Found", COL_OK, 250)
          return true
        end
      end
    end
  end
  state.lastMatchCol = 0
  setStatus("Not found", COL_WARN, 250)
  return false
end

local function applyHistoryStep(isRedo)
  local srcStack = isRedo and state.redoStack or state.undoStack
  local dstStack = isRedo and state.undoStack or state.redoStack
  if #srcStack == 0 then
    setStatus(isRedo and "No redo" or "No undo", COL_TEXT, 250)
    return
  end
  local u = table.remove(srcStack)
  dstStack[#dstStack + 1] = u
  if not isRedo then
    if u.type == "edit" then
      state.lines[u.idx] = u.oldL1
      state.lineEOL[u.idx] = u.oldE1
      state.colOffset = u.col
      selectLine(u.idx, true)
    elseif u.type == "split" then
      state.lines[u.idx] = u.oldL1
      state.lineEOL[u.idx] = u.oldE1
      table.remove(state.lines, u.idx + 1)
      table.remove(state.lineEOL, u.idx + 1)
      state.colOffset = u.col
      selectLine(u.idx, true)
    elseif u.type == "join" then
      state.lines[u.idx] = u.oldL1
      state.lineEOL[u.idx] = u.oldE1
      table.insert(state.lines, u.idx + 1, u.oldL2)
      table.insert(state.lineEOL, u.idx + 1, u.oldE2)
      state.colOffset = u.col
      selectLine(u.idx, true)
    elseif u.type == "insert" then
      table.remove(state.lines, u.idx)
      table.remove(state.lineEOL, u.idx)
      if u.prevIdx and u.prevEol ~= nil then
        state.lineEOL[u.prevIdx] = u.prevEol
      end
      selectLine(math.max(1, u.idx - 1))
    elseif u.type == "delete" then
      if u.wasSingle then
        state.lines = { u.oldL1 }
        state.lineEOL = { u.oldE1 }
      else
        table.insert(state.lines, u.idx, u.oldL1)
        table.insert(state.lineEOL, u.idx, u.oldE1)
      end
      state.colOffset = u.col
      selectLine(u.idx, true)
    end
  else
    if u.type == "edit" then
      state.lines[u.idx] = u.newL1
      state.lineEOL[u.idx] = u.newE1
      state.colOffset = u.col
      selectLine(u.idx, true)
    elseif u.type == "split" then
      state.lines[u.idx] = u.newL1
      state.lineEOL[u.idx] = u.newE1
      table.insert(state.lines, u.idx + 1, u.newL2)
      table.insert(state.lineEOL, u.idx + 1, u.newE2)
      selectLine(u.idx + 1, false)
    elseif u.type == "join" then
      state.lines[u.idx] = u.newL1
      state.lineEOL[u.idx] = u.newE1
      table.remove(state.lines, u.idx + 1)
      table.remove(state.lineEOL, u.idx + 1)
      state.colOffset = u.col
      selectLine(u.idx, true)
    elseif u.type == "insert" then
      if u.prevIdx and u.newPrevEol ~= nil then
        state.lineEOL[u.prevIdx] = u.newPrevEol
      end
      table.insert(state.lines, u.idx, u.text or "")
      table.insert(state.lineEOL, u.idx, u.newEol)
      selectLine(u.idx, false)
    elseif u.type == "delete" then
if u.wasSingle then
state.lines = { "" }
state.lineEOL = { "" }
state.colOffset = 1
else
table.remove(state.lines, u.idx)
table.remove(state.lineEOL, u.idx)
selectLine(math.min(u.idx, #state.lines))
end
end
end
state.modified = true
state.editSeq = state.editSeq + 1
local rem = #srcStack
local label = isRedo and ("Redo:" .. rem) or ("Undo:" .. rem)
if rem == 0 then
setStatus(label, COL_OK, 250)
else
setStatus(label, COL_OK, 0)
end
end
local function goParentDir(dirPath)
if dirPath == "/" then return "/" end
local parent = string.match(dirPath, "^(.*)/[^/]+$")
if not parent or parent == "" then return "/" end
return parent
end
local function buildBrowserUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
local hasBack = (state.hasOpenFile == true)
local hdrW = hasBack and 254 or 310
local hdrMaxChars = hasBack and 30 or 37
uiRefs.marqueeLabel = lvgl.label({
x = 6, y = 6, w = hdrW, h = 24,
text = getMarqueeText(state.curDir, hdrMaxChars),
color = COL_TITLE
})
uiRefs.marqueeFull = state.curDir
uiRefs.marqueeMax = hdrMaxChars
local defaultInfo = isReadOnlyPath(state.curDir) and "READ-ONLY folder: view only" or "Long-ENTER on item: Rename file / Delete"
local infoText = (state.statusMsg ~= "") and state.statusMsg or defaultInfo
local infoColor = (state.statusMsg ~= "") and state.statusColor or COL_TITLE
local statusLbl = lvgl.label({
x = 8, y = 32, w = 464, h = 22,
text = infoText,
color = infoColor
})
-- Liste créée EN PREMIER pour donner le focus LVGL initial à '..' (ou 1er élément à la racine)
local box = lvgl.box({
x = 6, y = 56, w = 468, h = 210,
flexFlow = lvgl.FLOW_COLUMN
})
local renderedCount = 0
for idx = 1, #state.entries do
if (idx % 10) == 0 and not hasEnoughMemory() then
break
end
local entry = state.entries[idx]
local rawLabel
if entry.isParent then
rawLabel = ".."
elseif entry.isDir then
rawLabel = "[DIR] " .. entry.name
else
local kb = math.max(1, math.ceil(entry.size / 1024))
local ext4 = string.sub(string.lower(entry.name), -4)
local prefix = (ext4 == ".bak") and "[BAK] " or ((ext4 == ".tmp") and "[TMP] " or "")
rawLabel = prefix .. entry.name .. " (" .. kb .. " KB)"
end
UI.boxButton(box, {
w = 446, h = 32,
text = formatBrowserLabel(rawLabel, 412),
color = COL_LINE_UNSEL,
press = function()
if entry.isParent then
state.curDir = goParentDir(state.curDir)
setStatus("", COL_TEXT)
scanDir(state.curDir)
buildUI()
elseif entry.isDir then
state.curDir = (state.curDir == "/" and "/" or state.curDir .. "/") .. entry.name
setStatus("", COL_TEXT)
scanDir(state.curDir)
buildUI()
else
local full = (state.curDir == "/" and "/" or state.curDir .. "/") .. entry.name
if loadFile(full, entry.name) then
switchScreen("editor")
else
buildUI()
end
end
end,
longpress = function()
if entry.isParent then
setStatus("Cannot rename/delete ..", COL_WARN)
buildUI()
elseif isReadOnlyPath(state.curDir) then
setStatus("Read-only folder", COL_WARN)
buildUI()
else
state.targetEntry = entry
state.renameInput = entry.name
setStatus("", COL_TEXT)
switchScreen("fileops")
end
end
})
renderedCount = renderedCount + 1
end
if renderedCount < #state.entries then
local truncMsg = string.format("Showing %d/%d items (RAM reserve)", renderedCount, #state.entries)
statusLbl:set({ text = truncMsg, color = COL_WARN })
end
local xPos = hasBack and 264 or 320
UI.button({
x = xPos, y = 4, w = 72, h = 26,
text = "+ Dir...",
color = COL_MENU_ITEM,
press = function()
if isReadOnlyPath(state.curDir) then
setStatus("Read-only folder", COL_WARN)
buildUI()
return
end
state.newDirInput = ""
state.newDirReturnScreen = "browser"
setStatus("", COL_TEXT)
switchScreen("newdir")
end
})
xPos = xPos + 76
UI.button({
x = xPos, y = 4, w = 74, h = 26,
text = "+ File...",
color = COL_MENU_ITEM,
press = function()
if isReadOnlyPath(state.curDir) then
setStatus("Read-only folder", COL_WARN)
buildUI()
return
end
state.lines = { "" }
state.lineEOL = { "" }
state.defaultEOL = "\n"
state.readOnlyFile = false
state.hasBOM = false
state.filePath = ""
state.fileName = "new.txt"
state.saveDir = state.curDir
state.saveName = "new.txt"
state.topLine = 1
state.selLine = 1
state.colOffset = 1
state.lastMatchCol = 0
clearHistory()
state.modified = false
state.originalBackedUp = false
state.hasOpenFile = true
resetTitleScroll()
setStatus("New*", COL_TEXT)
switchScreen("editor")
end
})
if hasBack then
UI.button({
x = 418, y = 4, w = 56, h = 26,
text = "Cancel",
color = COL_FOCUS,
press = function()
setStatus(state.modified and "Unsaved*" or "", state.modified and COL_WARN or COL_TEXT)
switchScreen("filemenu")
end
})
end
end
-- Root Quit Confirmation Screen (triggered by RTN at '/') — safe option first
local function buildConfirmQuitUI()
uiRefs = {}
lvgl.clear()
lvgl.label({
x = 14, y = 24, w = 452, h = 28,
text = "EXIT EDGEPAD?",
color = COL_TITLE
})
lvgl.label({
x = 14, y = 66, w = 452, h = 24,
text = "You are at the SD card root (/).",
color = COL_TEXT
})
lvgl.label({
x = 14, y = 96, w = 452, h = 24,
text = "Do you want to close EdgePad?",
color = COL_TEXT
})
UI.button({
x = 14, y = 148, w = 452, h = 44,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
setStatus("", COL_TEXT)
switchScreen("browser")
end
})
UI.button({
x = 14, y = 204, w = 452, h = 44,
text = "Exit EdgePad",
color = COL_WARN,
press = function()
state.pendingAction = "force_exit"
end
})
end
-- Consistent 6-item File Menu with full-width scrolling filename & document stats line
local function buildFileMenuUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
local modStatus = state.modified and " [Modified*]" or (state.readOnlyFile and " [RO]" or "")
local maxChars = (state.modified or state.readOnlyFile) and 44 or 56
uiRefs.marqueeLabel = lvgl.label({
x = 14, y = 6, w = 452, h = 22,
text = getMarqueeText(state.fileName, maxChars) .. modStatus,
color = COL_TITLE
})
uiRefs.marqueeFull = state.fileName
uiRefs.marqueeMax = maxChars
uiRefs.marqueeSuffix = modStatus
lvgl.label({
x = 14, y = 28, w = 452, h = 20,
text = getDocumentStatsText(),
color = COL_TEXT
})
local isNewFile = (state.filePath == "")
local canSave   = state.modified or isNewFile
local canReload = state.modified and (not isNewFile)
local yPos = 52
local btnH = 31
local gap  = 4
-- 1. Open / New...
UI.button({
x = 14, y = yPos, w = 452, h = btnH,
text = "Open / New...",
color = COL_MENU_ITEM,
active = function() return true end,
press = function()
if state.modified then
state.pendingAction = "browser"
switchScreen("confirm")
else
setStatus("", COL_TEXT)
scanDir(state.curDir)
switchScreen("browser")
end
end
})
yPos = yPos + btnH + gap
-- 2. Save File / Save New File...
UI.button({
x = 14, y = yPos, w = 452, h = btnH,
text = isNewFile and "Save New File..." or "Save File",
color = canSave and COL_OK or COL_DISABLED,
active = function() return canSave end,
press = function()
if not canSave then return end
if not isNewFile then
state.fileConfirmMode = "save"
switchScreen("file_confirm")
else
state.saveDir = state.curDir
state.saveName = state.fileName ~= "" and state.fileName or "new.txt"
state.exitAfterSave = false
state.saveAsReturnScreen = "filemenu"
setStatus("", COL_TEXT)
switchScreen("saveas")
end
end
})
yPos = yPos + btnH + gap
-- 3. Save As...
UI.button({
x = 14, y = yPos, w = 452, h = btnH,
text = "Save As...",
color = COL_MENU_ITEM,
active = function() return true end,
press = function()
state.saveDir = state.curDir
state.saveName = state.fileName ~= "" and state.fileName or "new.txt"
state.exitAfterSave = false
state.saveAsReturnScreen = "filemenu"
setStatus("", COL_TEXT)
switchScreen("saveas")
end
})
yPos = yPos + btnH + gap
-- 4. Discard & Reload Original
UI.button({
x = 14, y = yPos, w = 452, h = btnH,
text = "Discard & Reload Original",
color = canReload and COL_WARN or COL_DISABLED,
active = function() return canReload end,
press = function()
if not canReload then return end
state.fileConfirmMode = "reload"
switchScreen("file_confirm")
end
})
yPos = yPos + btnH + gap
-- 5. Back to Editor
UI.button({
x = 14, y = yPos, w = 452, h = btnH,
text = "Back to Editor",
color = COL_MENU_ITEM,
active = function() return true end,
press = function()
switchScreen("editor")
end
})
yPos = yPos + btnH + gap
-- 6. Exit EdgePad
UI.button({
x = 14, y = yPos, w = 452, h = btnH,
text = "Exit EdgePad",
color = COL_WARN,
active = function() return true end,
press = function()
if state.modified then
state.pendingAction = "exit"
switchScreen("confirm")
else
state.pendingAction = "force_exit"
end
end
})
end
-- Explicit Confirmation Screen for Save Overwrite & Discard/Reload Original
local function buildFileConfirmUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
local isSave = (state.fileConfirmMode == "save")
local titleTxt = isSave and "CONFIRM SAVE FILE" or "DISCARD & RELOAD ORIGINAL?"
local titleCol = isSave and COL_OK or COL_WARN
local desc1 = isSave
and "Overwrite file on SD card (creates .bak)?"
or "Discard all unsaved edits and reload from SD?"
local desc2 = isSave
and (state.modified and "Unsaved changes will be written." or "File has no pending modifications.")
or "This will reset your current Undo/Redo history."
lvgl.label({
x = 14, y = 16, w = 452, h = 28,
text = titleTxt,
color = titleCol
})
uiRefs.marqueeLabel = lvgl.label({
x = 14, y = 52, w = 452, h = 24,
text = "File: " .. getMarqueeText(state.fileName, 50),
color = COL_TITLE
})
uiRefs.marqueeFull = state.fileName
uiRefs.marqueeMax = 50
uiRefs.marqueePrefix = "File: "
lvgl.label({
x = 14, y = 84, w = 452, h = 24,
text = desc1,
color = COL_TEXT
})
lvgl.label({
x = 14, y = 112, w = 452, h = 24,
text = desc2,
color = isSave and COL_TEXT or COL_WARN
})
if not isSave then
-- En mode Reload (destructif), Cancel est créé en premier pour recevoir le focus
UI.button({
x = 14, y = 210, w = 452, h = 44,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
switchScreen("filemenu")
end
})
end
UI.button({
x = 14, y = 156, w = 452, h = 44,
text = isSave and "Confirm Save" or "Confirm Reload Original",
color = titleCol,
press = function()
if isSave then
saveFile(state.filePath)
switchScreen("editor")
else
removeRescue()
if loadFile(state.filePath, state.fileName) then
switchScreen("editor")
else
scanDir(state.curDir)
switchScreen("browser")
end
end
end
})
if isSave then
UI.button({
x = 14, y = 210, w = 452, h = 44,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
switchScreen("filemenu")
end
})
end
end
-- Create Folder Screen (supports both Browser and Save-As Folder Picker with marquee header)
local function buildNewDirUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
local retScreen = state.newDirReturnScreen or "browser"
local baseDir = (retScreen == "dirpicker") and state.dirPickerDir or state.curDir
lvgl.label({
x = 10, y = 10, w = 460, h = 24,
text = "CREATE NEW FOLDER",
color = COL_TITLE
})
uiRefs.marqueeLabel = lvgl.label({
x = 10, y = 40, w = 460, h = 22,
text = "Parent: " .. getMarqueeText(baseDir, 49),
color = COL_FOCUS
})
uiRefs.marqueeFull = baseDir
uiRefs.marqueeMax = 49
uiRefs.marqueePrefix = "Parent: "
lvgl.label({
x = 10, y = 72, w = 300, h = 22,
text = "Folder name:",
color = COL_TEXT
})
UI.textEdit({
x = 10, y = 98, w = 460, h = 36,
length = 64,
value = function() return state.newDirInput end,
set = function(val) state.newDirInput = val end
})
if state.statusMsg ~= "" then
lvgl.label({
x = 10, y = 144, w = 460, h = 22,
text = state.statusMsg,
color = state.statusColor
})
end
UI.button({
x = 10, y = 196, w = 224, h = 46,
text = "Create Folder",
color = COL_OK,
press = function()
local dName = state.newDirInput
if isReadOnlyPath(baseDir) then
setStatus("Err: read-only folder", COL_WARN)
buildUI()
return
end
if not isValidDirName(dName) then
setStatus("Err: invalid folder name", COL_WARN)
buildUI()
return
end
if type(mkdir) ~= "function" then
setStatus("Err: mkdir unsupported", COL_WARN)
buildUI()
return
end
local fullPath = (baseDir == "/" and "/" or baseDir .. "/") .. dName
if fstat(fullPath) ~= nil then
setStatus("Err: already exists!", COL_WARN)
buildUI()
return
end
mkdir(fullPath)
local info = fstat(fullPath)
if not isDirEntry(info) then
setStatus("Err: mkdir failed", COL_WARN)
buildUI()
return
end
if retScreen == "dirpicker" then
state.dirPickerDir = fullPath
setStatus("Created: " .. dName, COL_OK)
scanDir(state.dirPickerDir)
else
setStatus("Created folder: " .. dName, COL_OK)
scanDir(state.curDir)
end
state.newDirReturnScreen = "browser"
switchScreen(retScreen)
end
})
UI.button({
x = 246, y = 196, w = 224, h = 46,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
setStatus("", COL_TEXT)
state.newDirReturnScreen = "browser"
switchScreen(retScreen)
end
})
end
-- Folder Picker Screen for Save As (marquee path, browse subfolders, create/delete empty folder)
local function buildDirPickerUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
uiRefs.marqueeLabel = lvgl.label({
x = 6, y = 6, w = 386, h = 24,
text = "DEST: " .. getMarqueeText(state.dirPickerDir, 42),
color = COL_TITLE
})
uiRefs.marqueeFull = state.dirPickerDir
uiRefs.marqueeMax = 42
uiRefs.marqueePrefix = "DEST: "
local infoText = (state.statusMsg ~= "") and state.statusMsg or "Select folder or Long-ENTER to delete empty dir"
local infoColor = (state.statusMsg ~= "") and state.statusColor or COL_TEXT
lvgl.label({
x = 8, y = 32, w = 464, h = 20,
text = infoText,
color = infoColor
})
-- Liste des dossiers créée EN PREMIER pour donner le focus LVGL initial à '..' (ou 1er dossier)
local box = lvgl.box({
x = 6, y = 54, w = 468, h = 166,
flexFlow = lvgl.FLOW_COLUMN
})
for idx = 1, #state.entries do
if (idx % 10) == 0 and not hasEnoughMemory() then
break
end
local entry = state.entries[idx]
if entry.isParent or entry.isDir then
local rawLabel = entry.isParent and ".." or ("[DIR] " .. entry.name)
UI.boxButton(box, {
w = 446, h = 30,
text = formatBrowserLabel(rawLabel, 412),
color = COL_LINE_UNSEL,
press = function()
if entry.isParent then
state.dirPickerDir = goParentDir(state.dirPickerDir)
else
state.dirPickerDir = (state.dirPickerDir == "/" and "/" or state.dirPickerDir .. "/") .. entry.name
end
setStatus("", COL_TEXT)
scanDir(state.dirPickerDir)
buildUI()
end,
longpress = function()
if entry.isParent then
setStatus("Cannot delete ..", COL_WARN)
buildUI()
return
end
local fullPath = (state.dirPickerDir == "/" and "/" or state.dirPickerDir .. "/") .. entry.name
if isReadOnlyPath(fullPath) then
setStatus("Err: read-only folder", COL_WARN)
buildUI()
return
end
if isProtectedSystemDir(fullPath) then
setStatus("Err: system folder locked", COL_WARN)
buildUI()
return
end
if not isDirCompletelyEmpty(fullPath) then
setStatus("Err: folder is not empty!", COL_WARN)
buildUI()
return
end
state.targetEntry = entry
state.delReturnScreen = "dirpicker"
setStatus("", COL_TEXT)
switchScreen("confirm_del")
end
})
end
end
UI.button({
x = 10, y = 224, w = 266, h = 42,
text = "Select This Folder",
color = COL_OK,
press = function()
if isReadOnlyPath(state.dirPickerDir) then
setStatus("Err: read-only folder", COL_WARN)
buildUI()
return
end
state.saveDir = state.dirPickerDir
setStatus("", COL_TEXT)
switchScreen("saveas")
end
})
UI.button({
x = 286, y = 224, w = 184, h = 42,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
setStatus("", COL_TEXT)
switchScreen("saveas")
end
})
UI.button({
x = 396, y = 4, w = 78, h = 26,
text = "+ Dir...",
color = COL_MENU_ITEM,
press = function()
if isReadOnlyPath(state.dirPickerDir) then
setStatus("Read-only folder", COL_WARN)
buildUI()
return
end
state.newDirInput = ""
state.newDirReturnScreen = "dirpicker"
setStatus("", COL_TEXT)
switchScreen("newdir")
end
})
end
-- File Operations Screen: rename is for FILES ONLY (folders can never be renamed); empty folders/files can be deleted.
local function buildFileOpsUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
local entry = state.targetEntry
if not entry or entry.isParent then
switchScreen("browser")
return
end
local srcPath = (state.curDir == "/" and "/" or state.curDir .. "/") .. entry.name
local isFolder = (entry.isDir == true)
local headerTxt = isFolder and "FOLDER MANAGER" or string.format("FILE MANAGER (%d KB)", math.max(1, math.ceil((entry.size or 0) / 1024)))
lvgl.label({
x = 10, y = 6, w = 460, h = 24,
text = headerTxt,
color = COL_TITLE
})
uiRefs.marqueeLabel = lvgl.label({
x = 10, y = 32, w = 460, h = 22,
text = "Target: " .. getMarqueeText(srcPath, 49),
color = COL_FOCUS
})
uiRefs.marqueeFull = srcPath
uiRefs.marqueeMax = 49
uiRefs.marqueePrefix = "Target: "
if isFolder then
lvgl.label({
x = 10, y = 60, w = 460, h = 20,
text = "Folders cannot be renamed.",
color = COL_TEXT
})
lvgl.label({
x = 10, y = 84, w = 460, h = 20,
text = "Only an empty folder can be deleted.",
color = COL_TEXT
})
else
lvgl.label({
x = 10, y = 60, w = 260, h = 20,
text = "New name (for Rename):",
color = COL_TEXT
})
UI.textEdit({
x = 10, y = 82, w = 460, h = 34,
length = 80,
value = function() return state.renameInput end,
set = function(val) state.renameInput = val end
})
end
if state.statusMsg ~= "" then
lvgl.label({
x = 10, y = 122, w = 460, h = 22,
text = state.statusMsg,
color = state.statusColor
})
end
if isFolder then
-- Pour un dossier, Cancel est créé en premier pour recevoir le focus par défaut
UI.button({
x = 10, y = 212, w = 460, h = 42,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
state.targetEntry = nil
setStatus("", COL_TEXT)
switchScreen("browser")
end
})
else
UI.button({
x = 10, y = 152, w = 224, h = 44,
text = "Confirm Rename",
color = COL_OK,
press = function()
if isReadOnlyPath(srcPath) then
setStatus("Err: read-only folder", COL_WARN)
buildUI()
return
end
local newName = state.renameInput
if newName == entry.name then
setStatus("Err: same name", COL_WARN)
buildUI()
return
end
if not isValidSaveFileName(newName) then
setStatus("Err: invalid/forbidden name", COL_WARN)
buildUI()
return
end
local dstPath = (state.curDir == "/" and "/" or state.curDir .. "/") .. newName
if fstat(dstPath) ~= nil then
setStatus("Err: file already exists!", COL_WARN)
buildUI()
return
end
if not fstat(srcPath) then
setStatus("Err: source missing", COL_WARN)
buildUI()
return
end
if not copyFile(srcPath, dstPath) then
if fstat(dstPath) then del(dstPath) end
setStatus("Err: rename copy failed", COL_WARN)
buildUI()
return
end
del(srcPath)
if fstat(srcPath) ~= nil then
setStatus("Err: old file locked", COL_WARN)
buildUI()
return
end
if state.filePath == srcPath then
state.filePath = dstPath
state.fileName = newName
state.originalBackedUp = false
resetTitleScroll()
end
state.targetEntry = nil
setStatus("Renamed -> " .. newName, COL_OK)
scanDir(state.curDir)
switchScreen("browser")
end
})
end
UI.button({
x = isFolder and 10 or 246, y = 152, w = isFolder and 460 or 224, h = 44,
text = isFolder and "Delete Empty Dir..." or "Delete File...",
color = COL_WARN,
press = function()
if isReadOnlyPath(srcPath) then
setStatus("Err: read-only folder", COL_WARN)
buildUI()
return
end
if isFolder then
if isProtectedSystemDir(srcPath) then
setStatus("Err: system folder locked", COL_WARN)
buildUI()
return
end
if not isDirCompletelyEmpty(srcPath) then
setStatus("Err: folder is not empty!", COL_WARN)
buildUI()
return
end
end
state.delReturnScreen = "browser"
setStatus("", COL_TEXT)
switchScreen("confirm_del")
end
})
if not isFolder then
UI.button({
x = 10, y = 212, w = 460, h = 42,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
state.targetEntry = nil
setStatus("", COL_TEXT)
switchScreen("browser")
end
})
end
end
-- Second-step Permanent Delete Confirmation Screen (Files & Verified-Empty Folders)
local function buildConfirmDelUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
local retScreen = state.delReturnScreen or "browser"
local baseDir = (retScreen == "dirpicker") and state.dirPickerDir or state.curDir
local entry = state.targetEntry
if not entry or entry.isParent then
state.delReturnScreen = "browser"
switchScreen(retScreen)
return
end
local delPath = (baseDir == "/" and "/" or baseDir .. "/") .. entry.name
local isFolder = (entry.isDir == true)
local itemDesc = isFolder
and ("Empty folder: " .. shortFileName(entry.name, 42))
or string.format("File: %s (%d KB)", shortFileName(entry.name, 42), math.max(1, math.ceil((entry.size or 0) / 1024)))
lvgl.label({
x = 14, y = 14, w = 452, h = 28,
text = isFolder and "DELETE EMPTY FOLDER!" or "PERMANENT DELETE!",
color = COL_WARN
})
lvgl.label({
x = 14, y = 50, w = 452, h = 24,
text = itemDesc,
color = COL_TITLE
})
uiRefs.marqueeLabel = lvgl.label({
x = 14, y = 80, w = 452, h = 24,
text = "Path: " .. getMarqueeText(delPath, 50),
color = COL_TEXT
})
uiRefs.marqueeFull = delPath
uiRefs.marqueeMax = 50
uiRefs.marqueePrefix = "Path: "
lvgl.label({
x = 14, y = 112, w = 452, h = 24,
text = "This cannot be undone. Delete permanently?",
color = COL_WARN
})
-- Cancel créé en premier pour recevoir le focus par défaut
UI.button({
x = 14, y = 210, w = 452, h = 44,
text = isFolder and "Cancel (Keep Folder)" or "Cancel (Keep File)",
color = COL_MENU_ITEM,
press = function()
state.targetEntry = nil
state.delReturnScreen = "browser"
setStatus("", COL_TEXT)
switchScreen(retScreen)
end
})
UI.button({
x = 14, y = 156, w = 452, h = 44,
text = "Confirm Delete",
color = COL_WARN,
press = function()
local failScreen = (retScreen == "dirpicker") and "dirpicker" or "fileops"
if isReadOnlyPath(delPath) then
setStatus("Err: read-only folder", COL_WARN)
switchScreen(failScreen)
return
end
local info = fstat(delPath)
if not info then
setStatus("Err: target missing", COL_WARN)
switchScreen(failScreen)
return
end
if isFolder then
if not isDirEntry(info) or isProtectedSystemDir(delPath) then
setStatus("Err: invalid/locked dir", COL_WARN)
switchScreen(failScreen)
return
end
if not isDirCompletelyEmpty(delPath) then
setStatus("Err: folder not empty!", COL_WARN)
switchScreen(failScreen)
return
end
else
if isDirEntry(info) then
setStatus("Err: is a folder", COL_WARN)
switchScreen(failScreen)
return
end
end
del(delPath)
if fstat(delPath) ~= nil then
setStatus("Err: delete failed", COL_WARN)
switchScreen(failScreen)
return
end
if not isFolder then
if fstat(delPath .. ".rescue.tmp") then del(delPath .. ".rescue.tmp") end
if state.filePath == delPath then
state.filePath = ""
end
end
state.targetEntry = nil
state.delReturnScreen = "browser"
setStatus("Deleted: " .. entry.name, COL_OK)
scanDir(baseDir)
switchScreen(retScreen)
end
})
end
-- Pixel-calibrated line snippet (382px usable inside 400px button -> zero left/right clipping)
local function formatLineSnippet(raw, viewStart)
  local _, safeStart = utf8SafeSlice(raw, viewStart, 1)
  local hasLeftEllipsis = (safeStart > 1 and #raw > 0)
  local prefix = hasLeftEllipsis and ".." or ""
  local availPx = hasLeftEllipsis and (368 - 12) or 368
  local snippet, truncated = fitSnippetToPixels(raw, safeStart, availPx)
  snippet = string.gsub(snippet, "\t", ">>")
  snippet = string.gsub(snippet, "[%z\1-\31\127]", "?")
  local suffix = truncated and ".." or ""
  if snippet == "" and not hasLeftEllipsis then
    return " " .. suffix
  end
  return prefix .. snippet .. suffix
end

local function windowIsProtected(s)
  if state.readOnlyFile then return true end
  if hasDangerousControlChars(s) then return true end
  local _, tabs = string.gsub(s, "\t", "")
  if tabs > 0 then
    if string.find(s, ">>", 1, true) then return true end
    if #s + tabs >= TEXT_EDIT_MAX - 1 then return true end
  end
  return false
end

local function blockIfReadOnly()
  if state.readOnlyFile then
    setStatus("Read-only", COL_WARN, 150)
    return true
  end
  return false
end

local function refreshEditorView()
  if not uiRefs.fileLabel then return end
  local curLineStr = state.lines[state.selLine] or ""
  local sliceStr, safeStart = utf8SafeSlice(curLineStr, state.colOffset, WIN_EDIT_LEN)
  state.colOffset = safeStart
  uiRefs.fileLabel:set({ text = getMarqueeText(state.fileName, TITLE_MAX_CHARS) })
  uiRefs.lineLabel:set({ text = "L" .. state.selLine .. "/" .. #state.lines })
  uiRefs.colLabel:set({ text = formatColIndicator(curLineStr, safeStart, sliceStr) })
  uiRefs.statusLabel:set({ text = state.statusMsg, color = state.statusColor })
  local isProtected = windowIsProtected(sliceStr)
  if isProtected ~= uiRefs.lastProtected then
    buildUI()
    return
  end
  if uiRefs.editField and not isProtected then
    uiRefs.editField:set({})
  end
  if uiRefs.selRect then
    local selRowY = 62 + ((state.selLine - state.topLine) * 28)
    uiRefs.selRect:set({ y = selRowY - 1 })
  end
  for i = 0, VISIBLE_LINES - 1 do
    local lineIdx = state.topLine + i
    local numLbl = uiRefs.lineNums[i + 1]
    local btn = uiRefs.lineBtns[i + 1]
    if numLbl and btn then
      if lineIdx <= #state.lines then
        local isSel = (lineIdx == state.selLine)
        local raw = state.lines[lineIdx]
        local viewStart = isSel and state.colOffset or 1
        numLbl:set({
          text = string.format("%4d", lineIdx),
          color = isSel and COL_FOCUS or COL_TITLE
        })
        numLbl:show()
        btn:set({
          text = formatLineSnippet(raw, viewStart)
        })
        btn:show()
      else
        numLbl:hide()
        btn:hide()
      end
    end
  end
end

local function buildEditorUI()
  uiRefs = { lineNums = {}, lineBtns = {} }
  lvgl.clear()
  local curLineStr = state.lines[state.selLine] or ""
  local sliceStr, safeStart = utf8SafeSlice(curLineStr, state.colOffset, WIN_EDIT_LEN)
  state.colOffset = safeStart
  uiRefs.fileLabel = lvgl.label({
    x = 4, y = 4, w = 162, h = 20,
    text = getMarqueeText(state.fileName, TITLE_MAX_CHARS),
    color = COL_TITLE
  })
  uiRefs.lineLabel = lvgl.label({
    x = 168, y = 4, w = 92, h = 20,
    text = "L" .. state.selLine .. "/" .. #state.lines,
    color = COL_FOCUS
  })
  uiRefs.colLabel = lvgl.label({
    x = 262, y = 4, w = 138, h = 20,
    text = formatColIndicator(curLineStr, safeStart, sliceStr),
    color = COL_TEXT
  })
  uiRefs.statusLabel = lvgl.label({
    x = 402, y = 4, w = 74, h = 20,
    text = state.statusMsg,
    color = state.statusColor
  })

  -- Champ d'édition créé EN PREMIER pour recevoir le focus LVGL initial à l'ouverture de l'éditeur
  local isProtected = windowIsProtected(sliceStr)
  uiRefs.lastProtected = isProtected
  if isProtected then
    UI.button({
      x = 43, y = 26, w = 394, h = 32,
      text = state.readOnlyFile and "Read-only folder (view only)" or "Window locked (ctrl chars / TAB+>>)",
      color = COL_WARN,
      press = function()
        setStatus("Protected", COL_WARN)
        refreshEditorView()
      end
    })
  else
    uiRefs.editField = UI.textEdit({
      x = 43, y = 26, w = 394, h = 32,
      length = TEXT_EDIT_MAX,
      value = function()
        local s = state.lines[state.selLine] or ""
        local sl = utf8SafeSlice(s, state.colOffset, WIN_EDIT_LEN)
        if string.find(sl, "\t", 1, true) then sl = string.gsub(sl, "\t", ">>") end
        return sl
      end,
      set = function(editedDisplay)
        if type(editedDisplay) ~= "string" then return end
        local hitLimit = (#editedDisplay >= TEXT_EDIT_MAX - 1)
        if state.readOnlyFile then
          state.needRefresh = true
          return
        end
        local full = state.lines[state.selLine] or ""
        local sStr, sStart = utf8SafeSlice(full, state.colOffset, WIN_EDIT_LEN)
        local editedSlice = editedDisplay
        if string.find(sStr, "\t", 1, true) then
          editedSlice = string.gsub(editedDisplay, ">>", "\t")
        end
        if not isValidUtf8(editedSlice) then
          setStatus("Bad UTF-8", COL_WARN)
          state.needRefresh = true
          return
        end
        local before = (sStart > 1) and string.sub(full, 1, sStart - 1) or ""
        local after = string.sub(full, sStart + #sStr)
        local updated = before .. editedSlice .. after
        if updated ~= full then
          pushUndo({
            type = "edit",
            idx = state.selLine,
            oldL1 = full,
            oldE1 = state.lineEOL[state.selLine],
            newL1 = updated,
            newE1 = state.lineEOL[state.selLine],
            col = sStart
          })
          state.lines[state.selLine] = updated
          state.modified = true
          setStatus(hitLimit and "Max120B*" or "Unsaved*", COL_WARN)
          state.needRefresh = true
        end
      end
    })
  end

  local listY = 62
  uiRefs.selRect = lvgl.rectangle({
    x = 36, y = listY + ((state.selLine - state.topLine) * 28) - 1, w = 404, h = 28,
    color = COL_FOCUS,
    filled = true
  })
  for i = 0, VISIBLE_LINES - 1 do
    local lineIdx = state.topLine + i
    local isVisible = (lineIdx <= #state.lines)
    local isSel = (lineIdx == state.selLine)
    local numTxt = ""
    local txt = " "
    if isVisible then
      numTxt = string.format("%4d", lineIdx)
      local raw = state.lines[lineIdx]
      local viewStart = isSel and state.colOffset or 1
      txt = formatLineSnippet(raw, viewStart)
    end
    local rowY = listY + (i * 28)
    local slot = i
    local numLbl = lvgl.label({
      x = 2, y = rowY + 3, w = 34, h = 22,
      text = numTxt,
      color = isSel and COL_FOCUS or COL_TITLE
    })
    local btn = UI.button({
      x = 38, y = rowY, w = 400, h = 26,
      text = txt,
      color = COL_LINE_UNSEL,
      press = function()
        local targetIdx = state.topLine + slot
        if targetIdx <= #state.lines then
          selectLine(targetIdx)
          refreshEditorView()
        end
      end
    })
    if not isVisible then
      numLbl:hide()
      btn:hide()
    end
    uiRefs.lineNums[i + 1] = numLbl
    uiRefs.lineBtns[i + 1] = btn
  end

  UI.button({
    x = 6, y = 26, w = 34, h = 32,
    text = "<<",
    color = COL_MENU_ITEM,
    press = function()
      if state.colOffset > 1 then
        local full = state.lines[state.selLine] or ""
        state.colOffset = utf8RetreatChars(full, state.colOffset, WIN_STEP)
        refreshEditorView()
      end
    end,
    longpress = function()
      if state.colOffset > 1 then
        state.colOffset = 1
        setStatus("Start", COL_OK, 150)
        refreshEditorView()
      end
    end
  })
  UI.button({
    x = 440, y = 26, w = 34, h = 32,
    text = ">>",
    color = COL_MENU_ITEM,
    press = function()
      local full = state.lines[state.selLine] or ""
      if state.colOffset <= #full then
        local nextOff = utf8AdvanceChars(full, state.colOffset, WIN_STEP)
        if nextOff <= #full + 1 and nextOff ~= state.colOffset then
          state.colOffset = nextOff
          refreshEditorView()
        end
      end
    end,
    longpress = function()
      local full = state.lines[state.selLine] or ""
      if #full > 0 then
        local endOff = utf8RetreatChars(full, #full + 1, WIN_STEP)
        if endOff ~= state.colOffset then
          state.colOffset = endOff
          setStatus("End", COL_OK, 150)
          refreshEditorView()
        end
      end
    end
  })
  uiRefs.upBtn = UI.button({
    x = 440, y = 62, w = 34, h = 80,
    text = "Up",
    color = COL_MENU_ITEM,
    press = function()
      if state.selLine > 1 then
        selectLine(state.selLine - 1)
        refreshEditorView()
      end
    end
  })
  uiRefs.dnBtn = UI.button({
    x = 440, y = 148, w = 34, h = 80,
    text = "Dn",
    color = COL_MENU_ITEM,
    press = function()
      if state.selLine < #state.lines then
        selectLine(state.selLine + 1)
        refreshEditorView()
      end
    end
  })
  local btnY = 234
  UI.button({
    x = 2, y = btnY, w = 38, h = 34, text = "Goto", color = COL_MENU_ITEM,
    press = function()
      state.jumpInput = tostring(state.selLine)
      setStatus("", COL_TEXT)
      switchScreen("search")
    end
  })
  uiRefs.nextBtn = UI.button({
    x = 42, y = btnY, w = 38, h = 34, text = "Next", color = COL_MENU_ITEM,
    press = function()
      if state.searchQuery == "" then
        state.jumpInput = tostring(state.selLine)
        setStatus("", COL_TEXT)
        switchScreen("search")
      else
        findNext(false, true)
        refreshEditorView()
      end
    end
  })
  UI.button({
    x = 82, y = btnY, w = 38, h = 34, text = "Split", color = COL_MENU_ITEM,
    press = function()
      if blockIfReadOnly() then refreshEditorView() return end
      local memOk = hasEnoughMemory()
      if not memOk then
        setStatus("Err: low RAM", COL_WARN)
refreshEditorView()
return
end
local full = state.lines[state.selLine] or ""
if #full == 0 then
setStatus("Empty line", COL_WARN)
refreshEditorView()
return
end
local _, sStart = utf8SafeSlice(full, state.colOffset, WIN_EDIT_LEN)
local sEnd = math.min(#full + 1, sStart + WIN_EDIT_LEN)
if state.lastMatchCol >= sStart and state.lastMatchCol <= sEnd then
state.splitPos = state.lastMatchCol
else
local mid = math.floor((sStart + sEnd) / 2)
state.splitPos = utf8AdvanceChars(full, mid, 0)
end
switchScreen("split")
end
})
UI.button({
x = 122, y = btnY, w = 37, h = 34, text = "Join", color = COL_MENU_ITEM,
press = function()
if blockIfReadOnly() then refreshEditorView() return end
if state.selLine < #state.lines then
switchScreen("join")
else
setStatus("Last line", COL_WARN)
refreshEditorView()
end
end
})
UI.button({
x = 161, y = btnY, w = 36, h = 34, text = "Dup", color = COL_MENU_ITEM,
press = function()
if blockIfReadOnly() then refreshEditorView() return end
local memOk = hasEnoughMemory()
if not memOk then
setStatus("Err: low RAM", COL_WARN)
refreshEditorView()
return
end
switchScreen("dup")
end
})
UI.button({
x = 199, y = btnY, w = 38, h = 34, text = "+Tab", color = COL_MENU_ITEM,
press = function()
if blockIfReadOnly() then refreshEditorView() return end
local full = state.lines[state.selLine] or ""
local updated = "  " .. full
pushUndo({
type = "edit",
idx = state.selLine,
oldL1 = full,
oldE1 = state.lineEOL[state.selLine],
newL1 = updated,
newE1 = state.lineEOL[state.selLine],
col = state.colOffset
})
state.lines[state.selLine] = updated
state.modified = true
setStatus("Unsaved*", COL_WARN)
refreshEditorView()
end
})
UI.button({
x = 239, y = btnY, w = 38, h = 34, text = "-Tab", color = COL_MENU_ITEM,
press = function()
if blockIfReadOnly() then refreshEditorView() return end
local full = state.lines[state.selLine] or ""
local trimmed = string.gsub(full, "^  ", "", 1)
if trimmed == full then trimmed = string.gsub(full, "^ ", "", 1) end
if trimmed ~= full then
pushUndo({
type = "edit",
idx = state.selLine,
oldL1 = full,
oldE1 = state.lineEOL[state.selLine],
newL1 = trimmed,
newE1 = state.lineEOL[state.selLine],
col = state.colOffset
})
state.lines[state.selLine] = trimmed
state.modified = true
setStatus("Unsaved*", COL_WARN)
refreshEditorView()
end
end
})
uiRefs.addLnBtn = UI.button({
x = 279, y = btnY, w = 37, h = 34, text = "+Ln", color = COL_MENU_ITEM,
press = function()
if blockIfReadOnly() then refreshEditorView() return end
local memOk = hasEnoughMemory()
if not memOk then
setStatus("Err: low RAM", COL_WARN)
refreshEditorView()
return
end
local prevEol = state.lineEOL[state.selLine]
local newPrevEol = prevEol
local newEol = prevEol
if prevEol == "" then
newPrevEol = state.defaultEOL
state.lineEOL[state.selLine] = newPrevEol
newEol = ""
end
table.insert(state.lines, state.selLine + 1, "")
table.insert(state.lineEOL, state.selLine + 1, newEol)
pushUndo({
type = "insert",
idx = state.selLine + 1,
prevIdx = state.selLine,
prevEol = prevEol,
newPrevEol = newPrevEol,
newEol = newEol,
text = ""
})
selectLine(state.selLine + 1)
state.modified = true
setStatus("Unsaved*", COL_WARN)
refreshEditorView()
end
})
uiRefs.delLnBtn = UI.button({
x = 318, y = btnY, w = 37, h = 34, text = "-Ln", color = COL_MENU_ITEM,
press = function()
if blockIfReadOnly() then refreshEditorView() return end
local full = state.lines[state.selLine] or ""
local eol = state.lineEOL[state.selLine]
if #state.lines > 1 then
pushUndo({
type = "delete",
idx = state.selLine,
oldL1 = full,
oldE1 = eol,
col = state.colOffset,
wasSingle = false
})
table.remove(state.lines, state.selLine)
table.remove(state.lineEOL, state.selLine)
selectLine(math.min(state.selLine, #state.lines))
else
pushUndo({
type = "delete",
idx = 1,
oldL1 = full,
oldE1 = eol,
col = state.colOffset,
wasSingle = true
})
state.lines = { "" }
state.lineEOL = { "" }
state.colOffset = 1
end
state.modified = true
setStatus("Unsaved*", COL_WARN)
refreshEditorView()
end
})
uiRefs.undoBtn = UI.button({
x = 357, y = btnY, w = 38, h = 34, text = "Undo", color = COL_MENU_ITEM,
press = function()
applyHistoryStep(false)
refreshEditorView()
end
})
uiRefs.redoBtn = UI.button({
x = 397, y = btnY, w = 38, h = 34, text = "Redo", color = COL_MENU_ITEM,
press = function()
applyHistoryStep(true)
refreshEditorView()
end
})
UI.button({
x = 437, y = btnY, w = 41, h = 34, text = "File", color = COL_FOCUS,
press = function()
switchScreen("filemenu")
end
})
end
local function refreshSplitView()
if not uiRefs.splitTitle then return end
local full = state.lines[state.selLine] or ""
local len = #full
local pos = math.max(1, math.min(len + 1, state.splitPos))
state.splitPos = pos
local leftFull = (pos > 1) and string.sub(full, 1, pos - 1) or ""
local rightFull = string.sub(full, pos)
local cutChars = utf8Len(leftFull)
local previewStart = utf8RetreatChars(full, pos, 30)
local beforeWin = (pos > previewStart) and string.sub(full, previewStart, pos - 1) or ""
local afterWin = utf8SafeSlice(rightFull, 1, 30)
beforeWin = string.gsub(string.gsub(beforeWin, "\t", ">>"), "[%z\1-\31\127]", "?")
afterWin = string.gsub(string.gsub(afterWin, "\t", ">>"), "[%z\1-\31\127]", "?")
local leftEllipsis = (previewStart > 1) and ".." or ""
local rightEllipsis = (pos + #afterWin <= len) and ".." or ""
local previewText = leftEllipsis .. beforeWin .. " | " .. afterWin .. rightEllipsis
local leftPreview = utf8SafeSlice(leftFull, math.max(1, #leftFull - 56), 57)
local rightPreview = utf8SafeSlice(rightFull, 1, 57)
leftPreview = string.gsub(string.gsub(leftPreview, "\t", ">>"), "[%z\1-\31\127]", "?")
rightPreview = string.gsub(string.gsub(rightPreview, "\t", ">>"), "[%z\1-\31\127]", "?")
uiRefs.splitTitle:set({ text = string.format("SPLIT L%d (Pos %d/%d) [PAGE +-%d]", state.selLine, cutChars, utf8Len(full), SPLIT_PAGE_STEP) })
uiRefs.splitPreview:set({ text = previewText })
uiRefs.splitLine1:set({ text = "L" .. state.selLine .. ": " .. (#leftFull > 57 and ".." or "") .. leftPreview })
uiRefs.splitLine2:set({ text = "L" .. (state.selLine + 1) .. ": " .. rightPreview .. (#rightFull > 57 and ".." or "") })
end
local function buildSplitUI()
uiRefs = {}
lvgl.clear()
uiRefs.splitTitle = lvgl.label({
x = 10, y = 4, w = 460, h = 22,
text = "",
color = COL_TITLE
})
uiRefs.splitPreview = lvgl.label({
x = 10, y = 28, w = 460, h = 32,
text = "",
color = COL_FOCUS
})
uiRefs.splitLine1 = lvgl.label({
x = 10, y = 64, w = 460, h = 28,
text = "",
color = COL_TEXT
})
uiRefs.splitLine2 = lvgl.label({
x = 10, y = 96, w = 460, h = 28,
text = "",
color = COL_TEXT
})
local btnPlus1 = UI.button({
x = 246, y = 134, w = 108, h = 42,
text = "> (+1)",
color = COL_MENU_ITEM,
press = function()
local full = state.lines[state.selLine] or ""
state.splitPos = utf8AdvanceChars(full, state.splitPos, 1)
refreshSplitView()
end
})
UI.button({
x = 10, y = 134, w = 108, h = 42,
text = "<< (-10)",
color = COL_MENU_ITEM,
press = function()
local full = state.lines[state.selLine] or ""
state.splitPos = utf8RetreatChars(full, state.splitPos, 10)
refreshSplitView()
end
})
UI.button({
x = 126, y = 134, w = 108, h = 42,
text = "< (-1)",
color = COL_MENU_ITEM,
press = function()
local full = state.lines[state.selLine] or ""
state.splitPos = utf8RetreatChars(full, state.splitPos, 1)
refreshSplitView()
end
})
UI.button({
x = 362, y = 134, w = 108, h = 42,
text = ">> (+10)",
color = COL_MENU_ITEM,
press = function()
local full = state.lines[state.selLine] or ""
state.splitPos = utf8AdvanceChars(full, state.splitPos, 10)
refreshSplitView()
end
})
UI.button({
x = 10, y = 204, w = 224, h = 46,
text = "Cut Here (Split)",
color = COL_OK,
press = function()
local full = state.lines[state.selLine] or ""
local pos = math.max(1, math.min(#full + 1, state.splitPos))
local leftFull = (pos > 1) and string.sub(full, 1, pos - 1) or ""
local rightFull = string.sub(full, pos)
local origEol = state.lineEOL[state.selLine]
pushUndo({
type = "split",
idx = state.selLine,
oldL1 = full,
oldE1 = origEol,
newL1 = leftFull,
newE1 = state.defaultEOL,
newL2 = rightFull,
newE2 = origEol,
col = state.colOffset
})
state.lines[state.selLine] = leftFull
state.lineEOL[state.selLine] = state.defaultEOL
table.insert(state.lines, state.selLine + 1, rightFull)
table.insert(state.lineEOL, state.selLine + 1, origEol)
selectLine(state.selLine + 1)
state.modified = true
setStatus("Unsaved*", COL_WARN)
switchScreen("editor")
end
})
UI.button({
x = 246, y = 204, w = 224, h = 46,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
setStatus(state.modified and "Unsaved*" or "", state.modified and COL_WARN or COL_TEXT)
switchScreen("editor")
end
})
refreshSplitView()
if btnPlus1 and type(btnPlus1.focus) == "function" then
btnPlus1:focus()
end
end
local function buildJoinUI()
uiRefs = {}
lvgl.clear()
local idx = state.selLine
local l1 = state.lines[idx] or ""
local l2 = state.lines[idx + 1] or ""
local p1 = utf8SafeSlice(l1, 1, 58)
local p2 = utf8SafeSlice(l2, 1, 58)
p1 = string.gsub(string.gsub(p1, "\t", ">>"), "[%z\1-\31\127]", "?")
p2 = string.gsub(string.gsub(p2, "\t", ">>"), "[%z\1-\31\127]", "?")
local tail1 = utf8SafeSlice(l1, math.max(1, #l1 - 57), 58)
local head2 = utf8SafeSlice(l2, 1, 58)
tail1 = string.gsub(string.gsub(tail1, "\t", ">>"), "[%z\1-\31\127]", "?")
head2 = string.gsub(string.gsub(head2, "\t", ">>"), "[%z\1-\31\127]", "?")
local mergedTop = (#l1 > 58 and ".." or "") .. tail1
local mergedBot = head2 .. (#l2 > 58 and ".." or "")
if mergedTop == "" and mergedBot == "" then
mergedTop = "(empty)"
end
lvgl.label({
x = 10, y = 4, w = 460, h = 20,
text = string.format("JOIN L%d (%dB) + L%d (%dB)", idx, #l1, idx + 1, #l2),
color = COL_TITLE
})
lvgl.label({
x = 10, y = 26, w = 460, h = 22,
text = string.format("L%d: %s%s", idx, (p1 == "" and "(empty)" or p1), (#l1 > 58 and ".." or "")),
color = COL_LINE_UNSEL
})
lvgl.label({
x = 10, y = 50, w = 460, h = 22,
text = string.format("L%d: %s%s", idx + 1, (p2 == "" and "(empty)" or p2), (#l2 > 58 and ".." or "")),
color = COL_LINE_UNSEL
})
lvgl.label({
x = 10, y = 76, w = 460, h = 20,
text = "Merged result preview (end L" .. idx .. " + start L" .. (idx + 1) .. "):",
color = COL_TITLE
})
lvgl.label({
x = 10, y = 98, w = 460, h = 30,
text = mergedTop,
color = COL_FOCUS
})
lvgl.label({
x = 10, y = 130, w = 460, h = 30,
text = mergedBot,
color = COL_FOCUS
})
UI.button({
x = 10, y = 192, w = 224, h = 46,
text = "Confirm Join",
color = COL_OK,
press = function()
local e1 = state.lineEOL[idx]
local e2 = state.lineEOL[idx + 1]
local joined = l1 .. l2
pushUndo({
type = "join",
idx = idx,
oldL1 = l1,
oldE1 = e1,
oldL2 = l2,
oldE2 = e2,
newL1 = joined,
newE1 = e2,
col = state.colOffset
})
state.lines[idx] = joined
state.lineEOL[idx] = e2
table.remove(state.lines, idx + 1)
table.remove(state.lineEOL, idx + 1)
state.modified = true
setStatus("Unsaved*", COL_WARN)
switchScreen("editor")
end
})
UI.button({
x = 246, y = 192, w = 224, h = 46,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
setStatus(state.modified and "Unsaved*" or "", state.modified and COL_WARN or COL_TEXT)
switchScreen("editor")
end
})
end
local function buildDupUI()
uiRefs = {}
lvgl.clear()
local idx = state.selLine
local srcLine = state.lines[idx] or ""
local preview = utf8SafeSlice(srcLine, 1, 56)
preview = string.gsub(string.gsub(preview, "\t", ">>"), "[%z\1-\31\127]", "?")
local displayTxt = (preview == "" and "(empty line)" or preview) .. (#srcLine > 56 and ".." or "")
lvgl.label({
x = 10, y = 8, w = 460, h = 24,
text = string.format("DUPLICATE LINE %d -> INSERT AS LINE %d", idx, idx + 1),
color = COL_TITLE
})
lvgl.label({
x = 10, y = 46, w = 460, h = 22,
text = string.format("Source L%d (%d chars):", idx, #srcLine),
color = COL_TEXT
})
lvgl.label({
x = 10, y = 76, w = 460, h = 32,
text = displayTxt,
color = COL_FOCUS
})
lvgl.label({
x = 10, y = 116, w = 460, h = 22,
text = "An identical copy will be inserted right below.",
color = COL_TEXT
})
UI.button({
x = 10, y = 186, w = 224, h = 48,
text = "Confirm Duplicate",
color = COL_OK,
press = function()
local memOk = hasEnoughMemory()
if not memOk then
setStatus("Err: low RAM", COL_WARN)
switchScreen("editor")
return
end
local prevEol = state.lineEOL[idx]
local newPrevEol = prevEol
local newEol = prevEol
if prevEol == "" then
newPrevEol = state.defaultEOL
state.lineEOL[idx] = newPrevEol
newEol = ""
end
table.insert(state.lines, idx + 1, srcLine)
table.insert(state.lineEOL, idx + 1, newEol)
pushUndo({
type = "insert",
idx = idx + 1,
prevIdx = idx,
prevEol = prevEol,
newPrevEol = newPrevEol,
newEol = newEol,
text = srcLine
})
selectLine(idx + 1, true)
state.modified = true
setStatus("Unsaved*", COL_WARN)
switchScreen("editor")
end
})
UI.button({
x = 246, y = 186, w = 224, h = 48,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
setStatus(state.modified and "Unsaved*" or "", state.modified and COL_WARN or COL_TEXT)
switchScreen("editor")
end
})
end
local function buildSearchUI()
uiRefs = {}
lvgl.clear()
lvgl.label({
x = 10, y = 6, w = 460, h = 22,
text = "NAVIGATION & SEARCH (Total: " .. #state.lines .. " lines)",
color = COL_TITLE
})
lvgl.label({
x = 10, y = 34, w = 180, h = 22,
text = "Go to line:",
color = COL_TEXT
})
UI.textEdit({
x = 10, y = 58, w = 140, h = 34,
length = 10,
value = function() return state.jumpInput end,
set = function(val) state.jumpInput = val end
})
UI.button({
x = 158, y = 58, w = 110, h = 34,
text = "Jump",
color = COL_MENU_ITEM,
press = function()
local num = tonumber(state.jumpInput)
if num then
selectLine(math.floor(num))
setStatus("L" .. state.selLine, COL_OK, 250)
switchScreen("editor")
else
setStatus("Invalid number", COL_WARN)
if uiRefs.searchStatusLbl then
uiRefs.searchStatusLbl:set({ text = state.statusMsg, color = state.statusColor })
end
end
end
})
UI.button({
x = 276, y = 58, w = 92, h = 34,
text = "Top (L1)",
color = COL_MENU_ITEM,
press = function()
selectLine(1)
setStatus("Top", COL_OK, 250)
switchScreen("editor")
end
})
UI.button({
x = 376, y = 58, w = 94, h = 34,
text = "End (L" .. #state.lines .. ")",
color = COL_MENU_ITEM,
press = function()
selectLine(#state.lines)
setStatus("End", COL_OK, 250)
switchScreen("editor")
end
})
lvgl.label({
x = 10, y = 104, w = 300, h = 22,
text = "Find text:",
color = COL_TEXT
})
UI.textEdit({
x = 10, y = 128, w = 460, h = 34,
length = 80,
value = function() return state.searchQuery end,
set = function(val)
if val ~= state.searchQuery then
state.searchQuery = val
state.lastMatchCol = 0
setStatus("", COL_TEXT)
if uiRefs.searchStatusLbl then
uiRefs.searchStatusLbl:set({ text = "" })
end
end
end
})
uiRefs.searchStatusLbl = lvgl.label({
x = 10, y = 168, w = 460, h = 22,
text = state.statusMsg,
color = state.statusColor
})
UI.button({
x = 10, y = 216, w = 148, h = 42,
text = "Find from Top",
color = COL_MENU_ITEM,
press = function()
if findNext(true, false) then
switchScreen("editor")
elseif uiRefs.searchStatusLbl then
uiRefs.searchStatusLbl:set({ text = state.statusMsg, color = state.statusColor })
end
end
})
UI.button({
x = 166, y = 216, w = 148, h = 42,
text = "Find from Here",
color = COL_MENU_ITEM,
press = function()
if findNext(false, false) then
switchScreen("editor")
elseif uiRefs.searchStatusLbl then
uiRefs.searchStatusLbl:set({ text = state.statusMsg, color = state.statusColor })
end
end
})
UI.button({
x = 322, y = 216, w = 148, h = 42,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
setStatus(state.modified and "Unsaved*" or "", state.modified and COL_WARN or COL_TEXT)
switchScreen("editor")
end
})
end
local function completeSaveAs(fullPath, validDir)
if saveFile(fullPath) then
state.curDir = validDir
state.saveAsTargetPath = ""
if state.exitAfterSave then
state.exitAfterSave = false
if state.pendingAction == "browser" then
state.pendingAction = nil
state.hasOpenFile = false
setStatus("", COL_TEXT)
scanDir(state.curDir)
switchScreen("browser")
else
state.pendingAction = "force_exit"
end
else
switchScreen("editor")
end
else
switchScreen("saveas")
end
end
local function buildSaveAsConfirmUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
local targetName = string.match(state.saveAsTargetPath, "([^/]+)$") or state.saveAsTargetPath
lvgl.label({
x = 14, y = 16, w = 452, h = 28,
text = "FILE ALREADY EXISTS!",
color = COL_WARN
})
lvgl.label({
x = 14, y = 52, w = 452, h = 24,
text = "File: " .. shortFileName(targetName, 50),
color = COL_TITLE
})
uiRefs.marqueeLabel = lvgl.label({
x = 14, y = 84, w = 452, h = 24,
text = "Path: " .. getMarqueeText(state.saveAsTargetPath, 50),
color = COL_TEXT
})
uiRefs.marqueeFull = state.saveAsTargetPath
uiRefs.marqueeMax = 50
uiRefs.marqueePrefix = "Path: "
lvgl.label({
x = 14, y = 114, w = 452, h = 24,
text = "Overwrite existing file on SD (creates .bak)?",
color = COL_WARN
})
-- Cancel créé en premier pour recevoir le focus par défaut
UI.button({
x = 14, y = 210, w = 452, h = 44,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
state.saveAsTargetPath = ""
switchScreen("saveas")
end
})
UI.button({
x = 14, y = 156, w = 452, h = 44,
text = "Confirm Overwrite",
color = COL_WARN,
press = function()
completeSaveAs(state.saveAsTargetPath, state.saveAsTargetDir)
end
})
end
local function buildSaveAsUI()
uiRefs = {}
lvgl.clear()
lvgl.label({
x = 10, y = 8, w = 460, h = 24,
text = "SAVE AS (with or without extension)",
color = COL_TITLE
})
lvgl.label({
x = 10, y = 40, w = 220, h = 22,
text = "Destination folder:",
color = COL_TEXT
})
UI.textEdit({
x = 10, y = 64, w = 368, h = 34,
length = 120,
value = function() return state.saveDir end,
set = function(val) state.saveDir = val end
})
UI.button({
x = 384, y = 64, w = 86, h = 34,
text = "Browse...",
color = COL_MENU_ITEM,
press = function()
local validDir = normalizeAndCheckDir(state.saveDir)
state.dirPickerDir = validDir or state.curDir or "/"
setStatus("", COL_TEXT)
scanDir(state.dirPickerDir)
switchScreen("dirpicker")
end
})
lvgl.label({
x = 10, y = 106, w = 360, h = 22,
text = "File name (e.g. note.txt, script.lua, config):",
color = COL_TEXT
})
UI.textEdit({
x = 10, y = 130, w = 460, h = 34,
length = 80,
value = function() return state.saveName end,
set = function(val) state.saveName = val end
})
if state.statusMsg ~= "" then
lvgl.label({
x = 10, y = 172, w = 460, h = 24,
text = state.statusMsg,
color = state.statusColor
})
end
UI.button({
x = 10, y = 216, w = 224, h = 44,
text = "Confirm Save As",
color = COL_OK,
press = function()
local validDir = normalizeAndCheckDir(state.saveDir)
if not validDir then
setStatus("Error: invalid destination folder.", COL_WARN)
buildUI()
return
end
if isReadOnlyPath(validDir) then
setStatus("Error: /RADIO and /MODELS are read-only.", COL_WARN)
buildUI()
return
end
local n = state.saveName
if not isValidSaveFileName(n) then
setStatus("Error: invalid/forbidden file name.", COL_WARN)
buildUI()
return
end
local fullPath = (validDir == "/" and "/" or validDir .. "/") .. n
local existing = fstat(fullPath)
if existing ~= nil then
if isDirEntry(existing) then
setStatus("Error: target is a folder.", COL_WARN)
buildUI()
return
end
if fullPath ~= state.filePath then
state.saveAsTargetPath = fullPath
state.saveAsTargetDir = validDir
setStatus("", COL_TEXT)
switchScreen("saveas_confirm")
return
end
end
completeSaveAs(fullPath, validDir)
end
})
UI.button({
x = 246, y = 216, w = 224, h = 44,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
local ret = state.saveAsReturnScreen or "filemenu"
state.exitAfterSave = false
state.saveAsReturnScreen = "filemenu"
setStatus(state.modified and "Unsaved*" or "", state.modified and COL_WARN or COL_TEXT)
switchScreen(ret)
end
})
end
local function buildConfirmUI()
uiRefs = {}
lvgl.clear()
resetTitleScroll()
local isBrowser = (state.pendingAction == "browser")
lvgl.label({
x = 14, y = 18, w = 452, h = 28,
text = "UNSAVED CHANGES!",
color = COL_WARN
})
uiRefs.marqueeLabel = lvgl.label({
x = 14, y = 56, w = 452, h = 24,
text = "File: " .. getMarqueeText(state.fileName, 50),
color = COL_TITLE
})
uiRefs.marqueeFull = state.fileName
uiRefs.marqueeMax = 50
uiRefs.marqueePrefix = "File: "
lvgl.label({
x = 14, y = 86, w = 452, h = 24,
text = isBrowser
and "Do you want to save before opening a file?"
or "Do you want to save before exiting?",
color = COL_TEXT
})
UI.button({
x = 14, y = 132, w = 452, h = 38,
text = isBrowser and "Save and Continue" or "Save and Exit",
color = COL_OK,
press = function()
if state.filePath ~= "" then
if saveFile(state.filePath) then
if isBrowser then
state.pendingAction = nil
state.hasOpenFile = false
setStatus("", COL_TEXT)
scanDir(state.curDir)
switchScreen("browser")
else
state.pendingAction = "force_exit"
end
else
switchScreen("filemenu")
end
else
state.saveDir = state.curDir
state.saveName = state.fileName ~= "" and state.fileName or "new.txt"
state.exitAfterSave = true
state.saveAsReturnScreen = "confirm"
switchScreen("saveas")
end
end
})
UI.button({
x = 14, y = 178, w = 452, h = 38,
text = isBrowser and "Discard Changes" or "Discard Changes and Exit",
color = COL_WARN,
press = function()
state.modified = false
removeRescue()
if isBrowser then
state.pendingAction = nil
state.hasOpenFile = false
setStatus("", COL_TEXT)
scanDir(state.curDir)
switchScreen("browser")
else
state.pendingAction = "force_exit"
end
end
})
UI.button({
x = 14, y = 224, w = 452, h = 38,
text = "Cancel",
color = COL_MENU_ITEM,
press = function()
state.pendingAction = nil
state.exitAfterSave = false
switchScreen("filemenu")
end
})
end
buildUI = function()
if state.screen == "editor" and #state.lines > 300 and hasEnoughMemory() then
collectgarbage("step", 100)
else
collectgarbage("collect")
end
if state.screen == "browser" then
buildBrowserUI()
elseif state.screen == "confirm_quit" then
buildConfirmQuitUI()
elseif state.screen == "filemenu" then
buildFileMenuUI()
elseif state.screen == "file_confirm" then
buildFileConfirmUI()
elseif state.screen == "newdir" then
buildNewDirUI()
elseif state.screen == "dirpicker" then
buildDirPickerUI()
elseif state.screen == "fileops" then
buildFileOpsUI()
elseif state.screen == "confirm_del" then
buildConfirmDelUI()
elseif state.screen == "editor" then
buildEditorUI()
elseif state.screen == "split" then
buildSplitUI()
elseif state.screen == "join" then
buildJoinUI()
elseif state.screen == "dup" then
buildDupUI()
elseif state.screen == "saveas" then
buildSaveAsUI()
elseif state.screen == "saveas_confirm" then
buildSaveAsConfirmUI()
elseif state.screen == "search" then
buildSearchUI()
elseif state.screen == "confirm" then
buildConfirmUI()
end
end
local function init()
scanDir(state.curDir)
buildUI()
end
local function runInner(event, touchState)
if state.pendingAction == "force_exit" then
if not state.modified then removeRescue() end
return 1
end
if state.needRefresh then
state.needRefresh = false
if state.screen == "editor" then
refreshEditorView()
end
end
if state.needSearchRefresh then
state.needSearchRefresh = false
if state.screen == "search" then
buildUI()
end
end
if state.modified and state.hasOpenFile and state.editSeq ~= state.rescueSeq and type(getTime) == "function" then
local nowR = getTime()
if nowR - state.lastRescue >= RESCUE_INTERVAL_CS then
state.lastRescue = nowR
local seq = state.editSeq
if writeRescue(false) then state.rescueSeq = seq end
end
end
if type(getTime) == "function" then
local now = getTime()
if state.screen == "editor" and state.statusExpire > 0 and now >= state.statusExpire then
state.statusExpire = 0
if state.modified then
state.statusMsg = "Unsaved*"
state.statusColor = COL_WARN
else
state.statusMsg = ""
state.statusColor = COL_TEXT
end
if uiRefs.statusLabel then
uiRefs.statusLabel:set({ text = state.statusMsg, color = state.statusColor })
end
end
local mFull = (state.screen == "editor") and (state.fileName or "") or (uiRefs.marqueeFull or "")
local mMax  = (state.screen == "editor") and TITLE_MAX_CHARS or (uiRefs.marqueeMax or 50)
local mLbl  = (state.screen == "editor") and uiRefs.fileLabel or uiRefs.marqueeLabel
if mLbl and utf8Len(mFull) > mMax then
if (now - state.lastTitleTick) >= TITLE_TICK_CS then
state.lastTitleTick = now
if state.titleScrollPause > 0 then
state.titleScrollPause = state.titleScrollPause - 1
else
local nameChars = utf8Len(mFull)
local maxStart = math.max(1, nameChars - mMax + 1)
if state.titleScrollPos >= maxStart then
state.titleScrollPos = 1
state.titleScrollPause = 2
else
state.titleScrollPos = math.min(maxStart, state.titleScrollPos + TITLE_STEP_CH)
if state.titleScrollPos == maxStart then
state.titleScrollPause = 2
end
end
local prefix = (state.screen == "editor") and "" or (uiRefs.marqueePrefix or "")
local suffix = (state.screen == "editor") and "" or (uiRefs.marqueeSuffix or "")
mLbl:set({ text = prefix .. getMarqueeText(mFull, mMax) .. suffix })
end
end
end
end
if event == EVT_VIRTUAL_EXIT then
if state.screen == "browser" then
if state.curDir ~= "/" then
state.curDir = goParentDir(state.curDir)
setStatus("", COL_TEXT)
scanDir(state.curDir)
buildUI()
else
switchScreen("confirm_quit")
end
elseif state.screen == "confirm_quit" then
setStatus("", COL_TEXT)
switchScreen("browser")
elseif state.screen == "saveas_confirm" then
state.saveAsTargetPath = ""
switchScreen("saveas")
elseif state.screen == "dirpicker" then
if state.dirPickerDir ~= "/" then
state.dirPickerDir = goParentDir(state.dirPickerDir)
setStatus("", COL_TEXT)
scanDir(state.dirPickerDir)
buildUI()
else
setStatus("", COL_TEXT)
switchScreen("saveas")
end
elseif state.screen == "saveas" then
local ret = state.saveAsReturnScreen or "filemenu"
state.exitAfterSave = false
state.saveAsReturnScreen = "filemenu"
setStatus(state.modified and "Unsaved*" or "", state.modified and COL_WARN or COL_TEXT)
switchScreen(ret)
elseif state.screen == "filemenu" then
switchScreen("editor")
elseif state.screen == "file_confirm" then
switchScreen("filemenu")
elseif state.screen == "confirm_del" then
local ret = state.delReturnScreen or "browser"
state.targetEntry = nil
state.delReturnScreen = "browser"
setStatus("", COL_TEXT)
switchScreen(ret)
elseif state.screen == "newdir" then
local ret = state.newDirReturnScreen or "browser"
state.newDirReturnScreen = "browser"
setStatus("", COL_TEXT)
switchScreen(ret)
elseif state.screen == "fileops" then
state.targetEntry = nil
setStatus("", COL_TEXT)
switchScreen("browser")
elseif state.screen == "confirm" then
state.pendingAction = nil
state.exitAfterSave = false
switchScreen("filemenu")
elseif state.screen == "split" or state.screen == "join" or state.screen == "dup" or state.screen == "search" then
setStatus(state.modified and "Unsaved*" or "", state.modified and COL_WARN or COL_TEXT)
state.exitAfterSave = false
switchScreen("editor")
elseif state.screen == "editor" then
switchScreen("filemenu")
else
return 1
end
return 0
end
if state.screen == "editor" then
if event == EVT_VIRTUAL_ENTER_LONG then
if uiRefs.editField and type(uiRefs.editField.focus) == "function" then
uiRefs.editField:focus()
else
setStatus("Protected", COL_WARN)
refreshEditorView()
end
return 0
elseif event == EVT_VIRTUAL_NEXT_PAGE then
if state.selLine < #state.lines then
selectLine(state.selLine + PAGE_SIZE)
refreshEditorView()
end
return 0
elseif event == EVT_VIRTUAL_PREV_PAGE then
if state.selLine > 1 then
selectLine(state.selLine - PAGE_SIZE)
refreshEditorView()
end
return 0
end
elseif state.screen == "split" then
if event == EVT_VIRTUAL_NEXT_PAGE then
local full = state.lines[state.selLine] or ""
state.splitPos = utf8AdvanceChars(full, state.splitPos, SPLIT_PAGE_STEP)
refreshSplitView()
return 0
elseif event == EVT_VIRTUAL_PREV_PAGE then
local full = state.lines[state.selLine] or ""
state.splitPos = utf8RetreatChars(full, state.splitPos, SPLIT_PAGE_STEP)
refreshSplitView()
return 0
end
end
return 0
end
local function run(event, touchState)
local ok, res = pcall(runInner, event, touchState)
if ok then return res end
emergencyRescue("run", res)
return 1
end
return {
init = init,
run = run,
useLvgl = true
}
