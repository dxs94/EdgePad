# EdgePad

A hardened, full-featured text and Lua code editor designed specifically for **EdgeTX 2.12+** radios with **480×272** color touchscreens (such as the RadioMaster TX16S).

EdgePad allows you to view logs, edit Lua scripts, and modify configuration files directly on the radio without needing a computer or USB cable.

---

## Key Features

### Full Text & Code Editing
* **Sliding Window Editor:** Safely edits lines of any length without overflowing EdgeTX's 128-byte LVGL `textEdit` buffer, with calibrated horizontal scrolling (`36`-character steps) so every single character can be inspected on screen.
* **Line Operations:** Insert (`+Ln`), Delete (`-Ln`), Duplicate (`Dup`), Split (`Split` with live character-by-character preview), Join (`Join`), and Indent/Unindent (`+Tab` / `-Tab`).
* **Multi-Level Undo / Redo:** Up to 20 steps of Undo/Redo history with automatic memory capping.
* **Navigation & Search:** Jump directly to any line number, Top/End, or search text (`Find from Top`, `Find from Here`, `Next` with wrap-around).
* **UTF-8 & EOL Aware:** Preserves UTF-8 characters (with BOM detection), displays true UTF-8 character column positions (`Cxx-xx/xx`), and keeps original line endings (`LF` / `CRLF`).

### Built-In File & Folder Manager
* **SD Card Browser:** Browse directories, create new folders (`+ Dir...`), create new files (`+ File...`), rename files, and delete files or verified-empty folders.
* **Supported Extensions:** `.txt`, `.lua`, `.yml`, `.yaml`, `.json`, `.csv`, `.ini`, `.cfg`, `.conf`, `.log`, `.md`, `.xml`, `.py`, `.sh`, `.tsv`, plus extensionless files, `.bak`, and `.tmp`.
* **UI Calibrated for 480×272:** Pixel-calibrated snippets with left/right truncation indicators (`..`), smooth 1-character marquee scrolling for long file/folder paths, and scroll-wheel focus retention across all editor controls.

### Hardened Data & Memory Safety
* **Atomic Saves & Backups:** Writes to a `.tmp` file first, verifies byte size, creates a session-immutable `.bak` backup of the original file, and safely replaces the target.
* **Crash & Force-Exit Rescue:** Periodically mirrors unsaved changes to a `.rescue.tmp` file (and catches Lua errors) so edits can be recovered if the script is interrupted.
* **Read-Only Protection:** Automatically locks `/RADIO` and `/MODELS` directories as read-only to prevent accidental corruption of radio or model configurations, and protects system root folders from deletion.
* **Heap Memory Guard:** Dynamically monitors free Lua heap on the radio to prevent Out-Of-Memory (OOM) crashes when opening large files.

---

## Compatibility

* **Firmware:** EdgeTX **2.12.0** or newer (tested on **EdgeTX 2.12.6**).
* **Display:** **480×272** color screen radios (RadioMaster TX16S, Jumper T16/T18, Flysky Nirvana NV14/EL18, etc.).

---

## Installation

1. Download EdgePad release from the [Releases](../../releases) page.
2. Connect your radio to your computer via USB (select **USB Storage (SD)**) or insert the SD card into a card reader.
3. Extract the archive directly to the **root of your SD card** (this will place `EdgePad.lua` into `/SCRIPTS/TOOLS/EdgePad.lua`).
4. Safely eject the SD card and disconnect the USB cable.

*(Alternatively, if installing manually, copy `EdgePad.lua` into `/SCRIPTS/TOOLS/` on your SD card.)*

---

## Usage

1. Press the **SYS** button on your radio to open the **Tools** menu.
2. Select **EdgePad**.
3. **Browser Controls:**
   * **Short press / Click:** Open a folder or edit a file.
   * **Long-ENTER on an item:** Open the File/Folder Manager to rename a file or delete an empty folder/file.
   * **RTN (Exit):** Go up one directory (or exit EdgePad when at root `/`).
4. **Editor Controls:**
   * **Top text box:** Click to open the EdgeTX virtual keyboard and edit the active window.
   * **`<<` / `>>`:** Scroll horizontally along long lines (Long-press jumps to the start or end of the line).
   * **`Up` / `Dn`:** Move line by line (`PAGE>` / `PAGE<` jumps 12 lines at a time).
   * **`File` (or RTN):** Open the File Menu to Save, Save As, Discard & Reload, or Exit.

---

## License

This project is licensed under the [MIT License](LICENSE).

---

## Screenshots

| Lua & Text Editor View | Built-In SD Card File Browser |
| :---: | :---: |
| ![EdgePad Text & Lua Editor](Images/001.png) | ![EdgePad SD Card File Browser](Images/002.png) |
