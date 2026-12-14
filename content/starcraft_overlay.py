#!/usr/bin/env python3
"""
StarCraft build-order overlay for an Obsidian Canvas.

Windows-only. Tkinter is used only for the build selector.
The overlay itself is a native Win32 layered window with
WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_NOACTIVATE, so the mouse passes
straight through it to whatever is underneath (click, hover, drag, cursor).

Usage:
    python starcraft_overlay_native.py
    python starcraft_overlay_native.py "Snow vs Queen 25.12.10 PL"
    python starcraft_overlay_native.py --canvas "C:\\path\\PBuilds.canvas"

Close it with Ctrl+C in the console (or by closing the console window).
The game must run in Windowed / Windowed (Fullscreen) mode: no normal window
can draw on top of an exclusive-fullscreen game.
"""

from __future__ import annotations

import argparse
import colorsys
import ctypes
from ctypes import wintypes
import json
import random
import re
import signal
import sys
import tkinter as tk
from collections import Counter, defaultdict
from pathlib import Path


DEFAULT_CANVAS = Path(__file__).with_name("PBuilds.canvas")

# Overlay look.
POS_X = 12            # screen position of the overlay
POS_Y = 12
MARGIN_X = 12         # padding inside the overlay
MARGIN_Y = 10
COLUMN_GAP = 28       # gap between columns when a build is taller than the screen
FONT_HEIGHT = 16      # pixels
FONT_NAME = "Consolas"
ALPHA = 160           # 0..255 opacity of the whole overlay
BG_COLOR = 0x00101010    # 0x00BBGGRR
TEXT_COLOR = 0x00F0F0F0  # 0x00BBGGRR

# Canvas group colour -> matchup. Obsidian's preset colours are stored as
# "1".."6": 1 red, 2 orange, 3 yellow, 4 green, 5 cyan/blue, 6 purple.
MATCHUP_COLORS = {"3": "PvP", "5": "PvT", "1": "PvZ"}
MATCHUP_ORDER = ["PvP", "PvT", "PvZ"]
OTHER = "Other"          # builds not inside a red/yellow/blue group
NO_GROUP = "(no group)"  # builds not inside any named group


# ---------------------------------------------------------------------------
# Canvas parsing
# ---------------------------------------------------------------------------

def color_to_matchup(color) -> str | None:
    """Canvas colour (preset "1".."6" or "#rrggbb") -> PvP / PvT / PvZ."""
    if not color:
        return None
    color = str(color).strip()
    if color in MATCHUP_COLORS:
        return MATCHUP_COLORS[color]
    match = re.fullmatch(r"#?([0-9a-fA-F]{6})", color)
    if not match:
        return None
    r, g, b = (int(match.group(1)[i:i + 2], 16) / 255 for i in (0, 2, 4))
    hue = colorsys.rgb_to_hsv(r, g, b)[0] * 360
    if hue < 25 or hue >= 330:
        return MATCHUP_COLORS["1"]     # red
    if 40 <= hue < 75:
        return MATCHUP_COLORS["3"]     # yellow
    if 170 <= hue < 260:
        return MATCHUP_COLORS["5"]     # blue
    return None


def link_name(text: str) -> str | None:
    """'[[Name]]' or '[[path/to/note|Name]]' -> 'Name', anything else -> None."""
    match = re.fullmatch(r"\[\[([^\]]+)\]\]", text.strip())
    if not match:
        return None
    return match.group(1).split("|")[-1].strip() or None


class Canvas:
    def __init__(self, path: Path):
        with path.open("r", encoding="utf-8") as f:
            data = json.load(f)

        self.nodes = {node["id"]: node for node in data.get("nodes", [])}

        self.outgoing = defaultdict(list)   # id -> [(child id, fromSide)]
        self.incoming = defaultdict(list)   # id -> [parent id]
        for edge in data.get("edges", []):
            src, dst = edge.get("fromNode"), edge.get("toNode")
            if src in self.nodes and dst in self.nodes:
                self.outgoing[src].append((dst, edge.get("fromSide")))
                self.incoming[dst].append(src)

        self._bridge_gaps()
        self.builds = self._find_builds()          # name -> first step id
        self._starts = set(self.builds.values())

    # -- helpers -----------------------------------------------------------

    def _text(self, node_id) -> str:
        node = self.nodes.get(node_id, {})
        return node.get("text", "") if node.get("type") == "text" else ""

    def _is_step(self, node_id) -> bool:
        """A text node that is not a [[link]] node."""
        node = self.nodes.get(node_id)
        return (
            node is not None
            and node.get("type") == "text"
            and link_name(node.get("text", "")) is None
        )

    def _bridge_gaps(self):
        """
        Join a step that has no arrow leaving it to a step with no arrow
        entering it when that one sits directly underneath in the same column.
        Covers arrows that were forgotten in the middle of a build.
        """
        steps = [i for i in self.nodes if self._is_step(i)]
        heads = [i for i in steps if not self.incoming.get(i)]
        for tail in steps:
            if self.outgoing.get(tail):
                continue
            a = self.nodes[tail]
            bottom = a.get("y", 0) + a.get("height", 0)
            best = None
            for head in heads:
                b = self.nodes[head]
                gap = b.get("y", 0) - bottom
                if (head != tail
                        and abs(b.get("x", 0) - a.get("x", 0)) <= 60
                        and 0 <= gap <= 120
                        and (best is None or gap < best[0])):
                    best = (gap, head)
            if best:
                self.outgoing[tail].append((best[1], "bottom"))
                self.incoming[best[1]].append(tail)
                heads.remove(best[1])

    def _groups_of(self, node_id):
        """Groups containing the node's centre, smallest (innermost) first."""
        node = self.nodes[node_id]
        cx = node.get("x", 0) + node.get("width", 0) / 2
        cy = node.get("y", 0) + node.get("height", 0) / 2
        found = []
        for group in self.nodes.values():
            if group.get("type") != "group":
                continue
            gx, gy = group.get("x", 0), group.get("y", 0)
            gw, gh = group.get("width", 0), group.get("height", 0)
            if gx <= cx <= gx + gw and gy <= cy <= gy + gh:
                found.append((gw * gh, group))
        return [g for _, g in sorted(found, key=lambda t: t[0])]

    def _group_label(self, node_id) -> str:
        groups = self._groups_of(node_id)
        return groups[0].get("label", "").strip() if groups else ""

    def _matchup(self, node_id) -> str:
        for group in self._groups_of(node_id):
            matchup = color_to_matchup(group.get("color"))
            if matchup:
                return matchup
        return OTHER

    def _first_step(self, link_id):
        """The step a [[Build Name]] node is attached to."""
        outs = [(c, side) for c, side in self.outgoing.get(link_id, [])
                if self._is_step(c)]
        for child, side in outs:
            if side == "bottom":
                return child
        if outs:
            return outs[0][0]
        # Arrow drawn the wrong way round (step -> [[name]]).
        for parent in self.incoming.get(link_id, []):
            if self._is_step(parent):
                return parent
        return None

    def _find_builds(self):
        found = []
        for node_id, node in self.nodes.items():
            if node.get("type") != "text":
                continue
            name = link_name(node.get("text", ""))
            if not name:
                continue
            start = self._first_step(node_id)
            if start is not None:
                found.append((name, node_id, start))

        counts = Counter(name for name, _, _ in found)
        builds = {}
        self.matchups = {}                         # build name -> PvP/PvT/PvZ
        self.groups = {}                           # build name -> group label
        self.display = {}                          # build name -> name shown in list
        for name, link_id, start in found:
            key = name
            if counts[name] > 1:
                # Same name used twice: tell them apart by canvas group.
                group = self._group_label(link_id)
                if group:
                    key = f"{name} ({group})"
            base, n = key, 2
            while key in builds:
                key = f"{base} #{n}"
                n += 1
            builds[key] = start
            self.matchups[key] = self._matchup(link_id)
            group = self._group_label(link_id)
            self.groups[key] = group or NO_GROUP
            # The group is already the heading, so drop it from the shown name.
            suffix = f" ({group})"
            self.display[key] = key[:-len(suffix)] if group and key.endswith(suffix) else key
        return builds

    def tree(self):
        """
        {matchup: {group: [build names]}}, everything sorted,
        matchups in MATCHUP_ORDER, empty ones left out.
        """
        tree = defaultdict(lambda: defaultdict(list))
        for name in self.builds:
            tree[self.matchups[name]][self.groups[name]].append(name)
        order = MATCHUP_ORDER + sorted(set(tree) - set(MATCHUP_ORDER))
        return {
            m: {
                g: sorted(tree[m][g], key=lambda n: self.display[n].casefold())
                for g in sorted(tree[m], key=lambda g: (g == NO_GROUP, g.casefold()))
            }
            for m in order if tree.get(m)
        }

    # -- build order -------------------------------------------------------

    def build_lines(self, start_id):
        """
        Full, linear build order for the build whose first own step is
        start_id: the shared opening above it (walking arrows backwards),
        then the steps below it.

        At a fork the path that belongs to another named build is skipped,
        and arrows leaving the bottom of a node win over side arrows.
        """
        seen = {start_id}

        opening = []
        current = start_id
        while True:
            parents = [p for p in self.incoming.get(current, [])
                       if self._is_step(p) and p not in seen]
            if not parents:
                break
            current = parents[0]
            seen.add(current)
            opening.append(current)
        opening.reverse()

        rest = []
        current = start_id
        while current is not None:
            rest.append(current)
            seen.add(current)
            children = [(c, side) for c, side in self.outgoing.get(current, [])
                        if self._is_step(c) and c not in seen]
            if len(children) > 1:
                children = [k for k in children
                            if k[0] not in self._starts] or children
                children = [k for k in children if k[1] == "bottom"] or children
            current = children[0][0] if children else None

        lines = []
        for node_id in opening + rest:
            text = " ".join(self._text(node_id).split())
            if text:
                lines.append(text)
        return lines


# ---------------------------------------------------------------------------
# Selector
# ---------------------------------------------------------------------------

RANDOM_LABEL = "Random"
HEADER_COLORS = {"PvP": "#b58900", "PvT": "#1f6fb2", "PvZ": "#c0392b"}


def pick_random(tree):
    """Random matchup, then a random group in it, then a random build in that."""
    matchup = random.choice(list(tree))
    group = random.choice(list(tree[matchup]))
    return random.choice(tree[matchup][group])


class Selector:
    def __init__(self, tree, display):
        self.result = None
        self.tree = tree
        self.rows = []           # per listbox row: "random", None (header) or a build name

        self.root = tk.Tk()
        self.root.title("StarCraft Build")
        self.root.geometry("560x680")
        self.root.attributes("-topmost", True)

        frame = tk.Frame(self.root, padx=12, pady=12)
        frame.pack(fill="both", expand=True)

        tk.Label(
            frame,
            text="Select build order",
            font=("Segoe UI", 14, "bold"),
        ).pack(anchor="w", pady=(0, 8))

        self.listbox = tk.Listbox(
            frame,
            font=("Segoe UI", 11),
            activestyle="none",
        )
        self.listbox.pack(side="left", fill="both", expand=True)

        scrollbar = tk.Scrollbar(frame, command=self.listbox.yview)
        scrollbar.pack(side="right", fill="y")
        self.listbox.config(yscrollcommand=scrollbar.set)

        background = self.listbox.cget("background")

        self._add(RANDOM_LABEL, "random")
        for matchup, groups in tree.items():
            color = HEADER_COLORS.get(matchup, "#555555")
            count = sum(len(names) for names in groups.values())
            self._add("", None)
            self._header(f"{matchup}  ({count})", color, background)
            for group, names in groups.items():
                self._header(f"    {group}", "#777777", background)
                for name in names:
                    self._add(f"        {display.get(name, name)}", name)

        self.listbox.selection_set(0)
        self.listbox.activate(0)
        self.listbox.focus_set()

        self.listbox.bind("<Double-1>", self.select)
        self.listbox.bind("<Return>", self.select)
        self.root.bind("<Escape>", lambda _e: self.root.destroy())

    def _add(self, text, value):
        self.listbox.insert("end", text)
        self.rows.append(value)
        return len(self.rows) - 1

    def _header(self, text, color, background):
        index = self._add(text, None)
        self.listbox.itemconfig(
            index,
            fg=color,
            selectforeground=color,
            selectbackground=background,
        )

    def select(self, _event=None):
        selection = self.listbox.curselection()
        if not selection:
            return
        value = self.rows[selection[0]]
        if value is None:            # header / spacer row
            return
        if value == "random":
            self.result = pick_random(self.tree)
        else:
            self.result = value
        self.root.destroy()

    def run(self):
        self.root.mainloop()
        return self.result


# ---------------------------------------------------------------------------
# Native Win32 overlay
# ---------------------------------------------------------------------------

user32 = ctypes.WinDLL("user32", use_last_error=True)
gdi32 = ctypes.WinDLL("gdi32", use_last_error=True)
kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)

LRESULT = ctypes.c_ssize_t
UINT_PTR = ctypes.c_size_t

# Window styles.
WS_POPUP = 0x80000000
WS_EX_TOPMOST = 0x00000008
WS_EX_TRANSPARENT = 0x00000020
WS_EX_TOOLWINDOW = 0x00000080
WS_EX_LAYERED = 0x00080000
WS_EX_NOACTIVATE = 0x08000000

# Layered window.
LWA_ALPHA = 0x00000002

# Window messages.
WM_DESTROY = 0x0002
WM_PAINT = 0x000F
WM_ERASEBKGND = 0x0014
WM_SETCURSOR = 0x0020
WM_MOUSEACTIVATE = 0x0021
WM_NCHITTEST = 0x0084
WM_TIMER = 0x0113

# Hit test / activation.
HTTRANSPARENT = -1
MA_NOACTIVATE = 3

# ShowWindow.
SW_SHOWNOACTIVATE = 4

# SetWindowPos.
HWND_TOPMOST = wintypes.HWND(-1)
SWP_NOSIZE = 0x0001
SWP_NOMOVE = 0x0002
SWP_NOACTIVATE = 0x0010

# GetSystemMetrics.
SM_CYSCREEN = 1

# DrawText.
DT_NOCLIP = 0x00000100
DT_CALCRECT = 0x00000400
DT_NOPREFIX = 0x00000800

# GDI.
TRANSPARENT = 1
FW_NORMAL = 400
DEFAULT_CHARSET = 1

WNDPROC = ctypes.WINFUNCTYPE(
    LRESULT,
    wintypes.HWND,
    wintypes.UINT,
    wintypes.WPARAM,
    wintypes.LPARAM,
)


class WNDCLASSW(ctypes.Structure):
    _fields_ = [
        ("style", wintypes.UINT),
        ("lpfnWndProc", WNDPROC),
        ("cbClsExtra", ctypes.c_int),
        ("cbWndExtra", ctypes.c_int),
        ("hInstance", wintypes.HINSTANCE),
        ("hIcon", wintypes.HICON),
        ("hCursor", wintypes.HANDLE),
        ("hbrBackground", wintypes.HBRUSH),
        ("lpszMenuName", wintypes.LPCWSTR),
        ("lpszClassName", wintypes.LPCWSTR),
    ]


class PAINTSTRUCT(ctypes.Structure):
    _fields_ = [
        ("hdc", wintypes.HDC),
        ("fErase", wintypes.BOOL),
        ("rcPaint", wintypes.RECT),
        ("fRestore", wintypes.BOOL),
        ("fIncUpdate", wintypes.BOOL),
        ("rgbReserved", ctypes.c_byte * 32),
    ]


def _sig(func, restype, *argtypes):
    func.restype = restype
    func.argtypes = list(argtypes)


# kernel32
_sig(kernel32.GetModuleHandleW, wintypes.HMODULE, wintypes.LPCWSTR)

# user32
_sig(user32.RegisterClassW, wintypes.ATOM, ctypes.POINTER(WNDCLASSW))
_sig(user32.CreateWindowExW, wintypes.HWND,
     wintypes.DWORD, wintypes.LPCWSTR, wintypes.LPCWSTR, wintypes.DWORD,
     ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
     wintypes.HWND, wintypes.HMENU, wintypes.HINSTANCE, wintypes.LPVOID)
_sig(user32.DefWindowProcW, LRESULT,
     wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM)
_sig(user32.BeginPaint, wintypes.HDC, wintypes.HWND, ctypes.POINTER(PAINTSTRUCT))
_sig(user32.EndPaint, wintypes.BOOL, wintypes.HWND, ctypes.POINTER(PAINTSTRUCT))
_sig(user32.GetClientRect, wintypes.BOOL,
     wintypes.HWND, ctypes.POINTER(wintypes.RECT))
_sig(user32.FillRect, ctypes.c_int,
     wintypes.HDC, ctypes.POINTER(wintypes.RECT), wintypes.HBRUSH)
_sig(user32.DrawTextW, ctypes.c_int,
     wintypes.HDC, wintypes.LPCWSTR, ctypes.c_int,
     ctypes.POINTER(wintypes.RECT), wintypes.UINT)
_sig(user32.SetLayeredWindowAttributes, wintypes.BOOL,
     wintypes.HWND, wintypes.COLORREF, wintypes.BYTE, wintypes.DWORD)
_sig(user32.SetWindowPos, wintypes.BOOL,
     wintypes.HWND, wintypes.HWND,
     ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, wintypes.UINT)
_sig(user32.ShowWindow, wintypes.BOOL, wintypes.HWND, ctypes.c_int)
_sig(user32.UpdateWindow, wintypes.BOOL, wintypes.HWND)
_sig(user32.InvalidateRect, wintypes.BOOL,
     wintypes.HWND, ctypes.POINTER(wintypes.RECT), wintypes.BOOL)
_sig(user32.SetTimer, UINT_PTR,
     wintypes.HWND, UINT_PTR, wintypes.UINT, wintypes.LPVOID)
_sig(user32.KillTimer, wintypes.BOOL, wintypes.HWND, UINT_PTR)
_sig(user32.GetMessageW, ctypes.c_int,
     ctypes.POINTER(wintypes.MSG), wintypes.HWND, wintypes.UINT, wintypes.UINT)
_sig(user32.TranslateMessage, wintypes.BOOL, ctypes.POINTER(wintypes.MSG))
_sig(user32.DispatchMessageW, LRESULT, ctypes.POINTER(wintypes.MSG))
_sig(user32.PostQuitMessage, None, ctypes.c_int)
_sig(user32.GetSystemMetrics, ctypes.c_int, ctypes.c_int)
_sig(user32.GetDC, wintypes.HDC, wintypes.HWND)
_sig(user32.ReleaseDC, ctypes.c_int, wintypes.HWND, wintypes.HDC)

# gdi32
_sig(gdi32.CreateSolidBrush, wintypes.HBRUSH, wintypes.COLORREF)
_sig(gdi32.DeleteObject, wintypes.BOOL, wintypes.HGDIOBJ)
_sig(gdi32.CreateFontW, wintypes.HFONT,
     ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
     wintypes.DWORD, wintypes.DWORD, wintypes.DWORD, wintypes.DWORD,
     wintypes.DWORD, wintypes.DWORD, wintypes.DWORD, wintypes.DWORD,
     wintypes.LPCWSTR)
_sig(gdi32.SelectObject, wintypes.HGDIOBJ, wintypes.HDC, wintypes.HGDIOBJ)
_sig(gdi32.SetBkMode, ctypes.c_int, wintypes.HDC, ctypes.c_int)
_sig(gdi32.SetTextColor, wintypes.COLORREF, wintypes.HDC, wintypes.COLORREF)


class NativeOverlay:
    _instances = {}
    _wndproc = None          # keeps the callback alive
    _class_registered = False
    _class_name = "StarCraftBuildOverlayNative"

    def __init__(self, canvas_path, build_name, canvas):
        self.canvas_path = canvas_path
        self.build_name = build_name
        self.hwnd = None
        self.columns = []    # [(x, width, height, text)]
        self.width = 0
        self.height = 0

        try:
            self.last_mtime = canvas_path.stat().st_mtime
        except OSError:
            self.last_mtime = None

        self.hfont = gdi32.CreateFontW(
            -FONT_HEIGHT, 0, 0, 0, FW_NORMAL,
            0, 0, 0,              # italic, underline, strikeout
            DEFAULT_CHARSET,
            0, 0, 0, 0,           # out precision, clip precision, quality, pitch
            FONT_NAME,
        )
        if not self.hfont:
            raise ctypes.WinError(ctypes.get_last_error())

        self.set_lines(canvas)
        self._register_class()

        exstyle = (
            WS_EX_LAYERED
            | WS_EX_TRANSPARENT
            | WS_EX_NOACTIVATE
            | WS_EX_TOOLWINDOW
            | WS_EX_TOPMOST
        )

        self.hwnd = user32.CreateWindowExW(
            exstyle,
            self._class_name,
            "",
            WS_POPUP,
            POS_X,
            POS_Y,
            self.width,
            self.height,
            None,
            None,
            kernel32.GetModuleHandleW(None),
            None,
        )
        if not self.hwnd:
            raise ctypes.WinError(ctypes.get_last_error())

        NativeOverlay._instances[self.hwnd] = self

        # WS_EX_LAYERED + WS_EX_TRANSPARENT is what makes the window invisible
        # to the mouse, including for other processes.
        if not user32.SetLayeredWindowAttributes(self.hwnd, 0, ALPHA, LWA_ALPHA):
            raise ctypes.WinError(ctypes.get_last_error())

        user32.ShowWindow(self.hwnd, SW_SHOWNOACTIVATE)
        user32.UpdateWindow(self.hwnd)

        # Once per second: stay on top and check the Canvas for edits.
        user32.SetTimer(self.hwnd, 1, 1000, None)

    @classmethod
    def _register_class(cls):
        if cls._class_registered:
            return

        cls._wndproc = WNDPROC(cls._window_proc)

        wc = WNDCLASSW()
        wc.lpfnWndProc = cls._wndproc
        wc.hInstance = kernel32.GetModuleHandleW(None)
        wc.lpszClassName = cls._class_name

        if not user32.RegisterClassW(ctypes.byref(wc)):
            error = ctypes.get_last_error()
            if error != 1410:  # ERROR_CLASS_ALREADY_EXISTS
                raise ctypes.WinError(error)

        cls._class_registered = True

    @staticmethod
    def _window_proc(hwnd, msg, wparam, lparam):
        overlay = NativeOverlay._instances.get(hwnd)

        if msg == WM_NCHITTEST:
            return HTTRANSPARENT

        if msg == WM_MOUSEACTIVATE:
            return MA_NOACTIVATE

        if msg == WM_SETCURSOR:
            return 1

        if msg == WM_ERASEBKGND:
            return 1

        if msg == WM_PAINT:
            ps = PAINTSTRUCT()
            hdc = user32.BeginPaint(hwnd, ctypes.byref(ps))
            try:
                if overlay and hdc:
                    overlay.paint(hdc)
            finally:
                user32.EndPaint(hwnd, ctypes.byref(ps))
            return 0

        if msg == WM_TIMER:
            if overlay:
                overlay.on_timer()
            return 0

        if msg == WM_DESTROY:
            if overlay:
                user32.KillTimer(hwnd, 1)
                gdi32.DeleteObject(overlay.hfont)
                NativeOverlay._instances.pop(hwnd, None)
            user32.PostQuitMessage(0)
            return 0

        return user32.DefWindowProcW(hwnd, msg, wparam, lparam)

    # -- content -----------------------------------------------------------

    def set_lines(self, canvas):
        start_id = canvas.builds.get(self.build_name)
        lines = canvas.build_lines(start_id) if start_id else []
        if not lines:
            lines = [self.build_name, "(no build steps found)"]
        self._layout(lines)

    def _layout(self, lines):
        """Measure the text with the real font; wrap into columns if needed."""
        hdc = user32.GetDC(None)
        old_font = gdi32.SelectObject(hdc, self.hfont)

        def measure(text):
            rect = wintypes.RECT(0, 0, 0, 0)
            user32.DrawTextW(
                hdc, text, -1, ctypes.byref(rect), DT_CALCRECT | DT_NOPREFIX
            )
            return rect.right, rect.bottom

        line_height = max(1, measure("Ag")[1])
        screen_height = user32.GetSystemMetrics(SM_CYSCREEN) or 1080
        per_column = max(
            1, (screen_height - 2 * POS_Y - 2 * MARGIN_Y) // line_height
        )

        columns = []
        x = MARGIN_X
        tallest = 0
        for i in range(0, len(lines), per_column):
            text = "\n".join(lines[i:i + per_column])
            width, height = measure(text)
            columns.append((x, width, height, text))
            x += width + COLUMN_GAP
            tallest = max(tallest, height)

        gdi32.SelectObject(hdc, old_font)
        user32.ReleaseDC(None, hdc)

        self.columns = columns
        self.width = x - COLUMN_GAP + MARGIN_X
        self.height = tallest + 2 * MARGIN_Y

    def paint(self, hdc):
        rect = wintypes.RECT()
        user32.GetClientRect(self.hwnd, ctypes.byref(rect))

        brush = gdi32.CreateSolidBrush(BG_COLOR)
        user32.FillRect(hdc, ctypes.byref(rect), brush)
        gdi32.DeleteObject(brush)

        old_font = gdi32.SelectObject(hdc, self.hfont)
        gdi32.SetBkMode(hdc, TRANSPARENT)
        gdi32.SetTextColor(hdc, TEXT_COLOR)

        for x, width, height, text in self.columns:
            col_rect = wintypes.RECT(x, MARGIN_Y, x + width, MARGIN_Y + height)
            user32.DrawTextW(
                hdc, text, -1, ctypes.byref(col_rect), DT_NOPREFIX | DT_NOCLIP
            )

        gdi32.SelectObject(hdc, old_font)

    # -- timer -------------------------------------------------------------

    def on_timer(self):
        # The game can push itself above other topmost windows; go back on top.
        user32.SetWindowPos(
            self.hwnd, HWND_TOPMOST, 0, 0, 0, 0,
            SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE,
        )
        self.poll_canvas()

    def poll_canvas(self):
        try:
            mtime = self.canvas_path.stat().st_mtime
            if mtime == self.last_mtime:
                return

            canvas = Canvas(self.canvas_path)
            self.last_mtime = mtime
        except (OSError, ValueError, KeyError):
            # Obsidian can briefly leave a half-written file; retry next tick.
            return

        if self.build_name not in canvas.builds:
            return

        self.set_lines(canvas)
        user32.SetWindowPos(
            self.hwnd, HWND_TOPMOST, POS_X, POS_Y, self.width, self.height,
            SWP_NOACTIVATE,
        )
        user32.InvalidateRect(self.hwnd, None, True)

    def run(self):
        msg = wintypes.MSG()
        while user32.GetMessageW(ctypes.byref(msg), None, 0, 0) > 0:
            user32.TranslateMessage(ctypes.byref(msg))
            user32.DispatchMessageW(ctypes.byref(msg))


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def resolve_build(name, builds):
    """Exact name, else a unique case-insensitive prefix."""
    if name in builds:
        return name
    wanted = name.casefold()
    matches = [n for n in builds if n.casefold().startswith(wanted)]
    return matches[0] if len(matches) == 1 else None


def main():
    if sys.platform != "win32":
        print("This overlay is Windows-only.")
        return 1

    parser = argparse.ArgumentParser()
    parser.add_argument(
        "build",
        nargs="?",
        help="Build name, without [[ ]].",
    )
    parser.add_argument(
        "--canvas",
        type=Path,
        default=DEFAULT_CANVAS,
    )
    args = parser.parse_args()

    canvas_path = args.canvas.expanduser().resolve()

    if not canvas_path.exists():
        print(f"Canvas not found: {canvas_path}")
        return 1

    try:
        canvas = Canvas(canvas_path)
    except Exception as exc:
        print(f"Could not read canvas: {exc}")
        return 1

    if not canvas.builds:
        print("No [[build name]] nodes connected to a build step were found.")
        return 1

    if args.build is None:
        build_name = Selector(canvas.tree(), canvas.display).run()
        if build_name is None:
            return 0
    else:
        build_name = resolve_build(args.build, canvas.builds)
        if build_name is None:
            print(f"Build not found: {args.build}")
            print("\nAvailable builds:")
            for name in sorted(canvas.builds, key=str.casefold):
                print(f"  {name}")
            return 1

    print(
        f"Build: {canvas.matchups.get(build_name, OTHER)}"
        f" > {canvas.groups.get(build_name, NO_GROUP)}"
        f" > {canvas.display.get(build_name, build_name)}",
        flush=True,
    )

    # Let Ctrl+C in the console kill the overlay immediately.
    signal.signal(signal.SIGINT, signal.SIG_DFL)

    overlay = NativeOverlay(canvas_path, build_name, canvas)
    overlay.run()

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
