#!/usr/bin/env python3
"""Red-Black Christmas Tree  (text-only: no background colours; Linux / macOS / Windows)

A terminal animation: a real red-black tree (CLRS insert / delete with
recolouring + rotations, shown step by step) whose layout is squeezed into a
Christmas-tree silhouette with a star on top and a trunk at the bottom.

The node count is kept in a narrow band and every operation is rejected up
front (on a throw-away copy) if it would push the tree taller than HMAX, so the
overall shape never grows or shrinks noticeably.

    python3 rb_xmas_text.py [--speed 1.0] [--seed N]      q / Ctrl-C to quit
"""
import argparse
import copy
import math
import os
import random
import signal
import sys
import time

# sys.platform is 'win32' on every Windows (32- and 64-bit); 'darwin' on macOS.
WIN = sys.platform == "win32"
if WIN:
    import msvcrt
else:
    import select
    import termios
    import tty

R, B = 0, 1

# ---- shape control ---------------------------------------------------------
NMIN, NMAX, NTARGET = 34, 44, 39   # node count band
HMAX = 7                           # max tree height (levels), also during an op
LEVELS = 7                          # levels the canvas can show (HMAX + 1 transient)
KEYS = range(1, 100)
TOP = 3                            # blank rows above the star


# ============================================================================
#  Red-black tree (CLRS) that reports every atomic step through `hook`
# ============================================================================
class Node:
    __slots__ = ("key", "color", "left", "right", "parent")

    def __init__(self, key, color, nil=None):
        self.key, self.color = key, color
        self.left = self.right = self.parent = nil


def opp(d):
    return "right" if d == "left" else "left"


class RBTree:
    def __init__(self):
        n = self.nil = Node(None, B)
        n.left = n.right = n.parent = n
        self.root = n
        self.size = 0
        self.hook = None
        self.rot_count = 0
        self.rec_count = 0

    # -- helpers -------------------------------------------------------------
    def snap(self, msg, hl=None, dur=0.5):
        if self.hook:
            self.hook(msg, hl or {}, dur)

    def setc(self, node, c):
        if node is self.nil:
            return
        if node.color != c:
            node.color = c
            self.rec_count += 1

    def clone(self):
        h, self.hook = self.hook, None
        try:
            return copy.deepcopy(self)
        finally:
            self.hook = h

    def height(self):
        def h(n):
            return 0 if n is self.nil else 1 + max(h(n.left), h(n.right))
        return h(self.root)

    def keys(self):
        out = []

        def w(n):
            if n is not self.nil:
                w(n.left); out.append(n.key); w(n.right)
        w(self.root)
        return out

    def validate(self):
        nil = self.nil
        assert self.root.color == B and nil.color == B

        def chk(n):
            if n is nil:
                return 1
            if n.color == R:
                assert n.left.color == B and n.right.color == B, "red-red"
            if n.left is not nil:
                assert n.left.key < n.key and n.left.parent is n
            if n.right is not nil:
                assert n.right.key > n.key and n.right.parent is n
            l, r = chk(n.left), chk(n.right)
            assert l == r, "black height"
            return l + (n.color == B)
        chk(self.root)

    # -- rotation ------------------------------------------------------------
    def rot(self, x, d):
        """d='left' -> left rotate at x, d='right' -> right rotate at x."""
        nil, o = self.nil, opp(d)
        y = getattr(x, o)
        setattr(x, o, getattr(y, d))
        if getattr(y, d) is not nil:
            getattr(y, d).parent = x
        y.parent = x.parent
        if x.parent is nil:
            self.root = y
        elif x is x.parent.left:
            x.parent.left = y
        else:
            x.parent.right = y
        setattr(y, d, x)
        x.parent = y
        self.rot_count += 1
        self.snap(f"rotate {d} at {x.key}", {x: "rot", y: "rot"}, 0.9)

    # -- insert --------------------------------------------------------------
    def insert(self, k):
        nil = self.nil
        z = Node(k, R, nil)
        y, x = nil, self.root
        while x is not nil:
            y = x
            left = k < x.key
            self.snap(f"{k} {'<' if left else '>'} {x.key}: go {'left' if left else 'right'}",
                      {x: "cmp"}, 0.3)
            x = x.left if left else x.right
        z.parent = y
        if y is nil:
            self.root = z
        elif k < y.key:
            y.left = z
        else:
            y.right = z
        self.size += 1
        self.snap(f"attach {k} as a RED leaf", {z: "new"}, 0.7)
        self._insert_fix(z)

    def _insert_fix(self, z):
        nil = self.nil
        while z.parent.color == R:
            p = z.parent
            g = p.parent
            d = "left" if p is g.left else "right"
            o = opp(d)
            u = getattr(g, o)
            if u.color == R:
                self.snap("parent & uncle are RED -> recolor", {p: "fix", u: "fix", g: "fix", z: "cmp"}, 0.8)
                self.setc(p, B); self.setc(u, B); self.setc(g, R)
                self.snap("parent, uncle -> BLACK / grandparent -> RED", {g: "fix"}, 0.8)
                z = g
            else:
                if z is getattr(p, o):
                    self.snap(f"uncle BLACK, zig-zag -> rotate {d} at parent",
                              {p: "fix", g: "fix", z: "cmp"}, 0.8)
                    z = p
                    self.rot(z, d)
                    p = z.parent
                self.snap("uncle BLACK, straight line -> recolor + rotate grandparent",
                          {p: "fix", g: "fix"}, 0.8)
                self.setc(p, B); self.setc(g, R)
                self.snap("parent -> BLACK / grandparent -> RED", {p: "fix", g: "fix"}, 0.7)
                self.rot(g, o)
        if self.root.color == R:
            self.snap("root must be BLACK", {self.root: "fix"}, 0.6)
            self.setc(self.root, B)
            self.snap("root -> BLACK", {self.root: "fix"}, 0.6)

    # -- delete --------------------------------------------------------------
    def _transplant(self, u, v):
        if u.parent is self.nil:
            self.root = v
        elif u is u.parent.left:
            u.parent.left = v
        else:
            u.parent.right = v
        v.parent = u.parent

    def _min(self, n):
        while n.left is not self.nil:
            n = n.left
        return n

    def delete(self, k):
        nil = self.nil
        z = self.root
        while z is not nil and z.key != k:
            left = k < z.key
            self.snap(f"{k} {'<' if left else '>'} {z.key}: go {'left' if left else 'right'}",
                      {z: "cmp"}, 0.3)
            z = z.left if left else z.right
        if z is nil:
            return
        self.snap(f"found {k}: remove it", {z: "del"}, 0.8)
        y, ycolor = z, z.color
        succ = None
        if z.left is nil:
            x = z.right
            self._transplant(z, z.right)
        elif z.right is nil:
            x = z.left
            self._transplant(z, z.left)
        else:
            y = self._min(z.right)
            succ = y
            ycolor = y.color
            x = y.right
            self.snap(f"two children: in-order successor is {y.key}", {z: "del", y: "cmp"}, 0.8)
            if y.parent is z:
                x.parent = y
            else:
                self._transplant(y, y.right)
                y.right = z.right
                y.right.parent = y
            self._transplant(z, y)
            y.left = z.left
            y.left.parent = y
            y.color = z.color          # y takes z's colour (not counted as a recolor)
        self.size -= 1
        focus = x if x is not nil else x.parent
        hl = {focus: "fix"} if focus is not nil else {}
        if succ is not None:
            hl[succ] = "cmp"
        if ycolor == R:
            self.snap(f"removed {k}: it was effectively RED -> no fix needed", hl, 0.8)
        else:
            self.snap(f"removed {k}: a BLACK node vanished -> double-black", hl, 0.9)
            self._delete_fix(x)

    def _delete_fix(self, x):
        nil = self.nil
        while x is not self.root and x.color == B:
            p = x.parent
            d = "left" if x is p.left else "right"
            o = opp(d)
            w = getattr(p, o)

            def marks(extra=None):
                m = {p: "fix", w: "cmp"}
                if x is not nil:
                    m[x] = "fix"
                if extra:
                    m.update(extra)
                return m

            if w.color == R:
                self.snap("sibling RED -> recolor, rotate parent", marks(), 0.8)
                self.setc(w, B); self.setc(p, R)
                self.rot(p, d)
                w = getattr(x.parent, o)
            if getattr(w, d).color == B and getattr(w, o).color == B:
                self.snap("sibling's children BLACK -> sibling RED, double-black moves up", marks(), 0.8)
                self.setc(w, R)
                x = x.parent
            else:
                if getattr(w, o).color == B:
                    self.snap(f"far nephew BLACK -> recolor, rotate {o} at sibling", marks(), 0.8)
                    self.setc(getattr(w, d), B); self.setc(w, R)
                    self.rot(w, o)
                    w = getattr(x.parent, o)
                self.snap(f"far nephew RED -> recolor, rotate {d} at parent", marks(), 0.8)
                self.setc(w, x.parent.color)
                self.setc(x.parent, B)
                self.setc(getattr(w, o), B)
                self.rot(x.parent, d)
                x = self.root
        self.setc(x, B)


# ============================================================================
#  Rendering
# ============================================================================
KEEP = object()
HL_COLOR = {"new": 46, "cmp": 226, "fix": 51, "rot": 208}
ORN = [196, 220, 33, 51, 201, 231, 214]


def hsh(a, b):
    h = (a * 374761393 + b * 668265263) & 0xFFFFFFFF
    h = ((h ^ (h >> 13)) * 1274126177) & 0xFFFFFFFF
    return (h ^ (h >> 16)) & 0xFFFF


class Grid:
    def __init__(self, w, h):
        self.w, self.h = w, h
        self.c = [[(" ", None, None, False)] * w for _ in range(h)]

    def put(self, x, y, ch, fg=None, bg=KEEP, bold=False):
        if 0 <= x < self.w and 0 <= y < self.h:
            if bg is KEEP:
                bg = self.c[y][x][2]
            self.c[y][x] = (ch, fg, bg, bold)

    def text(self, cx, y, s, fg=None, bold=False):
        x0 = cx - len(s) // 2
        for i, ch in enumerate(s):
            self.put(x0 + i, y, ch, fg, KEEP, bold)

    def lines(self):
        out = []
        for row in self.c:
            parts, prev = [], None
            for ch, fg, bg, bold in row:
                st = (fg, bg, bold)
                if st != prev:
                    sgr = "0" + (";1" if bold else "")
                    if fg is not None:
                        sgr += f";38;5;{fg}"
                    if bg is not None:
                        sgr += f";48;5;{bg}"
                    parts.append(f"\x1b[{sgr}m")
                    prev = st
                parts.append(ch)
            parts.append("\x1b[0m")
            out.append("".join(parts))
        return out

    def plain(self):
        return "\n".join("".join(c[0] for c in row).rstrip() for row in self.c)


class Scene:
    def __init__(self, tree, speed=1.0):
        self.tree = tree
        self.speed = speed
        self.op = None
        self.msg = ""
        self.hl = {}
        self.pos = {}
        self.target = {}
        self.depth = {}
        self.t0 = time.time()
        self.flakes = []
        self.cols, self.rows = 0, 0
        self.fd = None        # POSIX: stdin fd while keys are wanted
        self.keys = False     # Windows: poll msvcrt

    # -- tree hook & timing ----------------------------------------------------
    def hook(self, msg, hl, dur):
        self.msg, self.hl = msg, hl
        self.wait(dur / self.speed)

    def wait(self, dur):
        end = time.time() + dur
        while True:
            now = time.time()
            if now >= end:
                break
            self.frame()
            self.poll_keys()
            time.sleep(max(0.0, (1 / 24 if WIN else 1 / 30) - (time.time() - now)))

    def poll_keys(self):
        if WIN:
            if not self.keys:
                return
            while msvcrt.kbhit():
                ch = msvcrt.getwch()
                if ch in ("\x00", "\xe0"):      # arrow / function key: swallow its 2nd code
                    msvcrt.getwch()
                    continue
                if ch in ("q", "Q", "\x03", "\x1b"):
                    raise KeyboardInterrupt
            return
        if self.fd is None:
            return
        while select.select([self.fd], [], [], 0)[0]:
            ch = os.read(self.fd, 16)
            if not ch or b"q" in ch.lower() or b"\x03" in ch:
                raise KeyboardInterrupt

    # -- geometry --------------------------------------------------------------
    def geom(self, cols, rows):
        self.cols, self.rows = cols, rows
        self.P = max(2, min(10, int((rows - 14 - TOP) / (LEVELS - 1 + 0.6))))
        self.TH = max(3, self.P // 2 + 1)   # trunk height
        self.TS = max(3, min(10, int(((cols - 3) / 2 - 3) / (LEVELS - 1 + 0.7))))
        self.cx = cols // 2
        self.fy = 3 + TOP

    def hw(self, r):
        t, j = divmod(r, self.P)
        return 3 + t * self.TS + j * self.TS * 0.35 * 3 / self.P

    def layout(self):
        nil = self.tree.nil
        rows = {}

        def walk(n, d):
            if n is nil:
                return
            walk(n.left, d + 1)
            rows.setdefault(d, []).append(n)
            walk(n.right, d + 1)
        walk(self.tree.root, 0)
        n = max(1, self.tree.size)
        rank = 0
        # ranks must be global in-order ranks, so recount in order
        order = {}

        def walk2(nd):
            nonlocal rank
            if nd is nil:
                return
            walk2(nd.left)
            order[nd] = rank
            rank += 1
            walk2(nd.right)
        walk2(self.tree.root)
        tgt, dep = {}, {}
        for d, nodes in rows.items():
            dd = min(d, LEVELS - 1)
            lim = round(self.hw(self.P * dd)) - 2.5   # same rounding as the drawn outline
            c0 = self.cx - 0.5          # node covers a-1..a+2, so its middle is a+1
            lo, hi = c0 - lim, c0 + lim
            xs = [c0 + ((order[nd] + 0.5) / n - 0.5) * 2 * lim for nd in nodes]
            gap = 5
            for _ in range(60):         # symmetric relaxation: push apart pairs, stay inside
                moved = False
                for i in range(len(xs) - 1):
                    d = xs[i + 1] - xs[i]
                    if d < gap - 0.01:
                        m = (gap - d) / 2
                        xs[i] -= m
                        xs[i + 1] += m
                        moved = True
                xs = [min(max(x, lo), hi) for x in xs]
                if not moved:
                    break
            for nd, x in zip(nodes, xs):
                tgt[nd] = x
                dep[nd] = dd
        self.target, self.depth = tgt, dep

    # -- one frame -------------------------------------------------------------
    def frame(self):
        try:
            cols, rows = os.get_terminal_size()
        except OSError:
            cols, rows = 100, 40
        if (cols, rows) != (self.cols, self.rows):
            sys.stdout.write("\x1b[2J")
            self.flakes = []
        g = self.render(cols, rows, time.time() - self.t0)
        out = ["\x1b[H"]
        for y, line in enumerate(g.lines()):
            out.append(f"\x1b[{y + 1};1H{line}")
        sys.stdout.write("".join(out))
        sys.stdout.flush()

    def render(self, cols, rows, t):
        self.geom(cols, rows)
        self.layout()
        # tween
        self.pos = {n: p for n, p in self.pos.items() if n in self.target}
        for n, x in self.target.items():
            if n not in self.pos:
                self.pos[n] = x
            else:
                p = self.pos[n]
                self.pos[n] = x if abs(x - p) < 0.05 else p + (x - p) * 0.3
        g = Grid(cols, rows)
        P, cx, fy = self.P, self.cx, self.fy
        k = P - 1
        nrows = P * (LEVELS - 1) + 3

        self.snow(g, t)

        # foliage
        for r in range(nrows):
            y = fy + r
            h = round(self.hw(r))
            lft, rgt = cx - h, cx + h
            for x in range(lft + 1, rgt):
                v = hsh(x, r) / 65535
                ch, fg, bold = " ", None, False
                if v < 0.055:
                    ph = hsh(x, r + 99) / 65535 * 6.283
                    if math.sin(t * 3 + ph) > -0.25:
                        ch = "o*+"[hsh(x + 5, r) % 3]
                        fg = ORN[(hsh(x + 7, r + 3) + int(t / 2.5 + ph)) % len(ORN)]
                        bold = True
                    else:
                        ch, fg = ".", 240
                elif v < 0.58:
                    w = hsh(x + 31, r + 17)
                    ch = "^\"';:*^\"'"[w % 8]
                    fg = (22, 28, 34, 28)[(w >> 3) % 4]
                if r == nrows - 1:
                    ch, fg = "_", 34
                g.put(x, y, ch, fg, None, bold)
            g.put(lft, y, "/", 40, KEEP, True)
            g.put(rgt, y, "\\", 40, KEEP, True)
            if r > 0 and r % P == 0:   # tier skirt on the row above
                hp = round(self.hw(r - 1))
                for x in range(lft, cx - hp):
                    g.put(x, y - 1, "_", 40, None, True)
                for x in range(cx + hp + 1, rgt + 1):
                    g.put(x, y - 1, "_", 40, None, True)

        # trunk + ground
        ty = fy + nrows
        for i in range(self.TH):
            for x in range(cx - 3, cx + 4):
                g.put(x, ty + i, "|" if x in (cx - 3, cx + 3) else "#", 94, None, True)
        gw = round(self.hw(nrows - 1)) + 3
        for x in range(cx - gw, cx + gw + 1):
            g.put(x, ty + self.TH, "~", 255, None, True)

        # star
        sc = 226 if int(t * 2) % 2 == 0 else 231
        rc = 220 if int(t * 2) % 2 == 0 else 226
        g.text(cx, TOP, "\\ | /", rc, True)
        g.text(cx, TOP + 1, "-=*=-", sc, True)
        g.text(cx, TOP + 2, "/ | \\", rc, True)

        # edges
        tr = self.tree
        nil = tr.nil

        def anchor(nd):
            return round(self.pos[nd]), fy + P * self.depth[nd]

        def edge(pa, py, ca):
            D = ca - pa

            def put(x, yy, ch):
                g.put(x, yy, ch, 137, KEEP, True)
            if D == 0:
                for i in range(1, k + 1):
                    put(pa, py + i, "|")
                return
            s0 = pa - 1 if D < 0 else pa + 1      # first slash column
            r = [s0 + (ca - s0) * (i - 1) / k for i in range(1, k + 2)]
            r = [int(math.floor(v + 0.5)) for v in r]
            for i in range(1, k + 1):
                if D < 0:
                    put(r[i - 1], py + i, "/")
                    for x in range(r[i] + 1, r[i - 1]):
                        put(x, py + i, "_")
                else:
                    put(r[i - 1], py + i, "\\")
                    for x in range(r[i - 1] + 1, r[i]):
                        put(x, py + i, "_")

        for nd in self.target:
            pa, py = anchor(nd)
            for ch in (nd.left, nd.right):
                if ch is not nil:
                    edge(pa, py, anchor(ch)[0])

        # nodes (blank margins first, so a neighbour's margin never eats a bracket)
        for nd in self.target:
            a, y = anchor(nd)
            g.put(a - 2, y, " ", None, None)
            g.put(a + 3, y, " ", None, None)
        for nd in sorted(self.target, key=lambda n: self.depth[n]):
            a, y = anchor(nd)
            red = nd.color == R
            col = 196 if red else 255
            pf = col
            l, r_ = "(", ")"
            st = self.hl.get(nd)
            if st == "del":
                col = pf = 201
                l, r_ = "{", "}"
            elif st:
                pf = HL_COLOR[st]
                l, r_ = "[", "]"
            s_ = f"{nd.key:>2}"
            g.put(a - 1, y, l, pf, None, True)
            g.put(a, y, s_[0], col, None, True)
            g.put(a + 1, y, s_[1], col, None, True)
            g.put(a + 2, y, r_, pf, None, True)

        # status
        sy = ty + self.TH + 2
        if self.op:
            kind, key = self.op
            lab, col = (f"+ INSERT {key}", 46) if kind == "ins" else (f"- DELETE {key}", 203)
            g.text(cx, sy, lab, col, True)
        g.text(cx, sy + 1, self.msg, 255)
        h = self.tree.height()
        g.text(cx, sy + 2,
               f"nodes {tr.size}   height {h}   rotations {tr.rot_count}   recolors {tr.rec_count}",
               244)
        g.text(cx, sy + 3, "q: quit", 238)
        return g

    def snow(self, g, t):
        want = g.w * g.h // 160
        rng = random
        while len(self.flakes) < want:
            self.flakes.append([rng.uniform(0, g.w), rng.uniform(0, g.h),
                                rng.uniform(0.04, 0.12), rng.uniform(0, 6.28)])
        for f in self.flakes:
            f[1] += f[2]
            f[0] += math.sin(t + f[3]) * 0.05
            if f[1] >= g.h:
                f[0], f[1] = rng.uniform(0, g.w), 0
            g.put(int(f[0]) % g.w, int(f[1]), "*" if f[2] > 0.09 else ".", 250 if f[2] > 0.09 else 244)


# ============================================================================
#  Operation chooser: keeps node count in band and height <= HMAX
# ============================================================================
def pick_op(tree, rng):
    n = tree.size
    existing = tree.keys()
    free = [k for k in KEYS if k not in set(existing)]
    for _ in range(80):
        if n <= NMIN:
            ins = True
        elif n >= NMAX:
            ins = False
        else:
            ins = rng.random() < 0.5 + (NTARGET - n) * 0.08
        k = rng.choice(free) if ins else rng.choice(existing)
        sim = tree.clone()
        peak = [0]
        sim.hook = lambda m, h, d: peak.__setitem__(0, max(peak[0], sim.height()))
        sim.insert(k) if ins else sim.delete(k)
        if max(peak[0], sim.height()) <= HMAX:
            return ("ins" if ins else "del"), k
    return ("del", rng.choice(existing)) if n > NTARGET else ("ins", rng.choice(free))


def build(rng):
    while True:
        t = RBTree()
        for k in rng.sample(list(KEYS), NTARGET):
            t.insert(k)
        if t.height() <= HMAX:
            return t


def enable_vt():
    """Windows only: turn on ANSI escape handling in the console (Win10+)."""
    try:
        import ctypes
        k32 = ctypes.windll.kernel32
        for std in (-11, -12):                 # stdout, stderr
            h = k32.GetStdHandle(std)
            mode = ctypes.c_ulong()
            if k32.GetConsoleMode(h, ctypes.byref(mode)):
                k32.SetConsoleMode(h, mode.value | 0x0004 | 0x0001)
    except Exception:
        os.system("")                          # old trick that also enables VT


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--speed", type=float, default=1.0, help="animation speed multiplier")
    ap.add_argument("--seed", type=int, default=None)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    random.seed(args.seed)

    tree = build(rng)
    scene = Scene(tree, args.speed)
    tree.hook = scene.hook

    fd = old = None
    if WIN:
        enable_vt()
        scene.keys = sys.stdin.isatty()
    elif sys.stdin.isatty():
        fd = sys.stdin.fileno()
        old = termios.tcgetattr(fd)
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))
    try:
        if fd is not None:
            tty.setcbreak(fd)
            scene.fd = fd
        sys.stdout.write("\x1b[?1049h\x1b[?25l\x1b[2J")
        scene.msg = "Merry Christmas!"
        scene.wait(1.5)
        while True:
            kind, k = pick_op(tree, rng)
            scene.op = (kind, k)
            tree.insert(k) if kind == "ins" else tree.delete(k)
            scene.hl = {}
            scene.msg = "red-black properties restored"
            scene.wait(1.6 / args.speed)
    except KeyboardInterrupt:
        pass
    finally:
        sys.stdout.write("\x1b[0m\x1b[?25h\x1b[?1049l")
        sys.stdout.flush()
        if old is not None:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)


if __name__ == "__main__":
    main()
