#!/usr/bin/env python3
"""Draw the rotating antipodal cap packing. Run with Python 3 (standard library).

The table gives one unit vector per line, rounded to 15 decimal places from
the reference coordinate enclosures. Contact signs are taken from the exact
contact list. Each signed pair lifts to two great-circle arcs on the sphere.
The cap radius is half the least angle between two lines.
"""
import itertools
import math
import os

N_LINES = 21
TABLE = [(-809256285757356, 0, 587455754897514),
 (0, 0, 1000000000000000),
 (732159586045710, 526947718358190, -431588279125456),
 (134867762221265, -986771056546784, -89964263321459),
 (-250073945103772, 769648463922346, 587455754897514),
 (-727406815974071, 533489345156950, 431588279125456),
 (980151473939962, -176662161931599, -89964263321459),
 (689119786057584, -719041272660323, 89964263321459),
 (-250073945103772, -769648463922346, 587455754897514),
 (-274907306608769, 859160945396519, -431588279125456),
 (470899162796939, 877587835947018, -89964263321459),
 (533113446512616, 0, 846043765503558),
 (164741114902198, -507021017230391, 846043765503558),
 (431297838158506, -313356221658928, -846043765503558),
 (896798612900582, 433195890128958, 89964263321459),
 (282597450125394, 856662266301109, 431588279125456),
 (431297838158506, 313356221658928, -846043765503558),
 (164741114902198, 507021017230391, 846043765503558),
 (-654702087982450, -475668910093157, -587455754897514),
 (654702087982450, -475668910093157, 587455754897514),
 (-902061645285618, 4042947703351, -431588279125456)]
SIGNED_CONTACTS = [(0, 2, -1), (0, 6, -1), (0, 13, -1), (0, 16, -1), (1, 11, 1), (1, 12, 1), (1, 13, -1),
 (1, 16, -1), (1, 17, 1), (2, 10, 1), (2, 14, 1), (2, 16, 1), (3, 4, -1), (3, 9, -1),
 (3, 15, -1), (4, 5, 1), (4, 13, -1), (4, 17, 1), (5, 6, -1), (5, 7, -1), (5, 13, -1),
 (6, 20, -1), (7, 9, -1), (7, 19, 1), (8, 9, -1), (8, 10, -1), (8, 12, 1), (8, 16, -1),
 (9, 12, -1), (10, 15, 1), (11, 18, -1), (11, 19, 1), (11, 20, -1), (12, 19, 1),
 (14, 18, -1), (14, 20, -1), (15, 17, 1), (15, 18, -1), (17, 18, -1), (19, 20, -1)]
COS = 0.8460437655035583
X = [tuple(v / 10**15 for v in row) for row in TABLE]
X += [tuple(-v for v in row) for row in X]
N = len(X)
DEGREES = f"{math.degrees(math.acos(COS)):.6f}"
CONTACTS = [(i + offset * N_LINES, j + (offset ^ (sign < 0)) * N_LINES)
            for i, j, sign in SIGNED_CONTACTS for offset in (0, 1)]
def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def unit(a):
    n = math.sqrt(dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)


assert N == 2 * N_LINES
assert all(abs(dot(p, p) - 1) < 1e-13 for p in X)
assert all(0 <= i < j < N_LINES and s in (-1, 1) for i, j, s in SIGNED_CONTACTS)
assert len(set(tuple(sorted(e)) for e in CONTACTS)) == 2 * len(SIGNED_CONTACTS)
touch = {tuple(sorted(e)) for e in CONTACTS}
for i, j in itertools.combinations(range(N), 2):
    product = dot(X[i], X[j])
    assert abs(product - COS) < 1e-13 if (i, j) in touch else product < COS - 1e-13
DEGREE = [sum(i in e for e in CONTACTS) for i in range(N)]

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY, RAD = 228, 212, 168              # the centre and the radius of the sphere in the picture
ELEV = math.radians(19)                 # the elevation of the direction from which one sees the sphere
START = math.radians(84)               # the rotation of the first picture
AXIS = (0.0, 0.0, 1.0)
STEPS = 60                               # stored positions of a full turn: every 6 degrees
DUR = "48s"                              # the time of a full turn
BALL = 5.6                               # the radius of a point in the picture

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN, VIOLET, ORANGE = "#2a78d6", "#149a6b", "#7a5bc9", "#d6842d"
TINT, RIM, ARC = "#8794a8", "#5b6b84", "#33415c"
COLOR = {3: GREEN, 4: BLUE, 5: VIOLET, 0: ORANGE}
GRAD = {GREEN: "g", BLUE: "b", VIOLET: "v", ORANGE: "o"}

AXIS = unit(AXIS)                        # this direction is vertical in the picture
E1 = unit(cross(AXIS, (0.0, 0.0, 1.0) if abs(AXIS[2]) < 0.9 else (1.0, 0.0, 0.0)))
E2 = cross(AXIS, E1)


def place(p, j):
    """The point `p` in picture number `j`: right, up, and towards the viewer."""
    t = START + 2 * math.pi * j / STEPS
    x, y, z = dot(p, E1), dot(p, E2), dot(p, AXIS)
    x, y = math.cos(t) * x - math.sin(t) * y, math.sin(t) * x + math.cos(t) * y
    return y, math.cos(ELEV) * z - math.sin(ELEV) * x, math.cos(ELEV) * x + math.sin(ELEV) * z


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def smooth(x, lo, hi):
    t = min(1.0, max(0.0, (x - lo) / (hi - lo)))
    return t * t * (3 - 2 * t)


def element(tag, static, animated, inner=""):
    """An element whose attributes `animated` run through the given values."""
    attrs, anims = "", inner
    for attr, values in animated:
        attrs += f' {attr}="{values[0]}"'
        if any(v != values[0] for v in values):
            anims += f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{";".join(values)}"/>'
    return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"


def cap(p, static, strong, faint):
    """The cap around `p` with half the least distance as radius: an ellipse in the picture."""
    rho = math.acos(COS) / 2
    pos = [place(p, j) for j in range(STEPS + 1)]
    cx, cy = [num(CX + RAD * math.cos(rho) * q[0]) for q in pos], [num(CY - RAD * math.cos(rho) * q[1]) for q in pos]
    ry = [num(max(0.4, RAD * math.sin(rho) * abs(q[2]))) for q in pos]
    turn, last = [], 0.0                 # the direction of the short axis, without jumps
    for q in pos:
        a = math.degrees(math.atan2(-q[1], q[0])) + 90
        a += 180 * round((last - a) / 180)
        last = a
        turn.append(a)
    rot = [f"{num(a)} {x} {y}" for a, x, y in zip(turn, cx, cy)]
    op = [num(faint + (strong - faint) * smooth(q[2], -0.12, 0.12), 2) for q in pos]
    inner = (f'<animateTransform attributeName="transform" type="rotate" dur="{DUR}" repeatCount="indefinite" '
             f'values="{";".join(rot)}"/>')
    return element("ellipse", f'{static} rx="{num(RAD * math.sin(rho))}" transform="rotate({rot[0]})"',
                   [("cx", cx), ("cy", cy), ("ry", ry), ("opacity", op)], inner)


def arc(p, q, static=""):
    """The arc of a great circle from `p` to `q`, in two halves, each drawn as a parabola."""
    m, out = unit(tuple(a + b for a, b in zip(p, q))), []
    for end in (p, q):
        mid = unit(tuple(a + b for a, b in zip(end, m)))
        ds, ops = [], []
        for j in range(STEPS + 1):
            (a, b, _), (c, d, h), (e, f, _) = place(end, j), place(mid, j), place(m, j)
            u, v = 2 * c - (a + e) / 2, 2 * d - (b + f) / 2
            ds.append("M{} {}Q{} {} {} {}".format(*(num(CX + RAD * t if k % 2 == 0 else CY - RAD * t)
                                                   for k, t in enumerate((a, b, u, v, e, f)))))
            ops.append(num(0.15 + 0.77 * smooth(h, -0.08, 0.08), 2))
        out.append(element("path", static, [("d", ds), ("stroke-opacity", ops)]))
    return "".join(out)


def ball(p, color, near, static=""):
    """A point: its pale copy on the far side of the sphere, or its copy on the near side."""
    pos = [place(p, j) for j in range(STEPS + 1)]
    op = [smooth(q[2], -0.05, 0.05) for q in pos]
    op = [num(v, 2) for v in op] if near else ["1" if v < 0.98 else "0" for v in op]
    if all(v == "0" for v in op):
        return ""
    return element("circle", f' r="{BALL}" fill="url(#{GRAD[color]}{"" if near else "f"})"{static}',
                   [("cx", [num(CX + RAD * q[0]) for q in pos]), ("cy", [num(CY - RAD * q[1]) for q in pos]), ("opacity", op)])


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, "#e7e8ea", haze)}"/>' for o, c in stops)
            + "</radialGradient>")


TX = 506                                 # the left edge of the text


def legend(y, color, text):
    return (f'<circle cx="{TX + 6}" cy="{y - 5}" r="5.5" fill="url(#{GRAD[color]})"/>'
            f'<text x="{TX + 23}" y="{y}">{text}</text>')


def diameter(i):
    """The diameter joining the two unit representatives of one line."""
    frames = [place(X[i], j) for j in range(STEPS + 1)]
    attrs = [(key, [num(centre + sign * RAD * p[k]) for p in frames])
             for key, centre, sign, k in (("x1", CX, 1, 0), ("y1", CY, -1, 1),
                                          ("x2", CX, -1, 0), ("y2", CY, 1, 1))]
    return element("line", "", attrs)

def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    used = sorted({COLOR[d] for d in DEGREE}, key=list(COLOR.values()).index)
    rows = [(COLOR[d], f"{DEGREE[:N_LINES].count(d)} "
             f'{"line" if DEGREE[:N_LINES].count(d) == 1 else "lines"} with {d} contacts')
            for d in sorted(set(DEGREE), reverse=True)]
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        f'<title id="t">{N_LINES} lines through the centre of a sphere</title>',
        f'<desc id="d">{N_LINES} rotating diameters join {N} cap centres in antipodal pairs. '
        f'The {len(CONTACTS)} great-circle arcs join the centres of touching caps. '
        f'The least angle between lines is approximately {DEGREES} degrees.</desc>',
        "<defs>", *(gradient(GRAD[c], c) + gradient(GRAD[c] + "f", c, 0.52) for c in used),
        f'<radialGradient id="glass"><stop offset="0" stop-color="{TINT}" stop-opacity=".02"/>'
        f'<stop offset=".7" stop-color="{TINT}" stop-opacity=".05"/>'
        f'<stop offset=".92" stop-color="{RIM}" stop-opacity=".12"/>'
        f'<stop offset="1" stop-color="{RIM}" stop-opacity=".30"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".19"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".06"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{CY + RAD + 22}" rx="{round(RAD * 0.8)}" ry="13" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
        '<g id="diameters" stroke="#71819c" stroke-width=".85" opacity=".52">',
        *(diameter(i) for i in range(N_LINES)), '</g>',
        f'<circle cx="{CX}" cy="{CY}" r="2" fill="{RIM}"/>',
        "<g>", *(ball(X[i], COLOR[DEGREE[i]], False) for i in range(N)), "</g>",
        '<g fill-opacity=".17" stroke-opacity=".45" stroke-width="1">',
        *(cap(X[i], f' fill="{COLOR[DEGREE[i]]}" stroke="{COLOR[DEGREE[i]]}"', 1, 0.22) for i in range(N)), "</g>",
        f'<g fill="none" stroke="{ARC}" stroke-width="1.7" stroke-linecap="round">',
        *(arc(X[i], X[j]) for i, j in CONTACTS), "</g>",
        "<g>", *(ball(X[i], COLOR[DEGREE[i]], True) for i in range(N)), "</g>",
        # the text
        f'<text x="{TX}" y="90" font-size="13" fill="{MUTED}">Line packings in three dimensions</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
        f'<tspan x="{TX}" y="122">{N_LINES} lines, {N} caps</tspan><tspan x="{TX}" y="150">{len(SIGNED_CONTACTS)} pairs of lines in contact</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        *(legend(192 + 26 * k, c, t) for k, (c, t) in enumerate(rows)),
        "</g>",
        f'<text x="{TX}" y="274" font-size="12" fill="{MUTED}">Arcs join the centres of touching caps.</text>',
        f'<line x1="{TX}" y1="296" x2="{W - 44}" y2="296" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="325" font-size="12" fill="{MUTED}">Least angle between lines</text>',
        f'<text x="{TX}" y="359" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">≈ {DEGREES}°</text>',
        "</svg>",
    ]
    return "\n".join(p for p in parts if p) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "21-lines.svg")
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
