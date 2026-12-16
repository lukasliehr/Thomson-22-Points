#!/usr/bin/env python3
"""Build a script-free SVG from the reference coordinates and contact graph.

The view makes a 120 degree turn around (1,1,1). At the end the underlying
point set and all three orbits agree with their starting positions.
"""
from itertools import combinations
from math import cos, sin, sqrt, pi, dist, isclose
from pathlib import Path
import json
import runpy

import xml.etree.ElementTree as ET

if not __debug__:
    raise RuntimeError("Enable assertions for the geometry checks")

HERE = Path(__file__).resolve().parent
LOCAL = HERE.parent / "Certificates" / "local"
MODEL = runpy.run_path(str(LOCAL / "model.py"))
POINTS = MODEL["coords"](0.1997016651766889)
I = range(22)
PAIRS = list(combinations(I, 2))
ORBIT = [max(abs(c) for c in code) for code in MODEL["code"]]
assert [ORBIT.count(k) for k in (1, 2, 4)] == [6, 4, 12]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2] * y[i-1] - x[i-1] * y[i-2] for i in range(3))


def unit(x):
    norm = sqrt(dot(x, x))
    return tuple(a / norm for a in x)


GRAPH = json.loads((LOCAL / "graph.json").read_text())["adjacency"]
EDGES = [(i, j) for i, j in PAIRS if dot(POINTS[i], POINTS[j]) >= 0.475]
assert EDGES == [(i, j) for i, j in PAIRS if GRAPH[i][j]]
assert all(isclose(dot(p, p), 1.) for p in POINTS)
ENERGY = sum(1 / dist(POINTS[i], POINTS[j]) for i, j in PAIRS)
assert abs(ENERGY - 185.28753614930758) < 1e-11


def hull():
    for i, j, k in combinations(I, 3):
        a, b, c = (POINTS[t] for t in (i, j, k))
        n = unit(cross(minus(a, b), minus(a, c)))
        if dot(n, a) < 0:
            n = tuple(-x for x in n)
        if all(dot(n, POINTS[t]) < dot(n, a) - 1e-9 for t in I if t not in (i, j, k)):
            yield (i, j, k), n


FACES = dict(hull())
assert len(FACES) == 40 and len(EDGES) == 60
assert {e for f in FACES for e in combinations(f, 2)} == set(EDGES)
ADJ = {e: [n for f, n in FACES.items() if set(e) <= set(f)] for e in EDGES}
assert all(len(a) == 2 for a in ADJ.values())

# An orthonormal camera frame. All motion is obtained by rotating the 3D points.
UP = unit((1, 1, 1))
RIGHT = unit((1, -1, 0))
FRONT = cross(RIGHT, UP)
TILT = 0.31
SAMPLES = 90
CX, CY, R = 222, 209, 175


def view(p, t):
    a = .16 + t * (2 * pi / 3)
    x, y, z = (dot(p, e) for e in (RIGHT, UP, FRONT))
    x, z = cos(a)*x + sin(a)*z, -sin(a)*x + cos(a)*z
    return (x, cos(TILT)*y - sin(TILT)*z, sin(TILT)*y + cos(TILT)*z)


def smooth(x):
    u = min(1., max(0., .5 + 6*x))
    return u*u*(3 - 2*u)


def values():
    for j in range(SAMPLES+1):
        t = j / SAMPLES
        P = [view(p, t) for p in POINTS]
        yield [(CX + R*x, CY - R*y, z) for x, y, z in P], {v: view(v, t) for v in FACES.values()}


def svg():
    frames = list(values())
    start, end = frames[0][0], frames[-1][0]
    for i, p in enumerate(end):
        assert min(dist(p, start[j]) for j in I if ORBIT[i] == ORBIT[j]) < 1e-9
    parts = ['''<svg xmlns="http://www.w3.org/2000/svg" width="900" height="430" viewBox="0 0 900 430"
 font-family="Inter,system-ui,DejaVu Sans,sans-serif" role="img" aria-labelledby="title description">
<title id="title">The 22-point Thomson minimizer</title>
<desc id="description">A rotating convex hull on the unit sphere. Six axis points, four tetrahedral vertices and a twelve-point orbit form 40 triangular faces.</desc>
<defs>
 <radialGradient id="glass" cx="30%" cy="20%" r="83%">
  <stop stop-color="#fff"/><stop offset=".58" stop-color="#e4f1f8"/><stop offset=".9" stop-color="#ccdfe9"/><stop offset="1" stop-color="#d8eaf3"/>
 </radialGradient>
 <radialGradient id="shade"><stop stop-color="#173a5f" stop-opacity=".16"/><stop offset="1" stop-color="#173a5f" stop-opacity="0"/></radialGradient>''']
    colors = {1:("#79f6dc","#009f8d","#005151"),2:("#ffdd99","#ef8d28","#9b3d09"),
              4:("#9dcaff","#3674df","#163f86")}
    for k, (hi, mid, lo) in colors.items():
        parts.append(f'<radialGradient id="g{k}" cx=".33" cy=".24" r=".78"><stop stop-color="{hi}"/><stop offset=".52" stop-color="{mid}"/><stop offset="1" stop-color="{lo}"/></radialGradient>')
    parts.append(f'''</defs>
<rect x=".5" y=".5" width="899" height="429" rx="14" fill="#f8fbfd" stroke="#d8e4ed"/>
<ellipse cx="{CX}" cy="{CY+R+16}" rx="148" ry="16" fill="url(#shade)"/>
<circle cx="{CX}" cy="{CY}" r="{R}" fill="url(#glass)" stroke="#aac4d7"/>
''')

    def element(kind, attrs, fixed=""):
        initial = ' '.join(f'{k}="{items[0]}"' for k, items in attrs.items())
        parts.append(f'<{kind} {fixed} {initial}>')
        for k, data in attrs.items():
            if len(set(data))>1:
                parts.append(f'<animate attributeName="{k}" values="{";".join(data)}" dur="9s" repeatCount="indefinite"/>')
        parts.append(f'</{kind}>')

    parts.append('<g fill="#5588b0">')
    for f, n in FACES.items():
        pos = [' '.join(f'{P[i][0]:.2f},{P[i][1]:.2f}' for i in f) for P, _ in frames]
        op = [f'{smooth(N[n][2])*(.14+.09*N[n][0]-.06*N[n][1]):.3f}' for _,N in frames]
        element('polygon', {'points':pos,'fill-opacity':op})
    parts.append('</g><g stroke="#274f72" stroke-width="1.55" stroke-linecap="round">')
    for e in EDGES:
        attrs = {xy+str(r+1):[f'{P[i][j]:.2f}' for P,_ in frames]
                 for j,xy in enumerate('xy') for r,i in enumerate(e)}
        attrs['opacity']=[f'{.105+.7*smooth(max(N[n][2] for n in ADJ[e])):.3f}' for _,N in frames]
        element('line',attrs)
    parts.append('</g><g stroke="#fff" stroke-width="1.2">')
    # Draw the translucent back layer first, so that a rear point never hides a front one.
    for sign in (-1,1):
        for i,k in enumerate(ORBIT):
            attrs={f'c{a}':[f'{P[i][j]:.2f}' for P,_ in frames] for j,a in enumerate('xy')}
            attrs['r']=[f'{7.1+2*P[i][2]:.2f}' for P,_ in frames]
            attrs['opacity']=[f'{smooth(sign*P[i][2])*(.23 if sign<0 else 1):.3f}' for P,_ in frames]
            element('circle',attrs,f'fill="url(#g{k})"')
    parts.append('''</g>
<g fill="#182f49">
<text x="458" y="81" font-size="15" font-weight="600" letter-spacing="1.3" fill="#506c82">THOMSON PROBLEM</text>
<text x="457" y="124" font-size="29" font-weight="650" letter-spacing="-.6">22 points on the sphere</text>
<text x="458" y="153" font-size="17" fill="#425e74">60 edges and 40 triangular faces</text>''')
    for y,k,label in ((198,1,"6 coordinate axis points"),(231,2,"4 vertices of a tetrahedron"),(264,4,"12 normalized signed permutations")):
        parts.append(f'<circle cx="466" cy="{y-5}" r="6.8" fill="url(#g{k})"/><text x="487" y="{y}" font-size="17">{label}</text>')
    parts.append(f'''<path d="M458 291H840" stroke="#ccdde8"/>
<text x="458" y="324" font-size="15" fill="#506c82">Minimum Coulomb energy</text>
<text x="456" y="363" font-size="30" font-weight="600" letter-spacing="-.5">{ENERGY:.10f}…</text>
</g></svg>''')
    text='\n'.join(parts)+'\n'
    ET.fromstring(text)
    return text


if __name__ == "__main__":
    path = HERE / "thomson-22-minimizer.svg"
    path.write_text(svg(), encoding="utf-8")
    print(f"{path.name}  {len(POINTS)} vertices, {len(EDGES)} edges, {len(FACES)} faces")
