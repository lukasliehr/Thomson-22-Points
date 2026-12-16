# The 22-point minimizer

![Three tetrahedral orbits inscribed in the sphere](thomson-22-minimizer.svg)

The green points lie on the coordinate axes. The orange points form a regular tetrahedron. The blue points are the twelve signed permutations in the third orbit. Lines are the straight edges of the convex hull.

Run `python3 -B Visualization/make_svg.py` from the repository root. The generator uses only the Python standard library. It evaluates the reference coordinates at a decimal approximation to the parameter, checks the contact adjacency against the [reference graph](../Certificates/local/graph.json), enumerates supporting faces, and checks that the last frame permutes each orbit onto the initial one.

The animation repeats after a turn of 120 degrees about a tetrahedral vertex. The initial frame is also a static illustration for renderers without SVG animation. The illustration plays no role in the energy comparisons.
