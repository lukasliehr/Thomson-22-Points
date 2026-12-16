"""List exceptional degree-four vertex patterns in a residual set of meshes."""
from collections import Counter
from itertools import combinations
import mesh


def patterns(ids):
    high_count = []
    different_distance = {}
    dist = Counter()
    for i in ids:
        A = mesh.graph(i)
        D = list(map(sum, A))
        if max(D) > 6:
            continue
        wheel = [v for v in mesh.V if D[v] == 4]
        if len(wheel) > 2:
            high_count.append(i)
        adj = [{u for u in mesh.V if A[u][v]} for v in mesh.V]
        for x, y in combinations(wheel, 2):
            ball = {x}
            for d in range(1, 22):
                ball = ball.union(*(adj[v] for v in ball))
                if y in ball:
                    break
            else:
                raise ValueError(f'No path in mesh {i}')
            dist[d] += 1
            if d != 3:
                different_distance.setdefault(i, []).append(d)
    return high_count, different_distance, dist


def compare(ids, left):
    high, other, counts = patterns(ids)
    assert high == [15639]
    assert other == {7148:[4], 10418:[4], 15576:[2], 15602:[4]}
    print('Maximum degree at most six, input pair distances', dict(sorted(counts.items())))
    high, other, counts = patterns(left)
    print('Maximum degree at most six, residual pair distances', dict(sorted(counts.items())))
    print('More than two degree-four vertices', high)
    print('Distance other than three', other)
