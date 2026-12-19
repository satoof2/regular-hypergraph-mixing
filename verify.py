"""Small exact checks for Sections 2 and 4. Python 3.9+, standard library."""
from collections import Counter
from itertools import combinations, product


def moves(state):
    """Off-diagonal proposal multiplicities, before division by A."""
    out = Counter()
    for e, f in combinations(state, 2):
        for i, j in product(e - f, f - e):
            a, b = (e - {i}) | {j}, (f - {j}) | {i}
            if a != b and a not in state and b not in state:
                out[(state - {e, f}) | {a, b}] += 1
    return out


def check(n, r, degrees):
    vertices = range(n)
    edges = frozenset(map(frozenset, combinations(vertices, r)))
    m, remainder = divmod(sum(degrees), r)
    assert not remainder
    states = [frozenset(row) for row in combinations(edges, m)
              if tuple(sum(i in e for e in row) for i in vertices) == degrees]
    assert len(states) > 1
    graph = {x: moves(x) for x in states}
    seen, stack = {states[0]}, [states[0]]
    while stack:
        for y in graph[stack.pop()]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    assert len(seen) == len(states)
    regular = len(set(degrees)) == 1
    subsets = [frozenset(s) for size in range(1, r + 1)
               for s in combinations(vertices, size)]
    counts = {x: {s: sum(s <= e for e in x) for s in subsets} for x in states}
    for x, row in graph.items():
        assert 2 * sum(row.values()) <= r*r*m*(m-1)
        assert all(graph[y][x] == c for y, c in row.items())
        assert moves(edges-x) == Counter({edges-y: c for y, c in row.items()})
        if not regular:
            continue
        links = [{e - {i} for e in x if i in e} for i in vertices]
        h = {(i, j): sum(j not in s for s in links[i] - links[j])
             for i in vertices for j in vertices}
        for s in subsets:
            lhs = sum(c * (counts[x][s] - counts[y][s]) for y, c in row.items())
            rhs = sum(h[i, j] * (counts[x][s] - counts[x][(s-{i}) | {j}])
                      for i in s for j in vertices if j not in s)
            assert lhs == rhs
    print(f"n={n} r={r} degrees={degrees} states={len(states)} OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    for args in [(5, 2, (2,)*5), (6, 3, (1,)*6), (6, 3, (2,)*6),
                 (6, 3, (2,)*3 + (1,)*3), (6, 4, (2,)*6)]:
        check(*args)
