"""Finite checks for Theorems 1 to 3 and the nested construction in Section 6.

At order two, enumerate all admissible arrays up to reordering the rows.
At higher prime orders, damage a known plane and check reconstruction.
Only the comparison after reconstruction uses the original plane.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product

from check_completion import plane, restore_lines


def complete(q, rows, points):
    """Rows are sets of labelled points. Return the full family and the restored rows."""
    n = q*q+q+1
    assert len(points) == n
    short = [row for row in rows if len(row) <= q]
    retained = [row for row in rows if len(row) > q]
    assert all(len(row) == q+1 for row in retained)
    assert len(retained) > q*q+1
    return restore_lines(q, points, retained, short)


def small_arrays(m, minimum):
    """All rectangle-free m by 7 arrays at or above the given mark count."""
    candidates = [[frozenset(r) for r in combinations(range(7), i)] for i in range(8)]

    def extend(sizes, rows, start):
        if not sizes:
            yield rows
            return
        for idx in range(start, len(candidates[sizes[0]])):
            row = candidates[sizes[0]][idx]
            if all(len(row & old) <= 1 for old in rows):
                # Equal rows of size zero or one are allowed.
                nxt = idx if len(sizes) > 1 and sizes[1] == sizes[0] else 0
                yield from extend(sizes[1:], rows+[row], nxt)

    for sizes in combinations_with_replacement(range(8), m):
        if sum(sizes) >= minimum and sum(d*(d-1) for d in sizes) <= 7*6:
            yield from extend(sizes[::-1], [], 0)


def order_two():
    points = set(range(7))
    # Include both endpoints, where extremal arrays need not complete.
    expected = {
        1: {(7,): 1},
        2: {},
        3: {},
        4: {(4, 3, 3, 3): 840},
        5: {(4, 3, 3, 3, 2): 5040, (3, 3, 3, 3, 3): 1050},
    }
    for m, counts in expected.items():
        sizes = Counter(tuple(map(len, a)) for a in small_arrays(m, 2*m+5))
        assert sizes == counts
    print('Order 2. Verified the upper bound through five rows and z(4,7)=13, z(5,7)=15.')
    planes = [frozenset(rows) for rows in small_arrays(7, 21)]
    assert len(planes) == 30
    for b, expected in [(0, 660), (1, 210)]:
        count = 0
        for rows in small_arrays(7-b, 2*(7-b)+6):
            # Compare to an independent search among all labelled Fano planes.
            assert sum(map(len, rows)) <= 3*(7-b)
            possible = [p for p in planes if all(any(r <= line for line in p) for r in rows)]
            result, _ = complete(2, rows, points)
            assert possible == [result]
            count += 1
        assert count == expected
        print(f'Order 2, {b} deleted rows. Verified {count} arrays up to row order.')


def damaged_planes(q):
    original = [frozenset(line) for line in plane(q).values()]
    points = set().union(*original)
    bound, count = q-1, 0

    def check(rows, holes):
        nonlocal count
        partial = list(rows)
        for i, x in holes:
            partial[i] = partial[i] - {x}
        result, assigned = complete(q, partial, points)
        assert result == frozenset(original)
        assert assigned == [row for row, current in zip(rows, partial) if row != current]
        count += 1

    for b in range(bound+1):
        if q == 3:
            # Every choice of deleted rows and remaining holes, including the endpoint.
            for rows in combinations(original, len(original)-b):
                cells = [(i, x) for i, line in enumerate(rows) for x in line]
                for t in range(bound-b+1):
                    for holes in combinations(cells, t):
                        check(rows, holes)
        else:
            # At the endpoint, concentrate all holes in one row or spread them out.
            rows, t = original[b:], bound-b
            check(rows, [(0, x) for x in sorted(rows[0])[:t]])
            if t > 1:
                check(rows, [(i, min(rows[i])) for i in range(t)])
    if q == 3:
        assert count == 2094
    print(f'Order {q}. Verified {count} damaged planes.')


def obstruction(q):
    """Test equality at the strict threshold, including the affine endpoint."""
    rows = plane(q)
    j = next(iter(rows))
    through = sorted(i for i in rows if j in rows[i])
    assert len(through) == q+1
    i = next(i for i in rows if j not in rows[i])
    for b in range(q+2):
        m = len(rows)-b
        kept = [rows[x] - {j} for x in rows.keys() - set(through[:b]) - {i}]
        enlarged = rows[i] | {j}
        assert len(enlarged) == q+2 and all(len(enlarged & line) == 1 for line in kept)
        assert len(kept)+1 == m
        assert sum(map(len, kept))+len(enlarged) == q*m+q*q+1
        if m == q*q:
            assert all(len(line) == q+1 for line in kept)
    print(f'Order {q}. Verified the sharp threshold at all {q+2} row counts.')


def nested(v, labels, subplane, incident):
    """Count the points and lines after each complement, using the smallest two planes."""
    q = v**6
    ell = (v-1)//2
    d = v**4-ell
    base, off = (0, 0, 1), (0, 0, 1)
    points = sorted(x for x in subplane if incident(x, base))[:v-ell]
    joins = {y for y in subplane if incident(off, y) and any(incident(x, y) for x in points)}
    assert len(joins) == v-ell
    first = subplane - {*points, off}
    second = subplane - {base} - joins
    assert len(first) == len(second) == v*v+ell
    rows, cols = set(labels) - first, set(labels) - second
    assert len(rows) == len(cols) == d+1
    degrees = [sum(incident(x, y) for y in cols) for x in rows]
    w = sum(degrees)
    assert w == q+v**3+v-ell*(2*v*v-2*v+3) > q+v*v+1
    n = q*q+q-d
    assert n*n < q*((q+1)*(n-d-1)+w)
    e = w-min(degrees)
    assert min(degrees) <= v*v and e > q+1 and (q+2)*d-e < q*q-q
    print(f'Order {q}. Nested block of side {d+1} has {w} marks, leaving {e} incidences after removing one row.')


def subplane_row(s):
    """Replace a subplane's lines by its entire point set, in order q = s²."""
    q = s*s
    # Work in F_s[X]/(X²-aX-b), encoding x+yX by x+s*y.
    a, b = (1, 1) if s == 2 else (0, 2)
    assert all((x*x-a*x-b) % s for x in range(s))
    table = {}
    for i, j in product(range(q), repeat=2):
        x, y, u, v = i % s, i//s, j % s, j//s
        table[i, j] = x*u+b*y*v, x*v+y*u+a*y*v

    def incident(x, y):
        terms = [table[i, j] for i, j in zip(x, y)]
        return all(sum(t) % s == 0 for t in zip(*terms))

    labels = [(1, x, y) for x, y in product(range(q), repeat=2)]
    labels += [(0, 1, x) for x in range(q)] + [(0, 0, 1)]
    long_row = {x for x in labels if max(x) < s}
    assert len(long_row) == q+s+1
    nested(s, labels, long_row, incident)
    rows = [{x for x in labels if incident(x, y)} for y in labels if y not in long_row]
    assert all(len(row) == q+1 and len(row & long_row) == 1 for row in rows)
    assert all(len(i & j) == 1 for i, j in combinations(rows, 2))
    m = len(rows)+1
    marks = sum(map(len, rows))+len(long_row)
    assert m == q*q+1-s and marks == q*m+q*q+1
    restored, _ = restore_lines(q, set(labels), list(map(frozenset, rows)), [])
    added = restored.difference(map(frozenset, rows))
    assert len(added) == len(long_row)
    assert all(len(row & long_row) == s+1 for row in added)
    assert added == {frozenset(x for x in labels if incident(x, y)) for y in long_row}
    print(f'Order {q}. Recovered a subplane of order {s} from {marks} marks on {m} by {len(labels)}.')


if __name__ == '__main__':
    order_two()
    obstruction(2)
    for order in (3, 5, 7, 11, 13, 17):
        damaged_planes(order)
        obstruction(order)
    for suborder in (2, 3, 5):
        subplane_row(suborder)
