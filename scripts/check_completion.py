"""Concrete tests for the completion arguments in Sections 4 to 6.

Run with python3 scripts/check_completion.py. Only the last comparison uses the
original labels of the deleted points and lines. The paper gives the general
proof of Theorem 5.
"""

from itertools import combinations, product
from random import Random


def plane(q):
    """Normalised homogeneous coordinates for prime q."""
    labels = [(1, x, y) for x, y in product(range(q), repeat=2)]
    labels += [(0, 1, x) for x in range(q)] + [(0, 0, 1)]
    return {(x, y, z): {(a, b, c) for a, b, c in labels if (a*x+b*y+c*z) % q == 0}
            for x, y, z in labels}


def transpose(rows, labels):
    cols = {j: set() for j in labels}
    for i, neighbours in rows.items():
        for j in neighbours:
            cols[j].add(i)
    return cols


def restrict(rows, points, lines):
    return {i: rows[i] & lines for i in points}


def covered(i, rows, cols):
    return set().union(*(cols[j] for j in rows[i]))


def exceptional(q, rows, cols):
    omitted = set()
    for i in rows:
        if len(rows[i]) == q+1:
            omitted.update(rows.keys() - covered(i, rows, cols))
    return omitted


def check_pairs(q, rows, cols, points, lines):
    """Check the two counts in the agreement argument before removing vertices."""
    full = {j for j in cols if len(cols[j]) == q+1}
    full_rows = {i for i in rows if len(rows[i]) == q+1}
    omitted = cols.keys() - lines
    deficit = {j: q+1-len(col & full_rows) for j, col in cols.items()}
    missed = {z: full - covered(z, cols, rows) for z in omitted}
    groups = {}
    pairs = budget = 0
    for i in points:
        if len(rows[i]) != q:
            continue
        group = frozenset({i} | (points - covered(i, rows, cols)))
        assert not group & full_rows
        groups[i] = group
        through = rows[i] & omitted
        weight = sum(deficit[z] for z in through)
        budget += weight
        counts = {j: len(col & group) for j, col in cols.items()}
        assert all(y <= deficit[j] for j, y in counts.items())
        assert all(counts[j] <= 1 + sum(j in missed[z] for z in through) for j in full)
        total = sum(counts[j]*(counts[j]-1) for j in full)
        middle = sum(len(rows[x] & missed[z]) for z in through for x in group)
        assert total <= middle <= len(group)*weight
        # The revised argument sums only over the bad members of the group.
        # Verify the bound for each member, so any subset can be used.
        for x in group:
            meetings = sum(counts[j]-1 for j in rows[x] & full)
            via_removed = sum(len(rows[x] & missed[z]) for z in through)
            assert meetings <= via_removed <= weight
        for j in cols.keys() - full:
            # All choices of the number of selected members on this column.
            y = counts[j]
            assert y <= deficit[j]-1
            for z in range(y+1):
                # At s = deficit[j]-z/2 the quadratic bound is weakest.
                assert 3*z*(y-1) <= (4*deficit[j]-7)*z-z*z
        pairs += total
    assert budget <= sum(deficit[z]**2 for z in omitted)
    return groups, pairs


def check_small_pairs():
    """Test the full-column inequality at q=2 without any density hypothesis."""
    # All possible rows of length four with at most three marks.
    subsets = [set(s) for k in range(4) for s in combinations(range(4), k)]
    total = active = 0
    for matrix in product(subsets, repeat=4):
        if any(len(x & y) > 1 for x, y in combinations(matrix, 2)):
            continue
        rows = dict(enumerate(matrix))
        cols = transpose(rows, range(4))
        if any(len(col) > 3 for col in cols.values()):
            continue
        points = rows.keys() - exceptional(2, rows, cols)
        lines = cols.keys() - exceptional(2, cols, rows)
        _, count = check_pairs(2, rows, cols, points, lines)
        total += 1
        active += count > 0
    assert (total, active) == (17537, 1344)
    print(f'Checked the full-column inequality on {total} arrays, {active} with positive counts.')


def classes(q, rows, cols, points, lines):
    """Recover the new columns from the ordinary nonexceptional rows."""
    groups, _ = check_pairs(q, rows, cols, points, lines)
    intact = {j for j in cols if len(cols[j]) == q+1 and cols[j] <= points}
    assert intact <= lines
    assert all(len(col & points) == q+1 or any(len(rows[x]) == q+1 for x in col & points)
               for col in cols.values())
    defects = {i for i in points if len(rows[i]) < q}
    assert any(not (cols[j] & defects) for j in intact)
    assert all(len(covered(j, cols, rows)) == len(cols) for j in intact)
    for i in points:
        if len(rows[i]) < q+1:
            assert rows[i] & intact
        if i in defects:
            assert any(cols[j] & defects == {i} for j in rows[i] & intact)
    original = set(groups.values())
    assert len(original) == q*q+q+1-len(cols)
    for group in original:
        assert all(groups[i] == group for i in group if i in groups)
        assert all(len(cols[j] & group) == 1 for j in intact)
    for i in points:
        incident = [group for group in original if i in group]
        assert len(incident) == q+1-len(rows[i])
        if incident:
            # Each other retained point missed in the original array occurs once.
            rest = [x for group in incident for x in group if x != i]
            assert len(rest) == len(set(rest))
            assert set(rest) == points - covered(i, rows, cols)

    return original


def check_plane(q, rows, cols):
    assert len(rows) == len(cols) == q*q+q+1
    assert all(len(neighbours) == q+1 for neighbours in cols.values())
    for i in rows:
        assert len(rows[i]) == q+1 and len(covered(i, rows, cols)) == len(rows)


def restore_lines(q, points, retained, short):
    """Complete intersecting lines and identify the discarded rows."""
    n = q*q+q+1
    assert len(points) == n and len(retained) <= n
    extra = n-len(retained)-(q+1)
    if extra > 0:
        # Each of the extra steps consumes at most q+1 ordinary points.
        ordinary = sum(sum(x in line for line in retained) == q for x in points)
        assert ordinary > (extra-1)*(q+1)
    assert all(len(row) == q+1 for row in retained)
    lines = list(retained)
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    while len(lines) < n:
        # Every point with defect one forces the same line in any completion.
        pencils = {x: [] for x in points}
        for line in lines:
            for x in line:
                pencils[x].append(line)
        forced = set()
        for x, pencil in pencils.items():
            if len(pencil) == q:
                new = frozenset({x} | (points - set().union(*pencil)))
                assert len(new) == q+1 and all(len(line & new) == 1 for line in lines)
                forced.add(new)
        assert forced
        assert all(len(a & b) == 1 for a, b in combinations(forced, 2))
        lines.extend(forced)
    assert len(lines) == n
    assigned = []
    for row in short:
        assert len(row) > n-len(retained)
        line, = [line for line in lines[len(retained):] if row <= line]
        assigned.append(line)
    assert len(set(assigned)) == len(assigned)
    return frozenset(lines), assigned


def reconstruct(q, original, lines):
    """Recover only the new columns, then use the intersecting lines argument."""
    dual = transpose(original, lines)
    points = original.keys() - exceptional(q, original, dual)
    good = dual.keys() - exceptional(q, dual, original)
    if q == 2:
        # The three retained rows are the vertices of a triangle.
        assert len(original) == len(lines) == 3
        assert all(len(row) == 2 for row in original.values())
        groups = {frozenset({i}) for i in points} | {frozenset()}
    else:
        groups = classes(q, original, dual, points, good)

    # Use the group itself as an anonymous column label.
    labels = lines | groups
    rows = {x: frozenset(original[x] | {g for g in groups if x in g}) for x in points}
    removed = list(original.keys() - points)
    short = [original[i] for i in removed]
    result, assigned = restore_lines(q, labels, list(rows.values()), short)
    rows.update(zip(removed, assigned))
    for extra in result - set(rows.values()):
        rows[extra] = extra
    check_plane(q, rows, transpose(rows, labels))
    assert all(js <= rows[i] for i, js in original.items())
    return rows, points, good, groups


def switch(q, old, labels):
    """Add a column without exceeding degree q+1, leaving two disjoint full rows."""
    rows = {i: set(js) for i, js in old.items()}
    full = {i for i, js in rows.items() if len(js) == q+1}
    assert len(full) > q
    short = next(i for i in rows if i not in full)
    x = next(j for j in rows[short] if sum(j in rows[i] for i in full) >= 2)
    i, k = [i for i in full if x in rows[i]][:2]
    rows[i].remove(x)
    rows[i].add(None)
    rows[short].add(None)
    assert len(rows[i]) == len(rows[k]) == q+1 and rows[i].isdisjoint(rows[k])
    cols = transpose(rows, labels | {None})
    assert max(map(len, rows.values())) == q+1 and max(map(len, cols.values())) <= q+1
    for i, neighbours in rows.items():
        assert len(covered(i, rows, cols)) == 1 + sum(len(cols[j])-1 for j in neighbours)
    marks = sum(map(len, rows.values()))
    assert marks == sum(map(len, old.values()))+1
    return marks


def split_obstructions(q):
    """Check every b+c+t=q up to transposition, then the triangle example."""
    ambient = plane(q)
    x = next(iter(ambient))
    through = sorted(i for i in ambient if x in ambient[i])
    line = sorted(ambient[through[0]] - {x})
    n = len(ambient)
    for b in range(q+1):
        for c in range(min(b, q-b)+1):
            points = ambient.keys() - set(through[:b])
            labels = ambient.keys() - {x} - set(line[:c])
            total = switch(q, restrict(ambient, points, labels), labels)
            assert total == (q+1)*(n-b-c)-(q-b-c)
    if q >= 6:
        triangle = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
        kept = ambient.keys() - triangle
        total = switch(q, restrict(ambient, kept, kept), kept)
        assert total == (q+1)*(n-5)-(q-6)
    print(f'Order {q}. Checked the bounded-degree examples at all b+c+t=q up to transposition.')


def obstruction(s):
    """Test the cubic obstruction in Section 6 over F_s[X]/(X³−X−1), s = 2 or 3."""
    # X³−X−1 has no root in either prime field. Encode a+bX+cX² as a+s*b+s²*c.
    assert s in (2, 3) and all((a**3-a-1) % s for a in range(s))
    q = s**3
    r = s*s+1
    n = q*q+q+1-r
    coeff = [(a % s, a//s % s, a//(s*s)) for a in range(q)]
    table = {}
    for i, (a, b, c) in enumerate(coeff):
        for j, (d, e, f) in enumerate(coeff):
            u, v = b*f+c*e, c*f
            table[i, j] = ((a*d+u) % s, (a*e+b*d+u+v) % s, (a*f+b*e+c*d+v) % s)

    def incident(x, y):
        terms = (table[i, j] for i, j in zip(x, y))
        return all(sum(t) % s == 0 for t in zip(*terms))

    labels = [(1, x, y) for x, y in product(range(q), repeat=2)]
    labels += [(0, 1, x) for x in range(q)] + [(0, 0, 1)]
    points = {x for x in labels if max(x) < s}
    # Leave s−1 points on z=0, the point (0,0,1) and the s corresponding lines.
    fixed = (0, 0, 1)
    remove = points - {fixed} - {(1, a, 0) for a in range(s-1)}
    omit = points - {fixed} - {(0, 1, 0)} - {(1, s-a, 0) for a in range(1, s-1)}
    assert len(remove) == len(omit) == r
    counts = {x: sum(incident(x, y) for y in omit) for x in remove}
    w = q+3*s-2
    assert sum(counts.values()) == w
    lines = set(labels) - omit
    rows = {x: {y for y in lines if incident(x, y)} for x in set(labels) - remove}
    marks = sum(map(len, rows.values()))
    assert len(rows) == len(lines) == n and marks == (q+1)*(n-r)+w
    assert n*n-q*marks == q*(3-2*s) < 0
    print(f'Order {q}. Verified {marks} marks on a {n} by {n} grid after deleting the cubic block.')

    # Leave one more point and test both ways to add a column.
    x = min(remove, key=counts.get)
    assert counts[x] <= s
    rows[x] = {y for y in lines if incident(x, y)}
    switched = switch(q, rows, lines)
    i = next(x for x in rows if len(rows[x]) == q+1)
    rows[i].add(None)
    cols = transpose(rows, lines | {None})
    baseline = (q+1)*(n+2-r)
    total = sum(map(len, rows.values()))
    assert len(rows) == len(cols) == n+1 and len(rows[i]) == q+2
    assert switched == total == baseline+w-counts[x]-q >= baseline+2*s-2
    for x, neighbours in rows.items():
        assert len(covered(x, rows, cols)) == 1 + sum(len(cols[y])-1 for y in neighbours)
    print(f'Order {q}. Verified a noncompletable {n+1} by {n+1} array with {total} marks.')


def test(q, ambient, deleted_points, deleted_lines, holes=()):
    points = ambient.keys() - deleted_points
    lines = ambient.keys() - deleted_lines
    partial = restrict(ambient, points, lines)
    for i, j in holes:
        partial[i].remove(j)
    recovered, core_points, core_lines, groups = reconstruct(q, partial, lines)

    # Identify anonymous columns by their trace and new rows by their full set of marks.
    dual = transpose(ambient, ambient)
    rename_line = {frozenset(dual[j] & core_points): j for j in deleted_lines}
    assert groups == set(rename_line)
    named = {i: {rename_line.get(j, j) for j in js} for i, js in recovered.items()}
    assert all(named[i] == ambient[i] for i in points)
    assert {frozenset(named[i]) for i in named.keys() - points} == {
        frozenset(ambient[i]) for i in deleted_points}
    if len(deleted_points) == len(deleted_lines) == 4 and not holes:
        block = {j: dual[j] & deleted_points for j in deleted_lines}
        if sum(map(len, block.values())) == 9:
            assert sorted(map(len, block.values())) == [2, 2, 2, 3]
            triple, = [col for col in block.values() if len(col) == 3]
            off, = deleted_points - triple
            assert {frozenset(col) for col in block.values() if col != triple} == {
                frozenset((off, x)) for x in triple}
    return len(points - core_points), len(lines - core_lines)


if __name__ == '__main__':
    check_small_pairs()
    for order in (3, 5, 7, 11, 13):
        split_obstructions(order)
    for s in (2, 3):
        obstruction(s)

    basis = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
    for q in [2, 3, 5, 7, 11, 13]:
        ambient = plane(q)
        assert test(q, ambient, basis | {(1, 1, 0)}, basis | {(1, q-1, 0)}) == (0, 0)
    print('Verified four-deletion completions and near-pencils at orders 2, 3, 5, 7, 11 and 13.')

    rng = Random(41)
    for q in [17, 23, 31]:
        ambient = plane(q)
        for b, c in [(0, 0), (0, 3), (3, 0), (2, 3), (4, 2)]:
            P = set(rng.sample(list(ambient), b))
            L = set(rng.sample(list(ambient), c))
            edges = [(i, j) for i, js in ambient.items() if i not in P
                     for j in sorted(js) if j not in L]
            for count in [0, 1, 3]:
                holes = rng.sample(edges, count)
                if b == c == 0 and count == 3:
                    # The first point and second line share a retained mark.
                    # Both labels are exceptional. The column is retained throughout.
                    holes = [((1, 0, 0), (0, 1, 0)),
                             ((0, 1, 0), (0, 0, 1)),
                             ((0, 0, 1), (1, 0, 0))]
                lost = test(q, ambient, P, L, holes)
                if b == c == 0 and count == 1:
                    assert lost == (1, 1)
                if b == c == 0 and count == 3:
                    assert lost == (3, 3)
        print('Verified 15 partial matrices at order', q)
