"""Draw the two arrays in Theorem 2 directly from PG(2,4)."""

from itertools import combinations, product
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parents[1] / "paper" / "figures"


def mul(x, y):
    """Represent a + b w by a + 2b, where w² = w + 1 over F₂."""
    a, b = x % 2, x // 2
    c, d = y % 2, y // 2
    return (a*c+b*d) % 2 + 2*((a*d+b*c+b*d) % 2)


def incident(x, y):
    a, b, c = [mul(i, j) for i, j in zip(x, y)]
    return (a ^ b ^ c) == 0


def arrays():
    labels = [(1, i, j) for i, j in product(range(4), repeat=2)]
    labels += [(0, 1, i) for i in range(4)] + [(0, 0, 1)]
    sub = [x for x in labels if max(x) < 2]
    # Group the remaining labels in pairs by their unique incident subplane label.
    other = sorted((x for x in labels if x not in sub),
                   key=lambda x: next(i for i, y in enumerate(sub) if incident(x, y)))
    labels = sub + other
    old = [{j for j, y in enumerate(labels) if incident(x, y)} for x in labels]
    new = [set(range(7)), *old[7:]]
    assert len(sub) == 7 and all(len(row) == 5 for row in old)
    assert sum(map(len, old)) == 105 and sum(map(len, new)) == 77
    assert sum(len(row & new[0]) for row in old[:7]) == 21
    for table in (old, new):
        assert all(len(a & b) == 1 for a, b in combinations(table, 2))
    return old, new


def draw():
    for rows, left, top, changed in zip(arrays(), (4, 254), (32, 86), (7, 1)):
        for i, row in enumerate(rows):
            for j in sorted(row):
                x, y = left + 9*j + 4.5, top + 9*i + 4.5
                if i < changed:
                    yield rf"\fill[restore] ({x-1.95},{y-1.95}) rectangle ++(3.9,3.9);"
                else:
                    yield rf"\fill[ink] ({x},{y}) circle[radius=1.85pt];"


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for path in HERE.glob("*.tex"):
            copyfile(path, tmp / path.name)
        (tmp / "subplane-data.tex").write_text("\n".join(draw()) + "\n")
        proc = run(["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "subplane.tex"],
                   cwd=tmp, capture_output=True, text=True)
        if proc.returncode or "Overfull" in proc.stdout or "LaTeX Warning" in proc.stdout:
            raise RuntimeError(proc.stdout[-2200:])
        copyfile(tmp / "subplane.pdf", HERE / "subplane.pdf")
        print("Verified both arrays and rebuilt subplane.pdf.")
