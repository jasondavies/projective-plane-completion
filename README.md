# Completing rectangle-free arrays to projective planes

[Jason Davies](mailto:jason@jasondavies.com)

[Hexagon 2612.04037](https://hexagonmath.org/2612.04037) · **[Read the paper (PDF)](paper/projective-plane-completion.pdf)** · [LaTeX source](paper/projective-plane-completion.tex) · [Proof guide](PROOFS.md) · [Lean verification](#lean-verification) · [Theorem index](#theorem-index)

How many marks force a rectangle-free array to come from a projective
plane? A completion preserves every mark and may fill blank cells, even
on the original rows and columns.

Let $z(m,n)$ be the maximum number of marks in an $m\times n$ array
in which no two rows share two marked columns. For integers $q\ge2$,
put $N=q^2+q+1$ and $T_m=qm+q^2+1$. For $1\le m\le N$ we prove

$$z(m,N)\le\max\{(q+1)m,T_m\}.$$

[Damásdi, Héger and Szőnyi asked](https://real.mtak.hu/13977/1/DHSzFIN.pdf#page=15)
whether this bound holds for large $q$ at $m=q^2+1$, where the two counts agree.
[Shmalo](https://doi.org/10.5281/zenodo.24645933) proved $z(50,57)=400$
at $q=7$. [Ahluwalia](https://doi.org/10.5281/zenodo.25212093) settled
the question for $q\ge5$ and obtained the bound for $q^2+1\le m\le N$.
Our proof covers all $1\le m\le N$ and $q\ge2$.

**More than $T_m$ marks force a unique completion** to a projective plane
of order $q$, up to relabelling the added points and lines. At exactly
$T_m$ marks a single row can be too long to complete.

## Why completion needs more than $T_m$ marks

In the projective plane over the field of order four, each of the 21 lines
contains five points.
Replace the seven lines of a subplane of order two by one row containing
its seven points. Each retained line meets this row once, so the array
is rectangle-free. It has 15 rows and $14\cdot5+7=77=T_{15}$ marks.
This attains the bound, yet no line of the plane can hold all seven points.

[See the two arrays side by side](paper/figures/subplane.pdf).

Above the threshold, think of columns as points and rows as lines.
Set aside the rows with at most $q$ marks.
The remaining rows each contain $q+1$ points and meet pairwise once.
If a point lies on just $q$ lines, exactly $q$ other points remain unjoined
to it. Together they form the only possible missing line through that point.
Repeating this step recovers the plane.
The original marks then determine where each short row belongs.

## Results and scope

* **All columns retained.** When a plane of order $q$ exists, the bound
  is sharp for every $q^2\le m\le N$. For $2\le m<q^2$, put $s=q^2+1-m$.
  Equality holds exactly when $q=s^2$ and some plane of order $q$ contains
  a subplane of order $s$.
* **Rows and columns missing.** Suppose there are $N-b$ rows and $N-c$
  columns with at least $(q+1)(N-b-c)-t$ marks. For nonnegative integers
  $b,c,t$, Theorem 5 proves unique completion if $9(\max\{b,c\}^2+t)\le q$.
* **Extremisers.** Suppose a plane of order $q$ exists and $b,c\le\sqrt q/3$.
  Let $I_q(b,c)$ be the maximum number of incidences between $b$ points
  and $c$ lines in any such plane. Corollary 6 gives
  $z(N-b,N-c)=(q+1)(N-b-c)+I_q(b,c)$. Every extremiser comes from a
  deletion attaining this maximum.
* **Limits.** Section 6 gives counterexamples to completion even with
  all degrees at most $q+1$. Their construction leaves open the question
  of whether extremisers at those sizes always complete.

Lean proves the bounds, equality criteria, uniqueness statements and
counterexamples. The [proof guide](PROOFS.md) explains the arguments and
how a character sum rules out planes of order $q\equiv6\pmod{36}$.

## Lean verification

With [Elan](https://github.com/leanprover/elan) installed, run the following
from the repository root. The [toolchain](lean-toolchain) and
[manifest](lake-manifest.json) pin Lean and Mathlib to 4.37.0.

```sh
make cache
lake build Solution
make audit kernel
```

The last command builds all targets, checks the [axiom audit](validation/Axioms.lean)
and replays the proof library through the Lean kernel. The
[recorded audit](validation/axioms.txt) lists only `propext`, `Classical.choice`
and `Quot.sound` for each of 58 declarations. Explicit hypotheses remain
part of each statement. The proofs require no Python or computer algebra.

### Palomar comparison

[Challenge.lean](Challenge.lean) independently states 27 results using
deliberate `sorry` placeholders, which produce warnings during a full build.
[Solution.lean](Solution.lean) imports only the proof library.
[comparator.json](comparator.json) selects the statements and
[formalization.yaml](formalization.yaml) maps them to the paper.

After `make cache`, run the comparison with Lean, NanoDa and con-ron
on Linux with Bubblewrap and Python 3.

```sh
./scripts/palomar/verify-comparator.sh
```

<details>
<summary>Local comparison and optional preflight</summary>

The [local scripts](scripts/palomar/) are adapted from the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).
The comparator script adds the two bundled external kernels to a temporary
copy of the configuration. If `.lake/packages` is a symlink, it also copies
the packages into a temporary project visible inside the sandbox. Set
`TMPDIR` to a directory with space for the copy if necessary.

The [preflight workflow](.github/workflows/palomar-preflight.yml) runs
only when started manually. Neither the local check nor the preflight
submits the project. See [Palomar’s guide](https://palomar-registry.org/how-to-submit).

</details>

## Theorem index

All declarations are in `PlaneCompletion`. See the [proof guide](PROOFS.md)
for notation and intermediate lemmas.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1, the bound in [Question 3.13](https://real.mtak.hu/13977/1/DHSzFIN.pdf#page=15) | [OneSide.manyRows, OneSide.smallBound, OneSide.boundaryBound](PlaneCompletion/RowExcess.lean) |
| Theorem 1, all row counts and the affine endpoint | [Recovery.oneSidedUpper, Recovery.oneSidedExact, Recovery.affineExact](PlaneCompletion/OneSidedExact.lean) |
| Section 2, restoring lines | [OneSide.Core.intersectingCompletion, OneSide.Core.restoreMany](PlaneCompletion/ForcedLines.lean) |
| Theorem 2, one long row and its length | [OneSide.Boundary.Family.concentration](PlaneCompletion/SharpPencils.lean), [OneSide.Boundary.Single.square](PlaneCompletion/SingleLine.lean) |
| Theorem 2, recovering the subplane | [OneSide.Boundary.Single.recover](PlaneCompletion/Baer.lean), [Recovery.affineShape, Recovery.affineEquality, Recovery.belowAffine](PlaneCompletion/AffineShape.lean) |
| Theorem 2, converse and exact values | [Recovery.subplaneRow, Recovery.belowAffineIff, Recovery.squareOrder, Recovery.beforeAffine, Recovery.exact15by21](PlaneCompletion/SubplaneRow.lean) |
| Theorem 3, completion of the full rows | [OneSide.Core.complete](PlaneCompletion/UniformLines.lean), [oneSidedCompletion](PlaneCompletion/OneSided.lean) |
| Theorem 3, sharp threshold, uniqueness and the gap without a plane | [Recovery.oneSidedThreshold, Recovery.sharpThreshold, Recovery.oneSidedGap](PlaneCompletion/OneSidedExact.lean), [noPlaneGap](PlaneCompletion/OneSided.lean) |
| Example after Theorem 3, q ≡ 6 (mod 36) | [noPlaneSixMod36, sixMod36Gap](PlaneCompletion/Ternary.lean) |
| Lemma 4, completion criterion | [Recovery.criterion](PlaneCompletion/Recognition.lean) |
| Theorem 5, unique completion with holes | [Recovery.stability](PlaneCompletion/Stability.lean) |
| Corollary 6, bounds, equality and the gap without a plane | [Recovery.deletionUpper, Recovery.deletionIff, Recovery.exactFormula, Recovery.deletionExact, Recovery.rectangularGap](PlaneCompletion/Rectangles.lean) |
| Eight and eleven deletions | [Recovery.sharpEight, Recovery.sharpEleven, Recovery.powersEight, Recovery.powersEleven](PlaneCompletion/TernaryBlocks.lean) |
| Section 6, limits of completion | [Recovery.Block.obstruction, Recovery.oneSideObstruction, Recovery.cubicObstruction](PlaneCompletion/Obstruction.lean) |
| Section 6, all degrees at most q+1 | [Recovery.switchObstruction](PlaneCompletion/Switch.lean), [Recovery.Block.switched, Recovery.splitObstruction, Recovery.triangleObstruction, Recovery.switchedCubic](PlaneCompletion/SwitchBlocks.lean) |
| Section 6, nested subplanes | [tower](PlaneCompletion/Subfield.lean), [Recovery.nestedBlock, Recovery.nestedSwitch](PlaneCompletion/Nested.lean) |

## Computational checks

`make examples` runs the [reconstruction](scripts/check_completion.py) and
[one-sided checks](scripts/check_one_sided.py) with Python 3.10 or later.
`make algebra` checks [identities and constants](scripts/check_algebra.py)
using SymPy. Both compare fresh output in `build/` with [recorded results](validation/).
The [proof guide](PROOFS.md#computational-checks) describes the cases covered.

To run both alongside the Lean and metadata checks, use Bash, Make and
Ruby after `make cache`.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r scripts/requirements.txt
PYTHON=.venv/bin/python ./scripts/check.sh
```

## Building the paper

`make paper` runs pdfLaTeX twice and checks the log for warnings.
The output goes to `build/projective-plane-completion.pdf`.
The [paper build job](.github/workflows/ci.yml) lists the TeX Live packages
for Ubuntu. To regenerate the vector figures from incidence data, run
`make figures` with Python and TikZ installed before `make paper`.

After `make cache` and the Python setup above, `make verify PYTHON=.venv/bin/python`
builds the paper with the supplied figures and runs `scripts/check.sh`.
The sandboxed comparison is a separate command.

## Acknowledgements and licence

Jason Davies directed the investigation. OpenAI’s Codex
contributed to the mathematics, Lean proofs, computational checks and
preparation of the paper.

This repository is licensed under the [Apache License 2.0](LICENSE).
