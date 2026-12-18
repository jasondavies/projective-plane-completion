# Lean guide

The [paper](paper.pdf) and [LaTeX source](paper.tex) use the same theorem
numbering as the index below. The [library entry point](PlaneCompletion.lean)
imports every proof. Declarations belong to the `PlaneCompletion` namespace.
The project pins Lean 4.37.0 and mathlib v4.37.0. Its only direct external
package dependency is mathlib.

## Building and checking

With Elan installed, run the following commands from the repository root.

```sh
lean --version
lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' PlaneCompletion/*.lean | sort -u)
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v PlaneCompletion
```

The second command fetches the relevant mathlib cache. The last command
replays all local modules through the Lean kernel. After fetching the cache,
`make audit kernel` builds the library and runs both checks.

[Audit.lean](Audit.lean) asks Lean for the transitive axiom dependencies of
58 declarations. The audit expects exactly `propext`, `Classical.choice`
and `Quot.sound` for each. A hypothesis in a theorem statement remains a
hypothesis even when the axiom audit passes. No Python script or computer
algebra system is needed to check the formal proofs.

## Statements

`Free M` specifies a zero–one matrix in which two distinct rows share
at most one marked column. `Recovery.RectUpper m n z` bounds the size
on any two finite label sets of cardinalities m and n. `Recovery.RectExact`
adds an attaining example. `Plane q M A B` describes an incidence plane
on two finite label sets. `HasPlane q` quantifies over all such planes.

* `planeSize q = q² + q + 1`
* `Recovery.baseline q b c = (q+1)(q² + q + 1 − b − c)`

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1, the bound in [Question 3.13](https://real.mtak.hu/13977/1/DHSzFIN.pdf#page=15) | [OneSide.manyRows, OneSide.smallBound, OneSide.boundaryBound](PlaneCompletion/RowExcess.lean) |
| Theorem 1, all row counts and the affine endpoint | [Recovery.oneSidedUpper, Recovery.oneSidedExact, Recovery.affineExact](PlaneCompletion/OneSidedExact.lean) |
| Theorem 2, one long row and its length | [OneSide.Boundary.Family.concentration](PlaneCompletion/SharpPencils.lean), [OneSide.Boundary.Single.square](PlaneCompletion/SingleLine.lean) |
| Theorem 2, recovering the subplane | [OneSide.Boundary.Single.recover](PlaneCompletion/Baer.lean), [Recovery.affineShape, Recovery.affineEquality, Recovery.belowAffine](PlaneCompletion/AffineShape.lean) |
| Theorem 2, converse and exact values | [Recovery.subplaneRow, Recovery.belowAffineIff, Recovery.squareOrder, Recovery.beforeAffine, Recovery.exact15by21](PlaneCompletion/SubplaneRow.lean) |
| Theorem 3, completion of the full rows | [OneSide.Core.complete](PlaneCompletion/UniformLines.lean), [oneSidedCompletion](PlaneCompletion/OneSided.lean) |
| Theorem 3, sharp threshold, uniqueness and the gap without a plane | [Recovery.oneSidedThreshold, Recovery.sharpThreshold, Recovery.oneSidedGap](PlaneCompletion/OneSidedExact.lean), [noPlaneGap](PlaneCompletion/OneSided.lean) |
| Example after Theorem 3, q ≡ 6 (mod 36) | [noPlaneSixMod36, sixMod36Gap](PlaneCompletion/Ternary.lean) |
| Lemma 4, completion criterion | [OneSide.Core.intersectingCompletion](PlaneCompletion/ForcedLines.lean), [Recovery.criterion](PlaneCompletion/Recognition.lean) |
| Theorem 5, unique completion with holes | [Recovery.stability](PlaneCompletion/Stability.lean) |
| Corollary 6, bounds, equality and the gap without a plane | [Recovery.deletionUpper, Recovery.deletionIff, Recovery.exactFormula, Recovery.deletionExact, Recovery.rectangularGap](PlaneCompletion/Rectangles.lean) |
| Eight and eleven deletions | [Recovery.sharpEight, Recovery.sharpEleven, Recovery.powersEight, Recovery.powersEleven](PlaneCompletion/TernaryBlocks.lean) |
| Section 6, limits of completion | [Recovery.Block.obstruction, Recovery.oneSideObstruction, Recovery.cubicObstruction](PlaneCompletion/Obstruction.lean) |
| Section 6, all degrees at most q+1 | [Recovery.switchObstruction](PlaneCompletion/Switch.lean), [Recovery.Block.switched, Recovery.splitObstruction, Recovery.triangleObstruction, Recovery.switchedCubic](PlaneCompletion/SwitchBlocks.lean) |
| Section 6, nested subplanes | [tower](PlaneCompletion/Subfield.lean), [Recovery.nestedBlock, Recovery.nestedSwitch](PlaneCompletion/Nested.lean) |

## Bounds and completion with all columns retained

For q ≥ 2, put N = q²+q+1. Theorem 1 gives z(m,N) ≤ qm+max{m,q²+1}
for 1 ≤ m ≤ N. If a plane of order q exists, the bound is attained for
every m from q² to N. For 2 ≤ m < q², Theorem 2 characterises equality
by a subplane of order s = q²+1−m in a plane of order q = s².
Theorem 3 gives unique completion if the number
of marks is strictly greater than qm+q²+1. For m = N−b this is equivalent
to at least (q+1)m−t marks for some integer t ≥ 0 with b+t < q.

* [Unjoined.lean](PlaneCompletion/Unjoined.lean) chooses a point minimising
  the ratio of its shortage of lines to their total excess length.
  Counting incidences on the points unjoined to it rules out a family
  with excessive total length. [RowExcess.lean](PlaneCompletion/RowExcess.lean)
  applies this to prove that more than q²+1 rows have at least q+1 marks.
  [ShortRows.lean](PlaneCompletion/ShortRows.lean) shows that each of those
  rows has length q+1 and bounds the defects of the other rows.
* At equality with 2 ≤ m ≤ q², [SharpPencils.lean](PlaneCompletion/SharpPencils.lean)
  puts all the excess length on one line. [SingleLine.lean](PlaneCompletion/SingleLine.lean)
  and [AffineShape.lean](PlaneCompletion/AffineShape.lean) rule out short
  rows and force q = s² if s ≥ 2. [Baer.lean](PlaneCompletion/Baer.lean)
  recovers the lines of a subplane on the points of the long row.
  [SubplaneRow.lean](PlaneCompletion/SubplaneRow.lean) proves the converse
  and the exact values for prime powers s and for one row below q².
* [Pencils.lean](PlaneCompletion/Pencils.lean) and
  [PencilDefects.lean](PlaneCompletion/PencilDefects.lean) count disjoint
  pairs of lines and the defects of points outside each pencil.
  [OrdinaryPoints.lean](PlaneCompletion/OrdinaryPoints.lean) proves that two
  unjoined points of defect one force the same new line.
* [DisjointLines.lean](PlaneCompletion/DisjointLines.lean) sets aside lines
  consisting entirely of points of defect at least two. The others meet
  pairwise and extend to a plane by [ForcedLines.lean](PlaneCompletion/ForcedLines.lean).
  [Secants.lean](PlaneCompletion/Secants.lean) counts ordered pairs of added
  lines. [UniformLines.lean](PlaneCompletion/UniformLines.lean) deduces that
  there were no disjoint pairs to begin with.
* [JoiningLines.lean](PlaneCompletion/JoiningLines.lean) proves the needed
  de Bruijn–Erdős inequality over the rationals. [OneSided.lean](PlaneCompletion/OneSided.lean)
  restores the short rows. Its `oneSidedCompletion` keeps the point set
  fixed. The declaration `Recovery.allColumns` in [Stability.lean](PlaneCompletion/Stability.lean)
  also permits arbitrary changes of labels in a competing plane.
* [OneSidedExact.lean](PlaneCompletion/OneSidedExact.lean) combines these
  arguments with the construction in [Obstruction.lean](PlaneCompletion/Obstruction.lean).
  When a plane exists, the construction attains the threshold without
  admitting a completion for every q² ≤ m ≤ N. If no plane exists,
  z(m,N) ≤ qm+q²+1 for every m ≤ N, so z(N) ≤ (q+1)N−q.

[Ternary.lean](PlaneCompletion/Ternary.lean) proves the specific nonexistence
example q ≡ 6 (mod 36) independently of the general Bruck–Ryser theorem.
The incidence matrix M satisfies MMᵀ = qI+J. Lifting vectors to the
integers and reducing this identity modulo 9 shows that every ternary
vector x in the kernel of Mᵀ satisfies ∑ xᵢ² = 0 in 𝔽₃. We evaluate
the sum of χ(∑ xᵢ² + xᵀMy) over x and y in both orders, using
χ(a) = 3ᵃ in 𝔽₁₃. The two evaluations would make the kernel size
congruent to −1 modulo 13, impossible for a power of 3.

## Recognising a deleted plane

In the namespace `PlaneCompletion.Recovery`, [IntoPlane](PlaneCompletion/Align.lean)
allows any two injections into a plane of order q that preserve the original
marks. A completion can add marks to old cells. `UniqueCompletion` asserts
existence and a unique pair of bijections identifying any other completion
with the given one, fixing the old labels on both sides.

* [TestColumns.lean](PlaneCompletion/TestColumns.lean) identifies the missing
  columns and proves the Gram identity on the retained rows.
  [Augment.lean](PlaneCompletion/Augment.lean) appends them, leaving the other
  rows blank on these columns. [Align.lean](PlaneCompletion/Align.lean)
  proves the column identifications are forced in every completion.
  [Recognition.lean](PlaneCompletion/Recognition.lean) then completes the rows.
* For Theorem 5, [Moments.lean](PlaneCompletion/Moments.lean) and
  [FullRows.lean](PlaneCompletion/FullRows.lean) bound the degrees and variances.
  [Exceptional.lean](PlaneCompletion/Exceptional.lean) and
  [Intact.lean](PlaneCompletion/Intact.lean) bound the exceptional sets and
  produce test columns. [Separation.lean](PlaneCompletion/Separation.lean)
  bounds the differences of distinct proposed lines.
  [Disagreement.lean](PlaneCompletion/Disagreement.lean) selects exactly
  ⌊d−u⌋+1 ordinary rows in a hypothetical disagreement.
  [Meetings.lean](PlaneCompletion/Meetings.lean) and
  [MeetingCosts.lean](PlaneCompletion/MeetingCosts.lean) count their meetings.
  [Stability.lean](PlaneCompletion/Stability.lean) proves the contradiction
  and unique completion under 9(max{b,c}²+t) ≤ q.
* In [PlaneBlocks.lean](PlaneCompletion/PlaneBlocks.lean), `Best q b c e` means
  that e is the maximum incidence count of a b by c block over all planes
  of order q. [Rectangles.lean](PlaneCompletion/Rectangles.lean) proves the
  formula with that maximum, including the structure of every extremiser.
  `deletionIff` characterises equality at any given upper bound on z(b,c).
  [TernaryBlocks.lean](PlaneCompletion/TernaryBlocks.lean) proves the bounds
  z(8) ≤ 24 and z(11) ≤ 39 directly and uses embedded subplanes to attain
  the larger exact values for powers of three.

## Examples and sharpness

* [Obstruction.lean](PlaneCompletion/Obstruction.lean) appends a singleton
  column to a deleted plane. It gives counterexamples for every split
  b+t = q when c = 0 and a plane exists, and for b = c = s² when q = s³.
  [Switch.lean](PlaneCompletion/Switch.lean) instead makes two full rows
  disjoint while keeping all degrees at most q+1. For plane orders q ≥ 3,
  [SwitchBlocks.lean](PlaneCompletion/SwitchBlocks.lean) covers every split
  b+c+t = q. For q ≥ 6 it gives an example with b+c+t = q−1 using a triangle.
  At q = s³ for a prime power s the switched square has at least 2s−2 marks
  above the deletion baseline. The square construction makes no claim of
  extremality. Historical attributions and cited numerical tables are
  outside the formalisation.

Run `python3 check_completion.py` to exercise the reconstruction in Sections 4
and 5 on 51 examples over prime fields. The script recovers the missing columns,
completes the intersecting rows, then identifies the exceptional rows. It checks the plane
axioms and compares the result with the original plane. It tests the full-column
pair estimate at q = 2 on all 17,537 rectangle-free 4 by 4 arrays of maximum
degree at most three. It also checks the cubic completion obstructions at
orders 8 and 27, the splits of q at orders 3, 5, 7, 11 and 13, and the
triangle at orders 7, 11 and 13. Theorem 5 proves unique completion when
9(max{b,c}² + t) ≤ q.
The SymPy script `check_algebra.py` checks the degree identities and
the numerical margins in that proof using exact rational arithmetic.

Run `python3 check_one_sided.py` to check Theorems 1 to 3. At order two
it checks the upper bounds at all seven row counts, including z(4,7) = 13
and z(5,7) = 15. It enumerates all 870 arrays above the strict threshold
up to row order and checks uniqueness against all 30 planes on seven
labelled points. At order three it tries all 2,094 allowed deletions of
rows and marks from a fixed plane. It tests the endpoint at orders 5, 7,
11, 13 and 17 and the sharpness examples at all seven orders. It also
replaces the lines of a subplane by a single row and recovers the deleted
lines at orders 4, 9 and 25. The first example has 77 marks in a 15 by 21 grid.
In those three planes it counts the nested incidence blocks directly
and checks both inequalities for ambient orders 64, 729 and 15,625.
