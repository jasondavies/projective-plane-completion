# Guide to the Lean proofs

Follow the [paper](paper/projective-plane-completion.pdf) section by section,
or use the [theorem index](README.md#theorem-index) to jump to a declaration.
[Solution.lean](Solution.lean) imports the entire library via
[PlaneCompletion.lean](PlaneCompletion.lean).

## Notation

Declarations below belong to the `PlaneCompletion` namespace.

`Free M` specifies a zero–one matrix in which two distinct rows share
at most one marked column. `Recovery.RectUpper m n z` bounds the size
on any two finite label sets of cardinalities m and n. `Recovery.RectExact`
adds an attaining example. `Plane q M A B` describes an incidence plane
on two finite label sets. `HasPlane q` asserts that a plane of order q exists.

* `planeSize q = q² + q + 1`
* `Recovery.baseline q b c = (q+1)(q² + q + 1 − b − c)`

[Basic.lean](PlaneCompletion/Basic.lean) defines the row degree `deg`,
the total number of marks `mass` and the restriction to a subarray.
A row is short if it has at most q marks and heavy otherwise.
A heavy row is full at q+1 marks and long above q+1.

## Section 1. Bounding the number of marks

Write N = q²+q+1 and Tₘ = qm+q²+1. Theorem 1 bounds z(m,N) by the
larger of Tₘ and (q+1)m. Discarding short rows preserves the strict
inequality above Tₘ because each discarded row costs at most q marks.

[Unjoined.lean](PlaneCompletion/Unjoined.lean) chooses a point minimising
the ratio of its shortage of lines to their total excess length. Counting
incidences on the points unjoined to it rules out a family with excessive
total length. [RowExcess.lean](PlaneCompletion/RowExcess.lean) deduces
that more than q²+1 rows are heavy. [ShortRows.lean](PlaneCompletion/ShortRows.lean)
shows that each heavy row is full and bounds the defects of the short rows.

At m = q²+1, `OneSide.boundaryBound` recovers the bound proved for
q ≥ 5 in [Ahluwalia’s `DHS.allOrders`](https://github.com/ahluwalij/dhs-q313-lean/blob/v1.0.2/lean/AllOrders.lean).
The two Lean proofs are independent. At m = q², `OneSide.smallBound`
gives the rectangular bound that Yan proved for
[q = 6](https://doi.org/10.5281/zenodo.23489149) and
[q = 7, 8, 9](https://doi.org/10.5281/zenodo.23292090).

## Section 2. Equality and subplanes

For a family of lines, the defect of a point is q+1 minus the number
of lines through it. A point of defect one is ordinary.

[ForcedLines.lean](PlaneCompletion/ForcedLines.lean) gives the restoration
argument used here and in Sections 3 and 4. Suppose each line has q+1
points and the lines meet pairwise once. An ordinary point determines its
missing line. With at most q+1 lines missing, `Core.intersectingCompletion`
shows that this step gives a unique plane. With d additional lines missing,
`Core.restoreMany` starts the process using d(q+1) ordinary points.

At equality with 2 ≤ m ≤ q², put s = q²+1−m.
[SharpPencils.lean](PlaneCompletion/SharpPencils.lean) puts all the excess
length on one line. [SingleLine.lean](PlaneCompletion/SingleLine.lean)
and [AffineShape.lean](PlaneCompletion/AffineShape.lean) rule out short
rows and force q = s² if s ≥ 2. In that case [Baer.lean](PlaneCompletion/Baer.lean)
recovers a subplane on the points of the long row.
[SubplaneRow.lean](PlaneCompletion/SubplaneRow.lean) proves the converse
and gives exact values for prime powers s and for one row below q².

## Section 3. Unique completion

For m = N−b, exceeding Tₘ is equivalent to having at least (q+1)m−t
marks for some integer t ≥ 0 with b+t < q. The crucial step is proving
that the full rows meet pairwise. A disjoint pair would force at least
two lines consisting entirely of points of defect at least two.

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
* [JoiningLines.lean](PlaneCompletion/JoiningLines.lean) proves the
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

## Section 4. Recovering the missing columns

In the namespace `PlaneCompletion.Recovery`, [IntoPlane](PlaneCompletion/Align.lean)
allows any two injections into a plane of order q that preserve the original
marks. A completion can add marks to old cells. `UniqueCompletion` asserts
existence and a unique pair of bijections identifying any other completion
with the given one, fixing the old labels on both sides.

[Traces.lean](PlaneCompletion/Traces.lean) defines the trace of an
ordinary row as the row itself together with the other retained rows it
misses. Each distinct trace proposes a new column.
[TestColumns.lean](PlaneCompletion/TestColumns.lean) counts these columns
and proves the Gram identity on the retained rows.
[Augment.lean](PlaneCompletion/Augment.lean) appends the columns, leaving
the other rows blank on them. [Align.lean](PlaneCompletion/Align.lean)
proves the column identifications are forced in every completion.
[Recognition.lean](PlaneCompletion/Recognition.lean) then completes the rows.

## Section 5. Completion and extremisers

Theorem 5 assumes 9K ≤ q, where K = max{b,c}²+t. To apply the
completion criterion from Section 4, the proof establishes three facts.

1. [Moments.lean](PlaneCompletion/Moments.lean) and
   [FullRows.lean](PlaneCompletion/FullRows.lean) use variance bounds
   to show that every degree is at most q+1.
2. [Exceptional.lean](PlaneCompletion/Exceptional.lean) bounds the number
   of exceptional vertices on each side by less than 3K/2.
   [Intact.lean](PlaneCompletion/Intact.lean) finds test columns avoiding
   the exceptional rows.
3. Ordinary retained rows that miss one another have the same trace.
   [Separation.lean](PlaneCompletion/Separation.lean) shows that distinct
   traces differ in many places. [Disagreement.lean](PlaneCompletion/Disagreement.lean)
   selects ordinary rows from one such difference.
   [Meetings.lean](PlaneCompletion/Meetings.lean) and
   [MeetingCosts.lean](PlaneCompletion/MeetingCosts.lean) count their
   meetings. [Stability.lean](PlaneCompletion/Stability.lean) shows that
   the required count exceeds the upper bound, then proves unique completion.

For Corollary 6, [PlaneBlocks.lean](PlaneCompletion/PlaneBlocks.lean)
defines `Best q b c e` to mean that e is the maximum incidence count of
a b by c block over all planes of order q.
[Rectangles.lean](PlaneCompletion/Rectangles.lean) proves the exact formula
and characterises every extremiser. Its `deletionIff` determines when
an upper bound on z(b,c) gives equality in the deletion bound.
[TernaryBlocks.lean](PlaneCompletion/TernaryBlocks.lean) proves z(8) ≤ 24
and z(11) ≤ 39 directly and uses embedded subplanes to attain the deletion
bounds for sufficiently large powers of three.

## Section 6. Limits of completion

* [Obstruction.lean](PlaneCompletion/Obstruction.lean) appends a singleton
  column to a deleted plane. Whenever a plane exists, this gives
  counterexamples for every split b+t = q with c = 0.
* [Switch.lean](PlaneCompletion/Switch.lean) makes two full rows disjoint
  while keeping all degrees at most q+1. Given a plane of order q ≥ 3,
  [SwitchBlocks.lean](PlaneCompletion/SwitchBlocks.lean) covers every split
  b+c+t = q. In a plane of order q ≥ 6 a triangle gives b+c+t = q−1.
* For a prime power s and q = s³, [CubicBlock.lean](PlaneCompletion/CubicBlock.lean)
  supplies a block for both constructions with b = c = s². The switched
  square has at least 2s−2 marks above the deletion baseline.
* For a prime power v and q = v⁶, [Nested.lean](PlaneCompletion/Nested.lean)
  uses the tower in [Subfield.lean](PlaneCompletion/Subfield.lean) to reduce
  the deletions on each side from v⁴ to v⁴−⌊(v−1)/2⌋.

Whether extremisers at these square sizes always complete remains open.

## Computational checks

See the [setup instructions](README.md#computational-checks) and
[recorded outputs](validation/). These checks illustrate the proofs on
finite examples and verify the algebra independently of Lean.

* [check_one_sided.py](scripts/check_one_sided.py) checks the bounds at all
  seven row counts for q = 2. It tests all 870 arrays above the threshold
  up to row order against the 30 planes on seven labelled points. At q = 3
  it tries all 2,094 allowed deletions of rows and marks from a fixed plane.
  It also tests the endpoint at orders 5, 7, 11, 13 and 17 and the sharpness
  examples at all seven orders.
* The same script recovers the lines replaced by a single row at orders
  4, 9 and 25. It counts the nested blocks in these planes and checks the
  inequalities for ambient orders 64, 729 and 15,625.
* [check_completion.py](scripts/check_completion.py) reconstructs 51 examples
  over prime fields, checks the plane axioms and compares each result with
  the original plane. It tests the full-column pair estimate at q = 2 on
  all 17,537 rectangle-free 4 by 4 arrays of maximum degree at most three.
  It also checks the cubic obstructions at orders 8 and 27, the splits of
  q at orders 3, 5, 7, 11 and 13, and the triangle at orders 7, 11 and 13.
* [check_algebra.py](scripts/check_algebra.py) uses SymPy and exact rational
  arithmetic to check the degree identities and numerical margins in Theorem 5.
