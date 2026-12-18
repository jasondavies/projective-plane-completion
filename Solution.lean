module

public import PlaneCompletion

@[expose] public section

/-!
# Solutions

The library proves each declaration named in comparator.json under the same name
as its statement in Challenge.lean. This module imports only the proof library.

OneSidedExact and SubplaneRow give the full-column results. Stability and Rectangles
treat simultaneous deletions. TernaryBlocks, SwitchBlocks and Nested give applications
and counterexamples.
-/
