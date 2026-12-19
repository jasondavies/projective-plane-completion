module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.IsPrimePow

@[expose] public section

/-!
# Completing rectangle-free arrays to projective planes

We study rectangle-free arrays with all or almost all columns of a plane.
At m = q²+1 we recover the bound in Question 3.13 of Damásdi, Héger and Szőnyi,
proved for q ≥ 5 by Ahluwalia (doi:10.5281/zenodo.25212093).
The later statements cover unique completion and counterexamples.

This module states the selected results independently of the proof library.
Each theorem has a deliberate placeholder. Solution imports the proofs of the
same declarations, and comparator.json specifies the claims to compare.
-/

/-! ## Incidence arrays -/

open Finset Function
noncomputable section

namespace PlaneCompletion

section
variable {α β : Type*}

/-- A zero–one array in which two different rows share at most one marked column. -/
structure Free (M : α → β → ℤ) : Prop where
  bit : ∀ i j, M i j = 0 ∨ M i j = 1
  rect : ∀ {i i' j j'}, i ≠ i' → M i j = 1 → M i' j = 1 → M i j' = 1 → M i' j' = 1 → j = j'

/-- Number of marks of row i in the columns B. -/
def deg (M : α → β → ℤ) (B : Finset β) (i : α) := ∑ j ∈ B, M i j

/-- Number of marks in the subarray on A and B. -/
def mass (M : α → β → ℤ) (A : Finset α) (B : Finset β) := ∑ i ∈ A, deg M B i
end

/-- Every rectangle-free square of side n has at most z marks. -/
def Upper (n z : ℤ) : Prop :=
  ∀ ⦃α β : Type⦄ (M : α → β → ℤ) (A : Finset α) (B : Finset β), Free M →
    (A.card : ℤ) = n → (B.card : ℤ) = n → mass M A B ≤ z

/-- Some rectangle-free square of side n has exactly e marks. -/
def Attains (n e : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β),
    Free M ∧ (A.card : ℤ) = n ∧ (B.card : ℤ) = n ∧ mass M A B = e

/-- The square Zarankiewicz number z(n,n;2,2) equals e. -/
def Exact (n e : ℤ) := Upper n e ∧ Attains n e

/-- Number of points, or lines, in a plane of order s. -/
def planeSize (s : ℤ) := s^2 + s + 1

/-- Number of rows left after r deletions. -/
def side (q r : ℤ) := q^2 + q + 1 - r

/-- Marks left after deleting r points and r lines with z mutual incidences. -/
def bound (q r z : ℤ) := (q + 1) * (q^2 + q + 1 - 2*r) + z

/-- A plane on A and B in incidence form. The sizes and degrees force each pair of
distinct rows to meet exactly once, and the same holds for the columns. -/
structure Plane {α β : Type} (q : ℤ) (M : α → β → ℤ) (A : Finset α) (B : Finset β) : Prop where
  free : Free M
  rows : (A.card : ℤ) = planeSize q
  cols : (B.card : ℤ) = planeSize q
  row : ∀ i ∈ A, deg M B i = q + 1
  col : ∀ j ∈ B, deg (swap M) A j = q + 1

/-- A projective plane of order q exists. -/
def HasPlane (q : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β), Plane q M A B

/-- Some plane of order q contains a subplane of order s. -/
def ContainsPlane (q s : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A C : Finset α) (B D : Finset β),
    Plane q M A B ∧ Plane s M C D ∧ C ⊆ A ∧ D ⊆ B

namespace Recovery
open scoped Classical

/-- A completion embeds row and column labels in a plane and preserves every mark.
It may add marks even in old cells. -/
structure IntoPlane {α β γ δ : Type} [Fintype γ] [Fintype δ]
    (q : ℤ) (M : α → β → ℤ) (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ) : Prop where
  plane : Plane q N univ univ
  keeps : ∀ i j, M i j = 1 → N (f i) (g j) = 1

/-- There is a completion and a unique isomorphism to each other completion
fixing the original labels. The two equivalences point in opposite directions. -/
def UniqueCompletion {α β : Type} (q : ℤ) (M : α → β → ℤ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (L : A → B → ℤ) (u : α ↪ A) (v : β ↪ B),
    IntoPlane q M L u v ∧
      ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
        IntoPlane q M N f g → ∃! e : (γ ≃ A) × (B ≃ δ),
          (∀ i, e.1 (f i) = u i) ∧ (∀ j, e.2 (v j) = g j) ∧
            ∀ a b, N a (e.2 b) = L (e.1 a) b

/-- The new labels in the target, outside the image of f. -/
def outside {α : Type} [Fintype α] {γ : Type} [Fintype γ] (f : α ↪ γ) := univ \ univ.image f


/-- Every rectangle-free m by n array has at most z marks. -/
def RectUpper (m n z : ℤ) : Prop :=
  ∀ ⦃α β : Type⦄ (M : α → β → ℤ) (A : Finset α) (B : Finset β), Free M →
    (A.card : ℤ) = m → (B.card : ℤ) = n → mass M A B ≤ z

/-- An upper bound together with an attaining rectangle-free array. -/
def RectExact (m n z : ℤ) : Prop :=
  RectUpper m n z ∧ ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β),
    Free M ∧ (A.card : ℤ) = m ∧ (B.card : ℤ) = n ∧ mass M A B = z

/-- With b rows and c columns missing, some rectangle-free array has at least z
marks and admits no completion to a plane of order q. -/
def Obstruction (q b c z : ℤ) : Prop :=
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (M : α → β → ℤ),
    Free M ∧ (Fintype.card α : ℤ) = side q b ∧ (Fintype.card β : ℤ) = side q c ∧
      z ≤ mass M univ univ ∧
      ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
        ¬ IntoPlane q M N f g

/-! ## All columns retained (Theorems 1 to 3) -/

theorem oneSidedUpper {q m : ℤ} (hq : 2 ≤ q) (lim : m ≤ planeSize q) :
    RectUpper m (planeSize q) (q*m + max m (q^2+1)) := by sorry

theorem oneSidedExact {q m : ℤ} (hq : 2 ≤ q) (lo : q^2 ≤ m) (hi : m ≤ planeSize q)
    (p : HasPlane q) : RectExact m (planeSize q) (q*m + max m (q^2+1)) := by sorry

theorem affineExact {q : ℤ} (hq : 2 ≤ q) (p : HasPlane q) :
    RectExact (q^2) (planeSize q) ((q+1)*q^2 + 1) := by sorry

/-- Below q² rows, equality is equivalent to the existence of a subplane
of the prescribed order in a plane of square order. -/
theorem belowAffineIff {q m : ℤ} (hq : 2 ≤ q) (lo : 2 ≤ m) (hi : m < q^2) :
    RectExact m (planeSize q) (q*m + q^2 + 1) ↔
      q = (q^2+1-m)^2 ∧ ContainsPlane q (q^2+1-m) := by sorry

theorem squareOrder {s : ℕ} (h : IsPrimePow s) :
    let q := (s:ℤ)^2
    RectExact (q^2+1-s) (planeSize q) (q*(q^2+1-s) + q^2+1) := by sorry

theorem exact15by21 : RectExact 15 21 77 := by sorry

theorem beforeAffine {q : ℤ} (hq : 2 ≤ q) (p : HasPlane q) :
    RectExact (q^2-1) (planeSize q) ((q+1)*(q^2-1) + 1 + (if q = 4 then 1 else 0)) := by sorry

theorem oneSidedThreshold {q m : ℤ} {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
    (hq : 2 ≤ q) (lim : m ≤ planeSize q) (f : Free M)
    (a : (Fintype.card α : ℤ) = m) (v : (Fintype.card β : ℤ) = planeSize q)
    (ex : q*m + q^2 + 1 < mass M univ univ) :
    q^2 + 1 < m ∧ UniqueCompletion q M := by sorry

theorem sharpThreshold {q m : ℤ} (hq : 2 ≤ q) (lo : q^2 ≤ m) (hi : m ≤ planeSize q)
    (p : HasPlane q) : Obstruction q (planeSize q-m) 0 (q*m + q^2 + 1) := by sorry

theorem oneSidedGap {q m : ℤ} (hq : 2 ≤ q) (lim : m ≤ planeSize q) (no : ¬ HasPlane q) :
    RectUpper m (planeSize q) (q*m + q^2 + 1) := by sorry

end Recovery

theorem noPlaneGap {q : ℤ} (hq : 2 ≤ q) (no : ¬ HasPlane q) :
    Upper (planeSize q) ((q+1)*planeSize q - q) := by sorry

theorem noPlaneSixMod36 {q : ℤ} (hq : 2 ≤ q) (h : q % 36 = 6) : ¬ HasPlane q := by sorry

theorem sixMod36Gap {q : ℤ} (hq : 2 ≤ q) (h : q % 36 = 6) :
    Upper (planeSize q) ((q+1)*planeSize q - q) := by sorry

namespace Recovery

/-! ## Deletions on both sides (Theorem 5 and Corollary 6) -/

/-- Deletion count before adding back the incidences counted twice. -/
def baseline (q b c : ℤ) := (q+1)*(planeSize q-b-c)

/-- In some plane of order q a block on b rows and c columns has e marks. -/
def Block (q b c e : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A P : Finset α) (B T : Finset β),
    Plane q M A B ∧ P ⊆ A ∧ T ⊆ B ∧ (P.card : ℤ) = b ∧ (T.card : ℤ) = c ∧ mass M P T = e

/-- The maximum block size in marks over all planes of order q is attained at e. -/
def Best (q b c e : ℤ) := Block q b c e ∧ ∀ z, Block q b c z → z ≤ e

theorem stability {q b c t : ℤ} {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
    (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (lim : 9 * ((max b c)^2 + t) ≤ q) (f : Free M)
    (na : (Fintype.card α : ℤ) = planeSize q-b)
    (nb : (Fintype.card β : ℤ) = planeSize q-c)
    (lo : (q+1)*(planeSize q-b-c)-t ≤ mass M univ univ) :
    UniqueCompletion q M := by sorry

theorem deletionUpper {q b c e : ℤ} (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9 * (max b c)^2 ≤ q) (nonneg : 0 ≤ e) (small : RectUpper b c e) :
    RectUpper (side q b) (side q c) (baseline q b c + e) := by sorry

theorem deletionIff {q b c e : ℤ} (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9 * (max b c)^2 ≤ q) (he : 0 ≤ e) (small : RectUpper b c e) :
    RectExact (side q b) (side q c) (baseline q b c + e) ↔ Block q b c e := by sorry

theorem exactFormula {q b c : ℤ} (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9 * (max b c)^2 ≤ q) (p : HasPlane q) :
    ∃ e, Best q b c e ∧ RectExact (side q b) (side q c) (baseline q b c + e) := by sorry

/-- Every extremiser is obtained by deleting the labels of an optimal block.
All marks on the retained labels are present. -/
theorem deletionExact {q b c e : ℤ} (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9 * (max b c)^2 ≤ q) (h : Best q b c e) :
    RectExact (side q b) (side q c) (baseline q b c + e) ∧
    ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β] (M : α → β → ℤ), Free M →
      (Fintype.card α : ℤ) = side q b → (Fintype.card β : ℤ) = side q c →
      mass M univ univ = baseline q b c + e →
      ∃ (γ δ : Type) (_ : Fintype γ) (_ : Fintype δ) (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
        IntoPlane q M N f g ∧ mass N (outside f) (outside g) = e ∧
          ∀ i j, N (f i) (g j) = M i j := by sorry

theorem rectangularGap {q b c : ℤ} (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9 * (max b c)^2 ≤ q) (no : ¬ HasPlane q) :
    RectUpper (side q b) (side q c) (baseline q b c - (q/9 - (max b c)^2) - 1) := by sorry

theorem sharpEight {q : ℤ} (hq : 576 ≤ q) : Upper (side q 8) (bound q 8 24) := by sorry

theorem sharpEleven {q : ℤ} (hq : 1089 ≤ q) : Upper (side q 11) (bound q 11 39) := by sorry

theorem powersEight {k : ℕ} (h : 6 ≤ k) :
    Exact (side (3^k) 8) (bound (3^k) 8 24) := by sorry

theorem powersEleven {k : ℕ} (h : 7 ≤ k) :
    Exact (side (3^k) 11) (bound (3^k) 11 39) := by sorry

/-! ## Limits of completion (Section 6) -/

/-- A rectangle-free counterexample with exactly e marks and degrees at most q+1. -/
def BoundedObstruction (q b c e : ℤ) : Prop :=
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (M : α → β → ℤ),
    Free M ∧ (Fintype.card α : ℤ) = side q b ∧ (Fintype.card β : ℤ) = side q c ∧
    mass M univ univ = e ∧ (∀ i, deg M univ i ≤ q+1) ∧ (∀ j, deg (swap M) univ j ≤ q+1) ∧
    ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
      ¬ IntoPlane q M N f g

theorem splitObstruction {q b c t : ℤ} (hq : 3 ≤ q) (p : HasPlane q) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (h : b+c+t = q) :
    BoundedObstruction q b c (baseline q b c - t) := by sorry

theorem triangleObstruction {q : ℤ} (hq : 6 ≤ q) (p : HasPlane q) :
    BoundedObstruction q 3 2 (baseline q 3 2 - (q-6)) := by sorry

theorem switchedCubic {s : ℕ} (hs : IsPrimePow s) :
    ∃ e, 2*(s:ℤ)-2 ≤ e ∧ BoundedObstruction ((s:ℤ)^3) ((s:ℤ)^2) ((s:ℤ)^2)
      (baseline ((s:ℤ)^3) ((s:ℤ)^2) ((s:ℤ)^2) + e) := by sorry

theorem nestedSwitch {t : ℕ} (ht : IsPrimePow t) :
    let b := (t:ℤ)^4 - ((t:ℤ)-1)/2
    let q := (t:ℤ)^6
    ∃ e, 2 ≤ e ∧ BoundedObstruction q b b (baseline q b b + e) := by sorry

end Recovery
end PlaneCompletion
