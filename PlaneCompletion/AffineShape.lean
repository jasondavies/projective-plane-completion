module

public import PlaneCompletion.Baer
public import PlaneCompletion.OneSidedExact

@[expose] public section

/-! The affine bound at and below q² rows. A short row cannot persist at equality. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

open OneSide.Boundary
variable {α β : Type} [Fintype β] {A : Finset α} {M : α → β → ℤ} {m k : ℤ}

/-- Deleting any row gives the same affine bound, with q fewer marks. -/
private theorem minimumRow (hq : 2 ≤ q) (n : (Fintype.card β : ℤ) = planeSize q)
    (hi : (A.card : ℤ) ≤ q^2+1) (f : Free M)
    (e : q*A.card+q^2+1 ≤ mass M A univ) (i : α) (hi' : i ∈ A) :
    q ≤ deg M univ i := by
  have c : ((A.erase i).card : ℤ) = A.card - (1:ℤ) := by
    rw [card_erase_of_mem hi',Nat.cast_sub (card_pos.mpr ⟨i,hi'⟩),Nat.cast_one]
  have a := smallBound f hq n (A.erase i) (by omega)
  rw [c,mass,sum_erase_eq_sub hi',←mass] at a
  linarith only [a,e]

/-- At least two retained rows at equality. If there were only one,
it would contain all the points, leaving no room for any other row. -/
private theorem firstTwo (hq : 2 ≤ q) (n : (Fintype.card β : ℤ) = planeSize q)
    (lo : 2 ≤ A.card) (hi : (A.card : ℤ) ≤ q^2) (f : Free M)
    (e : q*A.card+q^2+1 ≤ mass M A univ) :
    1 < (heavy M A univ q).card := by
  have h := (totals M A univ q).2
  by_contra! bad
  rcases Nat.eq_zero_or_pos (heavy M A univ q).card with v|v
  · rw [card_eq_zero.mp v,show mass M ∅ univ = 0 by simp [mass],card_empty,Nat.cast_zero] at h
    linarith only [h,e,sq_nonneg q]
  obtain ⟨i,t⟩ := card_eq_one.mp (le_antisymm bad v)
  have hi' : i ∈ A := (mem_filter.mp (show i ∈ heavy M A univ q by rw [t]; simp)).1
  rw [t,show mass M {i} univ = deg M univ i by simp [mass],card_singleton,Nat.cast_one] at h
  have a : marks M i = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    have p := marksSize f i
    unfold planeSize at n
    rw [card_univ]
    exact Int.ofNat_le.mp (by linarith only [e,h,n,p])
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A.erase i).card by rw [card_erase_of_mem hi']; omega)
  obtain ⟨d,u⟩ := mem_erase.mp hj
  have b := overlap f d
  rw [a,inter_univ] at b
  have := minimumRow hq n (by omega) f e j u
  have := marksSize f j
  omega

theorem affineShape (hq : 2 ≤ q) (n : (Fintype.card β : ℤ) = planeSize q)
    (lo : 2 ≤ A.card) (hi : (A.card : ℤ) ≤ q^2) (f : Free M)
    (e : q*A.card+q^2+1 ≤ mass M A univ) :
    ∃ L, Single q (q^2+1-A.card) (A.image (marks M)) L := by
  let H := heavy M A univ q
  have sub : H ⊆ A := filter_subset _ _
  have hc := Int.ofNat_le.mpr (card_le_card sub)
  have big : q*H.card+q^2+1 ≤ mass M H univ := by
    have h : mass M A univ - q*(A.card - (H.card : ℤ)) ≤ mass M H univ :=
      (totals M A univ q).2
    linarith only [e,h]
  have both := firstTwo hq n lo hi f e
  have sz := fewerRows f hq n H big (Or.inr both)
  have eq := big.antisymm (smallBound f hq n H (by omega))
  let k := q^2+1-H.card
  have pos : 1 ≤ k := by unfold k; omega
  have small : k < q := by unfold k; omega
  have g := retainedFamily (k := k) (u := 0) f hq n H (by omega)
    (by unfold k; omega) (by rw [←eq]; unfold k; ring) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨L,hL,ex,_⟩ := g.concentration pos small
  have v : Single q k (H.image (marks M)) L := ⟨g,hL,ex,pos,small⟩
  have full : H = A := by
    by_contra ne
    obtain ⟨i,iA,iH⟩ := not_subset.mp (show ¬ A ⊆ H from fun a => ne (Subset.antisymm sub a))
    have r := v.extraLine (K := marks M i) (by
      intro J hJ
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hJ
      exact overlap f (show i ≠ j from fun z => iH (z ▸ hj)))
    rw [marksSize f] at r
    have a := minimumRow hq n (by omega) f e i iA
    have z := card_lt_card (show H ⊂ A from ssubset_of_subset_of_ne sub ne)
    unfold k at r
    omega
  rw [←full]
  exact ⟨L,v⟩

theorem affineEquality (hq : 2 ≤ q) (lo : 2 ≤ m) (hi : m < q^2)
    {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
    (f : Free M) (a : (A.card : ℤ) = m) (v : (B.card : ℤ) = planeSize q)
    (e : q*m+q^2+1 ≤ mass M A B) :
    let s := q^2+1-m
    q = s^2 ∧ ContainsPlane q s := by
  have size : (((univ : Finset A).card) : ℤ) = m := by simpa using a
  obtain ⟨L,g⟩ := affineShape hq (M := restrict M A B) (A := univ)
    (by simpa using v) (by omega) (by omega) (restrictFree f A B)
    (by rw [restrictMass,size]; exact e)
  rw [size] at g
  exact ⟨g.square (by omega),g.subplane (by omega)⟩

theorem belowAffine (hq : 2 ≤ q) (lo : 2 ≤ m) (hi : m < q^2)
    (no : ¬ (q = (q^2+1-m)^2 ∧ ContainsPlane q (q^2+1-m))) :
    RectUpper m (planeSize q) (q*m+q^2) := by
  intro _ _ _ _ _ f a v
  by_contra! bad
  exact no (affineEquality hq lo hi f a v (by omega))

end PlaneCompletion.Recovery
