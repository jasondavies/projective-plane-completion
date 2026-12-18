module

public import PlaneCompletion.Separation

@[expose] public section

/-! A disagreement forces a controlled number of ordinary rows, each
with many meetings inside the same candidate line. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

variable {y : α}

def bad (M : α → β → ℤ) (q : ℤ) :=
  (ord M q).filter fun i => ∃ y ∈ ord M q, y ∈ line M q i ∧ line M q i ≠ line M q y

def spaceLeft (M : α → β → ℤ) (q : ℤ) (j : β) := q+1-load M q j

def charge (M : α → β → ℤ) (q : ℤ) (i : α) :=
  ∑ z ∈ omitted (swap M) q, M i z * spaceLeft M q z

theorem symmLine (hi : i ∈ ord M q) (a : x ∈ line M q i) : i ∈ line M q x :=
  mem_filter.mpr ⟨(mem_filter.mp hi).1,(Wsym M q x i).trans (mem_filter.mp a).2⟩

theorem subLine (hi : i ∈ ord M q) (a : x ∈ line M q i) : x ∈ low M q := by
  have h := (mem_filter.mp hi).1
  refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
  exact zero_ne_one ((onRetained h (mem_filter.mpr ⟨mem_univ _,z⟩)).symm.trans
    ((Wsym M q x i).trans (mem_filter.mp a).2))

theorem contrary (hx : x ∈ ord M q)
    (e : y ∈ line M q i) (a : x ∈ diff M q i y) : line M q i ≠ line M q x := by
  intro eq
  have h : y ∈ line M q x := eq ▸ e
  exact (mem_sdiff.mp a).2 (symmLine hx h)

structure Witness (M : α → β → ℤ) (q b c t K : ℤ) (i : α) (A : Finset α) : Prop where
  ordinary : i ∈ ord M q
  onLine : A ⊆ line M q i
  eligible : A ⊆ ord M q
  badLines : ∀ x ∈ A, line M q i ≠ line M q x
  least : ∀ x ∈ A, charge M q i ≤ charge M q x
  lower : margin q K - shift M q b c t < (A.card : ℝ)
  upper : 6*(A.card : ℝ) ≤ 5*q

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem manyOrdinary (hi : i ∈ ord M q) (hy : y ∈ ord M q)
    (ne : line M q i ≠ line M q y) :
    margin q K - shift M q b c t < ((diff M q i y ∩ ord M q).card : ℝ) := by
  have s : diff M q i y ⊆ (diff M q i y ∩ ord M q) ∪ severe M q := by
    intro x hx
    have h := (mem_sdiff.mp hx).1
    have l := (mem_filter.mp (subLine hi h)).2
    by_cases e : loss M q x = 1
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨(mem_filter.mp h).1,e⟩⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,by unfold loss at *; omega⟩))
  have a : ((diff M q i y).card : ℝ) ≤
      ((diff M q i y ∩ ord M q).card : ℝ)+(severe M q).card := by
    exact_mod_cast (card_le_card s).trans (card_union_le _ _)
  have z : ((severe M q).card : ℝ) ≤ shift M q b c t := by exact_mod_cast d.numberSevere
  linarith only [a,z,d.difference hi hy ne]

theorem chooseBad (h : (bad M q).Nonempty) :
    ∃ i A, Witness M q b c t K i A := by
  obtain ⟨i,hi,least⟩ := exists_min_image (bad M q) (charge M q) h
  obtain ⟨u,y,hy,e,ne⟩ := mem_filter.mp hi
  have a := d.manyOrdinary u hy ne
  let v : ℝ := margin q K - shift M q b c t
  have pos : 0 ≤ v := sub_nonneg.mpr ((show (shift M q b c t : ℝ) ≤ K by
    exact_mod_cast d.limits.2).trans d.range.marginBounds.1.le)
  have l : v < (⌊v⌋₊ : ℝ)+1 := Nat.lt_floor_add_one v
  have z : ⌊v⌋₊+1 ≤ (diff M q i y ∩ ord M q).card := by
    exact Nat.succ_le_of_lt ((Nat.floor_lt pos).mpr a)
  obtain ⟨A,s,sz⟩ := exists_subset_card_eq z
  have facts (x) (hx : x ∈ A) := mem_inter.mp (s hx)
  have diff' (x) (hx : x ∈ A) := contrary (facts x hx).2 e (facts x hx).1
  have inc : A ⊆ line M q i := fun x hx => (mem_sdiff.mp (facts x hx).1).1
  refine ⟨i,A,u,inc,fun x hx => (facts x hx).2,diff',?_,?_,?_⟩
  · intro x hx
    apply least x
    exact mem_filter.mpr ⟨(facts x hx).2,i,u,symmLine u (inc hx),(diff' x hx).symm⟩
  · rw [sz,Nat.cast_add,Nat.cast_one]; exact l
  · have z : (0:ℝ) ≤ shift M q b c t := by exact_mod_cast d.limits.1
    have le := Nat.floor_le pos
    rw [sz,Nat.cast_add,Nat.cast_one]
    unfold v margin at le ⊢
    linarith only [le,d.range.unit,z]

end Dense
end PlaneCompletion.Recovery
