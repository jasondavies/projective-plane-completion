module

public import PlaneCompletion.Intact

@[expose] public section

/-! Distinct candidate lines differ substantially. A test column through
one side of the difference meets the other side exactly once. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

variable {P : Finset α} {y : α}

theorem test.unique (h : test M q P j) (f : Free M) (hi : i ∈ ordinary M q P) :
    ∃! x, x ∈ trace M q P i ∧ M x j = 1 := by
  let A := (marks (swap M) j).filter (· ∈ trace M q P i)
  have size : (A.card : ℤ) = 1 := by
    unfold A
    rw [←sum_boole]
    apply Eq.trans _ ((h.partition f i).trans (mem_filter.mp hi).2)
    apply sum_congr rfl
    intro x hx
    by_cases ne : i = x
    · subst x
      rw [ite_eq_left (own f hi),diag f,(mem_filter.mp hi).2]
    rcases off f q ne with e|e <;> simp [trace,h.1 hx,e]
  have iff (x) : x ∈ A ↔ x ∈ trace M q P i ∧ M x j = 1 := by simp [A,marks,swap,and_comm]
  obtain ⟨x,e⟩ := card_eq_one.mp (show A.card = 1 by omega)
  exact ⟨x,(iff x).mp (by simp [e]),fun y a => mem_singleton.mp (e ▸ (iff y).mpr a)⟩

theorem comparison (f : Free M) (hi : i ∈ ordinary M q P)
    (hy : y ∈ ordinary M q P) (hx : x ∈ trace M q P i \ trace M q P y)
    {J : Finset β} (tests : ∀ j ∈ J, test M q P j) (sub : J ⊆ marks M x) :
    (J.card : ℤ) ≤ (trace M q P y \ trace M q P i).card := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  apply le_trans _ (meetBound f _ (fun e => b (mem_sdiff.mp e).1) sub)
  apply covers f
  intro j hj
  obtain ⟨u,⟨u1,u2⟩,_⟩ := (tests j hj).unique f hy
  refine ⟨u,mem_sdiff.mpr ⟨u1,?_⟩,u2⟩
  intro u3
  have e := ((tests j hj).unique f hi).unique ⟨u3,u2⟩ ⟨a,(mem_filter.mp (sub hj)).2⟩
  exact b (e ▸ u1)

def ord (M : α → β → ℤ) (q : ℤ) := ordinary M q (retained M q)
def line (M : α → β → ℤ) (q : ℤ) := trace M q (retained M q)
def diff (M : α → β → ℤ) (q : ℤ) (i y : α) := line M q i \ line M q y

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem onDifference (hi : i ∈ ord M q) (hy : y ∈ ord M q) (hx : x ∈ diff M q i y) :
    ((through M q x).card : ℤ) ≤ (diff M q y i).card :=
  comparison d.free hi hy hx (fun _ h => d.isTest (mem_filter.mp h).1)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)

theorem distinct (hi : i ∈ ord M q) (hy : y ∈ ord M q)
    (ne : line M q i ≠ line M q y) :
    4*q < 9*((diff M q i y).card : ℤ) := by
  have h {a b} (ha : a ∈ ord M q) (hb : b ∈ ord M q) (x) (hx : x ∈ diff M q a b) :
      4*q < 9*((diff M q b a).card : ℤ) := by
    have hp : x ∈ retained M q := (mem_filter.mp (mem_sdiff.mp hx).1).1
    linarith only [d.enough hp,d.onDifference ha hb hx]
  by_cases t : line M q y ⊆ line M q i
  · obtain ⟨x,a,b⟩ := not_subset.mp (show ¬ line M q i ⊆ line M q y from
      fun s => ne (Subset.antisymm s t))
    have w := h hi hy x (mem_sdiff.mpr ⟨a,b⟩)
    rw [diff,sdiff_eq_empty_iff_subset.mpr t,card_empty,Nat.cast_zero] at w
    linarith only [w,d.range.order]
  obtain ⟨x,a,b⟩ := not_subset.mp t
  exact h hy hi x (mem_sdiff.mpr ⟨a,b⟩)

theorem average (hi : i ∈ ord M q) (hy : y ∈ ord M q) :
    ((diff M q i y).card : ℤ)*(q+1-b-((omitted M q).card : ℤ)-(diff M q y i).card) ≤
      ∑ x ∈ diff M q i y, err (swap M) q b x := by
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x hx
  have hp : x ∈ retained M q := (mem_filter.mp (mem_sdiff.mp hx).1).1
  unfold err
  linarith only [neg_le_abs (load (swap M) q x - (q+1-b)),d.neighbours hp,
    d.onDifference hi hy hx]

end Dense
end PlaneCompletion.Recovery
