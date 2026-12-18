module

public import PlaneCompletion.Traces

@[expose] public section

/-! Section 4. Count the forced columns on test columns, isolating one
row of large defect at a time. This gives the full Gram identity. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
  {P : Finset α} {q c : ℤ} {i x : α} {j : β}

structure Criterion (M : α → β → ℤ) (q c : ℤ) (P : Finset α) : Prop where
  free : Free M
  columns : (Fintype.card β : ℤ) = planeSize q-c
  bounded : ∀ i ∈ P, 0 ≤ loss M q i
  meets : ∀ i ∈ P, loss M q i = 0 → ∀ x ∈ P, W M q i x = 0
  fixed : ∀ j, loss (swap M) q j = 0 ∨ ∃ i ∈ P, loss M q i = 0 ∧ M i j = 1
  first : ∃ j, test M q P j ∧ ∀ x ∈ marks (swap M) j, loss M q x ≤ 1
  isolate : ∀ i ∈ P, 1 < loss M q i → ∃ j, test M q P j ∧ i ∈ marks (swap M) j ∧
    ∀ x ∈ marks (swap M) j, x ≠ i → loss M q x ≤ 1
  agrees : ∀ i ∈ ordinary M q P, ∀ x ∈ ordinary M q P, x ∈ trace M q P i →
    trace M q P x = trace M q P i

omit [Fintype α] in
theorem representative (B : Group M q P) :
    ∃ i ∈ ordinary M q P, trace M q P i = B.val := mem_image.mp B.property

omit [Fintype α] in
theorem own (f : Free M) (h : i ∈ ordinary M q P) : i ∈ trace M q P i :=
  mem_filter.mpr ⟨(mem_filter.mp h).1,(diag f _ _).trans (mem_filter.mp h).2⟩

omit [Fintype α] in
theorem subset (B : Group M q P) : B.val ⊆ P := by
  obtain ⟨i,_,e⟩ := representative B
  rw [←e]
  exact filter_subset _ _

omit [Fintype α] in
theorem incidence (B : Group M q P) (x : α) :
    U M q P x B = 1 ↔ x ∈ B.val := by simp [U]

namespace Criterion
variable (g : Criterion M q c P)
include g

theorem indic (hi : i ∈ ordinary M q P) (hx : x ∈ P) :
    (if x ∈ trace M q P i then (1 : ℤ) else 0) = W M q i x := by
  by_cases ne : i = x
  · subst x; rw [ite_eq_left (own g.free hi),diag g.free,(mem_filter.mp hi).2]
  rcases off g.free q ne with z|z <;> simp [trace,hx,z]

theorem noFull (hi : i ∈ ordinary M q P) (hx : x ∈ trace M q P i) :
    0 < loss M q x := by
  obtain ⟨a,b⟩ := mem_filter.mp hx
  rcases (g.bounded x a).eq_or_lt with u|u
  · rw [Wsym,g.meets x a u.symm i (mem_filter.mp hi).1] at b; contradiction
  exact u

theorem once (h : test M q P j) (B : Group M q P) :
    ∑ x ∈ marks (swap M) j, U M q P x B = 1 := by
  obtain ⟨i,hi,e⟩ := representative B
  have s := h.partition g.free i
  rw [(mem_filter.mp hi).2] at s
  refine Eq.trans (sum_congr rfl ?_) s
  intro x hx
  rw [U,←e]
  exact g.indic hi (h.1 hx)

theorem simple (hi : i ∈ P) (z : loss M q i ≤ 1) (f : Group M q P → ℤ) :
    ∑ B, U M q P i B * f B =
      if a : i ∈ ordinary M q P then f ⟨trace M q P i,mem_image_of_mem _ a⟩ else 0 := by
  split
  next a =>
    let A : Group M q P := ⟨trace M q P i,mem_image_of_mem _ a⟩
    rw [sum_eq_single A, (incidence A i).mpr (own g.free a),one_mul]
    · intro B _ ne
      have b : i ∉ B.val := by
        obtain ⟨x,hx,e⟩ := representative B
        intro h
        exact ne (Subtype.ext (e.symm.trans (g.agrees x hx i a (e ▸ h)).symm))
      simp [U,b]
    · simp
  next a =>
    have z' : loss M q i = 0 := by
      have := g.bounded i hi
      exact le_antisymm (by by_contra! pos; exact a (mem_filter.mpr ⟨hi,by omega⟩)) this
    apply sum_eq_zero
    intro B _
    obtain ⟨x,hx,e⟩ := representative B
    have b : i ∉ B.val := by
      rw [←e]; exact fun v => (g.noFull hx v).ne' z'
    simp [U,b]

theorem smallDegree (hi : i ∈ P) (z : loss M q i ≤ 1) :
    ∑ B, U M q P i B = loss M q i := by
  have e := g.simple hi z (fun _ => 1)
  simp only [mul_one] at e
  rw [e]
  split
  next h => exact (mem_filter.mp h).2.symm
  next h =>
    have := g.bounded i hi
    by_contra ne
    exact h (mem_filter.mpr ⟨hi,by omega⟩)

theorem count : (Fintype.card (Group M q P) : ℤ) = c := by
  obtain ⟨j,h,l⟩ := g.first
  have a := h.budget g.free g.columns
  rw [sum_congr rfl (fun x hx => (g.smallDegree (h.1 hx) (l _ hx)).symm),sum_comm,
    sum_congr rfl (fun B _ => g.once h B),sum_const,nsmul_eq_mul,card_univ,mul_one] at a
  exact a

theorem degree (hi : i ∈ P) : ∑ B, U M q P i B = loss M q i := by
  rcases le_or_gt (loss M q i) 1 with l|l
  · exact g.smallDegree hi l
  obtain ⟨j,h,ij,a⟩ := g.isolate i hi l
  have e : ∑ x ∈ marks (swap M) j, ((∑ B, U M q P x B)-loss M q x) = 0 := by
    rw [sum_sub_distrib,sum_comm,sum_congr rfl (fun B _ => g.once h B),sum_const,
      nsmul_eq_mul,card_univ,mul_one,g.count,h.budget g.free g.columns,sub_self]
  rw [sum_eq_single_of_mem i ij] at e
  · exact sub_eq_zero.mp e
  intro x hx ne
  exact sub_eq_zero.mpr (g.smallDegree (h.1 hx) (a _ hx ne))

theorem smallGram (hi : i ∈ P) (hx : x ∈ P) (z : loss M q x ≤ 1) :
    hit (U M q P) i x = W M q i x := by
  rw [hit,sum_congr rfl (fun B _ => mul_comm _ (U M q P x B)),g.simple hx z,Wsym M q i x]
  split
  next a => exact g.indic a hi
  next a =>
    have := g.bounded x hx
    exact (g.meets x hx (by by_contra ne; exact a (mem_filter.mpr ⟨hx,by omega⟩)) i hi).symm

theorem gram (hi : i ∈ P) (hx : x ∈ P) : hit (U M q P) i x = W M q i x := by
  rcases le_or_gt (loss M q x) 1 with l|l
  · exact g.smallGram hi hx l
  obtain ⟨j,h,xj,a⟩ := g.isolate x hx l
  have e : ∑ y ∈ marks (swap M) j, (hit (U M q P) i y-W M q i y) = 0 := by
    simp only [hit,sum_sub_distrib,h.partition g.free]
    rw [sum_comm]
    simp only [←mul_sum,g.once h,mul_one,g.degree hi,sub_self]
  rw [sum_eq_single_of_mem x xj] at e
  · exact sub_eq_zero.mp e
  intro y hy ne
  exact sub_eq_zero.mpr (g.smallGram hi (h.1 hy) (a _ hy ne))

end Criterion
end PlaneCompletion.Recovery
