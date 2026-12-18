module

public import PlaneCompletion.Exceptional

@[expose] public section

/-! Test columns avoiding the exceptional rows. Any other row rules out
at most one of the columns through a given row. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

def through (M : α → β → ℤ) (q : ℤ) (i : α) :=
  (intact M q).filter fun j => M i j = 1

omit [Fintype α] [Fintype β] in
theorem covers (f : Free M) (A : Finset α) (B : Finset β)
    (h : ∀ j ∈ B, ∃ x ∈ A, M x j = 1) :
    (B.card : ℤ) ≤ mass M A B := by
  rw [turn,←mul_one (B.card : ℤ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro j hj
  obtain ⟨x,hx,v⟩ := h j hj
  exact le_trans v.ge (single_le_sum (fun x _ => f.nonneg x j) hx)

omit [Fintype α] [Fintype β] in
theorem smaller (f : Free M) (A : Finset α) {B C : Finset β} (s : B ⊆ C) :
    mass M A B ≤ mass M A C :=
  sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg s (fun j _ _ => f.nonneg i j)

omit [Fintype α] in
theorem meetBound (f : Free M) (A : Finset α) (ne : i ∉ A)
    {B : Finset β} (sub : B ⊆ marks M i) : mass M A B ≤ A.card := by
  apply (smaller f A sub).trans
  rw [←mul_one (A.card : ℤ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x hx
  have e : deg M (marks M i) x = hit M i x := by
    rw [deg,marks,sum_filter,hit]
    exact sum_congr rfl fun j _ => by rcases f.bit i j with u|u <;> simp [u]
  rw [e]
  exact f.common _ (by rintro rfl; contradiction)

omit [Fintype α] [Fintype β] in
theorem avoided (f : Free M) (A : Finset α) (B : Finset β) (h : mass M A B < B.card) :
    ∃ j ∈ B, ∀ x ∈ A, M x j ≠ 1 := by
  by_contra! z
  exact (covers f A B z).not_gt h

theorem columnLoss (f : Free M) (A : Finset β) (s : A ⊆ high (swap M) q) :
    (A.card : ℤ) ≤ ((A.filter (· ∈ intact M q)).card : ℤ) + mass M (omitted M q) A := by
  let J := A.filter (· ∈ intact M q)
  have e : J ⊆ A := filter_subset _ _
  have d : ((A \ J).card : ℤ) ≤ mass M (omitted M q) A := by
    apply le_trans _ (smaller f _ (B := A \ J) sdiff_subset)
    apply covers f
    intro j hj
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    have h : ¬marks (swap M) j ⊆ retained M q :=
      fun u => b (mem_filter.mpr ⟨a,mem_filter.mpr ⟨s a,u⟩⟩)
    obtain ⟨x,hx,z⟩ := not_subset.mp h
    exact ⟨x,by simpa [retained] using z,(mem_filter.mp hx).2⟩
  rw [card_sdiff_of_subset e] at d
  change _ ≤ (J.card : ℤ) + _
  have := card_le_card e; omega

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem fixed (j : β) : ∃ i ∈ retained M q, loss M q i = 0 ∧ M i j = 1 := by
  by_contra! h
  have le : load M q j ≤ deg (swap M) (omitted M q) j := by
    rw [load,deg,deg]
    calc
      _ = ∑ i ∈ high M q ∩ omitted M q, swap M j i := by
        symm
        apply sum_subset inter_subset_left
        intro i hi ne
        have e : i ∈ retained M q := mem_sdiff.mpr ⟨mem_univ _,fun z => ne (mem_inter.mpr ⟨hi,z⟩)⟩
        exact (d.free.bit i j).resolve_right (h i e ((d.full _).mp hi))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => d.free.nonneg i j)
  linarith only [le,deg_le_card d.free.flip (omitted M q) j,d.loadBound j,d.small,d.range.order]

theorem neighbours (hi : i ∈ retained M q) :
    load (swap M) q i ≤ ((through M q i).card : ℤ) + (omitted M q).card := by
  let A := (high (swap M) q).filter fun j => M i j = 1
  have e : (A.card : ℤ) = load (swap M) q i := by
    unfold A
    rw [←sum_boole]
    exact sum_congr rfl fun j _ => by rcases d.free.bit i j with z|z <;> simp [swap,z]
  have g : A.filter (· ∈ intact M q) = through M q i := by
    ext j
    simp only [A,mem_filter,through]
    exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨b,a⟩,fun ⟨a,b⟩ => ⟨⟨(mem_filter.mp a).1,b⟩,a⟩⟩
  have u := columnLoss d.free A (show A ⊆ high (swap M) q from filter_subset _ _)
  rw [e,g] at u
  exact u.trans (add_le_add le_rfl (meetBound d.free _ (mem_sdiff.mp hi).2
    (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)))

theorem enough (hi : i ∈ retained M q) : 4*q < 9*((through M q i).card : ℤ) := by
  linarith only [d.neighbours hi,d.flip.loadBound i,d.small]

theorem upperMass (A : Finset α) (B : Finset β) :
    mass M A B ≤ (A.card : ℤ)*(q+1) := by
  apply (smaller d.free A (subset_univ B)).trans
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => sub_nonneg.mp (d.bounded i)

theorem plenty : K*(q+1) < ((intact M q).card : ℤ) := by
  have h := columnLoss d.free _ (Subset.refl (high (swap M) q))
  have eq : (high (swap M) q).filter (· ∈ intact M q) = intact M q := by
    ext j
    simp only [mem_filter]
    exact ⟨And.right,fun a => ⟨(mem_filter.mp a).1,a⟩⟩
  rw [eq] at h
  have pos : 0 < q+1 := by linarith only [d.range.order]
  linarith only [h,d.upperMass (omitted M q) (high (swap M) q),d.flip.fullCount,
    mul_lt_mul_of_pos_right d.small pos, mul_le_mul_of_nonneg_right d.range.small pos.le,
    mul_nonneg (show 0 ≤ q by linarith only [d.range.order])
      (show 0 ≤ q-9 by linarith only [d.range.order]),d.range.order]

theorem first : ∃ j, test M q (retained M q) j ∧ ∀ x ∈ marks (swap M) j, loss M q x ≤ 1 := by
  have v := mul_le_mul_of_nonneg_right (d.numberSevere.trans d.limits.2)
    (show 0 ≤ q+1 by linarith only [d.range.order])
  obtain ⟨j,h,a⟩ := avoided d.free _ _ ((d.upperMass _ _).trans_lt (v.trans_lt d.plenty))
  refine ⟨j,d.isTest h,fun x hx => ?_⟩
  by_contra! bad
  exact a x (mem_filter.mpr ⟨mem_univ _,bad⟩) (mem_filter.mp hx).2

theorem isolate (hi : i ∈ retained M q) :
    ∃ j, test M q (retained M q) j ∧ i ∈ marks (swap M) j ∧
    ∀ x ∈ marks (swap M) j, x ≠ i → loss M q x ≤ 1 := by
  have h := meetBound d.free ((severe M q).erase i) (notMem_erase i _)
    (show through M q i ⊆ marks M i from fun j a => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩)
  have z : (((severe M q).erase i).card : ℤ) < (through M q i).card := by
    have := card_le_card (erase_subset i (severe M q))
    have := d.numberSevere; have := d.limits.2; have := d.enough hi; have := d.range.small
    omega
  obtain ⟨j,hj,a⟩ := avoided d.free _ _ (h.trans_lt z)
  obtain ⟨u,v⟩ := mem_filter.mp hj
  refine ⟨j,d.isTest u,mem_filter.mpr ⟨mem_univ _,v⟩,fun x hx ne => ?_⟩
  by_contra! bad
  exact a x (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,bad⟩⟩) (mem_filter.mp hx).2

end Dense
end PlaneCompletion.Recovery
