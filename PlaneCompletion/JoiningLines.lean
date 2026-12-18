module

public import PlaneCompletion.Pencils

@[expose] public section

/-! The de Bruijn–Erdős argument needed for the short rows. In a noncollinear
set the point-by-line incidence matrix has row Gram matrix J plus a strictly
positive diagonal. Work over ℚ so the argument is independent of the plane. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide

theorem gramBound {α β : Type} [Fintype α] [Fintype β] (M : α → β → ℚ)
    (diag : ∀ i, 1 < ∑ j, M i j * M i j)
    (off : ∀ i k, i ≠ k → ∑ j, M i j * M k j = 1) :
    Fintype.card α ≤ Fintype.card β := by
  let D (i) := (∑ j, M i j * M i j) - 1
  let A : (α → ℚ) →ₗ[ℚ] (β → ℚ) :=
    { toFun := fun v j => ∑ i, M i j * v i
      map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum,mul_left_comm] }
  have coeff (i k : α) : ∑ j, M i j * M k j = 1 + if i = k then D i else 0 := by
    by_cases e : i = k
    · subst k; simp [D]
    simp [e,off i k e]
  have ker (v : α → ℚ) (z : A v = 0) : v = 0 := by
    have eq (i : α) : (∑ k, v k) + D i * v i = 0 := by
      have h : ∑ j, M i j * A v j = 0 := by simp [z]
      change (∑ j, M i j * ∑ k, M k j * v k) = 0 at h
      simp only [mul_sum,←mul_assoc] at h
      rw [sum_comm] at h
      simp only [←sum_mul,coeff,add_mul,one_mul,ite_mul,zero_mul,
        sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at h
      exact h
    have pos (i : α) : 0 < D i := sub_pos.mpr (diag i)
    have nn (i : α) (_ : i ∈ univ) : 0 ≤ D i * v i ^ 2 :=
      mul_nonneg (pos i).le (sq_nonneg _)
    have e : ∑ i, ((∑ k, v k)*v i + D i * v i ^ 2) = 0 := by
      apply sum_eq_zero; intro i _
      linear_combination v i * eq i
    rw [sum_add_distrib,←mul_sum,←sq] at e
    have zero : ∑ i, D i * v i ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (∑ k, v k)]) (sum_nonneg nn)
    funext i
    have b := (sum_eq_zero_iff_of_nonneg nn).mp zero i (mem_univ _)
    simpa [(pos i).ne'] using b
  have inj : Injective A := by
    intro u v e
    exact sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

/-- Fewer joining lines than points force collinearity. Extra lines meeting
the set in at most one point are allowed. -/
theorem collinear {β : Type} {S : Finset β} {F : Finset (Finset β)}
    (h : Linear F) (sz : 1 < S.card) (few : F.card < S.card)
    (join : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L) :
    ∃ L ∈ F, S ⊆ L := by
  by_contra! bad
  let M (x : S) (L : F) : ℚ := if x.val ∈ L.val then 1 else 0
  have diag (x : S) : 1 < ∑ L, M x L * M x L := by
    obtain ⟨y,hy,ne⟩ := exists_mem_ne sz x.val
    obtain ⟨L,hl,hx,_⟩ := join x x.property y hy ne.symm
    obtain ⟨z,hz,nz⟩ := not_subset.mp (bad L hl)
    obtain ⟨K,hk,a,b⟩ := join x x.property z hz (by rintro rfl; contradiction)
    let u : F := ⟨L,hl⟩
    let v : F := ⟨K,hk⟩
    have ne' : u ≠ v := by
      intro eq
      have e : L = K := congrArg Subtype.val eq
      exact nz (e.symm ▸ b)
    have le := sum_le_sum_of_subset_of_nonneg (f := fun J => M x J * M x J)
      (subset_univ ({u,v} : Finset F)) (fun _ _ _ => mul_self_nonneg _)
    apply lt_of_lt_of_le _ le
    rw [sum_pair ne']
    norm_num [M,u,v,hx,a]
  have off (x y : S) (ne : x ≠ y) : ∑ L, M x L * M y L = 1 := by
    obtain ⟨L,hl,a,b⟩ := join x x.property y y.property (fun e => ne (Subtype.ext e))
    let u : F := ⟨L,hl⟩
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · simp [M,u,a,b]
    intro v _ nv
    have no : x.val ∈ v.val → y.val ∉ v.val := by
      intro c d
      have m := h hl v.property (fun e => nv (Subtype.ext e.symm))
      exact ne (Subtype.ext (card_le_one.mp m x (mem_inter.mpr ⟨a,c⟩)
        y (mem_inter.mpr ⟨b,d⟩)))
    by_cases c : x.val ∈ v.val
    · simp [M,no c]
    simp [M,c]
  have bound := gramBound M diag off
  rw [Fintype.card_coe,Fintype.card_coe] at bound
  exact few.not_ge bound

end PlaneCompletion.OneSide
