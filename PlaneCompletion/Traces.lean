module

public import PlaneCompletion.OneSided
public import PlaneCompletion.Leave
public import PlaneCompletion.Geometry

@[expose] public section

/-! Missing pairs on an arbitrary set of rows. A test column has full
degree, keeps all its marks and meets every other column. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
  {P : Finset α} {q c : ℤ} {i x : α} {j : β}

def loss (M : α → β → ℤ) (q : ℤ) (i : α) := q+1-deg M univ i

def trace (M : α → β → ℤ) (q : ℤ) (P : Finset α) (i : α) :=
  P.filter fun x => W M q i x = 1

def ordinary (M : α → β → ℤ) (q : ℤ) (P : Finset α) :=
  P.filter fun x => loss M q x = 1

def groups (M : α → β → ℤ) (q : ℤ) (P : Finset α) :=
  (ordinary M q P).image (trace M q P)

abbrev Group (M : α → β → ℤ) (q : ℤ) (P : Finset α) := ↥(groups M q P)

def U (M : α → β → ℤ) (q : ℤ) (P : Finset α) (i : α) (B : Group M q P) : ℤ :=
  if i ∈ B.val then 1 else 0

def test (M : α → β → ℤ) (q : ℤ) (P : Finset α) (j : β) : Prop :=
  marks (swap M) j ⊆ P ∧ ∀ k, W (swap M) q j k = 0

omit [Fintype α] in
theorem diag (f : Free M) (q : ℤ) (i : α) : W M q i i = loss M q i := by
  have e : hit M i i = deg M univ i := by
    apply sum_congr rfl
    intro j _
    rcases f.bit i j with z|z <;> simp [z]
  simp [W,loss,e,add_comm]

omit [Fintype α] in
theorem off (f : Free M) (q : ℤ) (ne : i ≠ x) :
    W M q i x = 0 ∨ W M q i x = 1 := by
  have a : 0 ≤ hit M i x := sum_nonneg fun j _ => mul_nonneg (f.nonneg _ _) (f.nonneg _ _)
  have b : hit M i x ≤ 1 := f.common _ ne
  simp only [W,ne,ite_false]
  omega

omit [Fintype α] in
theorem meet_iff (f : Free M) (q : ℤ) (ne : i ≠ x) :
    W M q i x = 0 ↔ ∃ j, M i j = 1 ∧ M x j = 1 := by
  simp only [W,ne,ite_false,add_zero]
  constructor
  · intro e
    by_contra! bad
    have z : hit M i x = 0 := by
      apply sum_eq_zero
      intro j _
      rcases f.bit i j with v|v <;> rcases f.bit x j with u|u <;> simp [v,u]
      exact bad j v u
    omega
  · rintro ⟨j,u,v⟩
    have a : M i j * M x j ≤ hit M i x :=
      single_le_sum (fun k _ => mul_nonneg (f.nonneg _ k) (f.nonneg _ k)) (mem_univ j)
    rw [u,v,one_mul] at a
    have b : hit M i x ≤ 1 := f.common _ ne
    omega

omit [Fintype α] in
theorem nonneg (f : Free M) (h : 0 ≤ loss M q i) (x : α) : 0 ≤ W M q i x := by
  by_cases ne : i = x
  · subst x; rwa [diag f]
  rcases off f q ne with e|e <;> omega

theorem commute (M : α → β → ℤ) (q : ℤ) (i : α) (j : β) :
    (∑ t, W M q i t * M t j) =
      (∑ u, M i u * W (swap M) q u j) + loss M q i - loss (swap M) q j := by
  have aux : ∑ t, hit M i t * M t j = ∑ u, M i u * hit (swap M) u j := by
    unfold hit
    simp only [sum_mul, mul_sum,swap,mul_assoc]
    rw [sum_comm]
  simp only [W,sub_mul,add_mul,one_mul,mul_sub,mul_add,mul_one,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,aux]
  unfold loss deg
  simp only [swap]
  ring

theorem lossSum (M : α → β → ℤ) (q : ℤ) (i : α) :
    (∑ j, M i j * loss (swap M) q j) =
      (∑ x, W M q i x) + (q+1)*deg M univ i - (Fintype.card α : ℤ) - q := by
  have e : ∑ x, hit M i x = ∑ j, M i j * deg (swap M) univ j := by
    unfold hit deg; rw [sum_comm]; simp [mul_sum,swap]
  simp only [W,loss,mul_sub,sum_sub_distrib,sum_add_distrib,←sum_mul,e,sum_const,
    sum_ite_eq,mem_univ,ite_true,card_univ,nsmul_eq_mul]
  unfold deg; ring

theorem test.partition (h : test M q P j) (f : Free M) (i : α) :
    ∑ x ∈ marks (swap M) j, W M q i x = loss M q i := by
  have z : loss (swap M) q j = 0 := (diag f.flip q j).symm.trans (h.2 j)
  have b (k : β) : W (swap M) q k j = 0 := (Wsym _ _ _ _).trans (h.2 k)
  have e := commute M q i j
  simp only [b,mul_zero,sum_const_zero,zero_add,z,sub_zero] at e
  rw [marks,sum_filter,←e]
  apply sum_congr rfl
  intro x _
  rcases f.bit x j with v|v <;> simp [swap,v]

theorem test.budget (h : test M q P j) (f : Free M)
    (n : (Fintype.card β : ℤ) = planeSize q-c) :
    ∑ x ∈ marks (swap M) j, loss M q x = c := by
  have z := (diag f.flip q j).symm.trans (h.2 j)
  unfold loss at z
  have e := lossSum (swap M) q j
  rw [sum_eq_zero (fun k _ => h.2 k),n,planeSize,show deg (swap M) univ j = q+1 by omega] at e
  rw [marks,sum_filter]
  calc
    _ = ∑ x, swap M j x * loss M q x := by
      apply sum_congr rfl
      intro x _
      rcases f.flip.bit j x with v|v <;> simp [v]
    _ = c := by rw [show swap (swap M) = M from rfl] at e; linarith

end PlaneCompletion.Recovery
