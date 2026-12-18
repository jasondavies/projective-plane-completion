module

public import PlaneCompletion.OneSided

@[expose] public section

/-! The example following Theorem 3. A ternary character sum gives the
special obstruction we need, without assuming the Bruck–Ryser theorem.
Use 𝔽₁₃ for the sums because 3 has order three there, so no power of 3 is −1. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Ternary

abbrev K := ZMod 3
abbrev R := ZMod 13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def χ (a : K) : R := 3^a.val

theorem add : ∀ a b, χ (a+b) = χ a * χ b := by decide
theorem zero : χ 0 = 1 := by decide
theorem orth : ∀ a : K, (∑ x, χ (a*x)) = if a = 0 then 3 else 0 := by decide
theorem gauss : ∀ a : K, (∑ x, χ (x^2+x*a)) = 7*χ (-(a^2)) := by decide
theorem dual : (∑ x : K, χ (-(x^2))) = 6 := by decide

variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] in
theorem sumχ (s : Finset α) (v : α → K) : χ (∑ i ∈ s, v i) = ∏ i ∈ s, χ (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,add,ih]

theorem factor (f : α → K → K) :
    (∑ v : α → K, χ (∑ i, f i (v i))) = ∏ i, ∑ x, χ (f i x) := by
  simp_rw [sumχ]
  exact (Fintype.prod_sum (κ := fun _ : α => K) (fun i x => χ (f i x))).symm

theorem orthogonal (v : α → K) :
    (∑ y : α → K, χ (∑ i, v i * y i)) = if v = 0 then 3^Fintype.card α else 0 := by
  rw [factor (fun i x => v i * x)]
  simp_rw [orth]
  split
  · rename_i e; simp [e]
  · rename_i e
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact e (funext h)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem quadratic (v : α → K) :
    (∑ x : α → K, χ (∑ i, (x i ^ 2 + x i * v i))) =
      7^Fintype.card α * χ (-(∑ i, v i ^ 2)) := by
  rw [factor (fun i y => y^2+y*v i)]
  simp_rw [gauss]
  rw [prod_mul_distrib,prod_const,card_univ,←sumχ, sum_neg_distrib]

/-- Translating one coordinate makes the sum of the coordinates uniform. -/
theorem uniform (j : α) :
    3 * (∑ y : α → K, χ (-((∑ i, y i)^2))) = 3^Fintype.card α * 6 := by
  let δ (a : K) (i : α) : K := if j = i then a else 0
  have shift (a : K) : (∑ y : α → K, χ (-((∑ i, y i)^2))) =
      ∑ y : α → K, χ (-((a+∑ i, y i)^2)) := by
    rw [←Equiv.sum_comp (Equiv.addLeft (δ a)) (fun y => χ (-((∑ i, y i)^2)))]
    simp [δ,sum_add_distrib]
  have h := sum_congr (s₁ := (univ : Finset K)) rfl (fun a _ => shift a)
  rw [sum_comm (f := fun a (y : α → K) => χ (-((a+∑ i, y i)^2)))] at h
  have e (y : α → K) : (∑ a, χ (-((a+∑ i, y i)^2))) = 6 :=
    (Equiv.sum_comp (Equiv.addRight (∑ i, y i)) (fun a => χ (-(a^2)))).trans dual
  simp only [e,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,K,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

def action (M : α → β → ℤ) : (α → K) →ₗ[K] (β → K) where
  toFun x j := ∑ i, (M i j : K)*x i
  map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum,mul_left_comm]

theorem adjoint (M : α → β → ℤ) (x : α → K) (y : β → K) :
    ∑ j, action M x j * y j = ∑ i, x i * action (swap M) y i := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,swap,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Evaluate the same character sum first in y and then in x. The first
evaluation counts the kernel because its quadratic form vanishes. -/
theorem obstruction (M : α → β → ℤ) (j : β) (sz : Fintype.card α % 12 = 7)
    (isotropic : ∀ x, action M x = 0 → ∑ i, x i ^ 2 = 0)
    (form : ∀ y, ∑ i, action (swap M) y i ^ 2 = (∑ l, y l)^2) : False := by
  let f (x : α → K) (y : β → K) := χ ((∑ i, x i ^ 2) + ∑ l, action M x l * y l)
  let V := LinearMap.ker (action M)
  have lhs (x : α → K) :
      ∑ y, f x y = if x ∈ V then (3:R)^Fintype.card β else 0 := by
    unfold f
    simp_rw [add,←mul_sum,orthogonal]
    by_cases h : action M x = 0
    · simp [V,LinearMap.mem_ker,h,isotropic x h,zero]
    simp [V,LinearMap.mem_ker,h]
  have rhs (y : β → K) :
      ∑ x, f x y = (7:R)^Fintype.card α * χ (-((∑ l, y l)^2)) := by
    unfold f
    simp_rw [adjoint,←sum_add_distrib]
    rw [quadratic,form]
  have e := sum_comm (s := univ) (t := univ) (f := f)
  simp_rw [lhs,rhs] at e
  rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_sum] at e
  have size : (univ.filter (fun x => x ∈ V)).card = 3^Module.finrank K V := by
    rw [←Fintype.card_subtype,Module.card_eq_pow_finrank (K := K)]
    rw [ZMod.card]
  have sev : (7:R)^Fintype.card α = 6 := by
    rw [←Nat.mod_add_div (Fintype.card α) 12,sz,pow_add,pow_mul,
      show (7:R)^12 = 1 by decide,one_pow,mul_one]
    decide
  rw [size,Nat.cast_pow,Nat.cast_ofNat,sev] at e
  have cancel : (3:R)^Module.finrank K V = -1 := by
    apply mul_right_cancel₀ (show (3:R)^Fintype.card β ≠ 0 from pow_ne_zero _ (by decide))
    apply mul_left_cancel₀ (show (3:R) ≠ 0 by decide)
    rw [e,mul_left_comm,uniform j]
    rw [neg_one_mul,mul_comm _ (6:R),←mul_assoc,show (6:R)*6 = -3 by decide]
    ring
  have eq : ((3:R)^Module.finrank K V)^3 = 1 := by
    rw [←pow_mul,mul_comm,pow_mul,show (3:R)^3 = 1 by decide,one_pow]
  rw [cancel] at eq
  exact (by decide : (-1:R)^3 ≠ 1) eq

variable {q : ℤ} {M : α → β → ℤ}

/-- Integer Gram identity. Working over the integers first allows us to
divide out a single factor of 3 before reduction. -/
theorem norm (p : Plane q M univ univ) (v : α → ℤ) :
    ∑ j, (∑ i, M i j * v i)^2 = q * (∑ i, v i ^ 2) + (∑ i, v i)^2 := by
  have dot (i k : α) : (∑ j, M i j * M k j) = 1 + if i = k then q else 0 := by
    by_cases ne : i = k
    · subst k
      rw [ite_eq_left rfl,add_comm,←p.row i (mem_univ _)]
      apply sum_congr rfl
      intro j _
      rcases p.free.bit i j with z|z <;> simp [z]
    rw [ite_eq_right ne,add_zero]
    apply le_antisymm (p.free.common _ ne)
    obtain ⟨j,hj,a,b⟩ := p.join (mem_univ _) (mem_univ _) ne
    have le := single_le_sum (f := fun j => M i j * M k j)
      (fun j _ => mul_nonneg (p.free.nonneg i j) (p.free.nonneg k j)) hj
    simpa [a,b] using le
  have atRow (i : α) :
      ∑ j, M i j * (∑ k, M k j * v k) = (∑ k, v k) + q*v i := by
    simp only [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp only [←sum_mul,dot,add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,
      sum_ite_eq,mem_univ,ite_true]
  calc
    _ = ∑ i, v i * ∑ j, M i j * (∑ k, M k j * v k) := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset α)) (t := (univ : Finset β))]
      apply sum_congr rfl
      intro j _
      rw [sq,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp_rw [atRow,mul_add,sum_add_distrib,←sum_mul]
      rw [sq (∑ i, v i),add_comm]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring

def lift (x : α → K) (i : α) : ℤ := (x i).val

omit [Fintype α] in
@[simp] theorem cast_lift (x : α → K) (i : α) : (lift x i : K) = x i := by
  simp [lift]

theorem form (p : Plane q M univ univ) (hq : q % 36 = 6) (x : α → K) :
    ∑ j, action M x j ^ 2 = (∑ i, x i)^2 := by
  have h : (q : K) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q 3).mpr (by norm_num; omega)
  have e := congrArg (fun z : ℤ => (z : K)) (norm p (lift x))
  simpa [action,h] using e

theorem isotropic (p : Plane q M univ univ) (hq : q % 36 = 6)
    (x : α → K) (hx : action M x = 0) : ∑ i, x i ^ 2 = 0 := by
  have a := form p hq x
  rw [hx] at a
  have z : ∑ i, x i = 0 := by simpa using a.symm
  have nine (n : ℤ) (h : (n : K) = 0) : 9 ∣ n^2 := by
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp h
    exact ⟨k^2,by rw [hk]; norm_num; ring⟩
  have d : (9:ℤ) ∣ ∑ j, (∑ i, M i j * lift x i)^2 := by
    apply Finset.dvd_sum
    intro j _
    apply nine
    simpa [action] using congrFun hx j
  rw [norm p] at d
  have u := nine (∑ i, lift x i) (by simpa)
  have w := (dvd_add_left u).mp d
  let s := ∑ i, lift x i ^ 2
  have k : q = 36 * (q/36) + 6 := by omega
  have v : (9:ℤ) ∣ 6 * s := by
    apply (dvd_add_right (show (9:ℤ) ∣ 36 * (q/36) * s from ⟨4 * (q/36) * s,by ring⟩)).mp
    rw [←add_mul,←k]
    exact w
  have e : (s : K) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mpr (by norm_num; omega)
  simpa [s] using e

end PlaneCompletion.Ternary

namespace PlaneCompletion
variable {q : ℤ}

/-- The order family in the example after Theorem 3. Only this special
case of the Bruck–Ryser obstruction is needed. -/
theorem noPlaneSixMod36 (hq : 2 ≤ q) (h : q % 36 = 6) : ¬ HasPlane q := by
  rintro ⟨α,β,M,A,B,p⟩
  let R : A → B → ℤ := fun i j => M i.val j.val
  have pr : Plane q R univ univ := by
    refine ⟨⟨fun _ _ => p.free.bit _ _,?_⟩,by simpa using p.rows,by simpa using p.cols,?_,?_⟩
    · intro i k j l ne w x y z
      exact Subtype.ext (p.free.rect (i := i.val) (i' := k.val) (j := j.val) (j' := l.val)
        (fun e => ne (Subtype.ext e)) w x y z)
    · intro i _
      change ∑ j ∈ B.attach, M i.val j.val = _
      rw [sum_attach]
      exact p.row i i.property
    · intro j _
      change ∑ i ∈ A.attach, M i.val j.val = _
      rw [sum_attach A (fun i => M i j.val)]
      exact p.col j j.property
  obtain ⟨j,hj⟩ := p.flip.point hq
  have sz : Fintype.card A % 12 = 7 := by
    have eq : planeSize q = 12*(108*(q/36)^2 + 39*(q/36) + 3) + 7 := by
      have e : q = 36*(q/36)+6 := by omega
      unfold planeSize
      linear_combination (q + 36*(q/36)+7) * e
    rw [Fintype.card_coe]
    have := p.rows
    omega
  exact Ternary.obstruction R ⟨j,hj⟩ sz (Ternary.isotropic pr h) (Ternary.form pr.flip h)

theorem sixMod36Gap (hq : 2 ≤ q) (h : q % 36 = 6) :
    Upper (planeSize q) ((q+1)*planeSize q - q) := by
  exact noPlaneGap hq (noPlaneSixMod36 hq h)

end PlaneCompletion
