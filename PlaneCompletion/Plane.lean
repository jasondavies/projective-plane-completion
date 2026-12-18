module

public import PlaneCompletion.Counts
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open Finset Function
namespace PlaneCompletion

def Upper (n z : ℤ) : Prop :=
  ∀ ⦃α β : Type⦄ (M : α → β → ℤ) (A : Finset α) (B : Finset β), Free M →
    (A.card : ℤ) = n → (B.card : ℤ) = n → mass M A B ≤ z

def side (q r : ℤ) := q^2+q+1-r
def bound (q r z : ℤ) := (q+1)*(q^2+q+1-2*r)+z
def planeSize (s : ℤ) := s^2+s+1

abbrev high {α β : Type} [Fintype α] [Fintype β] (M : α → β → ℤ) (q : ℤ) := heavy M univ univ q
abbrev low {α β : Type} [Fintype α] [Fintype β] (M : α → β → ℤ) (q : ℤ) := light M univ univ q

def Attains (n e : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β),
    Free M ∧ (A.card : ℤ) = n ∧ (B.card : ℤ) = n ∧ mass M A B = e

def Exact (n e : ℤ) := Upper n e ∧ Attains n e

/-- Finite incidence form of a projective plane. -/
structure Plane {α β : Type} (q : ℤ) (M : α → β → ℤ) (A : Finset α) (B : Finset β) : Prop where
  free : Free M
  rows : (A.card : ℤ) = planeSize q
  cols : (B.card : ℤ) = planeSize q
  row : ∀ i ∈ A, deg M B i = q+1
  col : ∀ j ∈ B, deg (swap M) A j = q+1

variable {α β : Type} {q s r z : ℤ} {M : α → β → ℤ} {A P : Finset α} {B T : Finset β}

/-- The pair count at the plane bound forces all degrees. -/
private theorem Free.exactDegrees (f : Free M) (hq : 0 ≤ q)
    (a : (A.card : ℤ) = planeSize q) (b : (B.card : ℤ) = planeSize q)
    (e : planeSize q * (q+1) ≤ mass M A B) (i : α) (hi : i ∈ A) :
    deg M B i = q+1 := by
  let d := deg M B
  have pairs : ∑ x ∈ A, d x * (d x - 1) ≤ planeSize q * (planeSize q - 1) := by
    rw [←b]
    exact f.flip.cross _ (Subset.refl _)
  have eq : ∑ x ∈ A, (d x - (q+1))^2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    have id (x) : (d x - (q+1))^2 = d x * (d x-1) - (2*q+1)*d x + (q+1)^2 := by ring
    have m : planeSize q * (q+1) ≤ ∑ x ∈ A, d x := e
    simp_rw [id]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,a]
    unfold planeSize at *
    linarith only [pairs,mul_le_mul_of_nonneg_left m (show 0 ≤ 2*q+1 by omega)]
  have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq i hi
  exact sub_eq_zero.mp (by simpa using z : d i - (q+1) = 0)

theorem Free.planeAt (f : Free M) (hq : 0 ≤ q)
    (a : (A.card : ℤ) = planeSize q) (b : (B.card : ℤ) = planeSize q)
    (e : planeSize q * (q+1) ≤ mass M A B) : Plane q M A B :=
  ⟨f,a,b,f.exactDegrees hq a b e,f.flip.exactDegrees hq b a (by rwa [← turn])⟩

theorem Plane.delete [DecidableEq α] [DecidableEq β] (g : Plane q M A B)
    (hp : P ⊆ A) (ht : T ⊆ B) (cp : (P.card : ℤ) = r) (ct : (T.card : ℤ) = r)
    (he : mass M P T = z) :
    ((A \ P).card : ℤ) = side q r ∧ ((B \ T).card : ℤ) = side q r ∧
    mass M (A \ P) (B \ T) = bound q r z := by
  have ep : mass M P B = r*(q+1) := by
    unfold mass
    rw [sum_congr rfl (fun i hi => g.row i (hp hi)),sum_const,nsmul_eq_mul,cp]
  have ea : mass M A B = planeSize q*(q+1) := by
    unfold mass
    rw [sum_congr rfl g.row,sum_const,nsmul_eq_mul,g.rows]
  have et : mass M A T = r*(q+1) := by
    rw [turn]
    unfold mass
    rw [sum_congr rfl (fun j hj => g.col j (ht hj)),sum_const,nsmul_eq_mul,ct]
  refine ⟨?_,?_,?_⟩
  · rw [card_sdiff_of_subset hp, Int.natCast_sub (card_le_card hp),g.rows,cp]; rfl
  · rw [card_sdiff_of_subset ht, Int.natCast_sub (card_le_card ht),g.cols,ct]; rfl
  · have sub (U : Finset β) : mass M (A \ P) U = mass M A U - mass M P U :=
      sum_sdiff_eq_sub hp
    have sub' (V : Finset α) : mass M V (B \ T) = mass M V B - mass M V T := by
      rw [turn, turn M V B, turn M V T]
      exact sum_sdiff_eq_sub ht
    rw [sub, sub', sub',ea,ep,et,he]
    unfold bound planeSize; ring

theorem Plane.lower (g : Plane q M A B)
    (hp : P ⊆ A) (ht : T ⊆ B) (cp : (P.card : ℤ) = r) (ct : (T.card : ℤ) = r)
    (he : mass M P T = z) : Attains (side q r) (bound q r z) := by
  classical
  exact ⟨α,β,M,A \ P,B \ T,g.free,g.delete hp ht cp ct he⟩

namespace Coord
abbrev Idx (F : Type) := (F × F) ⊕ Option F
variable {F : Type} [Field F]

def incident : Idx F → Idx F → Prop
  | .inl (x,y), .inl (u,v) => y+v = x*u
  | .inl (x,_), .inr (some a) => x = a
  | .inr (some a), .inl (u,_) => u = a
  | .inr _, .inr none => True
  | .inr none, .inr _ => True
  | _, _ => False

noncomputable def entry (p l : Idx F) : ℤ := by
  classical
  exact if incident p l then 1 else 0

@[simp] theorem mark (p l : Idx F) : entry p l = 1 ↔ incident p l := by
  classical
  simp [entry]

theorem symm (p l : Idx F) : entry p l = entry l p := by
  rcases p with ⟨x,y⟩|(_|a) <;> rcases l with ⟨u,v⟩|(_|b) <;>
    simp [entry, incident, add_comm,mul_comm] <;> grind

theorem unique {p p' l l' : Idx F} (ne : p ≠ p')
    (a : incident p l) (b : incident p' l) (c : incident p l') (d : incident p' l') :
    l = l' := by
  rcases p with ⟨x,y⟩|(_|t) <;> rcases p' with ⟨x',y'⟩|(_|t') <;>
    rcases l with ⟨u,v⟩|(_|w) <;> rcases l' with ⟨u',v'⟩|(_|w') <;>
    simp [incident] at * <;> grind

theorem free : Free (entry (F := F)) where
  bit p l := by unfold entry; split <;> simp
  rect h a b c d := unique h ((mark _ _).mp a) ((mark _ _).mp b)
    ((mark _ _).mp c) ((mark _ _).mp d)

variable [Fintype F]
theorem degree (p : Idx F) : deg entry univ p = (Fintype.card F : ℤ)+1 := by
  classical
  unfold deg
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type,Fintype.sum_option]
  rcases p with ⟨x,y⟩|(_|t)
  · simp [entry,incident,show ∀ u v : F, y+v = x*u ↔ v = x*u-y from fun u v => by grind]
    rw [sum_eq_single x] <;> simp_all [eq_comm]
  · simp [entry,incident, add_comm]
  · rw [sum_comm]
    simp [entry,incident]
    conv_rhs => rw [← mul_one (Fintype.card F : ℤ), ← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_congr rfl; intro j _; rw [sum_eq_single t] <;> simp_all

theorem plane : Plane (Fintype.card F : ℤ) (entry (F := F)) univ univ := by
  have sz : ((univ : Finset (Idx F)).card : ℤ) = planeSize (Fintype.card F : ℤ) := by
    simp [Idx,planeSize,Fintype.card_sum,Fintype.card_prod]; ring
  refine ⟨free,sz,sz,fun i _ => degree i,?_⟩
  intro j _
  rw [← degree j]
  exact sum_congr rfl fun i _ => symm i j

end Coord
end PlaneCompletion
