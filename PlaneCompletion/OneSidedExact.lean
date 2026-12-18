module

public import PlaneCompletion.Obstruction
public import PlaneCompletion.Rectangles

@[expose] public section

/-! The sharp completion threshold on N columns and the exact values at
all row counts from q² to N whenever a plane exists. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

variable {m n : ℤ} {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}

/-- Crossing the affine bound forces more than q²+1 rows and a unique
completion, even allowing both label sets to change. -/
theorem oneSidedThreshold (hq : 2 ≤ q) (lim : m ≤ planeSize q)
    (f : Free M) (a : (Fintype.card α : ℤ) = m) (v : (Fintype.card β : ℤ) = planeSize q)
    (ex : q*m + q^2+1 < mass M univ univ) :
    q^2+1 < m ∧ UniqueCompletion q M := by
  have large : q^2+1 < m := by
    by_contra! h
    have z := smallBound f hq v univ (by rw [card_univ,a]; exact h)
    rw [card_univ,a] at z
    omega
  refine ⟨large,allColumns (b := planeSize q-m) (t := m-(q^2+1)-1) hq
    (by omega) (by omega) (by unfold planeSize; omega) f (by omega) v ?_⟩
  rw [sub_sub_cancel]
  linarith only [show q*m+q^2+1+1 ≤ mass M univ univ by omega]

/-- An array above the threshold has at most q+1 marks in every row. -/
theorem oneSidedDichotomy (hq : 2 ≤ q) (lim : m ≤ planeSize q)
    {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
    (f : Free M) (a : (A.card : ℤ) = m) (v : (B.card : ℤ) = planeSize q) :
    mass M A B ≤ q*m+q^2+1 ∨ (q^2+1 < m ∧ HasPlane q ∧ mass M A B ≤ (q+1)*m) := by
  by_cases z : mass M A B ≤ q*m+q^2+1
  · exact Or.inl z
  have free := restrictFree f A B
  have s : (Fintype.card A : ℤ) = m := by simpa using a
  obtain ⟨big,γ,δ,_,_,N,i,j,p,_⟩ :=
    oneSidedThreshold hq lim free s (by simpa using v) (by rw [restrictMass]; omega)
  have each (x : A) (_ : x ∈ univ) : deg (restrict M A B) univ x ≤ q+1 := by
    have e := p.extra free x
    unfold loss at e; omega
  have u := sum_le_sum each
  rw [←mass,restrictMass,sum_const,nsmul_eq_mul,card_univ,s,mul_comm] at u
  exact Or.inr ⟨big,⟨γ,δ,N,univ,univ,p.plane⟩,u⟩

theorem oneSidedUpper (hq : 2 ≤ q) (lim : m ≤ planeSize q) :
    RectUpper m (planeSize q) (q*m+max m (q^2+1)) := by
  intro α β M A B f a v
  rcases oneSidedDichotomy hq lim f a v with z|⟨_,_,z⟩
  · linarith only [z,le_max_right m (q^2+1)]
  · linarith only [z,le_max_left m (q^2+1)]

theorem oneSidedGap (hq : 2 ≤ q) (lim : m ≤ planeSize q) (no : ¬HasPlane q) :
    RectUpper m (planeSize q) (q*m+q^2+1) := by
  intro _ _ _ _ _ f a v
  exact (oneSidedDichotomy hq lim f a v).resolve_right (fun w => no w.2.1)

theorem sharpThreshold (hq : 2 ≤ q) (lo : q^2 ≤ m) (hi : m ≤ planeSize q)
    (p : HasPlane q) : Obstruction q (planeSize q-m) 0 (q*m+q^2+1) := by
  have u := oneSideObstruction hq p (sub_nonneg.mpr hi) (by unfold planeSize; omega)
  rw [show (q+1)*(planeSize q-(planeSize q-m))-(q-(planeSize q-m)) = q*m+q^2+1 by
    unfold planeSize; ring] at u
  exact u

/-- For q² ≤ m ≤ N a plane gives the upper envelope everywhere.
The endpoint q² uses the extra singleton column. -/
theorem oneSidedExact (hq : 2 ≤ q) (lo : q^2 ≤ m) (hi : m ≤ planeSize q)
    (p : HasPlane q) : RectExact m (planeSize q) (q*m+max m (q^2+1)) := by
  have cap := oneSidedUpper hq hi
  refine ⟨cap,?_⟩
  rcases lo.eq_or_lt with z|z
  · obtain ⟨α,β,_,_,M,f,u,v,w,_⟩ := sharpThreshold hq lo hi p
    have a : ((univ : Finset α).card : ℤ) = m := by
      rw [card_univ,u,side,planeSize]; ring
    have b : ((univ : Finset β).card : ℤ) = planeSize q := by
      rw [card_univ,v,side,planeSize,sub_zero]
    refine ⟨_,_,M,univ,univ,f,a,b,le_antisymm (cap M _ _ f a b) ?_⟩
    rw [max_eq_right (by omega : m ≤ q^2+1)]
    linarith only [w]
  have m0 : 0 ≤ m := le_trans (sq_nonneg q) lo
  obtain ⟨_,h,_⟩ := bestExists (b := planeSize q-m) (c := 0) p
    (by omega) (by decide) (by omega) (by omega)
  obtain ⟨_,_,M,A,B,f,u,v,w⟩ := h.delete
  have eq := h.size
  simp only [mul_zero] at eq
  unfold side at u v
  unfold planeSize at u hi ⊢
  refine ⟨_,_,M,A,B,f,by omega,by omega,?_⟩
  rw [max_eq_left (by omega : q^2+1 ≤ m),w,baseline]
  linarith only [eq.1,eq.2]

theorem affineExact (hq : 2 ≤ q) (p : HasPlane q) :
    RectExact (q^2) (planeSize q) ((q+1)*q^2+1) := by
  have h := oneSidedExact hq le_rfl (by unfold planeSize; omega) p
  rw [max_eq_right (by omega : q^2 ≤ q^2+1),
    show q*q^2+(q^2+1) = (q+1)*q^2+1 by ring] at h
  exact h

end PlaneCompletion.Recovery
