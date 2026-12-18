module

public import PlaneCompletion.CubicBlock

@[expose] public section

/-! Appending a singleton column gives an obstruction to extending
completion statements by their mark threshold alone. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

variable {α β : Type} {M : α → β → ℤ} {e : ℤ}

/-- At least this many marks, but no embedding even with further old marks. -/
def Obstruction (q b c z : ℤ) : Prop :=
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (M : α → β → ℤ),
    Free M ∧ (Fintype.card α : ℤ) = side q b ∧ (Fintype.card β : ℤ) = side q c ∧
      z ≤ mass M univ univ ∧
      ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
        ¬ IntoPlane q M N f g

private def appendPoint (M : α → β → ℤ) (i : α) (x : α) : Option β → ℤ
  | none => if x = i then 1 else 0
  | some j => M x j

private theorem freeAppend (f : Free M) (i : α) : Free (appendPoint M i) := by
  constructor
  · rintro x (_|j)
    · by_cases a : x = i <;> simp [appendPoint,a]
    · exact f.bit x j
  intro x y j l ne a b d e
  rcases j with _|j
  · simp only [appendPoint,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at a b
    exact (ne (a.trans b.symm)).elim
  rcases l with _|l
  · simp only [appendPoint,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at d e
    exact (ne (d.trans e.symm)).elim
  exact congrArg some (f.rect ne a b d e)

theorem singletonObstruction [Fintype α] [Fintype β] (f : Free M)
    (a : (Fintype.card α : ℤ) = side q b) (d : (Fintype.card β : ℤ) = side q (c+1))
    (hi : q*side q b < mass M univ univ) :
    Obstruction q b c (mass M univ univ+1) := by
  have row : ∃ i, q < deg M univ i := by
    by_contra! h
    have u := sum_le_sum (s := univ) (fun i _ => h i)
    rw [sum_const,nsmul_eq_mul,card_univ,a,mul_comm] at u
    exact (not_le.mpr hi) u
  obtain ⟨i,hi⟩ := row
  have eq (x : α) : deg (appendPoint M i) univ x = (if x = i then 1 else 0)+deg M univ x := by
    rw [deg,Fintype.sum_option]
    rfl
  refine ⟨α,Option β,inferInstance,inferInstance,appendPoint M i,freeAppend f i,a,?_,?_,?_⟩
  · rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,d,side,side]; ring
  · rw [mass,mass,sum_congr rfl (fun x _ => eq x),sum_add_distrib]
    simp [add_comm]
  intro γ δ _ _ N u v g
  have h := g.extra (freeAppend f i) i
  rw [loss,eq,ite_eq_left rfl] at h
  omega

theorem Block.obstruction (a : Block q b (c+1) e)
    (hi : (q+1)*c+b-e < q^2) : Obstruction q b c (baseline q b c+e-q) := by
  obtain ⟨_,_,M,A,B,f,x,y,w⟩ := a.delete
  have h : q*side q b < mass (restrict M A B) univ univ := by
    rw [restrictMass,w,baseline,planeSize,side]
    linarith only [hi]
  have r := singletonObstruction (c := c) (restrictFree f A B)
    (by simpa using x) (by simpa using y) h
  rw [restrictMass,w,show baseline q b (c+1)+e+1 = baseline q b c+e-q by
    unfold baseline; ring] at r
  exact r

/-- Every split b+t=q and the affine endpoint b=q+1 admit a
counterexample to one-sided completion whenever a plane exists. -/
theorem oneSideObstruction (hq : 2 ≤ q) (p : HasPlane q) (hb : 0 ≤ b) (h : b ≤ q+1) :
    Obstruction q b 0 ((q+1)*(planeSize q-b)-(q-b)) := by
  obtain ⟨α,β,M,A,B,g⟩ := p
  obtain ⟨j,hj⟩ := g.flip.point hq
  have sz : ((A.filter fun i => M i j = 1).card : ℤ) = q+1 := g.flip.neighbours hj
  obtain ⟨P,sub,x⟩ := exists_subset_card_eq (s := A.filter fun i => M i j = 1)
    (n := b.toNat) (by omega)
  have e : mass M P {j} = b := by
    have r : (P.card : ℤ) = b := by omega
    simp only [mass,deg,sum_singleton]
    rw [sum_congr rfl (fun i hi => (mem_filter.mp (sub hi)).2),sum_const,nsmul_eq_mul,r,mul_one]
  have w : Block q b (0+1) b :=
    ⟨_,_,M,A,P,B,{j},g,sub.trans (filter_subset _ _),singleton_subset_iff.mpr hj,by omega,by simp,e⟩
  rw [show (q+1)*(planeSize q-b)-(q-b) = baseline q b 0+b-q by unfold baseline; ring]
  exact w.obstruction (by nlinarith)

theorem Block.omitRow (a : Block q (b+1) c e) {s : ℤ} (small : e < (b+1)*(s+1)) :
    ∃ w, Block q b c w ∧ e-s ≤ w := by
  obtain ⟨α,β,M,A,P,B,T,g,p,t,x,y,w⟩ := a
  have light : ∃ i ∈ P, deg M T i ≤ s := by
    by_contra! bad
    have u := sum_le_sum (s := P) (fun i hi => show s+1 ≤ deg M T i from bad i hi)
    rw [sum_const,nsmul_eq_mul,x,←mass,w] at u
    exact small.not_ge u
  obtain ⟨i,hi,d⟩ := light
  refine ⟨e-deg M T i,⟨_,_,M,A,P.erase i,B,T,g,(erase_subset _ _).trans p,t,?_,y,?_⟩,by omega⟩
  · rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),x]; simp
  · rw [mass,sum_erase_eq_sub hi,←mass,w]

/-- Drop the least populated row of the square block used for the
Ramsey obstruction. Its degree is at most s. -/
theorem cubicMinor {s : ℕ} (hs : IsPrimePow s) :
    ∃ e, Block ((s:ℤ)^3) ((s:ℤ)^2) ((s:ℤ)^2+1) e ∧
      (s:ℤ)^3+2*s-2 ≤ e ∧
      ((s:ℤ)^3+1)*(s:ℤ)^2+(s:ℤ)^2-e < ((s:ℤ)^3)^2-(s:ℤ)^3 := by
  have h : 2 ≤ (s : ℤ) := by have := hs.one_lt; omega
  obtain ⟨e,z,d⟩ := (cubicBlock hs).omitRow (s := s) (by linarith only [sq_nonneg ((s:ℤ)-1)])
  refine ⟨e,z,by linarith only [d],?_⟩
  have two : (2:ℤ)^3 ≤ (s:ℤ)^3 := pow_le_pow_left₀ (by decide) h _
  have a := mul_nonneg (sq_nonneg (s:ℤ))
    (show 0 ≤ (s:ℤ)^3*((s:ℤ)-1)-2 by
      linarith only [two,mul_nonneg (show 0 ≤ (s:ℤ)^3 by omega) (show 0 ≤ (s:ℤ)-2 by omega)])
  linarith only [a,h,d]

theorem cubicObstruction {s : ℕ} (hs : IsPrimePow s) :
    Obstruction ((s:ℤ)^3) ((s:ℤ)^2) ((s:ℤ)^2)
      (baseline ((s:ℤ)^3) ((s:ℤ)^2) ((s:ℤ)^2)+2*s-2) := by
  obtain ⟨e,z,d,small⟩ := cubicMinor hs
  have a := pow_nonneg (Int.natCast_nonneg s) 3
  obtain ⟨_,_,u,v,J,f,x,y,w,none⟩ := z.obstruction (by linarith only [small,a])
  exact ⟨_,_,u,v,J,f,x,y,by linarith only [w,d],none⟩

end PlaneCompletion.Recovery
