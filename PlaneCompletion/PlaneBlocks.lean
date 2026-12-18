module

public import PlaneCompletion.Stability

@[expose] public section

/-! Rectangular bounds and the incidences in the deleted block. We take
maxima over all planes of the order, on arbitrary finite sets of labels. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

variable {α β : Type} {M : α → β → ℤ} {A P : Finset α} {B T : Finset β} {e : ℤ}

def RectUpper (m n z : ℤ) : Prop :=
  ∀ ⦃α β : Type⦄ (M : α → β → ℤ) (A : Finset α) (B : Finset β), Free M →
    (A.card : ℤ) = m → (B.card : ℤ) = n → mass M A B ≤ z

def RectExact (m n z : ℤ) : Prop :=
  RectUpper m n z ∧ ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β),
    Free M ∧ (A.card : ℤ) = m ∧ (B.card : ℤ) = n ∧ mass M A B = z

def baseline (q b c : ℤ) := (q+1)*(planeSize q-b-c)

def Block (q b c e : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A P : Finset α) (B T : Finset β),
    Plane q M A B ∧ P ⊆ A ∧ T ⊆ B ∧ (P.card : ℤ) = b ∧ (T.card : ℤ) = c ∧ mass M P T = e

def Best (q b c e : ℤ) := Block q b c e ∧ ∀ z, Block q b c z → z ≤ e

def restrict (M : α → β → ℤ) (A : Finset α) (B : Finset β) (i : A) (j : B) := M i.val j.val

theorem restrictFree (f : Free M) (A : Finset α) (B : Finset β) : Free (restrict M A B) := by
  refine ⟨fun _ _ => f.bit _ _,?_⟩
  intro i k j l ne w x y z
  exact Subtype.ext (f.rect (i := i.val) (i' := k.val) (j := j.val) (j' := l.val)
    (fun h => ne (Subtype.ext h)) w x y z)

theorem restrictMass (M : α → β → ℤ) (A : Finset α) (B : Finset β) :
    mass (restrict M A B) univ univ = mass M A B := by
  change ∑ i ∈ A.attach, ∑ j ∈ B.attach, M i.val j.val = _
  simp only [sum_attach]
  rw [sum_attach A (fun i => ∑ j ∈ B, M i j)]
  rfl

theorem Block.size (h : Block q b c e) : 0 ≤ e ∧ e ≤ b*c := by
  obtain ⟨_,_,_,_,P,_,T,p,_,_,rfl,rfl,rfl⟩ := h
  refine ⟨sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => p.free.nonneg _ _)),?_⟩
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (fun i _ => deg_le_card p.free T i)

theorem bestExists (h : HasPlane q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : b ≤ planeSize q) (h2 : c ≤ planeSize q) :
    ∃ e, Best q b c e := by
  obtain ⟨α,β,M,A,B,p⟩ := h
  obtain ⟨P,a,u⟩ := exists_subset_card_eq (s := A) (n := b.toNat) (by have := p.rows; omega)
  obtain ⟨T,v,w⟩ := exists_subset_card_eq (s := B) (n := c.toNat) (by have := p.cols; omega)
  have h : Block q b c (mass M P T) := ⟨α,β,M,A,P,B,T,p,a,v,by omega,by omega,rfl⟩
  let values := (Finset.Icc 0 (b*c)).filter (Block q b c)
  have mem {z} (e : Block q b c z) : z ∈ values := mem_filter.mpr ⟨mem_Icc.mpr e.size,e⟩
  have ne : values.Nonempty := ⟨_,mem h⟩
  exact ⟨values.max' ne,(mem_filter.mp (max'_mem _ _)).2,fun _ g => le_max' _ _ (mem g)⟩

theorem countRemainder (p : Plane q M A B) (s : P ⊆ A) (t : T ⊆ B)
    (cp : (P.card : ℤ) = b) (ct : (T.card : ℤ) = c) :
    mass M (A \ P) (B \ T) = baseline q b c + mass M P T := by
  have r : mass M P B = b*(q+1) := by
    rw [mass,sum_congr rfl (fun i hi => p.row i (s hi)),sum_const,nsmul_eq_mul,cp]
  have a : mass M A B = planeSize q*(q+1) := by
    rw [mass,sum_congr rfl p.row,sum_const,nsmul_eq_mul,p.rows]
  have l : mass M A T = c*(q+1) := by
    rw [turn,mass,sum_congr rfl (fun j hj => p.col j (t hj)),sum_const,nsmul_eq_mul,ct]
  have u (X : Finset α) : mass M X (B \ T) = mass M X B - mass M X T := by
    rw [turn,turn M X B,turn M X T]
    exact sum_sdiff_eq_sub t
  have v : mass M (A \ P) (B \ T) = mass M A (B \ T) - mass M P (B \ T) :=
    sum_sdiff_eq_sub s
  rw [v,u,u,r,a,l,baseline]
  ring

theorem Block.delete (h : Block q b c e) :
    ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β),
      Free M ∧ (A.card : ℤ) = side q b ∧ (B.card : ℤ) = side q c ∧
        mass M A B = baseline q b c + e := by
  obtain ⟨_,_,M,A,P,B,T,p,a,v,s,t,rfl⟩ := h
  refine ⟨_,_,M,A \ P,B \ T,p.free,?_,?_,countRemainder p a v s t⟩
  · rw [card_sdiff_of_subset a,Nat.cast_sub (card_le_card a),p.rows,s]; rfl
  · rw [card_sdiff_of_subset v,Nat.cast_sub (card_le_card v),p.cols,t]; rfl

end PlaneCompletion.Recovery
