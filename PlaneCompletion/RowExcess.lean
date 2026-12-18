module

public import PlaneCompletion.Unjoined

@[expose] public section

/-! An array on N columns with more than qm+q²+1 marks has at least
q²+2 rows of length at least q+1, regardless of its number m of rows. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide
variable {α β : Type} [Fintype β] {M : α → β → ℤ} {q b t : ℤ}

def marks (M : α → β → ℤ) (i : α) := univ.filter fun x => M i x = 1

theorem marksSize (f : Free M) (i : α) : ((marks M i).card : ℤ) = deg M univ i := by
  rw [marks,←sum_boole,deg]
  exact sum_congr rfl fun x _ => by rcases f.bit i x with e|e <;> simp [e]

theorem overlap (f : Free M) {i j : α} (ne : i ≠ j) :
    (marks M i ∩ marks M j).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  simp only [marks,mem_inter,mem_filter,mem_univ,true_and] at hx hy
  exact f.rect ne hx.1 hx.2 hy.1 hy.2

theorem linesLinear (f : Free M) (A : Finset α) : Linear (A.image (marks M)) := by
  intro L hl K hk ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := mem_image.mp hk
  exact overlap f (fun h => ne (congrArg _ h))

theorem distinct (f : Free M) (A : Finset α) (a : ∀ i ∈ A, 1 < (marks M i).card) :
    Set.InjOn (marks M) A := by
  intro i hi j _ e
  by_contra ne
  have b := overlap f ne
  rw [←e,inter_self] at b
  exact (a i hi).not_ge b

/-- Cauchy and the ordered pair count handle short arrays. -/
theorem fewerRows (f : Free M) (hq : 2 ≤ q) (n : (Fintype.card β : ℤ) = planeSize q)
    (H : Finset α) (dense : q*H.card+q^2+1 ≤ mass M H univ)
    (strict : q*H.card+q^2+1 < mass M H univ ∨ 1 < H.card) :
    q^2-q+1 < (H.card : ℤ) := by
  have hp : 1 ≤ (H.card : ℤ) := by
    by_contra! bad
    have e : H = ∅ := card_eq_zero.mp (by omega)
    rw [e,card_empty,Nat.cast_zero,mul_zero,mass,sum_empty] at dense
    linarith only [dense,sq_nonneg q]
  let d := deg (swap M) H
  have le : ∑ j, (d j)^2 ≤ (H.card : ℤ)*(H.card-1 : ℤ) + mass M H univ := by
    have a := f.cross (univ : Finset β) (Subset.refl H)
    change (∑ j, d j*(d j-1)) ≤ _ at a
    simp only [mul_sub,mul_one,←sq,sum_sub_distrib] at a
    rw [turn]
    unfold mass
    rw [mul_sub,mul_one,←sq]
    exact sub_le_iff_le_add.mp a
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℤ)) d
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,n] at c
  have cs := c.trans (mul_le_mul_of_nonneg_left le (by rw [←n]; positivity))
  change (mass (swap M) univ H)^2 ≤ _ at cs
  rw [←turn,planeSize] at cs
  by_contra! low
  have a : 0 < mass M H univ+(q*H.card+q^2+1)-(q^2+q+1) := by
    linarith only [dense,hq,sq_nonneg q,
      mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ (H.card:ℤ)-1 by omega)]
  have b : 0 < q^3+q-(q+1)*H.card := by
    linarith only [hq,mul_le_mul_of_nonneg_left low (show 0 ≤ q+1 by omega)]
  rcases strict with e|e
  · linarith only [cs,mul_pos (sub_pos.mpr e) a,mul_nonneg (show 0 ≤ (H.card:ℤ)-1 by omega) b.le]
  linarith only [cs,mul_nonneg (sub_nonneg.mpr dense) a.le,mul_pos (show 0 < (H.card:ℤ)-1 by omega) b]

/-- The heavy rows form a linear family with total excess k+u. -/
theorem retainedFamily (f : Free M) (hq : 2 ≤ q)
    (n : (Fintype.card β : ℤ) = planeSize q) (H : Finset α)
    {k u : ℤ} (hu : 0 < k+u)
    (sz : (H.card : ℤ) = q^2+1-k) (e : mass M H univ = (q+1)*H.card+k+u)
    (hHeavy : ∀ i ∈ H, q+1 ≤ deg M univ i) :
    Boundary.Family q k u (H.image (marks M)) := by
  let F := H.image (marks M)
  have len (L) (hl : L ∈ F) : q+1 ≤ (L.card : ℤ) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    rw [marksSize f]
    exact hHeavy _ hi
  have inj := distinct f H (fun i hi => by
    have := hHeavy i hi; rw [←marksSize f] at this; omega)
  have countF : (F.card : ℤ) = H.card := by unfold F; rw [card_image_of_injOn inj]
  have tot : ∑ L ∈ F, Boundary.excess q L = k+u := by
    unfold Boundary.excess
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,countF]
    unfold F
    rw [sum_image inj,sum_congr rfl (fun i _ => marksSize f i),←mass,e]
    ring
  have cap (x : β) : 0 ≤ Boundary.gap q F x := by
    by_contra! bad
    unfold Boundary.gap at bad
    have z := ((linesLinear f H).fullPoint hq n len (x := x)
      (by change q+1 ≤ ((pencil F x).card : ℤ); omega)).1
    have zero (L) (hl : L ∈ F) : Boundary.excess q L = 0 := sub_eq_zero.mpr (z L hl)
    rw [sum_eq_zero zero] at tot
    omega
  exact ⟨n,countF.trans sz,linesLinear f H,fun L hl => sub_nonneg.mpr (len L hl),tot,cap⟩

theorem manyRows (f : Free M) (hq : 2 ≤ q) (n : (Fintype.card β : ℤ) = planeSize q)
    (A : Finset α) (dense : q*A.card+q^2+1 < mass M A univ) :
    q^2+1 < ((heavy M A univ q).card : ℤ) := by
  let H := heavy M A univ q
  let k := q^2+1-(H.card : ℤ)
  let u := mass M H univ - (q*H.card+q^2+1)
  have big : q*H.card+q^2+1 < mass M H univ := by
    have h : mass M A univ - q*(A.card - (H.card : ℤ)) ≤ mass M H univ :=
      (totals M A univ q).2
    linarith only [h,dense]
  have lo := fewerRows f hq n H big.le (Or.inl big)
  by_contra! small
  change (H.card : ℤ) ≤ _ at small
  have hk : 0 ≤ k := by unfold k; omega
  have hu : 1 ≤ u := by unfold u; omega
  have g := retainedFamily (k := k) (u := u) f hq n H (by omega)
    (by unfold k; omega) (by unfold k u; ring) (fun _ hi => (mem_filter.mp hi).2)
  exact g.contradiction hu (by unfold k; omega) hk

/-- The affine bound on every array with m ≤ q²+1 rows. -/
theorem smallBound (f : Free M) (hq : 2 ≤ q) (n : (Fintype.card β : ℤ) = planeSize q)
    (A : Finset α) (m : (A.card : ℤ) ≤ q^2+1) :
    mass M A univ ≤ q*A.card+q^2+1 := by
  by_contra! bad
  exact (manyRows f hq n A bad).not_ge
    ((Int.ofNat_le.mpr (card_le_card (show heavy M A univ q ⊆ A from filter_subset _ _))).trans m)

/-- Damásdi–Héger–Szőnyi, Question 3.13, for every integer q ≥ 2. -/
theorem boundaryBound (f : Free M) (hq : 2 ≤ q) (n : (Fintype.card β : ℤ) = planeSize q)
    (A : Finset α) (m : (A.card : ℤ) = q^2+1) :
    mass M A univ ≤ (q+1)*A.card := by
  linarith only [smallBound f hq n A m.le,m]

end PlaneCompletion.OneSide
