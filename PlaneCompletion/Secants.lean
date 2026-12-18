module

public import PlaneCompletion.Pencils

@[expose] public section

/-! Each q-point subset of a set of q+1 points with all joins in a short
list of lines uses at least q² ordered pairs of lines, provided each point
lies on at least three of the listed lines. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide

variable {β : Type} {F D T : Finset (Finset β)} {L K : Finset β}
  {x y z : β} {q r : ℤ}

def perPoint (D : Finset (Finset β)) (z : β) : ℤ :=
  ((pencil D z).card : ℤ)*((pencil D z).card-1)

def Spans (D : Finset (Finset β)) (K : Finset β) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ L ∈ D, x ∈ L ∧ y ∈ L

private theorem countFrom (lin : Linear D) (join : Spans D K) (hx : x ∈ K)
    {S : Finset β} (sub : S ⊆ K) (away : x ∉ S) :
    S.card = ∑ L ∈ pencil D x, (S ∩ L).card := by
  have c : S ⊆ covered D x := by
    intro y hy
    have ne : x ≠ y := by rintro rfl; contradiction
    obtain ⟨L,hl,a,b⟩ := join _ hx _ (sub hy) ne
    exact mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨hl,a⟩,mem_erase.mpr ⟨ne.symm,b⟩⟩
  have h := lin.trace away
  rwa [inter_eq_left.mpr c] at h

private theorem allPencils (lin : Linear D) (join : Spans D K)
    (sz : (K.card : ℤ) = q+1) {u : ℤ}
    (a : ∀ L ∈ D, ((K ∩ L).card : ℤ) ≤ u+1) (hx : x ∈ K) :
    q ≤ ((pencil D x).card : ℤ)*u := by
  have w (L) (hl : L ∈ pencil D x) : ((K.erase x ∩ L).card : ℤ) ≤ u := by
    obtain ⟨p,b⟩ := mem_filter.mp hl
    have e : K.erase x ∩ L = (K ∩ L).erase x := by ext; simp
    have v := a L p
    have h := card_erase_add_one (mem_inter.mpr ⟨hx,b⟩)
    rw [e]; omega
  have d := sum_le_sum w
  rw [←Nat.cast_sum,←countFrom lin join hx (erase_subset _ _) (notMem_erase x K),
    sum_const,nsmul_eq_mul] at d
  have := card_erase_add_one hx
  omega

private theorem offPencils (lin : Linear D) (join : Spans D K) (hl : L ∈ D)
    (hx : x ∈ K \ L) : (K ∩ L).card ≤ (pencil D x).card := by
  obtain ⟨p,w⟩ := mem_sdiff.mp hx
  have a (J) (hj : J ∈ pencil D x) : (K ∩ L ∩ J).card ≤ 1 := by
    obtain ⟨b,c⟩ := mem_filter.mp hj
    exact (card_le_card (inter_subset_inter inter_subset_right (Subset.refl _))).trans
      (lin hl b (by rintro rfl; contradiction))
  have d := sum_le_sum a
  rw [←countFrom lin join p inter_subset_left (fun h => w (mem_inter.mp h).2),
    sum_const,smul_eq_mul,mul_one] at d
  exact d

private theorem fewOnLine (lin : Linear D) (hl : L ∈ D)
    (deg : ∀ x ∈ K, (3:ℤ) ≤ (pencil D x).card) :
    2*((K ∩ L).card : ℤ) ≤ (D.card : ℤ)-1 := by
  have first (x) (hx : x ∈ K ∩ L) : (2:ℤ) ≤ (pencil (D.erase L) x).card := by
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have p : L ∈ pencil D x := mem_filter.mpr ⟨hl,b⟩
    have z : pencil (D.erase L) x = (pencil D x).erase L := by
      ext; simp [pencil,and_assoc]
    rw [z]
    have := card_erase_add_one p
    have := deg x a
    omega
  have last (J) (hj : J ∈ D.erase L) : ((K ∩ L ∩ J).card : ℤ) ≤ 1 := by
    obtain ⟨p,h⟩ := mem_erase.mp hj
    exact_mod_cast (card_le_card (inter_subset_inter inter_subset_right (Subset.refl J))).trans
      (lin hl h p.symm)
  have e : ∑ x ∈ K ∩ L, ((pencil (D.erase L) x).card : ℤ) =
      ∑ J ∈ D.erase L, ((K ∩ L ∩ J).card : ℤ) := by
    simp only [pencil,←sum_boole]
    rw [sum_comm]
    apply sum_congr rfl
    intro J _
    rw [sum_boole,filter_mem_eq_inter]
  have v := ((sum_le_sum first).trans_eq e).trans (sum_le_sum last)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at v
  have := card_erase_add_one hl
  omega

private theorem perPointBase {a u : ℤ} (hu : 0 < u) (p : q ≤ a*u) :
    q - max 0 (u*(u+1)-q) ≤ a*(a-1) := by
  rcases le_total q (u*(u+1)) with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith only [p,cons (a-u-1)]
  rw [max_eq_left (sub_nonpos.mpr h),sub_zero]
  have e : u+1 ≤ a := le_of_mul_le_mul_right
    (by rw [mul_comm]; exact h.trans p) hu
  exact p.trans (mul_le_mul_of_nonneg_left (by omega) (by omega))

private theorem balance {a u i o : ℤ} (hq : 2 ≤ q)
    (size : i+o = q) (bound : i ≤ u+1) (small : 3*(u+1) ≤ 2*q-3)
    (p : i*(q-max 0 (u*(u+1)-q)) + o*(q+max 0 (u*(u+1)-q)) ≤ a)
    (w : i*1 + o*(u*(u+1)) ≤ a) :
    q^2 ≤ a := by
  by_cases z : 2*(u+1) ≤ q
  · linarith only [p,congrArg (fun x => x*q) size,
      mul_nonneg (show 0 ≤ o-i by omega) (le_max_left 0 (u*(u+1)-q))]
  -- Four points off the line already contribute at least q²−1.
  have four : 4 ≤ o := by omega
  have more : 5 ≤ q := by omega
  have hi : q^2 ≤ (2*u+1)^2 :=
    pow_le_pow_left₀ (by omega) (by omega) 2
  have rem := mul_nonneg (sub_nonneg.mpr four)
    (show 0 ≤ u*(u+1)-1 by nlinarith [show 1 ≤ u by omega])
  linarith only [w,size,hi,rem,more]

theorem secants (hq : 2 ≤ q) (lin : Linear D) (small : 3*(D.card : ℤ) ≤ 4*q-3)
    (sz : (K.card : ℤ) = q+1) (join : Spans D K)
    (deg : ∀ x ∈ K, (3:ℤ) ≤ (pencil D x).card)
    {S : Finset β} (sub : S ⊆ K) (card : (S.card : ℤ) = q) :
    q^2 ≤ ∑ z ∈ S, perPoint D z := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < K.card by omega)
  obtain ⟨J,hj,i,j⟩ := join x hx y hy ne
  obtain ⟨L,hl,a⟩ := exists_max_image D (fun L => (K ∩ L).card) ⟨J,hj⟩
  let u := ((K ∩ L).card : ℤ)-1
  have pos : 0 < u := by
    have b := one_lt_card.mpr ⟨x,mem_inter.mpr ⟨hx,i⟩,y,mem_inter.mpr ⟨hy,j⟩,ne⟩
    have := a J hj
    unfold u; omega
  have maxL (H) (h : H ∈ D) : ((K ∩ H).card : ℤ) ≤ u+1 := by
    have := a H h
    unfold u; omega
  have lim : 3*(u+1) ≤ 2*q-3 := by
    have := fewOnLine lin hl deg
    unfold u; omega
  let t := max 0 (u*(u+1)-q)
  have basic (z) (h : z ∈ S) : q-t ≤ perPoint D z :=
    perPointBase pos (allPencils lin join sz maxL (sub h))
  have inner (z) (h : z ∈ S ∩ L) : 1 ≤ perPoint D z := by
    have a := deg z (sub (mem_inter.mp h).1)
    unfold perPoint; nlinarith
  have out (z) (h : z ∈ S \ L) : u*(u+1) ≤ perPoint D z := by
    obtain ⟨b,c⟩ := mem_sdiff.mp h
    have e := offPencils lin join hl (mem_sdiff.mpr ⟨sub b,c⟩)
    have lo : u+1 ≤ ((pencil D z).card : ℤ) := by unfold u; omega
    rw [mul_comm]
    exact mul_le_mul lo (by omega) (by omega) (by omega)
  have both (z) (h : z ∈ S \ L) : q+t ≤ perPoint D z := by
    unfold t
    rcases le_total 0 (u*(u+1)-q) with l|l
    · rw [max_eq_right l]
      have := out z h; omega
    rw [max_eq_left l]
    have e := basic z (mem_sdiff.mp h).1
    unfold t at e
    rw [max_eq_left l] at e; omega
  have split := sum_inter_add_sum_sdiff S L (perPoint D)
  rw [←split]
  refine balance (i := (S ∩ L).card) (o := (S \ L).card) hq ?_ ?_ lim ?_ ?_
  · have := card_sdiff_add_card_inter S L; omega
  · have := card_le_card (inter_subset_inter sub (Subset.refl L))
    unfold u; omega
  · have w := add_le_add (sum_le_sum (s := S ∩ L) fun z h => basic z (mem_inter.mp h).1)
      (sum_le_sum both)
    simpa only [sum_const,nsmul_eq_mul] using w
  · have w := add_le_add (sum_le_sum inner) (sum_le_sum out)
    simpa only [sum_const,nsmul_eq_mul] using w

end PlaneCompletion.OneSide
