module

public import PlaneCompletion.SharpPencils

@[expose] public section

/-! With a single long line, all deficiencies lie on it. Outside that line
the sets of mutually unjoined points have size at most q−k. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide.Boundary

variable {β : Type} [Fintype β] {F : Finset (Finset β)}
  {L K : Finset β} {q k : ℤ} {x y z : β}

structure Single (q k : ℤ) (F : Finset (Finset β)) (L : Finset β) : Prop where
  base : Family q k 0 F
  mem : L ∈ F
  long : excess q L = k
  pos : 1 ≤ k
  small : k < q

namespace Single
variable (g : Single q k F L)
include g

theorem order : 2 ≤ q := by have := g.pos; have := g.small; omega

theorem length : (L.card : ℤ) = q+1+k := by
  have := g.long
  unfold excess at this; omega

theorem zero (h : K ∈ F) (ne : K ≠ L) : excess q K = 0 := by
  exact le_antisymm (not_lt.mp fun a =>
    ne (g.base.uniqueLong g.pos g.small h a g.mem (g.long ▸ g.pos : 0 < excess q L)))
    (g.base.nonneg _ h)

theorem weightOn (hx : x ∈ L) : weight q F x = k := by
  have := g.base.pencilWeight g.mem hx
  have := g.long; have := g.base.cap x; omega

theorem weightOff (hx : x ∉ L) : weight q F x = 0 := by
  refine sum_eq_zero fun J h => ?_
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact g.zero a (by rintro rfl; contradiction)

theorem minimum (hx : x ∈ L) : k-1 ≤ gap q F x := by
  have h := (sum_nonneg (fun z _ => g.base.upper z)).trans (g.base.bound x)
  rw [g.weightOn hx] at h
  by_contra! bad
  have := g.small
  linarith only [h,mul_pos (show 0 < q-1-gap q F x by omega)
    (show 0 < k-gap q F x-1 by omega)]

/-- Count lines at points of a fixed line. At equality it meets every other line. -/
theorem lineCount (h : K ∈ F) :
    (q-1)*excess q K+k-1 ≤ ∑ z ∈ K, gap q F z ∧
    ((∑ z ∈ K, gap q F z) = (q-1)*excess q K+k-1 →
      ∀ J ∈ F, J ≠ K → (J ∩ K).card = 1) := by
  have eq := restricted F (fun _ => 1) K
  simp only [load,sum_const,nsmul_eq_mul,mul_one] at eq
  have e : ∑ z ∈ K, gap q F z = (K.card : ℤ)*q-
      (K.card : ℤ) - ∑ J ∈ F.erase K, ((J ∩ K).card : ℤ) := by
    simp only [gap,sum_sub_distrib,sum_const,nsmul_eq_mul,eq,
      sum_erase_eq_sub h,inter_self]
    ring
  have le (J) (hj : J ∈ F.erase K) : ((J ∩ K).card : ℤ) ≤ 1 :=
    Int.ofNat_le.mpr (g.base.linear (mem_erase.mp hj).2 h (mem_erase.mp hj).1)
  have t : (∑ _J ∈ F.erase K, (1:ℤ)) = q^2-k := by
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem h,
      Nat.cast_sub (card_pos.mpr ⟨K,h⟩),g.base.lines]
    simp; ring
  unfold excess
  constructor
  · linarith only [sum_le_sum le,t,e]
  intro a J hj n
  have v := (sum_eq_sum_iff_of_le le).mp (by linarith only [a,t,e]) J (mem_erase.mpr ⟨n,hj⟩)
  omega

theorem sumOn : ∑ z ∈ L, gap q F z = q*k-1 := by
  have a := (g.lineCount g.mem).1
  rw [g.long] at a
  have b := sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun i _ _ => g.base.upper i)
  rw [g.base.gapSum] at b
  linarith only [a,b]

theorem transverse (h : K ∈ F) (ne : K ≠ L) : (K ∩ L).card = 1 :=
  (g.lineCount g.mem).2 (by rw [g.sumOn,g.long]; ring) _ h ne

theorem gapOff (hx : x ∉ L) : gap q F x = 0 := by
  have e := single_le_sum (s := univ \ L) (fun z _ => g.base.upper z)
    (mem_sdiff.mpr ⟨mem_univ x,hx⟩)
  rw [sum_sdiff_eq_sub (subset_univ L),g.base.gapSum,g.sumOn] at e
  have := g.base.upper x
  omega

theorem spare : ∑ x ∈ L, (gap q F x-(k-1)) = q-k^2 := by
  rw [sum_sub_distrib,g.sumOn,sum_const,nsmul_eq_mul,g.length]
  ring

theorem squareLe : k^2 ≤ q := by
  have a := sum_nonneg (s := L) (fun x h => sub_nonneg.mpr (g.minimum h))
  rw [g.spare] at a
  omega

/-- Outside the long line, each point has exactly q−k−1 unjoined neighbours. -/
theorem offSize (hz : z ∉ L) : ((forced F z \ L).card : ℤ) = q-k := by
  have t (J) (hj : J ∈ pencil F z) : (L ∩ J).card = 1 := by
    rw [inter_comm]
    exact g.transverse (mem_filter.mp hj).1 (by rintro rfl; exact hz (mem_filter.mp hj).2)
  have i := g.base.linear.trace hz
  rw [sum_congr rfl t,sum_const,smul_eq_mul,mul_one] at i
  have d := g.gapOff hz
  have f := g.base.size z
  rw [d,g.weightOff hz] at f
  have p : L ∩ forced F z = L \ covered F z := by ext; simp [forced]
  have b := card_sdiff_add_card_inter L (covered F z)
  rw [←p,inter_comm L (forced F z),i] at b
  have c := card_sdiff_add_card_inter (forced F z) L
  have e := forceCard F z
  have a := g.length
  unfold gap at d
  omega

theorem extraLine (cross : ∀ J ∈ F, (K ∩ J).card ≤ 1) : (K.card : ℤ) ≤ q-k+1 := by
  have a := cross L g.mem
  by_cases h : K ⊆ L
  · rw [inter_eq_left.mpr h] at a
    have := g.small
    omega
  obtain ⟨z,hz,v⟩ := not_subset.mp h
  have sub : K ⊆ forced F z := by
    refine fun w hw => mem_sdiff.mpr ⟨mem_univ _,fun d => ?_⟩
    obtain ⟨J,u,b⟩ := mem_biUnion.mp d
    obtain ⟨j,x⟩ := mem_filter.mp u
    obtain ⟨ne,t⟩ := mem_erase.mp b
    exact ne (card_le_one.mp (cross J j) w (mem_inter.mpr ⟨hw,t⟩) z (mem_inter.mpr ⟨hz,x⟩))
  have b := card_le_card (sdiff_subset_sdiff sub (Subset.refl L))
  have c := card_sdiff_add_card_inter K L
  have := g.offSize v
  omega

theorem tightSize (hx : x ∈ L) (e : gap q F x = k-1) :
    ((unjoined F x).card : ℤ) = k*(q-1) := by
  rw [g.base.size,g.weightOn hx,e]; ring

theorem tightTrace (hx : x ∈ L) (e : gap q F x = k-1)
    (h : K ∈ F) (off : x ∉ K) :
    ((unjoined F x ∩ K).card : ℤ) = k := by
  have eq := g.weightOn hx
  rw [inter_comm,(g.base.tight (show weight q F x = gap q F x+1 by omega)
    (Or.inr eq)).2 K h off,g.zero h (by rintro rfl; contradiction),e]
  omega

/-- Through y outside Uₓ, a line containing x contributes nothing to Uₓ.
Every other line contributes exactly k points. -/
theorem pieces (hx : x ∈ L) (e : gap q F x = k-1) (h : y ∉ unjoined F x)
    (ne : x ≠ y) (b : K ∈ pencil F y) (a : x ∈ K) :
    ((unjoined F x ∩ covered F y).card : ℤ) = (((pencil F y).card : ℤ)-1)*k := by
  have off (J) (hj : J ∈ (pencil F y).erase K) : x ∉ J := by
    intro m
    obtain ⟨n,f⟩ := mem_erase.mp hj
    exact ne (card_le_one.mp
      (g.base.linear (mem_filter.mp f).1 (mem_filter.mp b).1 n)
      x (mem_inter.mpr ⟨m,a⟩) y (mem_inter.mpr ⟨(mem_filter.mp f).2,(mem_filter.mp b).2⟩))
  have zero : unjoined F x ∩ K = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z hz =>
      onLine (mem_filter.mp b).1 a (mem_inter.mp hz).1 (mem_inter.mp hz).2
  rw [g.base.linear.trace h,Nat.cast_sum,←add_sum_erase _ _ b,zero,card_empty,Nat.cast_zero,
    zero_add,sum_congr rfl (g := fun _ => k)
      (fun J (hj : J ∈ (pencil F y).erase K) => g.tightTrace hx e (mem_filter.mp (mem_erase.mp hj).2).1 (off J hj)),
    sum_const,nsmul_eq_mul,card_erase_of_mem b,Nat.cast_sub (card_pos.mpr ⟨K,b⟩),Nat.cast_one]

theorem common (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y)
    (a : gap q F x = k-1) (b : gap q F y = k-1) :
    ((unjoined F x ∩ unjoined F y).card : ℤ) = k*(k-1) := by
  have off : y ∉ unjoined F x := fun h => onLine g.mem hx h hy
  have t := g.pieces hx a off ne (K := L) (mem_filter.mpr ⟨g.mem,hy⟩) hx
  have eq : unjoined F x ∩ unjoined F y = unjoined F x \ covered F y := by
    ext z
    simp [unjoined] at *
    grind
  have d : ((pencil F y).card : ℤ) = q-k+1 := by unfold gap at b; omega
  rw [d] at t
  rw [eq,card_sdiff,inter_comm,Nat.cast_sub (card_le_card inter_subset_left),g.tightSize hx a,t]
  ring

theorem neighbours (hx : x ∈ L) (a : gap q F x = k-1) (h : z ∈ unjoined F x) :
    forced F z \ L ⊆ unjoined F x := by
  intro y hy
  obtain ⟨b,c⟩ := mem_sdiff.mp hy
  by_contra off
  have ne : x ≠ y := by rintro rfl; contradiction
  have v : y ∈ covered F x := by
    by_contra bad
    exact off (mem_sdiff.mpr ⟨mem_univ _,fun p => (mem_insert.mp p).elim ne.symm bad⟩)
  obtain ⟨K,m,n⟩ := mem_biUnion.mp v
  obtain ⟨u,i⟩ := mem_filter.mp m
  have t := g.pieces hx a off ne (K := K) (mem_filter.mpr ⟨u,(mem_erase.mp n).2⟩) i
  have j := g.gapOff c
  unfold gap at j
  have eq : unjoined F x ∩ covered F y = unjoined F x := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [show ((pencil F y).card : ℤ) = q by omega,mul_comm] at t
    have := g.tightSize hx a; omega
  exact (mem_sdiff.mp (forced_symm b)).2
    (mem_inter.mp (show z ∈ unjoined F x ∩ covered F y by rw [eq]; exact h)).2

private theorem two :
    ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ gap q F x = k-1 ∧ gap q F y = k-1 := by
  let U := L.filter fun x => gap q F x = k-1
  have n : 1 < U.card := by
    have a (x) (hx : x ∈ L) : (1:ℤ) ≤ (gap q F x-(k-1))+
        (if gap q F x = k-1 then (1:ℤ) else 0) := by
      have := g.minimum hx
      split <;> omega
    have h := sum_le_sum a
    rw [sum_const,nsmul_eq_mul,mul_one,g.length,sum_add_distrib,g.spare,sum_boole] at h
    change _ ≤ _ + (U.card : ℤ) at h
    have := g.pos
    have := sq_nonneg k
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp n
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨d,e⟩ := mem_filter.mp hy
  exact ⟨x,a,y,d,ne,b,e⟩

/-- Two tight points have k(k−1) common unjoined neighbours. If k > 1
they include a point and all of its q−k−1 unjoined neighbours off L. -/
theorem square (hk : 2 ≤ k) : q = k^2 := by
  obtain ⟨x,hx,y,hy,ne,a,b⟩ := g.two
  have h := g.common hx hy ne a b
  have t := mul_pos (show 0 < k by omega) (show 0 < k-1 by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (unjoined F x ∩ unjoined F y).card by omega)
  obtain ⟨i,j⟩ := mem_inter.mp hz
  have e := card_le_card (subset_inter (g.neighbours hx a i) (g.neighbours hy b j))
  have u := g.offSize (onLine g.mem hx i)
  have := g.squareLe
  rw [mul_sub,mul_one,←sq] at h
  omega

end Single
end PlaneCompletion.OneSide.Boundary
