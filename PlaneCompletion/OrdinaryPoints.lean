module

public import PlaneCompletion.PencilDefects

@[expose] public section

/-! The ordinary points unjoined to x form a class. Two of its points
on one line would account for more disjoint pairs than the pencil at x permits. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide

variable {β : Type} [Fintype β] {F D T : Finset (Finset β)} {L K : Finset β}
  {x y z : β} {q r : ℤ}

def companions (q : ℤ) (F : Finset (Finset β)) (x : β) :=
  (forced F x).filter fun y => defect q F y = 1

def share (F : Finset (Finset β)) (x : β) (L : Finset β) : ℤ :=
  (broken F x ∩ missed F L).card

omit [Fintype β] in
theorem shareNonneg (F : Finset (Finset β)) (x : β) (L : Finset β) :
    0 ≤ share F x L := Int.natCast_nonneg _

omit [Fintype β] in
theorem shareSum (F : Finset (Finset β)) (x : β) :
    ∑ L ∈ F, share F x L = cost F x := by
  have w (L) : broken F x ∩ missed F L = (broken F x).filter (Disjoint L) := by
    ext J
    have a (h : J ∈ broken F x) := (mem_filter.mp (mem_filter.mp h).1).1
    simp only [mem_inter,missed,mem_filter]
    grind
  simp only [share,w]
  simp only [cost_broken,missed,←sum_boole]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => if_congr disjoint_comm rfl rfl))

namespace Core
variable (g : Core q r F)
include g

theorem manyCompanions (small : r < q) (a : defect q F x = 1) :
    cost F x < ((companions q F x).card : ℤ) := by
  have u : ∑ y ∈ forced F x, (1:ℤ) ≤ ∑ y ∈ forced F x,
      ((if defect q F y = 1 then (1:ℤ) else 0) + (defect q F y-1)) := by
    apply sum_le_sum
    intro y hy
    have := g.outsidePositive a.ge hy
    split <;> omega
  rw [sum_const,nsmul_eq_mul,mul_one,g.forcedSize a,sum_add_distrib,sum_boole] at u
  have v := g.cost_eq x
  rw [a] at v
  unfold companions
  omega

private theorem manySound (small : r < q) (hx : defect q F x = 1) (hl : L ∈ F)
    (h : x ∈ L) : q+((missed F L).card : ℤ) ≤ 2*((sound F x).card : ℤ) := by
  have lp : L ∈ pencil F x := mem_filter.mpr ⟨hl,h⟩
  have a (J) (hj : J ∈ (broken F x).erase L) : (2:ℤ) ≤ (missed F J).card := by
    obtain ⟨p,⟨K,hk⟩⟩ := mem_filter.mp (mem_erase.mp hj).2
    have := g.many (mem_filter.mp p).1 (mem_filter.mp hk).1 (mem_filter.mp hk).2
    omega
  have sub : (broken F x).erase L ⊆ (pencil F x).erase L := erase_subset_erase _ (filter_subset _ _)
  have b := (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Int.natCast_nonneg _))
  rw [sum_erase_eq_sub lp,sum_const,nsmul_eq_mul,←cost] at b
  have c := (g.ordinaryCost hx).2
  rw [sound,card_sdiff_of_subset (show broken F x ⊆ pencil F x from filter_subset _ _)]
  unfold defect at hx
  by_cases z : L ∈ broken F x
  · rw [card_erase_of_mem z] at b
    omega
  · rw [erase_eq_of_notMem z] at b
    omega

private theorem overlapCost (hx : defect q F x = 1) (hy : y ∈ forced F x)
    (hz : z ∈ forced F x) (ne : y ≠ z) (hl : L ∈ F) (a : y ∈ L) (b : z ∈ L) :
    ((forced F x \ forced F y).card : ℤ) + (forced F x \ forced F z).card ≤
      cost F x + (missed F L).card := by
  have s (v) : broken F v ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
  have p : broken F y ∩ broken F z ⊆ {L} := by
    intro J hj
    obtain ⟨u,w⟩ := mem_inter.mp hj
    have v := mem_filter.mp (mem_filter.mp u).1
    have t := (mem_filter.mp (mem_filter.mp w).1).2
    exact mem_singleton.mpr (g.linear.identify v.1 hl (one_lt_card.mpr
      ⟨y,mem_inter.mpr ⟨v.2,a⟩,z,mem_inter.mpr ⟨t,b⟩,ne⟩) inter_subset_left inter_subset_right)
  have r1 := sum_le_sum_of_subset_of_nonneg (union_subset (s y) (s z))
    (fun J _ _ => shareNonneg F x J)
  have r2 := sum_le_sum_of_subset_of_nonneg p (fun J _ _ => shareNonneg F x J)
  have t := add_le_add r1 r2
  rw [sum_union_inter,shareSum,sum_singleton] at t
  rw [g.diff_eq hx hy,g.diff_eq hx hz]
  exact t.trans (add_le_add le_rfl (Int.ofNat_le.mpr (card_le_card inter_subset_right)))

theorem companionsMiss (small : r < q) (hx : defect q F x = 1)
    (hy : y ∈ companions q F x) (hz : z ∈ companions q F x)
    (hl : L ∈ F) (a : y ∈ L) (b : z ∈ L) : y = z := by
  by_contra ne
  obtain ⟨u,f⟩ := mem_filter.mp hy
  obtain ⟨w,h⟩ := mem_filter.mp hz
  have p := g.throughDifference hx f (mem_sdiff.mpr ⟨w,fun d => ne (not_joined d hl a b).symm⟩)
  have t := g.throughDifference hx h (mem_sdiff.mpr ⟨u,fun d => ne (not_joined d hl b a)⟩)
  have r1 := g.manySound small f hl a
  have r2 := g.manySound small h hl b
  have v := g.overlapCost hx u w ne hl a b
  have := (g.ordinaryCost hx).2
  omega

theorem companionUnjoined (small : r < q) (hx : defect q F x = 1)
    (hy : y ∈ companions q F x) (hz : z ∈ companions q F x) : z ∈ forced F y := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro w
  obtain ⟨L,hl,u⟩ := mem_biUnion.mp w
  obtain ⟨a,b⟩ := mem_filter.mp hl
  exact (mem_erase.mp u).1 (g.companionsMiss small hx hz hy a (mem_erase.mp u).2 b)

private theorem differenceSum (small : r < q) (hx : defect q F x = 1)
    (hy : y ∈ companions q F x) :
    ∑ z ∈ companions q F x, ((forced F y \ forced F z).card : ℤ) <
      (companions q F x).card := by
  have a := (mem_filter.mp hy).2
  have b (z) (hz : z ∈ companions q F x) : ((forced F y \ forced F z).card : ℤ) =
      ∑ L ∈ broken F z, share F y L := g.diff_eq a (g.companionUnjoined small hx hy hz)
  have p : (↑(companions q F x) : Set β).PairwiseDisjoint (broken F) := by
    intro v hv w hw ne
    apply disjoint_left.mpr
    intro L hl h
    obtain ⟨i,j⟩ := mem_filter.mp (mem_filter.mp hl).1
    exact ne (g.companionsMiss small hx hv hw i j (mem_filter.mp (mem_filter.mp h).1).2)
  have sub : (companions q F x).biUnion (broken F) ⊆ F := by
    intro L h
    obtain ⟨v,_,r⟩ := mem_biUnion.mp h
    exact (mem_filter.mp (mem_filter.mp r).1).1
  have eq : companions q F y = companions q F x := by
    have w : x ∈ companions q F y := mem_filter.mpr ⟨forced_symm (mem_filter.mp hy).1,hx⟩
    ext v
    exact ⟨fun h => mem_filter.mpr ⟨g.companionUnjoined small a w h,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨g.companionUnjoined small hx hy h,(mem_filter.mp h).2⟩⟩
  rw [sum_congr rfl b,←sum_biUnion p]
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun L _ _ => shareNonneg F y L)) ?_
  rw [shareSum,←eq]
  exact g.manyCompanions small a

private theorem twoDifferences (small : r < q) (hx : defect q F x = 1)
    (hy : defect q F y = 1) (ne : forced F x ≠ forced F y) :
    2 ≤ ((forced F x \ forced F y).card : ℤ) := by
  have h : ¬forced F x ⊆ forced F y :=
    fun p => ne (eq_of_subset_of_card_le p (by have := g.forcedSize hx; have := g.forcedSize hy; omega))
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr h
  have a := g.throughDifference hx hy hz
  have b := g.outsidePositive hx.ge (mem_sdiff.mp hz).1
  have w := g.soundBound b
  have t : 0 < ((sound F z).card - (1:ℤ)) :=
    pos_of_mul_pos_left (lt_of_lt_of_le
      (mul_pos (by have := g.order; omega) (by omega)) w) (by omega)
  omega

/-- Two ordinary points which are not joined force the same new line. -/
theorem sameForced (small : r < q) (hx : defect q F x = 1)
    (hy : defect q F y = 1) (h : y ∈ forced F x) : forced F x = forced F y := by
  by_contra ne
  have u := g.differenceSum small hx (y := x) (mem_filter.mpr ⟨mem_forced F x,hx⟩)
  have v := g.differenceSum small hx (y := y) (mem_filter.mpr ⟨h,hy⟩)
  have d (z) (hz : z ∈ companions q F x) : (2:ℤ) ≤
      (forced F x \ forced F z).card + ((forced F y \ forced F z).card : ℤ) := by
    have a := (mem_filter.mp hz).2
    by_cases e : forced F x = forced F z
    · have := g.twoDifferences small hy a (fun s => ne (e.trans s.symm))
      omega
    have := g.twoDifferences small hx a e
    omega
  have w := sum_le_sum d
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at w
  omega

end Core
end PlaneCompletion.OneSide
