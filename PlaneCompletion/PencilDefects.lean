module

public import PlaneCompletion.Pencils

@[expose] public section

/-! Count disjoint lines locally at a point. The points outside its
pencil give a second expression for the same sum of defects. -/
open Finset
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide

variable {β : Type} [Fintype β] {F : Finset (Finset β)} {L K : Finset β}
  {x y : β} {q r : ℤ}

def forced (F : Finset (Finset β)) (x : β) := univ \ covered F x
def broken (F : Finset (Finset β)) (x : β) :=
  (pencil F x).filter fun L => (missed F L).Nonempty
def sound (F : Finset (Finset β)) (x : β) := pencil F x \ broken F x
def cost (F : Finset (Finset β)) (x : β) : ℤ :=
  ∑ L ∈ pencil F x, ((missed F L).card : ℤ)

theorem mem_forced (F : Finset (Finset β)) (x : β) : x ∈ forced F x :=
  mem_sdiff.mpr ⟨mem_univ _,missSelf _ _⟩

theorem not_joined (h : y ∈ forced F x) (hl : L ∈ F) (hx : x ∈ L) (hy : y ∈ L) :
    y = x := by
  by_contra ne
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr
    ⟨L,mem_filter.mpr ⟨hl,hx⟩,mem_erase.mpr ⟨ne,hy⟩⟩)

theorem forced_symm (h : y ∈ forced F x) : x ∈ forced F y := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro a
  obtain ⟨L,hl,hx⟩ := mem_biUnion.mp a
  obtain ⟨b,c⟩ := mem_filter.mp hl
  exact (mem_erase.mp hx).1 (not_joined h b (mem_erase.mp hx).2 c).symm

omit [Fintype β] in
theorem cost_broken (F : Finset (Finset β)) (x : β) :
    cost F x = ∑ L ∈ broken F x, ((missed F L).card : ℤ) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro L hl a
  have : ¬ (missed F L).Nonempty := fun b => a (mem_filter.mpr ⟨hl,b⟩)
  simp [not_nonempty_iff_eq_empty.mp this]

namespace Core
variable (g : Core q r F)
include g

theorem outside (x : β) : ((forced F x).card : ℤ) = q*defect q F x+1 := by
  have c := g.linear.coverSize x
  rw [sum_congr rfl (g := fun _ => q) (fun L hl => by
    rw [g.length _ (mem_filter.mp hl).1]; ring),sum_const,nsmul_eq_mul] at c
  rw [forced,card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ,g.points,planeSize,defect]
  linarith only [c]

theorem forcedSize (a : defect q F x = 1) : ((forced F x).card : ℤ) = q+1 := by
  rw [g.outside,a,mul_one]

theorem outsidePositive (a : 1 ≤ defect q F x) (hy : y ∈ forced F x) : 1 ≤ defect q F y := by
  by_contra! h
  have e : defect q F y = 0 := by have := g.nonneg y; omega
  have s := g.outside y
  rw [e,mul_zero] at s
  have z := card_le_one.mp (show (forced F y).card ≤ 1 by omega) x (forced_symm hy) y (mem_forced F y)
  subst x
  omega

theorem positiveOnBroken (hl : L ∈ F) (bad : (missed F L).Nonempty) (hx : x ∈ L) :
    1 ≤ defect q F x := by
  obtain ⟨K,hk⟩ := bad
  obtain ⟨k,d⟩ := mem_filter.mp hk
  by_contra! a
  unfold defect at a
  exact (g.linear.fullPoint g.order g.points (fun i hi => (g.length i hi).ge)
    (x := x) (by omega)).2 L hl hx K k d

theorem cost_eq (x : β) :
    cost F x + ∑ y ∈ forced F x, (defect q F y-1) =
      defect q F x*(r-defect q F x)+defect q F x-1 := by
  have p (L) (hl : L ∈ pencil F x) :
      ((missed F L).card : ℤ) = (∑ y ∈ L.erase x, defect q F y) + (defect q F x-r) := by
    rw [g.misses (mem_filter.mp hl).1, sum_erase_eq_sub (mem_filter.mp hl).2]
    ring
  have c : (∑ y ∈ covered F x, defect q F y) =
      ∑ L ∈ pencil F x, ∑ y ∈ L.erase x, defect q F y :=
    sum_biUnion (g.linear.pencilDisjoint x)
  have z : (∑ y ∈ forced F x, defect q F y) =
      (∑ y, defect q F y) - ∑ y ∈ covered F x, defect q F y :=
    sum_sdiff_eq_sub (subset_univ _)
  rw [cost,sum_congr rfl p,sum_add_distrib,sum_const,nsmul_eq_mul,←c,sum_sub_distrib,
    z,g.total,sum_const,nsmul_eq_mul,g.outside,defect]
  ring

theorem cost_le (a : 1 ≤ defect q F x) : cost F x ≤ defect q F x*(r-defect q F x) := by
  have z : defect q F x-1 ≤ ∑ y ∈ forced F x, (defect q F y-1) :=
    single_le_sum (fun y hy => sub_nonneg.mpr (g.outsidePositive a hy)) (mem_forced F x)
  linarith only [z,g.cost_eq x]

theorem cost_lb (x : β) :
    (broken F x).card * (q-r+defect q F x) ≤ cost F x := by
  have z (L) (hl : L ∈ broken F x) : q-r+defect q F x ≤ ((missed F L).card : ℤ) := by
    obtain ⟨p,b⟩ := mem_filter.mp hl
    obtain ⟨i,j⟩ := mem_filter.mp p
    have h : (∑ _ ∈ L.erase x, (1 : ℤ)) ≤ ∑ y ∈ L.erase x, defect q F y :=
      sum_le_sum fun _ hy => g.positiveOnBroken i b (mem_erase.mp hy).2
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem j,sum_erase_eq_sub j] at h
    rw [g.misses i]
    have := g.length L i
    have := g.order
    omega
  have e := sum_le_sum z
  rw [sum_const,nsmul_eq_mul,←cost_broken] at e
  exact e

theorem soundBound (a : 1 ≤ defect q F x) :
    q*(q-r) ≤ ((sound F x).card- (1:ℤ))*(q-r+defect q F x) := by
  have z := (g.cost_lb x).trans (g.cost_le a)
  have e : broken F x ⊆ pencil F x := filter_subset _ _
  rw [sound,card_sdiff_of_subset e,Nat.cast_sub (card_le_card e)]
  unfold defect at *
  linarith only [z]

theorem ordinaryCost (hx : defect q F x = 1) :
    (broken F x).card * (q+1-r) ≤ cost F x ∧ cost F x ≤ r-1 := by
  have a := g.cost_lb x
  have b := g.cost_le hx.ge
  rw [hx] at a b
  constructor
  · linarith only [a]
  · linarith only [b]

theorem traceForced (hx : defect q F x = 1) (hl : L ∈ F) :
    (L ∩ forced F x).card = 1 + (broken F x ∩ missed F L).card := by
  have eq : broken F x ∩ missed F L = (pencil F x).filter (Disjoint L) := by
    ext K
    constructor
    · intro a
      obtain ⟨b,c⟩ := mem_inter.mp a
      exact mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp c).2⟩
    · intro a
      obtain ⟨p,d⟩ := mem_filter.mp a
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨p,⟨L,mem_filter.mpr ⟨hl,d.symm⟩⟩⟩,
        mem_filter.mpr ⟨(mem_filter.mp p).1,d⟩⟩
  rw [eq]
  by_cases a : x ∈ L
  · have one : L ∩ forced F x = {x} := by
      ext y
      constructor
      · intro h
        obtain ⟨hy,b⟩ := mem_inter.mp h
        exact mem_singleton.mpr (not_joined b hl a hy)
      · intro h
        rw [mem_singleton.mp h]
        exact mem_inter.mpr ⟨a,mem_forced F x⟩
    have zero : (pencil F x).filter (Disjoint L) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro K h
      obtain ⟨p,d⟩ := mem_filter.mp h
      exact disjoint_left.mp d a (mem_filter.mp p).2
    simp [one,zero]
  have e (K) (hk : K ∈ pencil F x) :
      (L ∩ K).card = if ¬Disjoint L K then 1 else 0 := by
    obtain ⟨i,j⟩ := mem_filter.mp hk
    split
    · rename_i h
      have b := card_pos.mpr (ne_empty_iff_nonempty.mp
        (fun e => h (disjoint_iff_inter_eq_empty.mpr e)))
      exact le_antisymm (g.linear hl i (by rintro rfl; contradiction)) b
    · rename_i h
      rw [disjoint_iff_inter_eq_empty.mp (not_not.mp h),card_empty]
  have t := g.linear.trace a
  rw [sum_congr rfl e,sum_boole,Nat.cast_id] at t
  have z := card_filter_add_card_filter_not (s := pencil F x) (Disjoint L)
  have b : L ∩ forced F x = L \ covered F x := by ext; simp [forced]
  rw [b]
  have := card_sdiff_add_card_inter L (covered F x)
  have := g.length L hl
  unfold defect at hx
  omega

theorem soundSingle (hx : defect q F x = 1) (h : L ∈ sound F y) :
    (L ∩ forced F x).card = 1 := by
  obtain ⟨p,b⟩ := mem_sdiff.mp h
  have e : ¬ (missed F L).Nonempty := fun a => b (mem_filter.mpr ⟨p,a⟩)
  rw [g.traceForced hx (mem_filter.mp p).1,not_nonempty_iff_eq_empty.mp e]
  simp

theorem diff_eq (hx : defect q F x = 1) (hy : y ∈ forced F x) :
    ((forced F x \ forced F y).card : ℤ) =
      ∑ L ∈ broken F y, ((broken F x ∩ missed F L).card : ℤ) := by
  have t := g.linear.trace (L := (forced F x).erase y) (x := y) (notMem_erase _ _)
  have e : (forced F x).erase y ∩ covered F y = forced F x \ forced F y := by
    ext z
    by_cases h : z = y
    · subst z; simp [forced,missSelf]
    simp [forced,h]
  have a (L) (hl : L ∈ pencil F y) :
      ((forced F x).erase y ∩ L).card = (broken F x ∩ missed F L).card := by
    obtain ⟨i,j⟩ := mem_filter.mp hl
    have c := card_erase_add_one (s := L ∩ forced F x) (mem_inter.mpr ⟨j,hy⟩)
    have p : (L ∩ forced F x).erase y = (forced F x).erase y ∩ L := by
      ext; simp only [mem_erase,mem_inter]; tauto
    rw [p,g.traceForced hx i] at c
    omega
  rw [e,sum_congr rfl a] at t
  rw [t,Nat.cast_sum]
  symm
  apply sum_subset (filter_subset _ _)
  intro L hl b
  have no : ¬ (missed F L).Nonempty := fun v => b (mem_filter.mpr ⟨hl,v⟩)
  simp [not_nonempty_iff_eq_empty.mp no]

theorem sameSize (hx : defect q F x = 1) (hy : defect q F y = 1) :
    (forced F x \ forced F y).card = (forced F y \ forced F x).card := by
  have a := card_sdiff_add_card_inter (forced F x) (forced F y)
  have b := card_sdiff_add_card_inter (forced F y) (forced F x)
  rw [inter_comm] at b
  have := g.forcedSize hx
  have := g.forcedSize hy
  omega

theorem throughDifference (hx : defect q F x = 1) (hy : defect q F y = 1)
    {z} (hz : z ∈ forced F x \ forced F y) :
    (sound F z).card ≤ (forced F x \ forced F y).card := by
  obtain ⟨hxz,hyz⟩ := mem_sdiff.mp hz
  have a (L) (hl : L ∈ sound F z) : 1 ≤ ((forced F y).erase z ∩ L).card := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (L ∩ forced F y).card by
      rw [g.soundSingle hy hl]; decide)
    obtain ⟨h,j⟩ := mem_inter.mp hw
    exact card_pos.mpr ⟨w,mem_inter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,j⟩,h⟩⟩
  have sub : (sound F z).biUnion (fun L => (forced F y).erase z ∩ L) ⊆ forced F y \ forced F x := by
    intro w hw
    obtain ⟨L,hl,e⟩ := mem_biUnion.mp hw
    obtain ⟨h,hL⟩ := mem_inter.mp e
    have b := (mem_filter.mp (mem_sdiff.mp hl).1).2
    exact mem_sdiff.mpr ⟨(mem_erase.mp h).2,fun bad => (mem_erase.mp h).1
      (card_le_one.mp (g.soundSingle hx hl).le w (mem_inter.mpr ⟨hL,bad⟩) z
        (mem_inter.mpr ⟨b,hxz⟩))⟩
  have dis : (↑(sound F z) : Set (Finset β)).PairwiseDisjoint
      (fun L => (forced F y).erase z ∩ L) := by
    intro L hl K hk ne
    apply disjoint_left.mpr
    intro w hw hw'
    have e := g.linear.pencilDisjoint z (mem_sdiff.mp hl).1 (mem_sdiff.mp hk).1 ne
    have wn := (mem_erase.mp (mem_inter.mp hw).1).1
    exact disjoint_left.mp e (mem_erase.mpr ⟨wn,(mem_inter.mp hw).2⟩)
      (mem_erase.mpr ⟨wn,(mem_inter.mp hw').2⟩)
  have c := card_le_card sub
  rw [card_biUnion dis,←g.sameSize hx hy] at c
  have b := sum_le_sum a
  rw [sum_const,smul_eq_mul,mul_one] at b
  exact b.trans c

end Core
end PlaneCompletion.OneSide
