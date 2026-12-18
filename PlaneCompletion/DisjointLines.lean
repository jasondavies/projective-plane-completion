module

public import PlaneCompletion.OrdinaryPoints
public import PlaneCompletion.ForcedLines

@[expose] public section

/-! A pair of disjoint lines forces many lines consisting entirely of points
of defect at least two. Count their intersections and disjoint pairs together. -/
open Finset
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide

variable {β : Type} [Fintype β] {F D : Finset (Finset β)} {L K : Finset β}
  {x y : β} {q r : ℤ}

def severe (q : ℤ) (F : Finset (Finset β)) :=
  F.filter fun L => ∀ x ∈ L, 2 ≤ defect q F x

def clean (q : ℤ) (F : Finset (Finset β)) := F \ severe q F

namespace Core
variable (g : Core q r F)
include g

private theorem moreMisses (small : r < q) (hl : L ∈ F) (hk : K ∈ F)
    (d : Disjoint L K) (hx : x ∈ L) (a : defect q F x = 1) :
    (missed F L).card < (missed F K).card := by
  let U := companions q F x
  have lo : (missed F L).card < U.card := by
    have e : ((missed F L).card : ℤ) ≤ cost F x :=
      single_le_sum (fun J _ => Int.natCast_nonneg (missed F J).card) (mem_filter.mpr ⟨hl,hx⟩)
    exact Int.ofNat_lt.mp (e.trans_lt (g.manyCompanions small a))
  have multi : 2 ≤ (K ∩ forced F x).card := by
    have m : L ∈ broken F x ∩ missed F K := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hx⟩,⟨K,mem_filter.mpr ⟨hk,d⟩⟩⟩,mem_filter.mpr ⟨hl,d.symm⟩⟩
    rw [g.traceForced a hk]
    have := card_pos.mpr ⟨L,m⟩
    omega
  have same (y) (hy : y ∈ U) : forced F x = forced F y :=
    g.sameForced small a (mem_filter.mp hy).2 (mem_filter.mp hy).1
  have sub : U ⊆ (missed F K).biUnion (fun J => J ∩ U) := by
    intro y hy
    have v := multi
    rw [same y hy,g.traceForced (mem_filter.mp hy).2 hk] at v
    obtain ⟨J,hj⟩ := card_pos.mp (show 0 < (broken F y ∩ missed F K).card by omega)
    exact mem_biUnion.mpr ⟨J,(mem_inter.mp hj).2,
      mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_inter.mp hj).1).1).2,hy⟩⟩
  have le (J) (hj : J ∈ missed F K) : (J ∩ U).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨v,w⟩ := mem_inter.mp hz
    obtain ⟨p,u⟩ := mem_inter.mp hy
    exact not_joined (by rw [←same z w]; exact (mem_filter.mp u).1)
      (mem_filter.mp hj).1 v p
  have b := sum_le_sum le
  rw [sum_const,smul_eq_mul,mul_one] at b
  exact lo.trans_le ((card_le_card sub).trans (card_biUnion_le.trans b))

private theorem disjointSevere (small : r < q) (hl : L ∈ F) (hk : K ∈ F)
    (d : Disjoint L K) (a : L ∉ severe q F) : K ∈ severe q F := by
  have point {J H} (p : J ∈ F) (h : H ∈ F) (e : Disjoint J H)
      (b : J ∉ severe q F) : ∃ x ∈ J, defect q F x = 1 := by
    by_contra! n
    refine b (mem_filter.mpr ⟨p,?_⟩)
    intro x hx
    have := g.positiveOnBroken p ⟨H,mem_filter.mpr ⟨h,e⟩⟩ hx
    have := n x hx
    omega
  by_contra w
  obtain ⟨x,hx,v⟩ := point hl hk d a
  obtain ⟨y,hy,u⟩ := point hk hl d.symm w
  exact (g.moreMisses small hl hk d hx v).not_ge (g.moreMisses small hk hl d.symm hy u).le

theorem manySevere (small : r < q) (hl : L ∈ F) (hk : K ∈ F) (d : Disjoint L K) :
    q+1-r ≤ ((severe q F).card : ℤ) := by
  by_cases sub : missed F L ⊆ severe q F
  · exact (g.many hl hk d).trans (Int.ofNat_le.mpr (card_le_card sub))
  obtain ⟨J,hj,v⟩ := not_subset.mp sub
  obtain ⟨p,u⟩ := mem_filter.mp hj
  have a : missed F J ⊆ severe q F := fun _ h =>
    g.disjointSevere small p (mem_filter.mp h).1 (mem_filter.mp h).2 v
  exact (g.many p hl u.symm).trans (Int.ofNat_le.mpr (card_le_card a))

omit g [Fintype β] in
private theorem symmetricCount (A B : Finset (Finset β)) :
    (∑ L ∈ A, ((missed B L).card : ℤ)) = ∑ K ∈ B, ((missed A K).card : ℤ) := by
  simp only [missed,←sum_boole]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => if_congr disjoint_comm rfl rfl))

omit g [Fintype β] in
private theorem bothSides (sub : D ⊆ F) :
    2*(∑ L ∈ D, ((missed F L).card : ℤ)) ≤
      (∑ L ∈ F, ((missed F L).card : ℤ)) + ∑ L ∈ D, ((missed D L).card : ℤ) := by
  have z (L) (_ : L ∈ F \ D) :
      ((missed D L).card : ℤ) ≤ (missed F L).card :=
    Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ sub))
  have e := sum_le_sum z
  rw [sum_sdiff_eq_sub sub,sum_sdiff_eq_sub sub,symmetricCount F D] at e
  linarith only [e]

theorem internalPairs (D : Finset (Finset β)) (sub : D ⊆ F) :
    (∑ L ∈ D, ((missed D L).card : ℤ)) +
      (∑ x, ((pencil D x).card : ℤ)*((pencil D x).card- (1:ℤ))) = (D.card : ℤ)*(D.card-1) := by
  have z : Core q (planeSize q-D.card) D :=
    ⟨g.order,g.points,by ring,fun L hl => g.length L (sub hl),
      fun _ h _ k => g.linear (sub h) (sub k)⟩
  have a := count D
  rw [sum_congr rfl z.length,sum_const,nsmul_eq_mul] at a
  have e (x) : (defect q D x)^2 = (q+1)^2 - (2*q+1)*(pencil D x).card +
      ((pencil D x).card : ℤ)*((pencil D x).card- (1:ℤ)) := by rw [defect]; ring
  rw [z.pairs,sum_congr rfl (fun x _ => e x),sum_add_distrib,sum_sub_distrib,sum_const,
    nsmul_eq_mul,card_univ,g.points,←mul_sum,a,planeSize]
  ring

/-- Count twice over the selected lines, crediting one ordered pair back
for each internal meeting or internal disjointness. -/
theorem fewSevere (pos : 0 ≤ r) (small : r < q) : 3*((severe q F).card : ℤ) < q := by
  let D := severe q F
  let d : ℤ := D.card
  have sub : D ⊆ F := filter_subset _ _
  have h (J) (hj : J ∈ D) := (mem_filter.mp hj).2
  have b (J) (hj : J ∈ D) : 2*(q+1)-r ≤ ((missed F J).card : ℤ) := by
    have low : (∑ _x ∈ J, (2 : ℤ)) ≤ ∑ x ∈ J, defect q F x := sum_le_sum (h J hj)
    rw [sum_const,nsmul_eq_mul,g.length _ (sub hj)] at low
    rw [g.misses (sub hj)]
    omega
  have w (x) (_ : x ∈ (univ : Finset β)) :
      2*((pencil D x).card : ℤ)-((pencil D x).card : ℤ)*((pencil D x).card-1) ≤
        (defect q F x)^2 - defect q F x := by
    by_cases z : (pencil D x).card = 0
    · rw [z,Nat.cast_zero]
      linarith only [cons (defect q F x-1)]
    obtain ⟨J,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
    obtain ⟨u,v⟩ := mem_filter.mp hj
    have f := h J u x v
    nlinarith only [cons ((pencil D x).card- (2:ℤ)),f]
  have a := sum_le_sum w
  have c := count D
  rw [sum_congr rfl (fun J hj => g.length J (sub hj)),sum_const,nsmul_eq_mul] at c
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,c,g.total] at a
  have e := sum_le_sum b
  rw [sum_const,nsmul_eq_mul] at e
  have p := g.internalPairs D sub
  have u := bothSides sub
  rw [g.pairs] at u
  have base : d*(q+1) ≤ r*(r-1) := by
    have lo := sum_le_sum_of_subset_of_nonneg (f := fun L => ((missed F L).card : ℤ))
      sub (fun _ _ _ => Int.natCast_nonneg _)
    rw [g.pairs] at lo
    have sq := sum_le_sum (s := univ) fun x _ =>
      show defect q F x ≤ (defect q F x)^2 by linarith only [cons (defect q F x-1)]
    rw [g.total] at sq
    unfold d
    linarith only [e,lo,sq,mul_nonneg (Int.natCast_nonneg D.card)
      (show 0 ≤ q+1-r by omega)]
  have less : r*(r-1) < q^2 := by
    linarith only [pos,mul_pos (show 0 < q-r by omega) (show 0 < q+r by omega)]
  have le : d < q := by
    by_contra! bad
    linarith only [base,less,mul_le_mul_of_nonneg_right bad (show 0 ≤ q+1 by omega),pos,small]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ q by omega)
  unfold d at *
  linarith only [p,a,e,u,less,mul_nonneg (Int.natCast_nonneg D.card)
    (show 0 ≤ 3*q+7-2*r-(D.card:ℤ) by omega)]

theorem enoughSingles (pos : 0 ≤ r) (small : r < q) :
    ((severe q F).card : ℤ)*(q+1) ≤ (singles q (clean q F)).card := by
  have same (x) (hx : defect q F x = 1) : pencil (clean q F) x = pencil F x := by
    ext L
    simp only [clean,pencil,mem_filter,mem_sdiff]
    have w (h : L ∈ severe q F) (a : x ∈ L) := (mem_filter.mp h).2 x a
    grind
  have sub : singles q F ⊆ singles q (clean q F) := by
    intro x hx
    have a := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [defect,same _ a]
    exact a
  have t (x) (_ : x ∈ (univ : Finset β)) :
      2*defect q F x - (defect q F x)^2 ≤ if defect q F x = 1 then 1 else 0 := by
    split
    · rename_i h; rw [h]; norm_num
    rename_i n
    have := g.nonneg x
    rcases eq_or_ne (defect q F x) 0 with h|h
    · rw [h]; norm_num
    linarith only [mul_nonneg this (show 0 ≤ defect q F x-2 by omega)]
  have a := sum_le_sum t
  rw [sum_sub_distrib,←mul_sum,g.total,sum_boole] at a
  have b (L) (hl : L ∈ severe q F) : q+1 ≤ ((missed F L).card : ℤ) := by
    have u := sum_le_sum (mem_filter.mp hl).2
    rw [sum_const,nsmul_eq_mul,g.length _ (mem_filter.mp hl).1] at u
    rw [g.misses (mem_filter.mp hl).1]; omega
  have h : severe q F ⊆ F := filter_subset _ _
  have u := (sum_le_sum b).trans (sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => Int.natCast_nonneg _))
  rw [sum_const,nsmul_eq_mul,g.pairs] at u
  apply le_trans _ (Int.ofNat_le.mpr (card_le_card sub))
  unfold singles
  linarith only [a,u,mul_nonneg pos (show 0 ≤ q+2-r by omega)]

theorem completeClean (pos : 0 ≤ r) (small : r < q) :
    ∃ T, Core q 0 T ∧ clean q F ⊆ T := by
  have sub : severe q F ⊆ F := filter_subset _ _
  have h : clean q F ⊆ F := sdiff_subset
  have p : Core q (r+(severe q F).card) (clean q F) := by
    refine ⟨g.order,g.points,?_,fun L hl => g.length L (h hl),fun _ a _ b => g.linear (h a) (h b)⟩
    rw [clean,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),g.lines]
    ring
  have m : Intersecting (clean q F) := fun _ a _ b e => (mem_sdiff.mp b).2
    (g.disjointSevere small (h a) (h b) e (mem_sdiff.mp a).2)
  exact p.restoreMany pos (by omega) (Int.natCast_nonneg _) m (g.enoughSingles pos small)

end Core
end PlaneCompletion.OneSide
