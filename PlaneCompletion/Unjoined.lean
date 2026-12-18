module

public import PlaneCompletion.Pencils

@[expose] public section

/-! The pencil through x leaves a set U of other points unjoined to x.
A retained line avoiding x has at least 1+y(x) plus its own excess
points in U. Count both incidences and excesses on that set. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide.Boundary
variable {β : Type} [Fintype β] {F : Finset (Finset β)}
  {L : Finset β} {q k u : ℤ} {x : β}

def excess (q : ℤ) (L : Finset β) := (L.card : ℤ)-(q+1)
def load (F : Finset (Finset β)) (w : Finset β → ℤ) (x : β) := ∑ L ∈ pencil F x, w L
def weight (q : ℤ) (F : Finset (Finset β)) := load F (excess q)
def gap (q : ℤ) (F : Finset (Finset β)) (x : β) := q-((pencil F x).card : ℤ)
def unjoined (F : Finset (Finset β)) (x : β) := univ \ insert x (covered F x)

omit [Fintype β] in
theorem restricted (F : Finset (Finset β)) (w : Finset β → ℤ) (U : Finset β) :
    ∑ z ∈ U, load F w z = ∑ L ∈ F, ((L ∩ U).card : ℤ)*w L := by
  simp only [load,pencil,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro L _
  rw [←sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul]

structure Family (q k u : ℤ) (F : Finset (Finset β)) : Prop where
  points : (Fintype.card β : ℤ) = planeSize q
  lines : (F.card : ℤ) = q^2+1-k
  linear : Linear F
  nonneg : ∀ L ∈ F, 0 ≤ excess q L
  total : (∑ L ∈ F, excess q L) = k+u
  upper : ∀ x, 0 ≤ gap q F x

namespace Family
variable (g : Family q k u F)
include g

theorem size (x : β) : ((unjoined F x).card : ℤ) = q*(1+gap q F x)-weight q F x := by
  have h (L : Finset β) : (L.card : ℤ)-1 = q+excess q L := by unfold excess; ring
  rw [unjoined,card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ,g.points,planeSize,card_insert_of_notMem (missSelf _ _),Nat.cast_add,Nat.cast_one,
    g.linear.coverSize]
  simp_rw [h]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,gap,weight,load]
  ring

theorem trace (hl : L ∈ F \ pencil F x) :
    1+gap q F x+excess q L ≤ ((L ∩ unjoined F x).card : ℤ) := by
  have a := (mem_sdiff.mp hl).1
  have b : x ∉ L := fun v => (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨a,v⟩)
  have eq : L ∩ unjoined F x = L \ covered F x := by
    ext y
    simp [unjoined]
    grind
  have le (K) (hk : K ∈ pencil F x) : (L ∩ K).card ≤ 1 :=
    g.linear a (mem_filter.mp hk).1 (by rintro rfl; exact b (mem_filter.mp hk).2)
  have z := sum_le_sum le
  rw [←g.linear.trace b,sum_const,smul_eq_mul,mul_one] at z
  rw [eq,card_sdiff,inter_comm (covered F x),gap,excess]
  omega

theorem avoiding (w : Finset β → ℤ) (hw : ∀ L ∈ F, 0 ≤ w L) (x : β) :
    ∑ L ∈ F \ pencil F x, (1+gap q F x+excess q L)*w L ≤
      ∑ z ∈ unjoined F x, load F w z := by
  rw [restricted]
  exact (sum_le_sum fun L hl => mul_le_mul_of_nonneg_right (g.trace hl)
    (hw L (mem_sdiff.mp hl).1)).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun L hl _ => mul_nonneg (Int.natCast_nonneg _) (hw L hl)))

theorem lower (x : β) :
    (gap q F x+2)*(k+u-weight q F x) ≤ ∑ z ∈ unjoined F x, weight q F z := by
  refine le_trans ?_ (g.avoiding (excess q) g.nonneg x)
  have sub : pencil F x ⊆ F := filter_subset _ _
  rw [←g.total,weight,load,←sum_sdiff_eq_sub sub,mul_sum]
  refine sum_le_sum fun L _ => ?_
  linarith only [cons (excess q L-1)]

/-- Keep the full remainder in the unweighted count for the equality case. -/
def remainder (q : ℤ) (F : Finset (Finset β)) (x : β) (L : Finset β) :=
  ((L ∩ unjoined F x).card : ℤ) - (1+gap q F x+excess q L)

theorem identity (x : β) :
    (∑ z ∈ unjoined F x, gap q F z) +
      ∑ L ∈ F \ pencil F x, remainder q F x L =
      gap q F x*(k+u-weight q F x)-(gap q F x+1)*u-
        (q-1-gap q F x)*(weight q F x-gap q F x-1) := by
  have sub : pencil F x ⊆ F := filter_subset _ _
  have z : ∑ L ∈ F \ pencil F x, ((L ∩ unjoined F x).card : ℤ) =
      ∑ z ∈ unjoined F x, ((pencil F z).card : ℤ) := by
    have d := restricted F (fun _ => 1) (unjoined F x)
    simp only [load,sum_const,nsmul_eq_mul,mul_one] at d
    rw [d]
    apply sum_subset sdiff_subset
    intro L hl h
    have hx : x ∈ L := (mem_filter.mp (show L ∈ pencil F x from
      Classical.byContradiction fun bad => h (mem_sdiff.mpr ⟨hl,bad⟩))).2
    have a : L ∩ unjoined F x = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨b,c⟩ := mem_inter.mp hy
      apply (mem_sdiff.mp c).2
      by_cases p : y = x
      · exact mem_insert.mpr (Or.inl p)
      exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
        ⟨L,mem_filter.mpr ⟨hl,hx⟩,mem_erase.mpr ⟨p,b⟩⟩))
    simp [a]
  have a : ∑ z ∈ unjoined F x, gap q F z =
      ((unjoined F x).card : ℤ)*q - ∑ z ∈ unjoined F x, ((pencil F z).card : ℤ) := by
    rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib]; rfl
  rw [a,g.size]
  unfold remainder
  rw [sum_sub_distrib,z,sum_add_distrib,sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,
    Nat.cast_sub (card_le_card sub),g.lines,sum_sdiff_eq_sub sub,g.total]
  unfold gap weight load
  ring

theorem bound (x : β) :
    ∑ z ∈ unjoined F x, gap q F z ≤
      gap q F x*(k+u-weight q F x)-(gap q F x+1)*u-
        (q-1-gap q F x)*(weight q F x-gap q F x-1) := by
  rw [←g.identity]
  exact le_add_of_nonneg_right (sum_nonneg fun L hl => sub_nonneg.mpr (g.trace hl))

end Family

/-- Select a point with minimum y/p among the strict violations p>y.
Every other point satisfies the cross-multiplied ratio inequality. -/
private theorem leastRatio {y p : β → ℤ} (hn : ∀ x, 0 ≤ y x)
    (bad : ∃ x, y x < p x) :
    ∃ x, y x < p x ∧ ∀ z, y x*p z ≤ p x*y z := by
  let S := univ.filter fun x => y x < p x
  have pos (x) (hx : x ∈ S) : 0 < p x := (hn x).trans_lt (mem_filter.mp hx).2
  have n : S.Nonempty := by obtain ⟨x,hx⟩ := bad; exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,h⟩ := exists_min_image S (fun x => (y x : ℚ)/p x) n
  have a := (mem_filter.mp hx).2
  refine ⟨x,a,?_⟩
  intro z
  by_cases b : y z < p z
  · have hz : z ∈ S := mem_filter.mpr ⟨mem_univ _,b⟩
    have w := (div_le_div_iff₀ (by exact_mod_cast pos x hx : (0:ℚ) < p x)
      (by exact_mod_cast pos z hz : (0:ℚ) < p z)).mp (h z hz)
    rw [mul_comm (y z : ℚ)] at w
    exact_mod_cast w
  exact (mul_le_mul_of_nonneg_left (not_lt.mp b) (hn x)).trans
    (mul_le_mul_of_nonneg_right a.le (hn z))

namespace Family
variable (g : Family q k u F)
include g

theorem gapSum : ∑ x, gap q F x = q*k-u-1 := by
  have w := g.total
  unfold excess at w
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,g.lines] at w
  simp only [gap,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,g.points,count,planeSize]
  linarith only [w]

theorem weightSum : (q+1)*(k+u) ≤ ∑ x, weight q F x := by
  rw [←g.total,mul_sum,weight,restricted]
  refine sum_le_sum fun L _ => ?_
  rw [inter_univ]
  unfold excess
  linarith only [sq_nonneg ((L.card:ℤ)-(q+1))]

theorem cap (x : β) : weight q F x ≤ k+u := by
  rw [←g.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => g.nonneg i hi)

theorem minimum (hk : 0 ≤ k) (hu : 0 ≤ u) (hq : 0 ≤ q) :
    ∃ x, gap q F x < weight q F x ∧
      ∀ z, gap q F x*weight q F z ≤ weight q F x*gap q F z := by
  apply leastRatio g.upper
  by_contra! h
  have w := sum_le_sum (s := univ) (fun x _ => h x)
  rw [g.gapSum] at w
  linarith only [w,g.weightSum,hu,hk,mul_nonneg hq hu]

theorem squeeze (hx : gap q F x < weight q F x)
    (ratio : ∀ z, gap q F x*weight q F z ≤ weight q F x*gap q F z) :
    let y := gap q F x
    let p := weight q F x
    y*(k+u-p)+(p+y*(y+1))*u+(p-y-1)*(p*(q-1)-y*k) ≤ 0 := by
  have r := sum_le_sum (s := unjoined F x) fun z _ => ratio z
  rw [←mul_sum,←mul_sum] at r
  have pp := (g.upper x).trans hx.le
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (g.lower x) (g.upper x),
    mul_le_mul_of_nonneg_left (g.bound x) pp,r]

theorem contradiction (hu : 1 ≤ u) (small : k ≤ q-1) (hk : 0 ≤ k) : False := by
  obtain ⟨x,hx,r⟩ := g.minimum hk (by omega) (by omega)
  have h := g.squeeze hx r
  let p := weight q F x
  let y := gap q F x
  have hy : 0 ≤ y := g.upper x
  have hp : y < p := hx
  have pp : 0 < p := by omega
  have w : 0 ≤ p*(q-1)-y*k := sub_nonneg.mpr (mul_le_mul hp.le small hk pp.le)
  have pos := mul_pos (add_pos_of_pos_of_nonneg pp (cons y)) (show 0 < u by omega)
  linarith only [h, mul_nonneg hy (sub_nonneg.mpr (g.cap x)),pos,
    mul_nonneg (show 0 ≤ p-y-1 by omega) w]

end Family
end PlaneCompletion.OneSide.Boundary
