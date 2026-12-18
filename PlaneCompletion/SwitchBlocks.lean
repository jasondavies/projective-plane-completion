module

public import PlaneCompletion.Switch

@[expose] public section

/-! Counterexamples with all degrees at most q+1, from incidence blocks. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

variable {α β : Type} {M : α → β → ℤ} {A P : Finset α} {B D : Finset β} {e : ℤ}

private theorem afterDeletion (g : Plane q M A B) (_s : P ⊆ A) (t : D ⊆ B)
    (i : ↥(A \ P)) :
    deg (restrict M (A \ P) (B \ D)) univ i = q+1-deg M D i.val := by
  have r := g.row _ (mem_sdiff.mp i.property).1
  change (∑ j ∈ (B \ D).attach, M i.val j.val) = _
  rw [sum_attach (B \ D) (M i.val),sum_sdiff_eq_sub t,←deg,r]
  rfl

theorem Block.switched (w : Block q b (c+1) e) (hq : 2 ≤ q) (hb : b ≤ q) (hc : 0 ≤ c)
    (margin : (q+1)*c+b-e < q^2-q) :
    BoundedObstruction q b c (baseline q b c+e-q) := by
  obtain ⟨α,β,M,A,P,B,D,g,s,t,u,v,rfl⟩ := w
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < D.card by omega)
  have outside : ∃ a ∈ A \ P, M a z = 1 := by
    have m := g.flip.neighbours (t hz)
    have h : P.card < (A.filter fun i => M i z = 1).card := by
      simp only [swap] at m
      omega
    obtain ⟨a,ha,off⟩ := exists_mem_notMem_of_card_lt_card h
    exact ⟨a,mem_sdiff.mpr ⟨(mem_filter.mp ha).1,off⟩,(mem_filter.mp ha).2⟩
  obtain ⟨a,ha,hit⟩ := outside
  let r : ↥(A \ P) := ⟨a,ha⟩
  let N := restrict M (A \ P) (B \ D)
  have rsz : (Fintype.card ↥(A \ P) : ℤ) = side q b := by
    rw [Fintype.card_coe,card_sdiff_of_subset s,Nat.cast_sub (card_le_card s),g.rows,u]; rfl
  have csz : (Fintype.card ↥(B \ D) : ℤ) = side q (c+1) := by
    rw [Fintype.card_coe,card_sdiff_of_subset t,Nat.cast_sub (card_le_card t),g.cols,v]; rfl
  have rows (i) : deg N univ i ≤ q+1 := by
    rw [afterDeletion g s t]
    exact sub_le_self _ (sum_nonneg fun _ _ => g.free.nonneg _ _)
  have cols (j) : deg (swap N) univ j ≤ q+1 := by
    change deg (restrict (swap M) (B \ D) (A \ P)) univ j ≤ _
    rw [afterDeletion g.flip t s]
    exact sub_le_self _ (sum_nonneg fun _ _ => g.free.flip.nonneg _ _)
  have ne : deg N univ r ≤ q := by
    rw [afterDeletion g s t]
    have h : M a z ≤ deg M D a := single_le_sum (fun _ _ => g.free.nonneg a _) hz
    change q+1-deg M D a ≤ q
    omega
  have meets (i) (hi : deg N univ i = q+1) : ∃ x, N i x = 1 ∧ N r x = 1 := by
    have diff : i ≠ r := by rintro rfl; omega
    obtain ⟨y,hy,ix,rx⟩ := g.join (mem_sdiff.mp i.property).1 (mem_sdiff.mp r.property).1
      (show i.val ≠ r.val from fun z => diff (Subtype.ext z))
    have outside : y ∉ D := by
      intro h
      have e : M i.val y ≤ deg M D i.val :=
        single_le_sum (fun _ _ => g.free.nonneg i.val _) h
      rw [afterDeletion g s t] at hi
      omega
    exact ⟨⟨y,mem_sdiff.mpr ⟨hy,outside⟩⟩,ix,rx⟩
  have h : mass N univ univ = baseline q b (c+1)+mass M P D := by
    rw [restrictMass,countRemainder g s t u v]
  have e : q*side q b+q < mass N univ univ := by
    rw [h,baseline,planeSize,side]
    linarith only [margin]
  have p := findSwitch hq (restrictFree g.free _ _) rsz csz rows cols e ne meets
  rw [show mass N univ univ + 1 = baseline q b c + mass M P D - q by
    rw [h]; unfold baseline; ring] at p
  exact p

/-- Choose b lines on a point and c further points on one of those lines. -/
private theorem pencilBlock (hq : 2 ≤ q) (p : HasPlane q) (hb : 0 ≤ b)
    (hi : b ≤ q) (hc : 0 ≤ c) (h : c ≤ b) : Block q b (c+1) (b+c) := by
  obtain ⟨α,β,M,A,B,g⟩ := p
  obtain ⟨x,hx⟩ := g.flip.point hq
  by_cases z : b = 0
  · have r : c = 0 := by omega
    refine ⟨_,_,M,A,∅,B,{x},g,empty_subset _,singleton_subset_iff.mpr hx,?_,?_,?_⟩ <;>
      simp [mass,z,r]
  have sz : ((A.filter fun i => M i x = 1).card : ℤ) = q+1 := g.flip.neighbours hx
  obtain ⟨P,s,v⟩ := exists_subset_card_eq (s := A.filter fun i => M i x = 1)
    (n := b.toNat) (by omega)
  obtain ⟨i,t⟩ := card_pos.mp (show 0 < P.card by omega)
  have points (j) (h : j ∈ P) := mem_filter.mp (s h)
  let R := B.filter fun y => M i y = 1
  have y : x ∈ R := mem_filter.mpr ⟨hx,(points _ t).2⟩
  have w : (R.card : ℤ) = q+1 := g.neighbours (points _ t).1
  obtain ⟨C,u,p⟩ := exists_subset_card_eq (s := R.erase x) (n := c.toNat)
    (by rw [card_erase_of_mem y]; omega)
  have off : x ∉ C := fun a => (mem_erase.mp (u a)).1 rfl
  have line (j) (hj : j ∈ C) : M i j = 1 := (mem_filter.mp (mem_erase.mp (u hj)).2).2
  refine ⟨_,_,M,A,P,B,insert x C,g,s.trans (filter_subset _ _),insert_subset hx
    (u.trans ((erase_subset _ _).trans (filter_subset _ _))),by omega,?_,?_⟩
  · rw [card_insert_of_notMem off]; omega
  have r (j) (hj : j ∈ P) : deg M (insert x C) j = 1+(if j = i then c else 0) := by
    rw [deg,sum_insert off,(points _ hj).2]
    by_cases eq : j = i
    · subst j
      rw [sum_congr rfl line,sum_const,nsmul_eq_mul,ite_eq_left rfl]
      omega
    have zero (l) (hl : l ∈ C) : M j l = 0 :=
      (g.free.bit j l).resolve_right fun e => off
        ((g.free.rect eq e (line l hl) (points _ hj).2 (points _ t).2) ▸ hl)
    rw [sum_eq_zero zero,ite_eq_right eq]
  rw [mass,sum_congr rfl r,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq',ite_eq_left t]
  omega

private theorem switchedHalf (hq : 3 ≤ q) (p : HasPlane q)
    (hc : 0 ≤ c) (h : c ≤ b) (sum : b+c ≤ q) :
    BoundedObstruction q b c (baseline q b c + (b+c)-q) := by
  apply (pencilBlock (by omega) p (by omega) (by omega) hc h).switched (by omega) (by omega) hc
  linarith only [mul_pos (show 0 < q by omega) (show 0 < q-c-1 by omega)]

theorem splitObstruction (hq : 3 ≤ q) (p : HasPlane q)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) (h : b+c+t = q) :
    BoundedObstruction q b c (baseline q b c-t) := by
  rcases le_total c b with w|w
  · have a := switchedHalf hq p hc w (by omega)
    rwa [show baseline q b c + (b+c)-q = baseline q b c-t by omega] at a
  have a := (switchedHalf hq p hb w (by omega)).flip
  rwa [show baseline q c b + (c+b)-q = baseline q b c-t by
    rw [show baseline q c b = baseline q b c by unfold baseline; ring]; omega] at a

theorem triangleObstruction (hq : 6 ≤ q) (p : HasPlane q) :
    BoundedObstruction q 3 2 (baseline q 3 2-(q-6)) := by
  obtain ⟨_,_,_,_,_,g⟩ := p
  obtain ⟨_,s,_,t,u,v,w⟩ := g.star (by omega) 2 (by omega)
  have z : Block q 3 (2+1) 6 := ⟨_,_,_,_,_,_,_,g,s,t,u,v,w⟩
  have h := z.switched (by omega) (by omega) (by omega) (by nlinarith)
  rwa [show baseline q 3 2+6-q = baseline q 3 2-(q-6) by ring] at h

theorem switchedCubic {s : ℕ} (hs : IsPrimePow s) :
    ∃ e, 2*(s:ℤ)-2 ≤ e ∧ BoundedObstruction ((s:ℤ)^3) ((s:ℤ)^2) ((s:ℤ)^2)
      (baseline ((s:ℤ)^3) ((s:ℤ)^2) ((s:ℤ)^2)+e) := by
  obtain ⟨e,z,d,small⟩ := cubicMinor hs
  have h : 2 ≤ (s : ℤ) := by have := hs.one_lt; omega
  have a : (s:ℤ)^2 ≤ (s:ℤ)^3 := pow_le_pow_right₀ (by omega) (by decide)
  have b : 2 ≤ (s:ℤ)^3 := by nlinarith only [a,h]
  refine ⟨e-(s:ℤ)^3,by omega,?_⟩
  rw [←add_sub_assoc]
  exact z.switched b a (sq_nonneg _) small

end PlaneCompletion.Recovery
