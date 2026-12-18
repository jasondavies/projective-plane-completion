module

public import PlaneCompletion.Plane

@[expose] public section

/-! Synthetic constructions in arbitrary finite planes. -/
open Finset Function
open scoped Classical
namespace PlaneCompletion
variable {α β : Type} {q : ℤ} {M : α → β → ℤ} {A : Finset α} {B : Finset β}

theorem Plane.flip (g : Plane q M A B) : Plane q (swap M) B A :=
  ⟨g.free.flip,g.cols,g.rows,g.col,g.row⟩

theorem Plane.neighbours (g : Plane q M A B) {i} (hi : i ∈ A) :
    ((B.filter fun j => M i j = 1).card : ℤ) = q+1 := by
  rw [← g.row i hi,← sum_boole,deg]
  exact sum_congr rfl fun j _ => by rcases g.free.bit i j with v|v <;> simp [v]

theorem Plane.join (g : Plane q M A B) {i k} (hi : i ∈ A) (hk : k ∈ A) (ne : i ≠ k) :
    ∃ j ∈ B, M i j = 1 ∧ M k j = 1 := by
  let f := fun x => ∑ j ∈ B, M i j * M x j
  have e : ∑ x ∈ A.erase i, f x = ∑ _ ∈ A.erase i, (1 : ℤ) := by
    have id : ∑ x ∈ A.erase i, f x = ∑ j ∈ B, M i j * q := by
      unfold f
      rw [sum_comm]; apply sum_congr rfl; intro j hj
      rw [←mul_sum,sum_erase_eq_sub hi]
      change M i j * (deg (swap M) A j - M i j) = _
      rw [g.col j hj]
      rcases g.free.bit i j with z|z <;> simp [z]
    rw [id,←sum_mul,←deg,g.row i hi,sum_const,nsmul_eq_mul,card_erase_of_mem hi,
      Int.natCast_sub (card_pos.mpr ⟨i,hi⟩),g.rows]
    unfold planeSize; push_cast; ring
  have b (x) (hx : x ∈ A.erase i) : f x ≤ 1 := g.free.common B (mem_erase.mp hx).1.symm
  have z := (sum_eq_sum_iff_of_le b).mp e k (mem_erase.mpr ⟨ne.symm,hk⟩)
  unfold f at z
  obtain ⟨j,hj,p⟩ := exists_ne_zero_of_sum_ne_zero (z.trans_ne one_ne_zero)
  refine ⟨j,hj,?_⟩
  rcases g.free.bit i j with a|a <;> rcases g.free.bit k j with c|c <;> simp_all

theorem Plane.point (g : Plane q M A B) (h : 2 ≤ q) : A.Nonempty :=
  card_pos.mp (by have := g.rows; unfold planeSize at this; nlinarith)

theorem Plane.off (g : Plane q M A B) (h : 2 ≤ q) {i} (hi : i ∈ A) :
    ∃ j ∈ B, M i j = 0 := by
  have t := g.neighbours hi
  have l := g.cols
  unfold planeSize at l
  obtain ⟨j,hj,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (B.filter fun j => M i j = 1).card < B.card by nlinarith)
  exact ⟨j,hj,(g.free.bit i j).resolve_right (fun e => hn (mem_filter.mpr ⟨hj,e⟩))⟩

theorem Plane.star (g : Plane q M A B) (h : 2 ≤ q) (m : ℕ) (hm : (m : ℤ) ≤ q+1) :
    ∃ P ⊆ A, ∃ T ⊆ B, (P.card : ℤ) = m+1 ∧ (T.card : ℤ) = m+1 ∧ mass M P T = 3*m := by
  obtain ⟨x,hx⟩ := g.point h
  obtain ⟨y,hy,z⟩ := g.off h hx
  have sz : ((A.filter fun i => M i y = 1).card : ℤ) = q+1 := g.flip.neighbours hy
  obtain ⟨S,sub,sc⟩ := exists_subset_card_eq (s := A.filter fun i => M i y = 1) (n := m) (by omega)
  have a (i) (hi : i ∈ S) := mem_filter.mp (sub hi)
  have nx : x ∉ S := fun e => by have := (a x e).2; omega
  have lines (i : α) (hi : i ∈ S) := g.join hx (a i hi).1 (show x ≠ i by grind)
  let : Nonempty β := ⟨y⟩
  choose! l hl hx' hi' using lines
  have ny (i) (hi : i ∈ S) : l i ≠ y := by have := hx' i hi; grind
  have inj : Set.InjOn l ↑S := by
    intro i hi k hk e
    by_contra ne
    exact ny i hi (g.free.rect ne (hi' i hi) (e.symm ▸ hi' k hk) (a i hi).2 (a k hk).2)
  have yl : y ∉ S.image l := by simp; exact ny
  let T := insert y (S.image l)
  refine ⟨insert x S,insert_subset hx (fun i hi => (a i hi).1),T,
    insert_subset hy (image_subset_iff.mpr hl),?_,?_,?_⟩
  · simp [card_insert_of_notMem nx,sc]
  · simp [T,card_insert_of_notMem yl,card_image_iff.mpr inj,sc]
  have mid (i) (hi : i ∈ S) : deg M T i = 2 := by
    unfold deg T
    rw [sum_insert yl,sum_image inj,sum_eq_single_of_mem i hi,(a i hi).2,hi' i hi]
    · decide
    intro k hk ne
    exact (g.free.bit _ _).resolve_right fun w =>
      ny k hk (g.free.rect ne (hi' k hk) w (a k hk).2 (a i hi).2)
  have top : deg M T x = m := by
    unfold deg T
    rw [sum_insert yl,z,sum_image inj,sum_congr rfl hx',sum_const,nsmul_eq_mul,sc]; ring
  unfold mass
  rw [sum_insert nx,top,sum_congr rfl mid,sum_const,nsmul_eq_mul,sc]; ring

/-- Delete the complement of a small configuration inside a subplane. -/
theorem Plane.nested {r z s : ℤ} {C P : Finset α} {D T : Finset β}
    (g : Plane q M A B) (p : Plane s M C D) (ca : C ⊆ A) (db : D ⊆ B)
    (pc : P ⊆ C) (td : T ⊆ D) (cp : (P.card : ℤ) = r) (ct : (T.card : ℤ) = r)
    (e : mass M P T = z) : Attains (side q (side s r)) (bound q (side s r) (bound s r z)) := by
  obtain ⟨u,v,w⟩ := p.delete pc td cp ct e
  exact g.lower (sdiff_subset.trans ca) (sdiff_subset.trans db) u v w

end PlaneCompletion
