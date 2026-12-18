module

public import PlaneCompletion.Obstruction

@[expose] public section

/-! A switch of a mark from a full row to the new column keeps all degrees
at most q+1. Two disjoint full rows now rule out every completion. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

variable {α β : Type} {M : α → β → ℤ} {i j r : α} {x : β} {e : ℤ}

def BoundedObstruction (q b c e : ℤ) : Prop :=
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (M : α → β → ℤ),
    Free M ∧ (Fintype.card α : ℤ) = side q b ∧ (Fintype.card β : ℤ) = side q c ∧
    mass M univ univ = e ∧ (∀ i, deg M univ i ≤ q+1) ∧ (∀ j, deg (swap M) univ j ≤ q+1) ∧
    ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
      ¬ IntoPlane q M N f g

theorem BoundedObstruction.flip (h : BoundedObstruction q b c e) :
    BoundedObstruction q c b e := by
  obtain ⟨α,β,_,_,M,f,a,b,n,u,v,h⟩ := h
  exact ⟨β,α,_,_,swap M,f.flip,b,a,(turn M _ _).symm.trans n,v,u,
    fun N i j p => h (swap N) j i p.flip⟩

private theorem noMeet [Fintype β] (f : Free M) (ne : i ≠ j)
    (a : deg M univ i = q+1) (b : deg M univ j = q+1)
    (dis : ∀ y, M i y = 1 → M j y ≠ 1)
    {γ δ : Type} [Fintype γ] [Fintype δ] (P : γ → δ → ℤ) (u : α ↪ γ) (v : β ↪ δ) :
    ¬ IntoPlane q M P u v := by
  intro p
  obtain ⟨z,_,x,y⟩ := p.plane.join (mem_univ _) (mem_univ _) (u.injective.ne ne)
  have h := p.extra f i
  rw [loss,a,sub_self] at h
  have sub : marks P (u i) ⊆ (marks M i).image v :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  obtain ⟨w,t,rfl⟩ := mem_image.mp (sub (mem_filter.mpr ⟨mem_univ z,x⟩))
  exact dis w (mem_filter.mp t).2 (p.noSpace f (by rw [loss,b,sub_self]) y)

private def switched (M : α → β → ℤ) (i r : α) (x : β) (a : α) : Option β → ℤ
  | none => if a = i ∨ a = r then 1 else 0
  | some y => if a = i ∧ y = x then 0 else M a y

private theorem oldMark {a : α} {y : β} (h : switched M i r x a (some y) = 1) :
    M a y = 1 ∧ ¬(a = i ∧ y = x) := by
  simp only [switched] at h
  split at h <;> simp_all

private theorem freeSwitch (f : Free M) (a : M i x = 1) (b : M r x = 1) :
    Free (switched M i r x) := by
  have alone (u v : α) (m : u ≠ v) (y : β) (p : switched M i r x u none = 1)
      (w : switched M i r x v none = 1) (c : switched M i r x u (some y) = 1)
      (d : switched M i r x v (some y) = 1) : False := by
    have e : u = i ∨ u = r := by simp [switched] at p; tauto
    have h : v = i ∨ v = r := by simp [switched] at w; tauto
    obtain ⟨l,n⟩ := oldMark c
    obtain ⟨s,t⟩ := oldMark d
    have eq := f.rect m l s (show M u x = 1 by rcases e with rfl|rfl <;> assumption)
      (show M v x = 1 by rcases h with rfl|rfl <;> assumption)
    grind
  constructor
  · rintro u (_|y)
    · simp only [switched]; split <;> simp
    simp only [switched]
    split
    · exact Or.inl rfl
    exact f.bit u y
  rintro u v (_|y) (_|z) m p w c d
  · rfl
  · exact (alone u v m z p w c d).elim
  · exact (alone u v m y c d p w).elim
  exact congrArg some (f.rect m (oldMark p).1 (oldMark w).1 (oldMark c).1 (oldMark d).1)

variable [Fintype α] [Fintype β]

omit [Fintype α] in
private theorem rowChange (a : M i x = 1) (ne : i ≠ r) (z : α) :
    deg (switched M i r x) univ z = deg M univ z + if z = r then 1 else 0 := by
  rw [deg,Fintype.sum_option]
  by_cases h : z = i
  · subst z
    have eq (y : β) : switched M i r x i (some y) = M i y - if y = x then 1 else 0 := by
      by_cases h : y = x
      · subst y; simp [switched,a]
      simp [switched,h]
    rw [sum_congr rfl (fun y _ => eq y),sum_sub_distrib]
    simp [switched,ne,deg]
  simp [switched,h,deg,add_comm]

theorem switchObstruction (hq : 2 ≤ q) (f : Free M)
    (size : (Fintype.card α : ℤ) = side q b) (num : (Fintype.card β : ℤ) = side q (c+1))
    (rows : ∀ z, deg M univ z ≤ q+1) (cols : ∀ y, deg (swap M) univ y ≤ q+1)
    (ne : i ≠ j) (u : deg M univ i = q+1) (v : deg M univ j = q+1)
    (w : deg M univ r ≤ q) (a : M i x = 1) (d : M j x = 1) (h : M r x = 1) :
    BoundedObstruction q b c (mass M univ univ+1) := by
  have ir : i ≠ r := by rintro rfl; omega
  have jr : j ≠ r := by rintro rfl; omega
  have free := freeSwitch f a h
  have row := rowChange a ir
  refine ⟨α,Option β,inferInstance,inferInstance,_,free,size,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,num,side,side]; ring
  · rw [mass,sum_congr rfl (fun z _ => row z),sum_add_distrib,←mass]
    simp
  · intro z
    rw [row]
    split
    · subst z; omega
    have := rows z; omega
  · rintro (_|y)
    · have lim (z : α) : switched M i r x z none ≤
          (if z = i then (1:ℤ) else 0)+(if z = r then 1 else 0) := by
        simp only [switched]; split_ifs <;> first | omega | tauto
      have g := sum_le_sum (s := univ) (fun z _ => lim z)
      rw [sum_add_distrib] at g
      simp only [sum_ite_eq',mem_univ,ite_true] at g
      exact g.trans (by omega)
    refine le_trans (sum_le_sum fun z _ => ?_) (cols y)
    simp only [swap,switched]
    split
    · exact f.nonneg _ _
    exact le_rfl
  intro γ δ _ _ P f' g'
  apply noMeet (i := i) (j := j) free ne (by rw [row,u,ite_eq_right ir,add_zero])
    (by rw [row,v,ite_eq_right jr,add_zero]) _ P f' g'
  rintro (_|y) c m
  · simp [switched,ne.symm,jr] at m
  obtain ⟨l,n⟩ := oldMark c
  exact n ⟨rfl,f.rect ne l (oldMark m).1 a d⟩

/-- More than q full rows meet a fixed short row. Two meet it at the same point. -/
theorem findSwitch (hq : 2 ≤ q) (f : Free M)
    (size : (Fintype.card α : ℤ) = side q b) (num : (Fintype.card β : ℤ) = side q (c+1))
    (rows : ∀ z, deg M univ z ≤ q+1) (cols : ∀ y, deg (swap M) univ y ≤ q+1)
    (e : q*side q b+q < mass M univ univ) (w : deg M univ r ≤ q)
    (hit : ∀ i, deg M univ i = q+1 → ∃ x, M i x = 1 ∧ M r x = 1) :
    BoundedObstruction q b c (mass M univ univ+1) := by
  let H := univ.filter fun i => deg M univ i = q+1
  have u (i : α) (_ : i ∈ univ) :
      deg M univ i ≤ q+(if deg M univ i = q+1 then 1 else 0) := by
    have := rows i; split <;> omega
  have a := sum_le_sum u
  rw [←mass,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,size,mul_comm, sum_boole] at a
  have many : q < (H.card : ℤ) := by unfold H; omega
  have less : (marks M r).card < H.card := by have := marksSize f r; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨x,_⟩ := hit i (mem_filter.mp hi).2
  let : Nonempty β := ⟨x⟩
  choose! v h1 h2 using fun i (h : i ∈ H) => hit i (mem_filter.mp h).2
  obtain ⟨l,hl,m,hm,ne,z⟩ := exists_ne_map_eq_of_card_lt_of_maps_to less (f := v)
    (fun i h => mem_filter.mpr ⟨mem_univ _,h2 i h⟩)
  exact switchObstruction hq f size num rows cols ne (mem_filter.mp hl).2
    (mem_filter.mp hm).2 w (h1 l hl) (by rw [z]; exact h1 m hm) (h2 l hl)

end PlaneCompletion.Recovery
