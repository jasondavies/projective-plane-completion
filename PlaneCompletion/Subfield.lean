module

public import PlaneCompletion.Geometry

@[expose] public section
open Finset Function
open scoped Classical
namespace PlaneCompletion
namespace Coord
variable {K F : Type} [Field K] [Field F] (f : K →+* F)

def lift : Idx K → Idx F
  | .inl (x,y) => .inl (f x,f y)
  | .inr a => .inr (a.map f)

theorem inj : Injective (lift f) := by
  rintro (⟨x,y⟩|(_|t)) (⟨u,v⟩|(_|w)) <;> simp [lift,f.injective.eq_iff]

theorem preserve (i j : Idx K) : entry (lift f i) (lift f j) = entry i j := by
  rcases i with ⟨x,y⟩|(_|t) <;> rcases j with ⟨u,v⟩|(_|w) <;>
    simp [entry,lift,incident,←map_add,←map_mul,f.injective.eq_iff] <;> split_ifs <;> grind

variable [Fintype K]

theorem subfield : Plane (Fintype.card K) entry (univ.image (lift f)) (univ.image (lift f)) := by
  have sz : ((univ.image (lift f)).card : ℤ) = planeSize (Fintype.card K) := by
    rw [card_image_of_injective _ (inj f)]
    exact (plane (F := K)).rows
  refine ⟨free,sz,sz,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    rw [deg,sum_image (inj f).injOn]
    simp_rw [preserve]; exact degree x
  · intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    rw [deg,sum_image (inj f).injOn]
    simp only [swap,preserve]
    exact (plane (F := K)).col x (mem_univ _)

end Coord

/-- An ambient incidence plane with a subplane, on the same label types. -/
def ContainsPlane (q s : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A C : Finset α) (B D : Finset β),
    Plane q M A B ∧ Plane s M C D ∧ C ⊆ A ∧ D ⊆ B

/-- Three coordinate planes, on nested sets of labels. -/
theorem tower {s k l : ℕ} (hs : IsPrimePow s) (hk : 0 < k) (hl : 0 < l) :
    ∃ (α : Type) (M : α → α → ℤ) (A B C : Finset α),
      Plane (((s:ℤ)^k)^l) M A A ∧ Plane ((s:ℤ)^k) M B B ∧ Plane s M C C ∧
      B ⊆ A ∧ C ⊆ B := by
  obtain ⟨p,n,hp,hn,rfl⟩ := (isPrimePow_nat_iff _).mp hs
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p n
  let F := GaloisField p (n*k)
  let G := GaloisField p (n*k*l)
  let := Fintype.ofFinite K
  let := Fintype.ofFinite F
  let := Fintype.ofFinite G
  have kn := Nat.mul_pos hn hk
  have ln := Nat.mul_pos kn hl
  have d : Module.finrank (ZMod p) K ∣ Module.finrank (ZMod p) F := by
    rw [GaloisField.finrank p hn.ne', GaloisField.finrank p kn.ne']
    exact dvd_mul_right _ _
  have e : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) G := by
    rw [GaloisField.finrank p kn.ne', GaloisField.finrank p ln.ne']
    exact dvd_mul_right _ _
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd d
  obtain ⟨g⟩ := FiniteField.nonempty_algHom_of_finrank_dvd e
  have a := Coord.plane (F := G)
  have b := Coord.subfield g.toRingHom
  have c := Coord.subfield (g.toRingHom.comp f.toRingHom)
  rw [←Nat.card_eq_fintype_card,GaloisField.card p _ ln.ne',pow_mul p (n*k),
    pow_mul p n,Nat.cast_pow,Nat.cast_pow] at a
  rw [←Nat.card_eq_fintype_card,GaloisField.card p _ kn.ne',pow_mul p n,
    Nat.cast_pow (p^n)] at b
  rw [←Nat.card_eq_fintype_card,GaloisField.card p n hn.ne'] at c
  refine ⟨_,_,_,_,_,a,b,c,subset_univ _,?_⟩
  intro i hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  refine mem_image.mpr ⟨Coord.lift f.toRingHom x,mem_univ _,?_⟩
  rcases x with ⟨x,y⟩|(_|x) <;> rfl

theorem embedded {s k : ℕ} (hs : IsPrimePow s) (hk : 0 < k) :
    ContainsPlane ((s : ℤ)^k) s := by
  obtain ⟨_,_,_,_,_,_,a,b,_,u⟩ := tower hs hk (by decide : 0 < 1)
  exact ⟨_,_,_,_,_,_,_,a,b,u,u⟩

end PlaneCompletion
