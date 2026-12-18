module

public import PlaneCompletion.Subfield
public import PlaneCompletion.PlaneBlocks

@[expose] public section
open Finset Function
namespace PlaneCompletion

open Recovery

/-- A near-pencil in a subplane and its complement. -/
theorem cubicBlock {s : ℕ} (hs : IsPrimePow s) :
    Block ((s:ℤ)^3) ((s:ℤ)^2+1) ((s:ℤ)^2+1) ((s:ℤ)^3+3*s-2) := by
  classical
  obtain ⟨_,_,M,A,C,B,D,g,p,a,b⟩ := embedded (k := 3) hs (by decide)
  have h := hs.one_lt
  obtain ⟨P,pc,T,td,cp,ct,e⟩ := p.star (by omega) (s-1) (by omega)
  obtain ⟨u,v,w⟩ := p.delete pc td (r := s) (by omega) (by omega) e
  refine ⟨_,_,M,A,C \ P,B,D \ T,g,sdiff_subset.trans a,sdiff_subset.trans b,?_,?_,?_⟩
  · rw [u,side]; ring
  · rw [v,side]; ring
  · rw [w,bound,show ((s-1:ℕ):ℤ) = s-1 by omega]; ring

end PlaneCompletion
