module

public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section

variable {V F : Type*} [DecidableEq V] [Fintype F] [DecidableEq F]
variable (edges : F → Finset (V×V)) (p : F → V×V → ℝ)

private def trace (e : V×V) : ℝ :=
  if h : ∃ f : F, e∈edges f then p (Classical.choose h) e else 0

omit [DecidableEq F] in
private theorem trace_at (unique : ∀ f g e, e∈edges f → e∈edges g → f=g)
    {f : F} {e : V×V} (he : e∈edges f) : trace edges p e=p f e := by
  have hx : ∃ f : F, e∈edges f := ⟨f,he⟩
  simp only [trace,dite_eq_left hx,unique _ f e (Classical.choose_spec hx) he]

/-- A directed side occurs in one positive face. On each interior side the *sum*
of the two directional payments need only be nonnegative. -/
theorem sum_ge_boundary (unique : ∀ f g e, e∈edges f → e∈edges g → f=g)
    (t : ℝ) (outer : ∀ f e, e∈edges f → e∈boundaryEdges Finset.univ edges → t≤p f e)
    (inner : ∀ f g e, e∈edges f → e.swap∈edges g → 0≤p f e+p g e.swap) :
    ((boundaryEdges Finset.univ edges).card:ℝ)*t ≤ ∑ f : F, ∑ e∈edges f,p f e := by
  let T := allEdges Finset.univ edges
  let I := T.filter (fun e => e.swap∈T)
  let B := boundaryEdges Finset.univ edges
  let y := trace edges p
  have disj : ((↑(Finset.univ : Finset F)) : Set F).PairwiseDisjoint edges := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e hfe hge
    exact hfg (unique f g e hfe hge)
  have total : (∑ f : F,∑ e∈edges f,p f e)=∑ e∈T,y e := by
    calc
      _ = ∑ f : F,∑ e∈edges f,y e := by
        apply Finset.sum_congr rfl
        intro f _
        exact Finset.sum_congr rfl (fun e he => (trace_at edges p unique he).symm)
      _ = _ := (Finset.sum_biUnion disj).symm
  have sw {e : V×V} (hi : e∈I) : e.swap ∈ I :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by simpa using (Finset.mem_filter.mp hi).1⟩
  have perm : (∑ e∈I,y e.swap)=∑ e∈I,y e := by
    exact Finset.sum_bij' (fun e _ => e.swap) (fun e _ => e.swap)
      (fun _ he => sw he) (fun _ he => sw he)
      (fun e _ => Prod.swap_swap e) (fun e _ => Prod.swap_swap e) (fun _ _ => rfl)
  have inside := Finset.sum_nonneg (s:=I) (f:=fun e => y e+y e.swap) (by
    intro e he
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp he
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hb
    change 0≤trace edges p e+trace edges p e.swap
    rw [trace_at edges p unique hf,trace_at edges p unique hg]
    exact inner f g e hf hg)
  rw [Finset.sum_add_distrib,perm] at inside
  have outside : (∑ _e∈B,t) ≤ ∑ e∈B,y e := by
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    exact (outer f e hf he).trans_eq (trace_at edges p unique hf).symm
  have split : (∑ e∈I,y e)+(∑ e∈B,y e)=∑ e∈T,y e :=
    Finset.sum_filter_add_sum_filter_not T (fun e => e.swap∈T) y
  rw [Finset.sum_const,nsmul_eq_mul] at outside
  rw [total]
  linarith only [outside,inside,split]

end
end DiskCovering.N26.Lower.Residual.Star
