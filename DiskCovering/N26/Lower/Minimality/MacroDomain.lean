module

public import DiskCovering.N26.Lower.Minimality.NineLeaf
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.N26.Lower.Minimality.NineLeaf

@[expose] public section

namespace DiskCovering.N26.Minimality.MacroDomain
open Classification.ActualCentral UnitDiskVoronoi BoundaryPathSpan OwnerCuts EightOrder MarkedArcs
open VoronoiInteriorLink
open scoped Classical BigOperators
noncomputable section

private def possibleMarks (a b : Fin 15) := Finset.univ.filter fun t => t=a ∨ ¬before a b t
private theorem oriented_four : ∀ a b : Fin 15,
    6≤(possibleMarks a b).card → cyclicSpan a b≤4 → distance a b≤4 := by native_decide
private theorem oriented_pair : ∀ a b c : Fin 15,
    distance a b≤4 → distance b c≤4 → cyclicSpan a c≤5 → distance a b+distance b c≤5 := by
  native_decide
private theorem cast_span {b : ℕ} (eq : b=15) (a c : Fin 15) :
    cyclicSpan (finCongr eq.symm a) (finCongr eq.symm c)=cyclicSpan a c := by subst b; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sine_check :
    RationalTrig50.checkSmallSinPi (39/100) ⟨94/100,1⟩=true := by native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=15) (cap : R≤workingUpper) (hm : D.m=26)

include cap hm in
theorem single (i : Fin A.rim.size) : EightSteps.step D A hb i≤4 := by
  let a := mark D hb A (VoronoiAnnulusLink.previous A.rim i)
  let b := mark D hb A i
  have sub : marks D A hb ⊆ possibleMarks a b := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases eq : mark D hb A j=a
    · exact Or.inl eq
    · exact Or.inr (no_other_label D hb A i j eq)
  have E := cut_at D hb A i
  have near := LocalStars.span_two_fifteen D cap hb E.az E.zb
  change cyclicSpan (finCongr hb.symm a) (finCongr hb.symm b)≤4 at near
  rw [cast_span hb] at near
  exact oriented_four a b ((six_marks D A hb cap hm).trans (Finset.card_le_card sub)) near

include hb cap in
theorem three {i j : Fin D.B} {x y : Fin D.m}
    (ax : VoronoiAdjacent D.center (D.boundary.owner i) x) (xy : VoronoiAdjacent D.center x y)
    (yb : VoronoiAdjacent D.center y (D.boundary.owner j)) : cyclicSpan i j≤5 := by
  let P : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) :=
    .cons ax (.cons xy (.cons yb .nil))
  have hs (a : Fin D.B) : D.boundary.arcShare a≤(755/10000:ℝ) := by
    have h := D.boundary.arcShare_physical D.normalizedCover D.rho_half
      (RadialNormalization.covers_mono_radius D.covering (D.rho_lt.trans_le cap).le) a
    exact h.2.trans (Classification.SupportTangents.max_arc_le.trans (by norm_num [Classification.SupportTangents.arcCap]))
  have cut := (RationalTrig50.checkSmallSinPi_sound sine_check).1
  norm_num at cut
  have bound : ((3:ℝ)+1)*workingUpper < Real.sin (((39:ℝ)/50*Real.pi)/2) := by
    convert (show ((3:ℝ)+1)*workingUpper < Real.sin (Real.pi*(39/100)) from by
      dsimp [workingUpper]; linarith only [cut]) using 2; ring
  have count : D.boundary.count=D.B := rfl
  have h := BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering (U:=workingUpper) (A:=755/10000) (θ:=39/50*Real.pi)
    (ℓ:=3) (M:=8) (D.rho_lt.trans_le cap).le (by norm_num) hs (by positivity)
    (by linarith [Real.pi_pos]) (by rw [show (((3:ℕ):ℝ)+1)=3+1 by norm_num]; exact bound)
    (by norm_num; linarith [Real.pi_pos]) (by omega) (by omega) P (Nat.le_refl 3)
  omega

include cap hm in
theorem pair (i : Fin A.rim.size) :
    EightSteps.step D A hb i+EightSteps.step D A hb (finRotate A.rim.size i)≤5 := by
  let j := finRotate A.rim.size i
  let a := mark D hb A (VoronoiAnnulusLink.previous A.rim i)
  let b := mark D hb A i
  let c := mark D hb A j
  have prev : VoronoiAnnulusLink.previous A.rim j=i := (finRotate A.rim.size).symm_apply_apply i
  have ne : A.rim.vertex i≠A.rim.vertex j :=
    (A.rim.vertex.injective.ne (FiniteCyclicList.rotate_ne (by have := A.seven; omega) i)).symm
  let f := A.rim.outsideFace i
  have ij : VoronoiAdjacent D.center (A.rim.vertex i) (A.rim.vertex j) :=
    ⟨ne,f.witness,f.witness_mem D.normalizedCover.no_three_collinear _ (by simp [f,A.rim.outside_vertices]),
      f.witness_mem D.normalizedCover.no_three_collinear _ (by simp [f,j,A.rim.outside_vertices])⟩
  have near := three D hb cap (cut_at D hb A i).az ij (cut_at D hb A j).zb
  change cyclicSpan (finCongr hb.symm a) (finCongr hb.symm c)≤5 at near
  rw [cast_span hb] at near
  have ab := single D A hb cap hm i
  have bc := single D A hb cap hm j
  change distance (mark D hb A (VoronoiAnnulusLink.previous A.rim j)) c≤4 at bc
  rw [prev] at bc
  change distance a b+distance (mark D hb A (VoronoiAnnulusLink.previous A.rim j)) c≤5
  rw [prev]
  exact oriented_pair a b c ab bc near

end
end DiskCovering.N26.Minimality.MacroDomain
