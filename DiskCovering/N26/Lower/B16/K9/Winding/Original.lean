module

public import DiskCovering.N26.Lower.B16.K9.Winding.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Winding.Residual.B16NineWinding
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Candidate

/-- Positions label the owner *before* a shell site, while a winding variable
uses the outside face of the edge beginning at that site. -/
def members (r : Role) (p : Shell → Anchor) : Bool :=
  (List.finRange 9).all (fun i => p (finRotate 9 (r.rep i))==p (finRotate 9 i)) &&
  r.reps.all (fun i => r.reps.all (fun j => decide (p (finRotate 9 i)=p (finRotate 9 j) → i=j)))

def roleMatches (m : Fin 512) (p : Shell → Anchor) (r : Role) :=
  (r.spokes==m) && members r p

theorem necessary {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (s9 : A.rim.size=9) (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16)
    (ten : (originalBlock A.root).card=10) (p : Packet) (mem : p∈packets) :
    roleMatches (neighborMask (actualFaces A s9)) (position A s9 hb) p.role≠true := by
  have real (i : Shell) : pinMap A s9 hb (position A s9 hb (finRotate 9 i))=owner A s9 i := by
    have turn : Fin.cast s9.symm (finRotate 9 i)=finRotate A.rim.size (Fin.cast s9.symm i) :=
      DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm i
    simp only [position,Equiv.apply_symm_apply,owner,turn,
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]
  intro yes
  obtain ⟨mask,users⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨same,distinct⟩ := Bool.and_eq_true_iff.mp users
  apply actual_absent D A s9 cap hm hb ten p mem
  refine ⟨beq_iff_eq.mp mask,fun i => ?_,fun i hi j hj eq => ?_⟩
  · rw [←real,←real]
    exact congrArg _ (beq_iff_eq.mp (List.all_eq_true.mp same i (List.mem_finRange _)))
  · apply of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp distinct i hi) j hj)
    apply (pinMap A s9 hb).injective
    simpa only [real] using eq

end DiskCovering.N26.Lower.B16.K9.Winding.Residual.B16NineWinding
