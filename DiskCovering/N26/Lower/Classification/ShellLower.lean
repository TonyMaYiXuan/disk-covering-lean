module

public import DiskCovering.N26.Lower.Classification.CentralBranches
public import DiskCovering.N26.Lower.Classification.GlobalLower

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

/-- Residual providers receive the winding cycle of the same diagram, after the
    independent source counts and grouped-support prices have been applied. -/
structure ShellBounds (R : ℝ) (hR : R ≤ workingUpper) : Prop where
  fourteen : ∀ (D : RadialStrictVoronoiCover 26 R) (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D hR))),
    D.m=26 → D.B=14 → 9 ≤ C.cycle.length → C.cycle.length ≤ 11 → False
  fifteen : ∀ (D : RadialStrictVoronoiCover 26 R) (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D hR))),
    D.m=26 → D.B=15 → 8 ≤ C.cycle.length → C.cycle.length ≤ 10 → False
  sixteen : ∀ (D : RadialStrictVoronoiCover 26 R) (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D hR))),
    D.m=26 → D.B=16 → 8 ≤ C.cycle.length → C.cycle.length ≤ 9 →
    ¬ Nonempty (CandidateMap D) → False
  candidate : ∀ (D : RadialStrictVoronoiCover 26 R), CandidateMap D → R ≤ D.rho
  seventeen : ∀ (D : RadialStrictVoronoiCover 26 R) (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D hR)))
    (z : Fin D.m), D.m=26 → D.B=17 → C.cycle.length=8 →
    (((usedOwners C).card=7 ∧ (repeatedOwners C).card=1) ∨
     ((usedOwners C).card=8 ∧ (repeatedOwners C).card=0)) →
    deepSites D.center={z} → VoronoiCell D.center z (0,0) →
    Finset.univ.image C.cycle.vertex=shellSites D.center → False

theorem ShellBounds.toBranchBounds {R : ℝ} {hR : R ≤ workingUpper}
    (s : ShellBounds R hR) : BranchBounds R where
  fourteen D hm hb := by
    obtain ⟨C⟩ := original_cycle D hR
    obtain ⟨lo,hi⟩ := (shell_cases C hm).1 hb
    exact s.fourteen D C hm hb lo hi
  fifteen D hm hb := by
    obtain ⟨C⟩ := original_cycle D hR
    obtain ⟨lo,hi⟩ := (shell_cases C hm).2.1 hb
    exact s.fifteen D C hm hb lo hi
  sixteenResidual D hm hb h := by
    obtain ⟨C⟩ := original_cycle D hR
    obtain ⟨lo,hi⟩ := (shell_cases C hm).2.2.1 hb
    exact s.sixteen D C hm hb lo hi h
  sixteenCandidate := s.candidate
  seventeen D hm hb := by
    obtain ⟨C⟩ := original_cycle D hR
    obtain ⟨h8,roles⟩ := (shell_cases C hm).2.2.2 hb
    obtain ⟨z,hz,h0,hall⟩ := seventeen_deep C hm hb
    exact s.seventeen D C z hm hb h8 roles hz h0 hall

end
end DiskCovering.N26.Lower.Classification
