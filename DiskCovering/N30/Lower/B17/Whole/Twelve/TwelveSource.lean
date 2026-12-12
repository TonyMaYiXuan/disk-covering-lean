module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.StarPackets

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource
open Root (radius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Classification.UnifiedKernels Classification.UnifiedKernels.StarPackets DiskCovering.N30.Lower.B17.OneDeep DiskCovering.Geometry.Circle.HarmonicCircleMass
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

def b : ℚ := -12/5
def c : ℚ := 19/20

def accept (r : Source) : Bool := decide (1+Classification.UnifiedKernels.StarPackets.E<r.radius) &&
  match Classification.UnifiedKernels.StarPackets.decode r with
  | some p => Classification.UnifiedKernels.ScalarSupport.check b c Classification.UnifiedKernels.StarPackets.E r.radius r.limit p
  | none => false

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem neighbor_cap {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z})
    (i : Fin P.size) (hit : P.vertex i∈neighbors M.diagram.center z)
    (r : Source) (ok : accept r=true) (base : (r.radius:ℝ)≤OneDeep.Eleven.rad M P i) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.cap M P z i≤(r.limit:ℝ) := by
  let Z:=scaledSite M.diagram z
  let S:=scaledSite M.diagram (P.vertex i)
  let t:=length S
  let s:=length (vsub S Z)
  have sq : sqNorm Z≤(Classification.UnifiedKernels.StarPackets.E:ℝ)^2 := by
    rw [←length_sq]
    have zr : length Z≤(Classification.UnifiedKernels.StarPackets.E:ℝ) := by
      simpa [Z,Classification.UnifiedKernels.StarPackets.E,OneDeep.Eleven.E] using OneDeep.Eleven.z_bound M single
    exact pow_le_pow_left₀ (length_nonneg _) zr 2
  have ecc:=OneDeep.DiskMass.eccentricity_range Z S sq
  have range:=DiskCovering.N30.Lower.B17.OneDeep.neighbor_range M.diagram z (P.vertex i) hit
  change 0<s ∧ s≤2 at range
  have den : 0≤densityMinimum (b:ℝ) c Classification.UnifiedKernels.StarPackets.E := by
    norm_num [b,c,Classification.UnifiedKernels.StarPackets.E,densityMinimum,minimumPoint]
  unfold accept at ok
  obtain ⟨outside,pay⟩:=Bool.and_eq_true_iff.mp ok
  cases dec : Classification.UnifiedKernels.StarPackets.decode r with
  | none => simp [dec] at pay
  | some p =>
    have valid : Classification.UnifiedKernels.ScalarSupport.check b c Classification.UnifiedKernels.StarPackets.E r.radius r.limit p=true := by
      simpa only [dec] using pay
    have both:=Classification.UnifiedKernels.GridTransfer.supported valid (by norm_num [c]) (by norm_num [Classification.UnifiedKernels.StarPackets.E])
      (of_decide_eq_true outside) den base range.1 range.2 (ecc.1.trans ecc.2)
    change capMass DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c t s (sqNorm Z)≤(r.limit:ℝ)
    rw [←show (b:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b from by norm_num [b,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b],
      ←show (c:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c from by norm_num [c,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c]]
    exact DiskCovering.Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (by norm_num [c] : (0:ℝ)≤c)
      range.1 ecc ((le_max_left _ _).trans both) ((le_max_right _ _).trans both)

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource
