module

public import DiskCovering.N23.Lower.R1.FiveRootPatchRadius
public import DiskCovering.N23.Lower.R1.FiveRootPhysicalScalar
public import DiskCovering.N23.Lower.R1.FiveRootPrice
public import DiskCovering.N23.Lower.R1.FiveRootScalar

@[expose] public section

/-! The actual shared-owner double ear is impossible. Its same
shallow radius, two original far arcs, and actual common witnesses
feed the completed fixed scalar theorem. No PP geometry premise is
left at this source-level consumer. -/

namespace DiskCovering.N23.Classification.StrictVoronoiCover.OriginEarStar

open SupportCapacity R1.FiveRootPeakSource R1.FiveRootIntervalSound
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace SharedPatchPair
variable {D S} {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz)

include P in
theorem five_root_excludes
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=5) : False := by
  have hshort := r1_all_patches_short D S hB hs hd hq
  have hsUpper := P.shallow_lt_three_halves hB hs hd hq hm
  have hsRange : P.shallowRadius ∈ Set.Icc (1 : ℝ) (3/2) :=
    ⟨P.shallow_gt_one.le,hsUpper.le⟩
  have htRange : radialT U P.arc ∈ Set.Icc (lowerEndpoint : ℝ) (P.shallowRadius+2) :=
    ⟨(R1.FiveRootPhysicalScalar.radial_domain P.physical_arc).1,
      by linarith only [P.radial_point_lower]⟩
  have hleft := R1.FiveRootScalar.shared_patch_scalar_lt hsRange htRange
    (R1.FiveRootPhysicalScalar.radial_domain P.physical_left)
  have hright := R1.FiveRootScalar.shared_patch_scalar_lt hsRange htRange
    (R1.FiveRootPhysicalScalar.radial_domain P.physical_right)
  have hgeom := P.sharp_bound (hshort P.left) (hshort P.right) hsUpper.le
  have hdemand := P.priced_demand hB hs hd hq hm
    (by norm_num : (0 : ℝ) ≤ 123/100)
    (fun a ha => R1.FiveRootPrice.normal_price ha)
    (fun a ha => R1.FiveRootPrice.port_price ha)
  have he := R1.FiveRootPhysicalScalar.combined_identity (s := P.shallowRadius)
    P.physical_arc P.physical_left P.physical_right
  nlinarith only [hleft,hright,hgeom,hdemand,he]

end SharedPatchPair

theorem r1_five_root_patch_pair_excludes
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=5)
    (f g : PatchFace D S) (j k : Fin 2) (hfg : f ≠ g)
    (he : chargeOwner D S (single_deep_shell_neighbors D S hd) (.inr (f,j))=
      chargeOwner D S (single_deep_shell_neighbors D S hd) (.inr (g,k))) : False := by
  obtain ⟨P,_,_,_,_⟩ := sharedPatchPair_of_collision D S
    (single_deep_shell_neighbors D S hd) hB hd hq f g j k hfg he
  exact P.five_root_excludes hB hs hd hq hm

end
end DiskCovering.N23.Classification.StrictVoronoiCover.OriginEarStar
