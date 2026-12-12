module

public import DiskCovering.Geometry.Radial.CapRadialTransport
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.N26.Lower.Exact.Threshold

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (PreparedRadialCover SiteGeneralPosition covers_restrict exists_irredundant_subcover private_restrict restrictCenters sqNorm unitDisk_iff)

open Geometry.Radial.RadialNormalization
open scoped Classical
noncomputable section

/-- A raw strict competitor gives an irredundant diagram at a working
radius strictly below the fixed threshold. The radial wall at the threshold
holds for the *same* sites as the diagram and its original Voronoi faces. -/
theorem strict_competitor_fixed_diagram {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < workingUpper) :
    ∃ D : RadialStrictVoronoiCover n workingUpper,
      r < D.rho ∧ NormalizedCover D.center workingUpper := by
  obtain ⟨ρ,d,hrρ,hρ,cov,hd,_⟩ :=
    Geometry.Radial.CapRadialTransport.prepare_fixed hc hr (by norm_num [workingUpper])
  obtain ⟨s,hs,hsn,hsc,hsp⟩ := exists_irredundant_subcover cov
  let f := fun i : Fin s.card => (s.equivFin.symm i).val
  have hf : Function.Injective f := by
    intro i j hij
    exact s.equivFin.symm.injective (Subtype.ext hij)
  have gp : SiteGeneralPosition d := ⟨hd.distinct,hd.no_three_collinear,
    hd.no_four_cocircular,hd.no_boundary_circumcenter⟩
  have gp' : SiteGeneralPosition (restrictCenters d s) := gp.comp f hf
  have cov' : covers s.card (restrictCenters d s) ρ := covers_restrict hsc
  have wall (i : Fin s.card) : sqNorm (restrictCenters d s i) < 1-workingUpper^2 :=
    hd.radial_wall (f i)
  have hsq : ρ^2 ≤ workingUpper^2 := by
    nlinarith only [mul_self_le_mul_self cov.1 hρ.le]
  let prep : PreparedRadialCover n ρ := {
    m := s.card
    positive := Finset.card_pos.mpr hs
    within_budget := hsn
    center := restrictCenters d s
    cover := cov'
    private_points := private_restrict hsp
    normalized := by intro i; apply (unitDisk_iff _).mpr; linarith [wall i,sq_nonneg workingUpper]
    general_position := gp'
    radial_wall := by intro i; linarith [wall i] }
  let D : RadialStrictVoronoiCover n workingUpper := ⟨ρ,hρ,hρ.trans workingUpper_lt_half,prep⟩
  exact ⟨D,hrρ,⟨covers_mono_radius cov' hρ.le,wall,gp'.injective,
    gp'.no_three,gp'.no_four,gp'.no_boundary_three⟩⟩

end
end DiskCovering.N26.Lower.Minimality
