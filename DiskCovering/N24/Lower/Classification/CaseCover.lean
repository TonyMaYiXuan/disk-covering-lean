module

public import DiskCovering.N24.Lower.Minimality.Verified
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.N24.Lower.Classification
open DiskCovering.N24.Lower.Minimality (comparisonRadius comparison_lt_quarter)
open DiskCovering.Proof (StrictCaseCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

inductive Layer where
  | b13 | b14 | b15 | b16
  deriving DecidableEq

def Layer.ownerCount : Layer → ℕ
  | .b13 => 13
  | .b14 => 14
  | .b15 => 15
  | .b16 => 16

/-- Labels are parameters on a prepared, actual competitor. In particular the
model used to refute a branch retains the original face set and witnesses. -/
def Realizes (R ρ : ℝ) (k : Layer) (D : RadialStrictVoronoiCover 24 R) : Prop :=
  D.rho = ρ ∧ D.B = k.ownerCount ∧ D.m = 24 ∧ D.faces.card + D.B + 2 = 2 * D.m

theorem classify (R : ℝ) (hR : R ≤ comparisonRadius) :
    StrictCaseCover (Model := fun _ => RadialStrictVoronoiCover 24 R) 24 R (Realizes R) := by
  intro c r hc hr
  have hhalf : R < 1/2 := lt_of_le_of_lt hR (comparison_lt_quarter.trans (by norm_num))
  obtain ⟨D, hρ⟩ := reduce_strict_radial_voronoi_cover hc hr hhalf
  have hl := DiskCovering.N24.Lower.Minimality.thirteen_le_boundary D (D.rho_lt.le.trans hR)
  have hu := DiskCovering.N24.Lower.Minimality.boundary_plus_eight_le D (D.rho_lt.le.trans hR)
  have hm := D.within_budget
  have hcases : D.B = 13 ∨ D.B = 14 ∨ D.B = 15 ∨ D.B = 16 := by omega
  have mk (k : Layer) (hk : D.B = k.ownerCount) : Realizes R D.rho k D :=
    ⟨rfl, hk, le_antisymm hm (DiskCovering.N24.Lower.Minimality.full_budget D hR),
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half⟩
  rcases hcases with h | h | h | h
  · exact ⟨D.rho, .b13, D, hρ, D.rho_lt, mk .b13 h⟩
  · exact ⟨D.rho, .b14, D, hρ, D.rho_lt, mk .b14 h⟩
  · exact ⟨D.rho, .b15, D, hρ, D.rho_lt, mk .b15 h⟩
  · exact ⟨D.rho, .b16, D, hρ, D.rho_lt, mk .b16 h⟩

theorem b16_uses_all_sites {R : ℝ} (hR : R ≤ comparisonRadius)
    {ρ : ℝ} {D : RadialStrictVoronoiCover 24 R} (h : Realizes R ρ .b16 D) :
    D.m = 24 := by
  have hu := DiskCovering.N24.Lower.Minimality.boundary_plus_eight_le D (D.rho_lt.le.trans hR)
  have hb : D.B = 16 := h.2.1
  have hn := D.within_budget
  omega

end DiskCovering.N24.Lower.Classification
