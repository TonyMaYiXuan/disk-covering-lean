module

public import DiskCovering.N17.Lower.Classification.Kernel6Criterion
public import DiskCovering.N17.Lower.Classification.Kernel6Actual

@[expose] public section

/-! Discharge the finite six-site gate for the actual inner faces. -/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteTriangleFan

noncomputable section

namespace SupportedCycle
open Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem hexagonal_kernel (h : S.cycle.length = 6) :
    ∃ kind : Fin 3, ∃ shift : Fin 6, ∃ reflected : Bool,
      (innerVoronoiFaces G.centers).image Subtype.val =
        Finset.univ.image (fun k : Fin 4 =>
          (vertices (DiskCovering.N17.Lower.Classification.Kernel6Certificate.template kind k)).image
            (S.siteOfLength h ∘ DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral shift reflected)) :=
  S.hexagonal_kernel_of_check h DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
