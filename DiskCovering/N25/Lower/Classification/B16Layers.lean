module

public import DiskCovering.N25.Lower.Classification.CentralSeven

@[expose] public section

/-! The actual B16 layer and central-block interfaces.  These identities
refer to the same prepared cover and its actual original site labels. -/

namespace DiskCovering.N25.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

theorem Prepared25.b16_layer_counts {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) :
    C.m = 25 ∧ (interiorSites C.center).card = 9 ∧
      (shellSites C.center).card = 8 ∧ (deepSites C.center).card = 1 :=
  CentralSeven.b16_layer_counts C hB

theorem Prepared25.b16_central_eq_interior {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) : C.centralBlock = interiorSites C.center :=
  (CentralSeven.b16_central_rigidity C hB).1

theorem Prepared25.b16_central_shell_eq {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) : C.centralShell = shellSites C.center :=
  (CentralSeven.b16_central_rigidity C hB).2.1

theorem Prepared25.b16_central_shell_card {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) : C.centralShell.card = 8 := by
  rw [C.b16_central_shell_eq hB,(C.b16_layer_counts hB).2.2.1]

theorem Prepared25.b16_deep_singleton {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) : deepSites C.center = {C.originSite.val} :=
  (CentralSeven.b16_central_rigidity C hB).2.2.2

theorem Prepared25.b16_central_boundary_size {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) : C.centralBoundary.size = 8 :=
  (CentralSeven.b16_central_rigidity C hB).2.2.1

theorem Prepared25.b16_no_outside_interior {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) : interiorSites C.center \ C.centralBlock = ∅ := by
  rw [C.b16_central_eq_interior hB,Finset.sdiff_self]

/-- Exact accounting holds before choosing any finite core catalog. -/
theorem Prepared25.central_parameter_sum {ρ : ℝ} (C : Prepared25 ρ) :
    C.boundary.count+C.centralShell.card+(deepSites C.center).card+
      (interiorSites C.center\C.centralBlock).card=C.m := by
  have hB:=C.boundary.count_eq_boundary_card
  have hI:=boundary_card_add_interior_card C.center
  have hQ:=C.central_layers_card
  have hrest:=Finset.card_sdiff_add_card_eq_card C.centralCutData.interior
  change (interiorSites C.center \ C.centralBlock).card + C.centralBlock.card =
    (interiorSites C.center).card at hrest
  omega


end
end DiskCovering.N25.Lower.Classification
