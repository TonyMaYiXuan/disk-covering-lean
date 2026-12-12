module

public import DiskCovering.N30.Lower.Classification.TwoFanNormalized
public import DiskCovering.N30.Lower.Classification.TwoFanRoleData
public import DiskCovering.N30.Lower.Classification.TwoFan.RadialExit
public import DiskCovering.N30.Lower.Classification.TwoFanAttachments

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanClosure
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanNormalized DiskCovering.N30.Lower.Classification.TwoFanRoleData DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
open DiskCovering.N30.Lower.Classification.PhysicalRim TwoFan.Prices
open scoped BigOperators
noncomputable section

/-- Each remaining zero-ear network is measured at the original face witnesses.
Rotating the source rim to the start of the shorter fan preserves all repeated supports. -/
theorem long_excluded {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B≤19)
    (H : DiskCovering.N30.Lower.Classification.TwoFanResidual.LongFans M) : False := by
  obtain ⟨S,P,T,W,hw,hlo,hhi,hm⟩ := H
  let q : Fin 4 := ⟨W.length-3,by omega⟩
  have he : q.val+3=W.length := by dsimp [q]; omega
  let b := DiskCovering.N30.Lower.Classification.TwoFanTours.index T.size_eq T.base (baseShift W.start q)
  have hmark : Marking P T.size_eq b (zeroFace 0 ((short q).val+3)) :=
    canonical P T.size_eq T.base W.start q (by rwa [he])
  have hU := M.diagram.rho_lt.trans radius_lt_upperRadius
  obtain ⟨role,hrole⟩ := DiskCovering.N30.Lower.Classification.TwoFanRoleData.physical M.diagram P T.size_eq b hU hB hw
  obtain ⟨z,φ,hz,hrod⟩ := unprojected_nodes M.diagram P T.size_eq b hU hmark
  have hsum := (angular_data P T.size_eq b hU hw).2.1
  apply TwoFan.Prices.Radial.canonical_excluded (short q) role z φ (gap P T.size_eq b)
    (amount M.diagram P T.size_eq b role) (DiskCovering.N30.Lower.Classification.TwoFanRoleData.t M.diagram P T.size_eq b)
    hrole.angles hsum hrole.bounds hrole.total hrole.load_le hrole.repeated_budget _ hrod
  intro i
  rw [hz i]
  have hcancel : (TwoFan.Prices.Radial.L:ℝ)+DiskCovering.N30.Lower.Classification.TwoFanRoleData.t M.diagram P T.size_eq b i =
      sizeAt M.diagram P (DiskCovering.N30.Lower.Classification.TwoFanTours.index T.size_eq b i) := by
    unfold DiskCovering.N30.Lower.Classification.TwoFanRoleData.t excess
    ring
  rw [hcancel]
  rfl

theorem eleven_interior_excluded {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B≤19)
    (hN : M.diagram.m=M.diagram.B+11) : False :=
  long_excluded M hB (DiskCovering.N30.Lower.Classification.TwoFanResidual.physical M hN)

end
end DiskCovering.N30.Lower.Classification.TwoFanClosure
