module

public import DiskCovering.N12.Root.ConfigurationData

@[expose] public section

/-! Exact polynomial identities for the original 9 anchors and 36 active
edges. Each proof is an explicit combination of the original KKT equations.
No interval overlap is used to assert equality. -/

set_option maxHeartbeats 1000000

namespace DiskCovering.N12.Root
open Geometry.Basic (sqNorm)
noncomputable section

attribute [local simp] Exact.Certificate.vecCons_eq_fastVecCons Exact.Certificate.fastVecCons

private theorem identity_unit_0 (x : Params) (hx : KKT x) :
    (1 / 16) * (x 4) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 4) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 16) * (x 5) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 4 + -1 = 0 := by
  have h0 := hx 0
  have h5 := hx 5
  norm_num [kktResidual] at h0 h5
  linear_combination ((1 / 16) * (x 4) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 2 + (1 / 16) * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 2 + (1 / 16) * (x 6) ^ 4 + (1 / 8) * (x 6) ^ 2 + (1 / 16)) * h0 + ((1 / 16) * (x 6) ^ 2 + (5 / 16)) * h5

private theorem identity_unit_1 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 6) ^ 2 + (-3 / 4) = 0 := by
  have h5 := hx 5
  norm_num [kktResidual] at h5
  linear_combination ((1 / 4)) * h5

private theorem identity_unit_2 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 + -1 = 0 := by
  have h0 := hx 0
  have h5 := hx 5
  norm_num [kktResidual] at h0 h5
  linear_combination ((1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + ((1 / 4)) * h5

private theorem identity_unit_3 (x : Params) (hx : KKT x) :
    (1 / 16) * (x 4) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 4) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 16) * (x 5) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 4 + -1 = 0 := by
  have h0 := hx 0
  have h5 := hx 5
  norm_num [kktResidual] at h0 h5
  linear_combination ((1 / 16) * (x 4) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 2 + (1 / 16) * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 2 + (1 / 16) * (x 6) ^ 4 + (1 / 8) * (x 6) ^ 2 + (1 / 16)) * h0 + ((1 / 16) * (x 6) ^ 2 + (5 / 16)) * h5

private theorem identity_unit_4 (x : Params) (_hx : KKT x) :
    0 = 0 := by
  ring

private theorem identity_unit_5 (x : Params) (hx : KKT x) :
    (x 4) ^ 4 + 2 * (x 4) ^ 2 * (x 5) ^ 2 + (x 5) ^ 4 + -1 = 0 := by
  have h0 := hx 0
  norm_num [kktResidual] at h0
  linear_combination ((x 4) ^ 2 + (x 5) ^ 2 + 1) * h0

private theorem identity_unit_6 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 + -1 = 0 := by
  have h0 := hx 0
  have h5 := hx 5
  norm_num [kktResidual] at h0 h5
  linear_combination ((1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + ((1 / 4)) * h5

private theorem identity_unit_7 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 6) ^ 2 + (-3 / 4) = 0 := by
  have h5 := hx 5
  norm_num [kktResidual] at h5
  linear_combination ((1 / 4)) * h5

private theorem identity_unit_8 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 + -1 = 0 := by
  have h0 := hx 0
  have h5 := hx 5
  norm_num [kktResidual] at h0 h5
  linear_combination ((1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + ((1 / 4)) * h5

private theorem identity_boundary_0_0 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (x 2) ^ 2 + (-1 / 2) * (x 2) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 2) * (x 4) ^ 2 + -2 * (x 2) * (x 4) * (x 5) * (x 6) + (1 / 2) * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 2) * (x 2) * (x 5) ^ 2 + (1 / 16) * (x 4) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 4) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 16) * (x 5) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h2 := hx 2
  have h5 := hx 5
  norm_num [kktResidual] at h0 h2 h5
  linear_combination ((1 / 2) * (x 2) * (x 6) ^ 2 + (-3 / 2) * (x 2) + (1 / 16) * (x 4) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 2 + (1 / 16) * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 2 + (1 / 16) * (x 6) ^ 4 + (1 / 8) * (x 6) ^ 2 + (1 / 16)) * h0 + (1) * h2 + (-1 * (x 2) * (x 4) ^ 2 + (1 / 2) * (x 2) + (1 / 16) * (x 6) ^ 2 + (5 / 16)) * h5

private theorem identity_boundary_0_1 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-3 / 4) * (x 1) * (x 4) ^ 3 * (x 6) ^ 2 + (1 / 4) * (x 1) * (x 4) ^ 3 + (1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 6) ^ 3 + (-3 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 6) + (-3 / 4) * (x 1) * (x 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) * (x 4) * (x 5) ^ 2 + (1 / 4) * (x 1) * (x 5) ^ 3 * (x 6) ^ 3 + (-3 / 4) * (x 1) * (x 5) ^ 3 * (x 6) + (1 / 16) * (x 4) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 4) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 16) * (x 5) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 + (-3 / 4) * (x 1) * (x 4) * (x 6) ^ 2 + (1 / 4) * (x 1) * (x 4) + (1 / 4) * (x 1) * (x 5) * (x 6) ^ 3 + (-3 / 4) * (x 1) * (x 5) * (x 6) + (1 / 16) * (x 4) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 2 + (1 / 16) * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 2 + (1 / 16) * (x 6) ^ 4 + (1 / 8) * (x 6) ^ 2 + (1 / 16)) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h1 + ((1 / 4) * (x 0) ^ 2 + (-1 / 4) * (x 1) * (x 4) + (1 / 4) * (x 1) * (x 5) * (x 6) + (1 / 16) * (x 6) ^ 2 + (1 / 16)) * h5

private theorem identity_boundary_1_1 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 6) ^ 2 + (1 / 4) = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h1 + ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_boundary_1_2 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 6) ^ 2 + (1 / 4) = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h1 + ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_boundary_2_2 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 4) ^ 3 * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) ^ 3 + (-1 / 2) * (x 1) * (x 4) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 5) ^ 2 + (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h1 + ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_boundary_2_3 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 2) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) ^ 2 + (-1 / 2) * (x 2) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 2) * (x 4) ^ 2 + -2 * (x 2) * (x 4) * (x 5) * (x 6) + (1 / 2) * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 2) * (x 2) * (x 5) ^ 2 + (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h2 := hx 2
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h0 h2 h4 h5
  linear_combination ((1 / 2) * (x 2) * (x 6) ^ 2 + (-3 / 2) * (x 2) + (1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + (1) * h2 + ((1 / 4) * (x 6) ^ 2 + (-3 / 4)) * h4 + ((1 / 2) * (x 0) * (x 2) + (-1 / 4) * (x 0) * (x 3) + (1 / 4) * (x 2) * (x 3) + -1 * (x 2) * (x 4) ^ 2 + (1 / 2) * (x 2) + (-1 / 4) * (x 3) ^ 2 + (1 / 4)) * h5

private theorem identity_boundary_3_3 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 2) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) ^ 2 + (-1 / 4) * (x 2) * (x 4) ^ 2 * (x 6) ^ 2 + (-1 / 4) * (x 2) * (x 4) ^ 2 + (-1 / 2) * (x 2) * (x 4) * (x 5) * (x 6) ^ 3 + (-1 / 2) * (x 2) * (x 4) * (x 5) * (x 6) + (1 / 4) * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) * (x 5) ^ 2 + (1 / 16) * (x 4) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 4) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 16) * (x 5) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h2 := hx 2
  have h5 := hx 5
  norm_num [kktResidual] at h0 h2 h5
  linear_combination ((1 / 16) * (x 4) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 2 + (1 / 16) * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 2 + (1 / 16) * (x 6) ^ 4 + (1 / 8) * (x 6) ^ 2 + (1 / 16)) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h2 + ((1 / 4) * (x 0) ^ 2 + (1 / 16) * (x 6) ^ 2 + (1 / 16)) * h5

private theorem identity_boundary_3_4 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (x 1) ^ 2 * (x 4) ^ 2 + (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 4) ^ 3 * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) ^ 3 + (-1 / 2) * (x 1) * (x 4) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 5) ^ 2 + (1 / 16) * (x 4) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 4) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 8) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 16) * (x 5) ^ 4 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((x 1) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) + (1 / 16) * (x 4) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 4) ^ 2 + (1 / 16) * (x 5) ^ 2 * (x 6) ^ 4 + (1 / 8) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 16) * (x 5) ^ 2 + (1 / 16) * (x 6) ^ 4 + (1 / 8) * (x 6) ^ 2 + (1 / 16)) * h0 + (1) * h1 + ((-1 / 2) * (x 1) * (x 4) + (1 / 16) * (x 6) ^ 2 + (5 / 16)) * h5

private theorem identity_boundary_4_4 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (x 1) ^ 2 * (x 4) ^ 2 + (x 1) ^ 2 * (x 5) ^ 2 + -2 * (x 1) * (x 4) + 1 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  norm_num [kktResidual] at h0 h1
  linear_combination ((x 1) ^ 2) * h0 + (1) * h1

private theorem identity_boundary_4_5 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (x 1) ^ 2 * (x 4) ^ 2 + (x 1) ^ 2 * (x 5) ^ 2 + -2 * (x 1) * (x 4) + 1 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  norm_num [kktResidual] at h0 h1
  linear_combination ((x 1) ^ 2) * h0 + (1) * h1

private theorem identity_boundary_5_5 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (x 1) ^ 2 * (x 4) ^ 2 + (x 1) ^ 2 * (x 5) ^ 2 + -2 * (x 1) * (x 4) ^ 3 + -2 * (x 1) * (x 4) * (x 5) ^ 2 + (x 4) ^ 4 + 2 * (x 4) ^ 2 * (x 5) ^ 2 + (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  norm_num [kktResidual] at h0 h1
  linear_combination ((x 1) ^ 2 + -2 * (x 1) * (x 4) + (x 4) ^ 2 + (x 5) ^ 2 + 1) * h0 + (1) * h1

private theorem identity_boundary_5_6 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 2) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) ^ 2 + -1 * (x 2) * (x 4) ^ 2 + -2 * (x 2) * (x 4) * (x 5) * (x 6) + (x 2) * (x 5) ^ 2 + (x 4) ^ 4 + 2 * (x 4) ^ 2 * (x 5) ^ 2 + (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h2 := hx 2
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h0 h2 h4 h5
  linear_combination ((x 4) ^ 2 + (x 5) ^ 2 + 1) * h0 + (1) * h2 + ((1 / 4) * (x 6) ^ 2 + (-3 / 4)) * h4 + ((1 / 2) * (x 0) * (x 2) + (-1 / 4) * (x 0) * (x 3) + (1 / 4) * (x 2) * (x 3) + (-1 / 4) * (x 3) ^ 2) * h5

private theorem identity_boundary_6_6 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 2) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) ^ 2 + (-1 / 2) * (x 2) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 2) * (x 4) ^ 2 + -2 * (x 2) * (x 4) * (x 5) * (x 6) + (1 / 2) * (x 2) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 2) * (x 2) * (x 5) ^ 2 + (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h2 := hx 2
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h0 h2 h4 h5
  linear_combination ((1 / 2) * (x 2) * (x 6) ^ 2 + (-3 / 2) * (x 2) + (1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + (1) * h2 + ((1 / 4) * (x 6) ^ 2 + (-3 / 4)) * h4 + ((1 / 2) * (x 0) * (x 2) + (-1 / 4) * (x 0) * (x 3) + (1 / 4) * (x 2) * (x 3) + -1 * (x 2) * (x 4) ^ 2 + (1 / 2) * (x 2) + (-1 / 4) * (x 3) ^ 2 + (1 / 4)) * h5

private theorem identity_boundary_6_7 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 4) ^ 3 * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) ^ 3 + (-1 / 2) * (x 1) * (x 4) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 5) ^ 2 + (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h1 + ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_boundary_7_7 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 6) ^ 2 + (1 / 4) = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h1 + ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_boundary_7_8 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 6) ^ 2 + (1 / 4) = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h1 + ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_boundary_8_8 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 4) ^ 3 * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) ^ 3 + (-1 / 2) * (x 1) * (x 4) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 5) ^ 2 + (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 + (-1 / 2) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h1 + ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_boundary_8_0 (x : Params) (hx : KKT x) :
    -1 * (x 0) ^ 2 + (x 2) ^ 2 + -1 * (x 2) * (x 4) ^ 2 + -2 * (x 2) * (x 4) * (x 5) * (x 6) + (x 2) * (x 5) ^ 2 + (1 / 4) * (x 4) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 4 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 2) * (x 4) ^ 2 * (x 5) ^ 2 + (1 / 4) * (x 5) ^ 4 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 4 = 0 := by
  have h0 := hx 0
  have h2 := hx 2
  have h5 := hx 5
  norm_num [kktResidual] at h0 h2 h5
  linear_combination ((1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 5) ^ 2 + (1 / 4) * (x 6) ^ 2 + (1 / 4)) * h0 + (1) * h2 + ((1 / 4)) * h5

private theorem identity_active_0_1 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) + (1 / 2) * (x 0) * (x 3) * (x 6) ^ 2 + (1 / 2) * (x 0) * (x 3) + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 3) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 3) * (x 4) + (1 / 4) * (x 3) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 3) ^ 2 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h3 := hx 3
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h3 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2) * h0 + ((x 0) + (x 3) + (1 / 4) * (x 6) ^ 2 + (-3 / 4)) * h1 + ((x 0) + (x 3) + -1) * h3 + ((1 / 2) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) + (1 / 2) * (x 0) * (x 3) + (-1 / 2) * (x 1) * (x 3) * (x 4) + (1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 3) ^ 2 + (-1 / 4)) * h5

private theorem identity_active_0_2 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) + (1 / 2) * (x 0) * (x 3) * (x 6) ^ 2 + (1 / 2) * (x 0) * (x 3) + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 3) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 3) * (x 4) + (1 / 4) * (x 3) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 3) ^ 2 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h3 := hx 3
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h3 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2) * h0 + ((x 0) + (x 3) + (1 / 4) * (x 6) ^ 2 + (-3 / 4)) * h1 + ((x 0) + (x 3) + -1) * h3 + ((1 / 2) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) + (1 / 2) * (x 0) * (x 3) + (-1 / 2) * (x 1) * (x 3) * (x 4) + (1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 3) ^ 2 + (-1 / 4)) * h5

private theorem identity_active_0_11 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 = 0 := by
  have h5 := hx 5
  norm_num [kktResidual] at h5
  linear_combination ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_active_1_4 (x : Params) (hx : KKT x) :
    -2 * (x 0) * (x 1) * (x 4) + 2 * (x 0) * (x 3) + (x 1) ^ 2 * (x 4) ^ 2 + (x 1) ^ 2 * (x 5) ^ 2 + -2 * (x 1) * (x 3) * (x 4) + (x 3) ^ 2 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h3 := hx 3
  norm_num [kktResidual] at h0 h1 h3
  linear_combination ((x 1) ^ 2) * h0 + ((x 0) + (x 3)) * h1 + ((x 0) + (x 3) + -1) * h3

private theorem identity_active_1_5 (x : Params) (hx : KKT x) :
    -2 * (x 0) * (x 1) * (x 4) + 2 * (x 0) * (x 3) + (x 1) ^ 2 * (x 4) ^ 2 + (x 1) ^ 2 * (x 5) ^ 2 + -2 * (x 1) * (x 3) * (x 4) + (x 3) ^ 2 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h3 := hx 3
  norm_num [kktResidual] at h0 h1 h3
  linear_combination ((x 1) ^ 2) * h0 + ((x 0) + (x 3)) * h1 + ((x 0) + (x 3) + -1) * h3

private theorem identity_active_1_9 (x : Params) (_hx : KKT x) :
    0 = 0 := by
  ring

private theorem identity_active_2_7 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) + (1 / 2) * (x 0) * (x 3) * (x 6) ^ 2 + (1 / 2) * (x 0) * (x 3) + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 3) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 3) * (x 4) + (1 / 4) * (x 3) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 3) ^ 2 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h3 := hx 3
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h3 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2) * h0 + ((x 0) + (x 3) + (1 / 4) * (x 6) ^ 2 + (-3 / 4)) * h1 + ((x 0) + (x 3) + -1) * h3 + ((1 / 2) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) + (1 / 2) * (x 0) * (x 3) + (-1 / 2) * (x 1) * (x 3) * (x 4) + (1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 3) ^ 2 + (-1 / 4)) * h5

private theorem identity_active_2_8 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) + (1 / 2) * (x 0) * (x 3) * (x 6) ^ 2 + (1 / 2) * (x 0) * (x 3) + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 4) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2 * (x 5) ^ 2 + (-1 / 2) * (x 1) * (x 3) * (x 4) * (x 6) ^ 2 + (-1 / 2) * (x 1) * (x 3) * (x 4) + (1 / 4) * (x 3) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 3) ^ 2 = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h3 := hx 3
  have h5 := hx 5
  norm_num [kktResidual] at h0 h1 h3 h5
  linear_combination ((1 / 4) * (x 1) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 1) ^ 2) * h0 + ((x 0) + (x 3) + (1 / 4) * (x 6) ^ 2 + (-3 / 4)) * h1 + ((x 0) + (x 3) + -1) * h3 + ((1 / 2) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 1) * (x 4) + (1 / 2) * (x 0) * (x 3) + (-1 / 2) * (x 1) * (x 3) * (x 4) + (1 / 2) * (x 1) * (x 4) + (1 / 4) * (x 3) ^ 2 + (-1 / 4)) * h5

private theorem identity_active_2_10 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 = 0 := by
  have h5 := hx 5
  norm_num [kktResidual] at h5
  linear_combination ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_active_3_0 (x : Params) (_hx : KKT x) :
    0 = 0 := by
  ring

private theorem identity_active_3_10 (x : Params) (hx : KKT x) :
    -2 * (x 0) * (x 2) + (x 0) * (x 3) + (x 2) ^ 2 + -1 * (x 2) * (x 3) + (1 / 4) * (x 3) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 3) ^ 2 = 0 := by
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h4 h5
  linear_combination (1) * h4 + ((1 / 4) * (x 3) ^ 2) * h5

private theorem identity_active_3_11 (x : Params) (hx : KKT x) :
    -2 * (x 0) * (x 2) + (x 0) * (x 3) + (x 2) ^ 2 + -1 * (x 2) * (x 3) + (1 / 4) * (x 3) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 3) ^ 2 = 0 := by
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h4 h5
  linear_combination (1) * h4 + ((1 / 4) * (x 3) ^ 2) * h5

private theorem identity_active_4_3 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 = 0 := by
  have h5 := hx 5
  norm_num [kktResidual] at h5
  linear_combination ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_active_4_9 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 2) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 2) + (x 0) * (x 3) + (1 / 4) * (x 2) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) ^ 2 + -1 * (x 2) * (x 3) + (x 3) ^ 2 = 0 := by
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h4 h5
  linear_combination ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h4 + ((1 / 4) * (x 0) ^ 2 + (-1 / 4) * (x 0) * (x 3) + (1 / 4) * (x 2) * (x 3) + (-1 / 4) * (x 3) ^ 2) * h5

private theorem identity_active_4_11 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 2) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 2) + (1 / 2) * (x 0) * (x 3) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 3) + (1 / 4) * (x 2) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) ^ 2 + (-1 / 2) * (x 2) * (x 3) * (x 6) ^ 2 + (1 / 2) * (x 2) * (x 3) + (1 / 4) * (x 3) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 3) ^ 2 = 0 := by
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h4 h5
  linear_combination ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h4 + ((1 / 4) * (x 0) ^ 2 + (1 / 4) * (x 0) * (x 3) + (-1 / 4) * (x 2) * (x 3)) * h5

private theorem identity_active_5_6 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 = 0 := by
  have h5 := hx 5
  norm_num [kktResidual] at h5
  linear_combination ((1 / 4) * (x 0) ^ 2) * h5

private theorem identity_active_5_9 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 2) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 2) + (x 0) * (x 3) + (1 / 4) * (x 2) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) ^ 2 + -1 * (x 2) * (x 3) + (x 3) ^ 2 = 0 := by
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h4 h5
  linear_combination ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h4 + ((1 / 4) * (x 0) ^ 2 + (-1 / 4) * (x 0) * (x 3) + (1 / 4) * (x 2) * (x 3) + (-1 / 4) * (x 3) ^ 2) * h5

private theorem identity_active_5_10 (x : Params) (hx : KKT x) :
    (1 / 4) * (x 0) ^ 2 * (x 6) ^ 2 + (-3 / 4) * (x 0) ^ 2 + (-1 / 2) * (x 0) * (x 2) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 2) + (1 / 2) * (x 0) * (x 3) * (x 6) ^ 2 + (-1 / 2) * (x 0) * (x 3) + (1 / 4) * (x 2) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 2) ^ 2 + (-1 / 2) * (x 2) * (x 3) * (x 6) ^ 2 + (1 / 2) * (x 2) * (x 3) + (1 / 4) * (x 3) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 3) ^ 2 = 0 := by
  have h4 := hx 4
  have h5 := hx 5
  norm_num [kktResidual] at h4 h5
  linear_combination ((1 / 4) * (x 6) ^ 2 + (1 / 4)) * h4 + ((1 / 4) * (x 0) ^ 2 + (1 / 4) * (x 0) * (x 3) + (-1 / 4) * (x 2) * (x 3)) * h5

theorem anchors_unit (x : Params) (hx : KKT x) (i : Fin 9) :
    sqNorm (anchors x i) = 1 := by
  fin_cases i
  · have h := identity_unit_0 x hx
    norm_num [anchors, sqNorm];
      nlinarith only [h]
  · have h := identity_unit_1 x hx
    norm_num [anchors, sqNorm];
      nlinarith only [h]
  · have h := identity_unit_2 x hx
    norm_num [anchors, sqNorm];
      nlinarith only [h]
  · have h := identity_unit_3 x hx
    norm_num [anchors, sqNorm];
      nlinarith only [h]
  · have h := identity_unit_4 x hx
    norm_num [anchors, sqNorm]
  · have h := identity_unit_5 x hx
    norm_num [anchors, sqNorm];
      nlinarith only [h]
  · have h := identity_unit_6 x hx
    norm_num [anchors, sqNorm];
      nlinarith only [h]
  · have h := identity_unit_7 x hx
    norm_num [anchors, sqNorm];
      nlinarith only [h]
  · have h := identity_unit_8 x hx
    norm_num [anchors, sqNorm];
      nlinarith only [h]

theorem boundary_contacts_left (x : Params) (hx : KKT x) (i : Fin 9) :
    sqDist (anchors x i) (centersAt x (boundaryCenter i)) = (x 0)^2 := by
  fin_cases i
  · have h := identity_boundary_0_0 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_1_1 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_2_2 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_3_3 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_4_4 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_5_5 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_6_6 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_7_7 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_8_8 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]

theorem boundary_contacts_right (x : Params) (hx : KKT x) (i : Fin 9) :
    sqDist (anchors x i) (centersAt x (boundaryCenter (next9 i))) = (x 0)^2 := by
  fin_cases i
  · have h := identity_boundary_0_1 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_1_2 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_2_3 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_3_4 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_4_5 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_5_6 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_6_7 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_7_8 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]
  · have h := identity_boundary_8_0 x hx
    norm_num [anchors, centersAt, boundaryCenter, next9, sqDist];
      nlinarith only [h]

theorem active_contacts (x : Params) (hx : KKT x) (k : Fin 6) (j : Fin 3) :
    sqDist (activeWitnesses x k) (centersAt x (activeFaces k j)) = (x 0)^2 := by
  fin_cases k <;> fin_cases j
  · have h := identity_active_0_1 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_0_2 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_0_11 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_1_4 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_1_5 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_1_9 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist]
  · have h := identity_active_2_7 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_2_8 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_2_10 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_3_0 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist]
  · have h := identity_active_3_10 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_3_11 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_4_3 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_4_9 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_4_11 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_5_6 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_5_9 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]
  · have h := identity_active_5_10 x hx
    norm_num [activeWitnesses, centersAt, activeFaces, sqDist];
      nlinarith only [h]

end
end DiskCovering.N12.Root
