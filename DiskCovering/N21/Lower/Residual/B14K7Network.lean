module

public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block000
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block001
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block002
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block003
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block004
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block005
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block006
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block007
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block008
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block009
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block010
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block011
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block012
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block013
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block014
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block015
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block016
public import DiskCovering.N21.Lower.Residual.B14RoleChecks.Block017
public import DiskCovering.N21.Lower.Residual.B14K7Bindings
public import DiskCovering.N21.Lower.Residual.B14CodecChecks

@[expose] public section

/-! One physical-identity transport for every original B14 seven-ring key.
The graph map may identify owners and anchors. It maps all objects at once;
no equality or position premise is added to a competing cover. -/
namespace DiskCovering.N21.Lower.Residual.B14K7Network
open Energy.Graph (weightedEnergy)
open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B14K7Data B14RoleChecks.B14K7Data

theorem role_check (i : Fin 854) : DiskCovering.N21.Lower.Residual.Network.check (roleCertificate i) = true := by
  apply DiskCovering.N21.Lower.Residual.B14RoleChecks.checked_of_blocks _ i
  intro s
  fin_cases s
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block0_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block1_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block2_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block3_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block4_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block5_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block6_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block7_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block8_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block9_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block10_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block11_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block12_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block13_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block14_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block15_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block16_checked
  · exact DiskCovering.N21.Lower.Residual.B14RoleChecks.block17_checked

/-- The physical source energy bound uses only the already checked role
network. Neither elimination nor Taylor checking is rerun for an original key. -/
theorem energy_le (j : Fin 19800) (z : Fin 47 → Point) (t : ℝ)
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ t) :
    weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs (fun k => (response j k : ℝ))
      (fun i => z (anchor i)) ≤ t :=
  energy_le_of_checks j (role_check (responseIndex j))
    (fun k => (bindings j k).1) z t hrods
end DiskCovering.N21.Lower.Residual.B14K7Network
