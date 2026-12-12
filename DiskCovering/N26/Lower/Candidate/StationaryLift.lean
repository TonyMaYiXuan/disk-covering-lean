module

public import DiskCovering.N26.Lower.Candidate.VirtualWork
public import DiskCovering.N26.Root.FrozenGeometry
public import DiskCovering.Exact.Matrix.HarmonicResponse

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift
open DiskCovering.N26.Root (centersAt anchorsAt)
open Geometry.Basic (vsmul vsub)
open scoped BigOperators Matrix
noncomputable section
attribute [local instance] Matrix.linftyOpNormedAddCommGroup
attribute [local instance] Matrix.linftyOpNormedRing

abbrev Orbit := Fin 9

def pairReaction (z : Root.Variables) (j : Fin 16) (site : Center) : Point :=
  let q := anchorsAt z (anchorOfPair j)
  let owner := ownersOfPair j
  if site = owner 0 then vsmul (pairShares z j 0) (vsub (centersAt z (owner 0)) q)
  else if site = owner 1 then vsmul (pairShares z j 1) (vsub (centersAt z (owner 1)) q)
  else (0,0)

def tripleReaction (z : Root.Variables) (j : Interior) (site : Center) : Point :=
  let q := innerAt z j
  let owner := ownersOfTriple j
  if site = owner 0 then vsmul (tripleShares z j 0) (vsub (centersAt z (owner 0)) q)
  else if site = owner 1 then vsmul (tripleShares z j 1) (vsub (centersAt z (owner 1)) q)
  else if site = owner 2 then vsmul (tripleShares z j 2) (vsub (centersAt z (owner 2)) q)
  else (0,0)

def representativeReaction (z : Root.Variables) (site : Center) : Orbit → Point :=
  ![pairReaction z 0 site,pairReaction z 2 site,pairReaction z 3 site,pairReaction z 4 site,
    tripleReaction z 0 site,tripleReaction z 1 site,tripleReaction z 2 site,
    tripleReaction z 3 site,tripleReaction z 16 site]

def frame (z : Root.Variables) : Matrix Orbit Orbit ℝ := fun i j =>
  (![ (representativeReaction z 3 j).2,(representativeReaction z 1 j).1,
      (representativeReaction z 1 j).2,(representativeReaction z 3 j).1,
      (representativeReaction z 18 j).2,(representativeReaction z 17 j).1,
      (representativeReaction z 17 j).2,(representativeReaction z 4 j).2,1] : Orbit → ℝ) i

def rhs : Orbit → ℝ := ![0,0,0,0,0,0,0,0,1]

def orbitWeights (z : Root.Variables) : Orbit → ℝ := (frame z)⁻¹ *ᵥ rhs

theorem solve_of_residual {z : Root.Variables} (Y : Matrix Orbit Orbit ℝ)
    (h : Exact.Matrix.HarmonicResponse.rowNorm (1 - Y * frame z) ≤ 1/2) :
    frame z *ᵥ orbitWeights z = rhs := by
  have hu := Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual (frame z) Y h (by norm_num : (1/2 : ℝ)<1)
  rw [orbitWeights,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.one_mulVec]

theorem bounded_solution {z : Root.Variables} (Y : Matrix Orbit Orbit ℝ) (m : Orbit → ℝ)
    (h : Exact.Matrix.HarmonicResponse.rowNorm (1 - Y * frame z) ≤ 1/2)
    (hr : ‖Y *ᵥ (frame z *ᵥ m - rhs)‖ ≤ 1/10^33) :
    ‖orbitWeights z - m‖ ≤ 2/10^33 := by
  let u := orbitWeights z
  let A := frame z
  have hu : A *ᵥ u = rhs := solve_of_residual Y h
  have hid : (1-Y*A) *ᵥ (u-m) - Y *ᵥ (A *ᵥ m-rhs) = u-m := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_sub,
      hu,Matrix.mulVec_sub,Matrix.mulVec_sub]
    abel
  have hD := Matrix.linfty_opNorm_mulVec (1-Y*A) (u-m)
  have hD' : ‖(1-Y*A) *ᵥ (u-m)‖ ≤ 1/2*‖u-m‖ :=
    hD.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have ht := norm_sub_le ((1-Y*A) *ᵥ (u-m)) (Y *ᵥ (A *ᵥ m-rhs))
  rw [hid] at ht
  change ‖u-m‖ ≤ 2/10^33
  linarith

end
end DiskCovering.N26.Lower.Candidate.StationaryLift
