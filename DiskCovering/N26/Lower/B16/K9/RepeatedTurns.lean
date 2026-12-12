module

public import DiskCovering.N26.Lower.B16.K9.OriginalWinding
public import DiskCovering.Geometry.Basic.SignedAnglePath

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Basic (dot dot_comm length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

private theorem advance_one (i : Shell) (k : Nat) : walk i (k+1)=finRotate 9 (walk i k) :=
  Function.iterate_succ_apply' (finRotate 9) k i

private theorem near_owner (g v : Shell) (hv : touches g v) :
    length (vsub (site A s9 v) (D.center (D.boundary.owner (owner A s9 g)))) ≤ 2*D.rho :=
  edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods (face A s9 g) (shell_in A s9 g v hv))
    (D.witness_rods (face A s9 g) (owner_in A s9 g))

private theorem dot_of_near (cap : R≤workingUpper) (o : Fin D.B) (x : Point)
    (rod : length (vsub x (D.center (D.boundary.owner o)))≤2*D.rho) :
    0<dot (D.center (D.boundary.owner o)) x := by
  have far := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary o)
  have u := D.rho_lt.trans_le cap
  have b : 2*D.rho<length (D.center (D.boundary.owner o)) := by
    norm_num [workingUpper] at u
    linarith only [u,far]
  have nn := D.radius_nonneg
  have sq : sqDist x (D.center (D.boundary.owner o))≤(2*D.rho)^2 := by
    change sqNorm (vsub x (D.center (D.boundary.owner o)))≤(2*D.rho)^2
    rw [←length_sq]
    nlinarith only [mul_self_le_mul_self (length_nonneg _) rod]
  rw [dot_comm]
  exact DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk (by linarith) b sq

theorem witness_dot (cap : R≤workingUpper) (g : Shell) :
    0<dot (D.center (D.boundary.owner (owner A s9 g))) (face A s9 g).witness := by
  apply dot_of_near (D:=D) cap
  exact (D.witness_rod_length _ (owner_in A s9 g)).trans (by linarith only [D.radius_nonneg])

theorem shell_dot (cap : R≤workingUpper) (g v : Shell) (h : touches g v) :
    0<dot (D.center (D.boundary.owner (owner A s9 g))) (site A s9 v) :=
  dot_of_near (D:=D) cap _ _ (near_owner A s9 g v h)

def repeatedRun (i : Shell) (n : Nat) : Prop :=
  0<n ∧ ∀k,k<n → owner A s9 (walk i k)=owner A s9 i

/-- A whole run of repeated original SSO supporters, including its two
witnesses. The shell path and both end corrections use one open half-plane. -/
theorem run_prices (cap : R≤workingUpper) (i : Shell) (n : Nat)
    (rep : repeatedRun A s9 i n) :
    let j := walk i n
    let h := walk i (n-1)
    |along A s9 i n|≤G workingUpper (share A s9 i) ∧
    |DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 i).witness (site A s9 i)+along A s9 i n+
      DiskCovering.Geometry.Basic.SignedAngle.turn (site A s9 j) (face A s9 h).witness|≤Energy.SupportCapacity.D workingUpper (share A s9 i) := by
  let j := walk i n
  let h := walk i (n-1)
  let o := owner A s9 i
  let w := D.center (D.boundary.owner o)
  have last : finRotate 9 h=j := by
    change finRotate 9 (walk i (n-1))=walk i n
    rw [←advance_one,show n-1+1=n by have := rep.1; omega]
  have same : owner A s9 h=o := rep.2 (n-1) (by have := rep.1; omega)
  have left : touches i i := Or.inl rfl
  have right : touches h j := Or.inr last
  have hp (k : Nat) (hk : k≤n) : 0<dot w (site A s9 (walk i k)) := by
    by_cases e : k=n
    · subst k
      simpa only [same] using shell_dot A s9 cap h j right
    · have a := shell_dot A s9 cap (walk i k) (walk i k) (Or.inl rfl)
      rw [rep.2 k (by omega)] at a
      exact a
  have H := DiskCovering.Geometry.Basic.SignedAngle.turn_sum_of_halfPlane (fun k => site A s9 (walk i k)) w n hp
  have path : along A s9 i n=turn A s9 i j := by simpa [along,turn,walk,j] using H
  have leftW := witness_dot A s9 cap i
  have leftS := shell_dot A s9 cap i i left
  have rightW : 0<dot w (face A s9 h).witness := by simpa only [same] using witness_dot A s9 cap h
  have rightS : 0<dot w (site A s9 j) := hp n le_rfl
  have cov := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.le.trans cap)
  dsimp only
  rw [path]
  constructor
  · rw [turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    apply boundary_neighbors_G D.boundary D.normalizedCover D.rho_half cov workingUpper_pos (by norm_num [workingUpper])
    · exact owner_adj A s9 i i left
    · simpa only [same] using owner_adj A s9 h j right
  · change |(DiskCovering.Geometry.Basic.SignedAngle.turn _ _ + DiskCovering.Geometry.Basic.SignedAngle.turn _ _)+DiskCovering.Geometry.Basic.SignedAngle.turn _ _|≤_
    rw [DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane leftW leftS rightS,
      DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane leftW rightS rightW,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    apply boundary_cell_D D.boundary D.normalizedCover D.rho_half cov workingUpper_pos (by norm_num [workingUpper])
    · exact (face A s9 i).witness_mem D.normalizedCover.no_three_collinear _ (owner_in A s9 i)
    · have b := (face A s9 h).witness_mem D.normalizedCover.no_three_collinear _ (owner_in A s9 h)
      rw [same] at b
      exact b

theorem reversed_edge_halves (cap : R≤workingUpper) (i : Shell) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 i).witness (site A s9 i)= -first A s9 i ∧
    DiskCovering.Geometry.Basic.SignedAngle.turn (site A s9 (finRotate 9 i)) (face A s9 i).witness= -second A s9 i :=
  ⟨DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane (witness_dot A s9 cap i) (shell_dot A s9 cap i i (Or.inl rfl)),
    DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane (shell_dot A s9 cap i _ (Or.inr rfl)) (witness_dot A s9 cap i)⟩

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding
