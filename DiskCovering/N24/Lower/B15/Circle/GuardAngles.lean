module

public import DiskCovering.N24.Lower.B15.Circle.SixGuardRadius
meta import DiskCovering.N24.Lower.B15.Circle.SixGuardRadius

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.GuardAngles
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.SignedAngle
open scoped BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)

def point (j : Fin C.rim.size) := D.center (C.rim.support j)
def step (j : Fin C.rim.size) := turn (point D C j) (point D C (finRotate _ j))
def cap : ℚ := 2260001/10000000

private theorem lens (i : Fin C.rim.size) :
    sqDist (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i) (point D C i)≤(2*D.rho)^2 ∧
    sqDist (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (finRotate _ i)) (point D C i)≤(2*D.rho)^2 := by
  obtain ⟨p,q,o⟩ := DiskCovering.N24.Lower.B15.Radial.outside_rods D C.rim i
  have pair {x : Point} (h : sqDist (DiskCovering.N24.Lower.B15.Radial.witness D C.rim i) x≤D.rho^2) :
      sqDist x (point D C i)≤(2*D.rho)^2 := by
    have t := edgeLength_le_of_common_disk D.radius_nonneg h o
    have b := pow_le_pow_left₀ (length_nonneg _) t 2
    simpa only [edgeLength,length_sq,sqDist,point,sqNorm,vsub] using b
  exact ⟨pair p,pair q⟩

theorem reverse (hu : D.rho≤comparisonRadius) (i : Fin C.rim.size) :
    turn (point D C (finRotate _ i)) (point D C i) = -step D C i := by
  have far (j) : 2*D.rho<length (point D C j) := by
    have b := boundary_center_far D.covering (C.rim.support_outer j)
    dsimp only [point]
    linarith [comparison_lt_quarter]
  exact turn_antisymm_of_common_witness (by linarith [D.radius_nonneg] : 0≤2*D.rho)
    (far _) (far _) (lens D C (finRotate _ i)).1 (lens D C i).2

theorem winding (hu : D.rho≤comparisonRadius) : ∑ i,step D C i=1 := by
  let S := DiskCovering.N24.Lower.B15.Radial.shell D C.rim
  let O := point D C
  let N := finRotate C.rim.size
  have far (i) : 1-D.rho≤length (O i) := boundary_center_far D.covering (C.rim.support_outer i)
  have sh (i) : D.rho<length (S i) := by
    have h := (DiskCovering.N24.Lower.B15.Radial.lengths D C.rim i).2
    dsimp only [S]
    linarith [comparison_lt_quarter]
  have ofar (i) : 2*D.rho<length (O i) := by linarith [far i,comparison_lt_quarter]
  have a (i) : turn (S i) (O i)+turn (O i) (S (N i))=turn (S i) (S (N i)) := by
    obtain ⟨l,r,g⟩ := DiskCovering.N24.Lower.B15.Radial.outside_rods D C.rim i
    apply turn_add_of_halfPlane (w:=DiskCovering.N24.Lower.B15.Radial.witness D C.rim i)
    · exact dot_pos_of_common_disk D.radius_nonneg (sh i) l
    · exact dot_pos_of_common_disk D.radius_nonneg (by linarith [ofar i,D.radius_nonneg]) g
    · exact dot_pos_of_common_disk D.radius_nonneg (sh (N i)) r
  have b (i) : turn (O i) (S (N i))+turn (S (N i)) (O (N i))=turn (O i) (O (N i)) := by
    apply turn_add_of_halfPlane (w:=S (N i))
    · exact dot_pos_of_common_disk (by linarith [D.radius_nonneg]) (ofar i) (lens D C i).2
    · apply dot_pos_of_common_disk D.radius_nonneg (sh _); simpa [sqDist] using sq_nonneg D.rho
    · exact dot_pos_of_common_disk (by linarith [D.radius_nonneg]) (ofar (N i)) (lens D C (N i)).1
  change (∑ i,turn (O i) (O (N i)))=1
  calc
    _ = ∑ i,(turn (O i) (S (N i))+turn (S (N i)) (O (N i))) :=
      Finset.sum_congr rfl (fun i _=>(b i).symm)
    _ = (∑ i,turn (O i) (S (N i))) + ∑ i,turn (S i) (O i) := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Equiv.sum_comp N (fun j => turn (S j) (O j))
    _ = ∑ i,turn (S i) (S (N i)) := by
      rw [add_comm,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _=>a i)
    _ = 1 := DiskCovering.N24.Lower.B15.Radial.rim_sum D C.rim hu C.allDeep

theorem bounded (hu : D.rho≤comparisonRadius) (i : Fin C.rim.size) :
    |step D C i|≤(cap:ℝ) := by
  let n := finRotate C.rim.size i
  let q : ℝ := 2*comparisonRadius/(1-comparisonRadius)
  let p := point D C
  have far (j) : 1-comparisonRadius≤length (p j) :=
    (sub_le_sub_left hu 1).trans (boundary_center_far D.covering (C.rim.support_outer j))
  have pos0 : 0<1-comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have pos (j) := pos0.trans_le (far j)
  have changeLen := edgeLength_le_of_common_disk (by linarith [D.radius_nonneg] : 0≤2*D.rho)
    (lens D C i).2 (lens D C n).1
  change edgeLength (p i) (p n)≤2*(2*D.rho) at changeLen
  have small : 2*comparisonRadius≤1-comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have angle := angle_le_arcsin_endpoints (pos i) (pos n)
    (show edgeLength (p i) (p n)/2≤length (p i) by linarith [far i])
    (show edgeLength (p i) (p n)/2≤length (p n) by linarith [far n])
  have arg (j) : (edgeLength (p i) (p n)/2)/length (p j)≤q := by
    apply (div_le_iff₀ (pos j)).mpr
    have prod := mul_le_mul_of_nonneg_left (far j)
      (by norm_num [q,comparisonRadius,comparisonQ] : 0≤q)
    have eq : q*(1-comparisonRadius)=2*comparisonRadius := by
      dsimp only [q]; field_simp [pos0.ne']
    linarith
  have cert : Exact.Interval.RationalTrig.checkSinTurn (2260001/20000000) (490603302/754698349) 1=true := by native_decide
  have hs : q≤Real.sin (Real.pi*(cap:ℝ)) := by
    convert (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ cert).1 using 1 <;>
      norm_num [q,comparisonRadius,comparisonQ,cap]; ring_nf
  have as := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin (by norm_num [cap]; linarith [Real.pi_pos])
    (by norm_num [cap]; linarith [Real.pi_pos])] at as
  rw [step,abs_turn]
  apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
  change DiskCovering.Geometry.Basic.VectorAngle.angle (p i) (p n)≤_
  linarith [Real.arcsin_le_arcsin (arg i),Real.arcsin_le_arcsin (arg n)]

end
end DiskCovering.N24.Lower.B15.Circle.GuardAngles
