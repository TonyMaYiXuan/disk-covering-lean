module

public import DiskCovering.N30.Lower.Classification.TwoFanFootprints
meta import DiskCovering.N30.Lower.Classification.TwoFanFootprints

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSupportAngles
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (dot dot_comm length length_nonneg length_sq sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.N30.Lower.Classification.TwoFanFootprints
open scoped BigOperators
noncomputable section

theorem price {a t r o H q b : ℝ} (a0 : 0≤a) (a1 : a≤0.221)
    (nonneg : 0≤r) (far : r<o) (radial : b+8*upperRadius*a^2≤o)
    (angle : t≤2*Real.arcsin (r/o)) (budget : r≤b*q)
    (margin : b+8*upperRadius*0.221^2≤8*upperRadius*q)
    (qpos : 0.221^2≤q) (hrange : 0.221^2≤H ∧ H≤1)
    (trig : q≤Real.sin H) : t≤2*H-2*a^2 := by
  have Upos : 0≤upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have sq := pow_le_pow_left₀ a0 a1 2
  have hslack : 0≤8*upperRadius*q-b-8*upperRadius*a^2 := by
    linarith only [margin,mul_le_mul_of_nonneg_left sq (show 0≤8*upperRadius by positivity)]
  have hpay : r≤(b+8*upperRadius*a^2)*(q-a^2) := by
    nlinarith only [budget,mul_nonneg (sq_nonneg a) hslack]
  have ratio : r/o≤q-a^2 := (div_le_iff₀ (nonneg.trans_lt far)).mpr (by
    rw [mul_comm]; exact hpay.trans (mul_le_mul_of_nonneg_right radial (by linarith only [sq,qpos])))
  have lip := Real.abs_sin_sub_sin_le H (H-a^2)
  rw [show H-(H-a^2)=a^2 by ring,abs_of_nonneg (sq_nonneg a)] at lip
  have hsin : q-a^2≤Real.sin (H-a^2) := by linarith only [trig,(abs_le.mp lip).2]
  have hin := (Real.arcsin_le_iff_le_sin' (y:=H-a^2)
    (by constructor <;> linarith [hrange.1,hrange.2,Real.pi_gt_d2,sq_nonneg a])).mpr
    (ratio.trans hsin)
  linarith only [hin,angle]

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}

def shell (P : Data D.center Q) (i : Fin P.size) := D.center (P.vertex i)

def turn (P : Data D.center Q) (i : Fin P.size) :=
  DiskCovering.Geometry.Basic.SignedAngle.value (shell P i) (shell P (finRotate P.size i))

theorem single (P : Data D.center Q) (hU : D.rho<upperRadius) (i : Fin P.size) :
    turn P i≤0.794-2*(D.halfArc (owner D P i))^2 := by
  let a := D.halfArc (owner D P i)
  let w := carrier P i
  have hr : D.rho<length w := by
    have hh := carrier_radius D P i
    have hu := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
    unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hu
    change D.rho<length (carrier P i)
    linarith
  have rods := carrier_rods D P i
  have ang := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle D.radius_nonneg hr
    (by rw [sqDist_swap]; exact rods.1) (by rw [sqDist_swap]; exact rods.2.1)
  have hval : turn P i≤2*Real.arcsin (D.rho/length w) :=
    (le_abs_self _).trans ((DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _).le.trans ang)
  have hc : Exact.Interval.RationalTrig.checkSinRadian (397/1000) (38665/100000) 1=true := by native_decide
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hc).1
  norm_num only [Rat.cast_ofNat,Rat.cast_div] at hs
  have sine_bound : (0.38665 : ℝ) ≤ Real.sin 0.397 := by
    rw [show (0.38665 : ℝ) = 7733 / 20000 by norm_num,
      show (0.397 : ℝ) = 397 / 1000 by norm_num]
    exact hs
  rw [show (0.794:ℝ)=2*0.397 by norm_num]
  exact price (a:=a) (H:=0.397) (b:=1-2*upperRadius) (q:=0.38665)
    (D.halfArc_pos _).le (DiskCovering.N30.Lower.Classification.EightRim.arc_cap D hU _) D.radius_nonneg hr (witness_quadratic D hU P i)
    hval (hU.le.trans (by norm_num [upperRadius,upperRadiusQ]))
    (by norm_num [upperRadius,upperRadiusQ]) (by norm_num) (by norm_num) sine_bound

theorem outer_rods (P : Data D.center Q) (i : Fin P.size) :
    sqDist (shell P i) (D.center (P.support i)) ≤ (2*D.rho)^2 ∧
    sqDist (shell P (finRotate P.size i)) (D.center (P.support i))≤(2*D.rho)^2 := by
  have data := carrier_rods D P i
  have make (p : Point) (hp : sqDist (carrier P i) p≤D.rho^2) :
      sqDist p (D.center (P.support i))≤(2*D.rho)^2 := by
    have h := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg hp data.2.2
    change length (vsub p (D.center (P.support i)))≤2*D.rho at h
    change sqNorm (vsub p (D.center (P.support i))) ≤ (2 * D.rho)^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) h 2
  exact ⟨make _ data.1,make _ data.2.1⟩

theorem double (P : Data D.center Q) (hU : D.rho<upperRadius) (i : Fin P.size)
    (h : P.support i=P.support (finRotate P.size i)) :
    turn P i + turn P (finRotate P.size i) ≤ 1.184-2*(D.halfArc (owner D P i))^2 := by
  let o := D.center (P.support i)
  let a := D.halfArc (owner D P i)
  let j := finRotate P.size i
  let l := finRotate P.size j
  have r1 := (outer_rods P i).1
  have r2 := (outer_rods P i).2
  have r3 : sqDist (shell P l) o ≤ (2*D.rho)^2 := by
    change sqDist (shell P (finRotate P.size j)) (D.center (P.support i))≤_
    rw [h]
    exact (outer_rods P j).2
  have hr : 0≤2*D.rho := by linarith only [D.radius_nonneg]
  have far := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (P.support_outer i)
  have hu := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hu
  have ho : 2*D.rho<length o := by change 2*D.rho<length (D.center (P.support i)); linarith
  have positive (p : Point) (hp : sqDist p o≤(2*D.rho)^2) : 0<dot o p := by
    rw [dot_comm]
    exact DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr ho hp
  have heq : turn P i+turn P j=DiskCovering.Geometry.Basic.SignedAngle.value (shell P i) (shell P l) :=
    DiskCovering.Geometry.Basic.SignedAngle.value_add_of_halfPlane (positive _ r1) (positive _ r2) (positive _ r3)
  have ang := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle hr ho r1 r3
  have bound : turn P i+turn P j≤2*Real.arcsin ((2*D.rho)/length o) :=
    heq.le.trans ((le_abs_self _).trans ((DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _).le.trans ang))
  have hrad := owner_quadratic D hU (owner D P i)
  rw [owner_id] at hrad
  have hc : Exact.Interval.RationalTrig.checkSinRadian (592/1000) (5578/10000) 1=true := by native_decide
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hc).1
  norm_num only [Rat.cast_ofNat,Rat.cast_div] at hs
  rw [show (1.184:ℝ)=2*0.592 by norm_num]
  apply price (a:=a) (H:=0.592) (b:=1-upperRadius) (q:=0.5578)
    (D.halfArc_pos _).le (DiskCovering.N30.Lower.Classification.EightRim.arc_cap D hU _) hr ho hrad bound
  · exact (mul_le_mul_of_nonneg_left hU.le (by norm_num : (0:ℝ)≤2)).trans
      (by norm_num [upperRadius,upperRadiusQ])
  · norm_num [upperRadius,upperRadiusQ]
  · norm_num
  · norm_num
  · rw [show (0.5578 : ℝ) = 2789 / 5000 by norm_num,
      show (0.592 : ℝ) = 74 / 125 by norm_num]
    exact hs

theorem total (P : Data D.center Q) (hU : D.rho<upperRadius)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1) :
    (∑ j,turn P j)=2*Real.pi := by
  have weight (i : Fin P.size) : D.rho<length (carrier P i) := by
    have h := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
    unfold DiskCovering.N30.Lower.Classification.EightRim.cap at h
    linarith only [h,carrier_radius D P i]
  have he := DiskCovering.Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks (finRotate P.size) (shell P) (carrier P)
    (fun _ => D.rho) (fun _ => D.radius_nonneg) weight
    (fun i => (carrier_rods D P i).1) (fun i => (carrier_rods D P i).2.1)
  have H := he.symm.trans hw
  change (∑ i,turn P i/(2*Real.pi))=1 at H
  rw [← Finset.sum_div] at H
  exact ((div_eq_iff (by positivity : 2*Real.pi≠0)).mp H).trans (one_mul _)

end
end DiskCovering.N30.Lower.Classification.TwoFanSupportAngles
