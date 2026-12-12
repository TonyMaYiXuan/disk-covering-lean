module

public import DiskCovering.N30.Lower.Classification.EightRimAngles
public import DiskCovering.Geometry.Circle.ArcOwnerRadius
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EightRim
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
open DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ}

theorem arc_cap (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (k : Fin D.B) : D.halfArc k ≤ 0.221 := by
  have hr := radius_le D hU
  unfold cap at hr
  by_contra! h
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ 0.221 by linarith [Real.pi_pos])
    (show D.halfArc k ≤ Real.pi/2 by linarith [D.halfArc_lt_pi_div_six k,Real.pi_pos]) h.le
  have hc := Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<0.221)
  linarith only [hr,hm,hc,D.halfArc_sine_le k]

/-- Both endpoints of the actual owner arc lie in its own disk. The resulting
radial excess admits an affine minorant on the full admissible arc interval. -/
theorem owner_price (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (k : Fin D.B) : 1-cap+0.3*D.halfArc k-0.014 ≤ length (D.center (D.boundary.owner k)) := by
  let a := D.halfArc k
  have hrad := DiskCovering.Geometry.Circle.ArcOwnerRadius.owner_length_of_endpoints (D.anchor_rods k).1 (D.anchor_rods k).2
  change Real.cos a-Real.sqrt (D.rho^2-(Real.sin a)^2) ≤
    length (D.center (D.boundary.owner k)) at hrad
  have ha : 0 ≤ a := (D.halfArc_pos k).le
  have hb : a ≤ 0.221 := arc_cap D hU k
  have hs := Real.sin_ge_sub_cube ha
  have hsq := pow_le_pow_left₀ ha hb 2
  have hsin : 0.991*a ≤ Real.sin a := by
    nlinarith only [hs,ha,mul_nonneg ha (sub_nonneg.mpr hsq)]
  have hsin0 : 0≤Real.sin a := by linarith
  have hs2 := pow_le_pow_left₀ (show 0≤0.991*a by linarith) hsin 2
  have hn := pow_le_pow_left₀ hsin0 (D.halfArc_sine_le k) 2
  have hroot := Real.sq_sqrt (sub_nonneg.mpr hn)
  have hcos := Real.one_sub_sq_div_two_le_cos (x:=a)
  have hu2 := pow_le_pow_left₀ D.radius_nonneg (radius_le D hU) 2
  change 1-cap+0.3*a-0.014 ≤ _
  unfold cap at hu2 ⊢
  nlinarith only [hrad,hroot,hs2,ha,hcos,hu2,
    sq_nonneg (0.21804-Real.sqrt (D.rho^2-(Real.sin a)^2)),sq_nonneg (a-0.086)]

theorem impossible (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (hB : D.B ≤ 19) {Q : Finset (Fin D.m)} (P : Data D.center Q) (hk : P.size=8)
    (hw : (∑ i, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1) :
    False := by
  have hu := radius_le D hU
  let w := carrier P
  have hr (i : Fin P.size) : 1-2*cap ≤ length (w i) := by
    linarith only [carrier_radius D P i,hu]
  have hd (i : Fin P.size) : length (vsub (w i) (w (finRotate P.size i))) ≤ 2*cap :=
    (carrier_step D P i).trans (by linarith)
  obtain ⟨he,hsmall⟩ := angles hk w hr hd hw
  have hs : Function.Injective P.support := by
    apply support_injective hk P.support w (fun i => by have h:=hr i; unfold cap at h; linarith) he
    intro i j hij
    apply common_turn D.radius_nonneg hu (boundary_center_far D.covering (P.support_outer i))
      (carrier_rods D P i).2.2
    simpa only [hij] using (carrier_rods D P j).2.2
  let pick := fun i => (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨P.support i,P.support_outer i⟩
  have howner (i : Fin P.size) : D.boundary.owner (pick i) = P.support i :=
    (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
  have hinj : Function.Injective pick := by
    intro i j hh
    exact hs ((howner i).symm.trans ((congrArg D.boundary.owner hh).trans (howner j)))
  have hshare (i : Fin D.B) : (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) i ≤ 0.071 := by
    have ht : 0 ≤ (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) i := ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos D.boundary) i).le
    have hc : Real.pi * (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) i ≤ 0.221 := arc_cap D hU i
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr Real.pi_gt_d2.le) ht]
  have ha := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.selected_arc_lower D.boundary) pick hinj hshare
  change 1-((D.B:ℝ)-(P.size:ℝ))*0.071 ≤ ∑ i, (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) (pick i) at ha
  have hks : (P.size:ℝ)=8 := by exact_mod_cast hk
  rw [hks] at ha
  have hb : (D.B : ℝ) ≤ 19 := by exact_mod_cast hB
  have hl : 0.219 ≤ ∑ i, (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) (pick i) := by
    norm_num at ha
    linarith only [ha,hb]
  have hlarge : 0.68 ≤ ∑ i, D.halfArc (pick i) := by
    change 0.68 ≤ ∑ i, Real.pi*(Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) (pick i)
    rw [← Finset.mul_sum]
    have hprod := mul_le_mul Real.pi_gt_d2.le hl (by norm_num)
      (by positivity : 0 ≤ Real.pi)
    linarith only [hprod]
  have hrow (i : Fin P.size) : 1-2*cap+0.3*D.halfArc (pick i)-0.014 ≤ length (w i) := by
    have hprice := owner_price D hU (pick i)
    rw [howner] at hprice
    have hrod := length_le_radius_of_sqDist_le D.radius_nonneg (carrier_rods D P i).2.2
    have htri := length_vsub_triangle (D.center (P.support i)) (w i) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (D.center (P.support i)) (w i)] at htri
    change length (vsub (w i) (D.center (P.support i))) ≤ D.rho at hrod
    linarith only [hrod,htri,hprice,hu]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hk,nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith only [hsum,hlarge,hsmall]

/-- In both eleven-site critical branches only the nine- and ten-edge words survive. -/
theorem critical (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (hN : D.m = D.B+11) (hB : D.B ≤ 19) (root : InteriorVertex D.center)
    (horigin : VoronoiCell D.center root.val (0,0))
    (hroot : root.val ∉ shellSites D.center) :
    originalBlock root = interiorSites D.center ∧
    ∃ P : Data D.center (originalBlock root),
      (P.size = 9 ∨ P.size = 10) ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock root)).card + P.size = 20 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (originalBlock root)).card + P.size = 30 ∧
      (∑ i : Fin P.size, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i))) = 1 := by
  obtain ⟨hQ,P,h8,h10,hf,he,hw⟩ := tight_rim D hU hN root horigin hroot
  have hne : P.size ≠ 8 := fun hk => impossible D hU hB P hk hw
  exact ⟨hQ,P,by omega,hf,he,hw⟩

end
end DiskCovering.N30.Lower.Classification.EightRim
