module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiWinding
public import DiskCovering.Energy.SupportCapacity.PolygonRayCover
public import DiskCovering.Energy.SupportCapacity.SupportCircleCapacity
public import DiskCovering.N26.Lower.Exact.Threshold

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.Rod.AngularHolonomy Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Basic.VectorAngle Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped BigOperators Classical
noncomputable section

/-- The winding bound for the actual III/OII interfaces counts each selected physical
ball once, even when edges assigned to it are separated around the cycle. -/
theorem actual_support_ball_budget {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (hthird : D.rho < 1/3)
    {ι : Type*} [Fintype ι] (label : Fin C.cycle.length → ι) (center : ι → Point) (radius : ι → ℝ)
    (hr : ∀ o, 0 ≤ radius o) (hfar : ∀ o, radius o < length (center o))
    (h₀ : ∀ i, sqDist (D.center (C.cycle.vertex i)) (center (label i)) ≤ (radius (label i))^2)
    (h₁ : ∀ i, sqDist (D.center (C.cycle.vertex (finRotate C.cycle.length i)))
      (center (label i)) ≤ (radius (label i))^2) :
    1 ≤ ∑ o, Geometry.CentralPatch.DiskRayCone.width (center o) (radius o) := by
  let P := fun i : Fin C.cycle.length => D.center (C.cycle.vertex i)
  let next := finRotate C.cycle.length
  have hz : length (0,0) < 1-3*D.rho := by
    simpa only [length,sqNorm,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_zero] using
      (show 0 < 1-3*D.rho by linarith)
  have hlen (i : Fin C.cycle.length) : 0 < length (P i) := by
    simpa [P,vsub] using (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_relative_nonzero D) C.cycle hz i
  have hcol (i : Fin C.cycle.length) (hc : cross (P i) (P (next i)) = 0) :
      angle (P i) (P (next i)) = 0 := by
    have hh := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_collinear_angle_zero D) C.cycle hz i (by simpa [P,next,vsub] using hc)
    simpa [P,next,vsub] using hh
  have heq (i : Fin C.cycle.length) :
      signedIncrement (P i) (P (next i)) = signedAngle (P i) (P (next i)) := by
    rw [← signed_value_eq_increment (hlen i) (hlen (next i))]
    rcases lt_trichotomy (cross (P i) (P (next i))) 0 with hn | he | hp
    · simp [Geometry.Basic.SignedAngle.value,signedAngle,hn,not_lt_of_gt hn,not_le_of_gt hn]
    · simp [Geometry.Basic.SignedAngle.value,signedAngle,he,hcol i he]
    · simp [Geometry.Basic.SignedAngle.value,signedAngle,hp,hp.le]
  have hshort (i : Fin C.cycle.length) : signedIncrement (P i) (P (next i)) < Real.pi := by
    rw [heq]
    rcases lt_trichotomy (cross (P i) (P (next i))) 0 with hn | he | hp
    · rw [signedAngle_of_neg hn]
      linarith [(angle_mem_Icc (P i) (P (next i))).1,Real.pi_pos]
    · simp [signedAngle,he,Real.pi_pos]
    · rw [signedAngle_of_pos hp]
      exact (angle_pos_lt_pi_of_cross_pos hp).2
  let ix := fun j : ℕ => (⟨j % C.cycle.length, Nat.mod_lt j C.cycle.length_pos⟩ : Fin C.cycle.length)
  have hstep (j : ℕ) : ix (j+1) = next (ix j) := by
    apply Fin.ext
    simp only [ix,next,finRotate_val,Nat.mod_add_mod]
  have hself (j : Fin C.cycle.length) : ix j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hincr (i : Fin C.cycle.length) :
      signedIncrement (P (ix i.val)) (P (ix (i.val+1))) = signedAngle (P i) (P (next i)) := by
    rw [hstep,hself,heq]
  have hsum : 2 * Real.pi ≤ ∑ j ∈ Finset.range C.cycle.length,
      signedIncrement (P (ix j)) (P (ix (j+1))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hincr,P,next] using C.origin_angular_lower_explicit_of_third hthird
  apply Energy.SupportCapacity.PolygonRayCover.one_le_sum_widths (fun j => P (ix j)) (fun j => label (ix j))
    center radius C.cycle.length C.cycle.length_pos (fun i _ => hlen (ix i)) hsum
    (fun j _ => by rw [hstep]; exact hshort _) hr hfar
    (fun j _ => h₀ (ix j)) (fun j _ => by rw [hstep]; exact h₁ (ix j))

open Energy.SupportCapacity.SupportCapacityGeometry Energy.SupportCapacity Geometry.UnitDiskVoronoi

def usedOwners {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) : Finset (Fin D.B) :=
  Finset.univ.image (fun i => (C.support i).owner)

def soleSupport {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (o : Fin D.B) : Prop :=
  ∀ i j, (C.support i).owner = o → (C.support j).owner = o → i = j

/-- The selected original owner is charged once at the original face-witness radius for
a single use, or once at twice the threshold around its own center for a repeated use. -/
theorem actual_grouped_support_capacity {n : ℕ} (D : RadialStrictVoronoiCover n workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) :
    1 ≤ ∑ o : ↥(usedOwners C), if soleSupport C o.val
      then Energy.SupportCapacity.F workingUpper ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) o.val)
      else Energy.SupportCapacity.G workingUpper ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) o.val) := by
  let L := Fin C.cycle.length
  let O := ↥(usedOwners C)
  let a := fun o : O => (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) o.val
  let T := fun o : O => radialT workingUpper (a o)
  let p := fun i : L => D.center (C.cycle.vertex i)
  let next := finRotate C.cycle.length
  let label := fun i : L => (⟨(C.support i).owner, Finset.mem_image.mpr
    ⟨i,Finset.mem_univ i,rfl⟩⟩ : O)
  have hex (o : O) : ∃ i, (C.support i).owner = o.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp o.property
    exact ⟨i,hi⟩
  let rep := fun o : O => (hex o).choose
  have hrep (o : O) : (C.support (rep o)).owner = o.val := (hex o).choose_spec
  let W := fun o : O => (C.support (rep o)).outside.witness
  let B := fun o : O => D.center (D.boundary.owner o.val)
  let center := fun o : O => if soleSupport C o.val then W o else B o
  let radius := fun o : O => if soleSupport C o.val then workingUpper else 2*workingUpper
  have hU := workingUpper_pos
  have h17 : 17*workingUpper^2 ≤ 1 := by norm_num [workingUpper]
  have cov := Geometry.Radial.RadialNormalization.covers_mono_radius D.covering D.rho_lt.le
  have hT (o : O) : 3 < T o :=
    (radial_bounds hU h17 ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half cov o.val)).2.2.2.2
  have hW (o : O) : workingUpper*(T o-1) ≤ length (W o) := by
    have hm : D.boundary.owner o.val ∈ (C.support (rep o)).outside.val := by
      rw [(C.support (rep o)).outside_eq,hrep o]
      simp
    exact boundary_face_witness_radial D.boundary cov hU D.normalizedCover.no_three_collinear
      o.val (C.support (rep o)).outside hm
  have hB (o : O) : workingUpper*T o ≤ length (B o) := by
    obtain ⟨hp,hm⟩ := boundary_arc_endpoint_bounds D.boundary cov o.val
    have hh := arc_center_norm (boundaryPoint_sqNorm _) hp hm
    have hprod : workingUpper*T o = outerRadius workingUpper (a o) := by
      dsimp [T,radialT]
      field_simp [hU.ne']
    rw [hprod]
    exact hh
  have hfar (o : O) : radius o < length (center o) := by
    dsimp only [center,radius]
    split_ifs
    · exact lt_of_lt_of_le (by nlinarith only [mul_pos hU (sub_pos.mpr (hT o)),hU]) (hW o)
    · exact lt_of_lt_of_le (by nlinarith only [mul_pos hU (sub_pos.mpr (hT o)),hU]) (hB o)
  have hpoint (i : L) (v : Fin D.m) (hv : v ∈ (C.support i).outside.val) :
      sqDist (D.center v) (center (label i)) ≤ (radius (label i))^2 := by
    have hw := cell_distance_le cov ((C.support i).outside.witness_mem
      D.normalizedCover.no_three_collinear v hv)
    dsimp only [center,radius]
    split_ifs with hs
    · have hh : rep (label i) = i := hs _ _ (hrep _) rfl
      change sqDist (D.center v) ((C.support (rep (label i))).outside.witness) ≤ _
      rw [hh]
      simpa only [sqDist_swap (D.center v)] using hw
    · have ho : D.boundary.owner (C.support i).owner ∈ (C.support i).outside.val := by
        rw [(C.support i).outside_eq]
        simp
      have how := cell_distance_le cov ((C.support i).outside.witness_mem
        D.normalizedCover.no_three_collinear _ ho)
      have he := edgeLength_le_of_common_disk hU.le hw how
      have hsq := mul_self_le_mul_self (length_nonneg _) he
      change sqDist (D.center v) (D.center (D.boundary.owner (C.support i).owner)) ≤ _
      have heq : (edgeLength (D.center v) (D.center (D.boundary.owner (C.support i).owner)))^2 =
          sqDist (D.center v) (D.center (D.boundary.owner (C.support i).owner)) := length_sq _
      rw [← heq]
      simpa only [pow_two, edgeLength] using hsq
  have hb := actual_support_ball_budget D C
    (D.rho_lt.trans (by norm_num [workingUpper])) label center radius
    (by intro o; dsimp only [radius]; split_ifs <;> positivity) hfar
    (fun i => hpoint i _ (by rw [(C.support i).outside_eq]; simp))
    (fun i => hpoint i _ (by rw [(C.support i).outside_eq]; simp))
  apply hb.trans
  apply Finset.sum_le_sum
  intro o _
  dsimp only [center,radius]
  split_ifs
  · have hpos : 0 < workingUpper*(T o-1) := mul_pos hU (by linarith [hT o])
    have hh := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance hU.le hpos (hW o)
    change Geometry.CentralPatch.DiskRayCone.aperture workingUpper (length (W o)) ≤ _
    apply hh.trans
    have he : workingUpper/(workingUpper*(T o-1)) = 1/(T o-1) := by
      field_simp [hU.ne', show T o-1 ≠ 0 by linarith [hT o]]
    rw [Geometry.CentralPatch.DiskRayCone.aperture, he]
    norm_num [F, basicCapacity, profile, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, T, a]
  · have hpos : 0 < workingUpper*T o := mul_pos hU (by linarith [hT o])
    have hh := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance (by linarith : 0 ≤ 2*workingUpper) hpos (hB o)
    change Geometry.CentralPatch.DiskRayCone.aperture (2*workingUpper) (length (B o)) ≤ _
    apply hh.trans
    have he : (2*workingUpper)/(workingUpper*T o) = 2/(T o) := by
      field_simp [hU.ne', show T o ≠ 0 by linarith [hT o]]
    rw [Geometry.CentralPatch.DiskRayCone.aperture, he]
    norm_num [G, basicCapacity, profile, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, T, a]

end
end DiskCovering.N26.Lower.Minimality
