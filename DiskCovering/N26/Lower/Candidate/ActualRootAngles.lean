module

public import DiskCovering.N26.Lower.Candidate.PhysicalGaps
public import DiskCovering.N26.Lower.Candidate.RootNetwork
public import DiskCovering.N26.Upper.Actual
public import DiskCovering.Exact.Interval.HighPrecisionTrig

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Root (reflectX reflectY antipode radius_nonneg)
open Root (coordinates_spec radius_le_workingUpper radius_pos)
open Geometry.Basic (sqNorm sqNorm_nonneg vadd vsub)
open scoped BigOperators
noncomputable section

/- The strict rational working bound still fits inside the angular cap used in the Hessian. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem workingUpper_le_sin_physicalCap :
    workingUpper ≤ Real.sin (Real.pi*(Response.cap : ℝ)) := by
  have hc : DiskCovering.Exact.Interval.HighPrecisionTrig.checkSinPi Response.cap
      ⟨234700091/1000000000,1⟩ = true := by decide +kernel
  have bound := (DiskCovering.Exact.Interval.HighPrecisionTrig.checkSinPi_sound hc).1
  norm_num [workingUpper] at bound ⊢
  exact bound

def qpoint (i : Fin 4) : Point := DiskCovering.N26.Root.anchors (Upper.base i)
def qangle (i : Fin 4) : ℝ := Real.arcsin (qpoint i).2

private theorem qbounds (i : Fin 4) :
    0 ≤ (qpoint i).1 ∧ 0 ≤ (qpoint i).2 ∧ (qpoint i).2 ≤ 1 := by
  have hw := (Upper.enclose Root.coordinates coordinates_spec.1).2 (26+(Upper.base i).val)
  rw [Upper.vertex_anchor] at hw
  have hg : ∀ j : Fin 4, 0 ≤ (Upper.vertexBounds (26+j.val)).1.lo ∧
      0 ≤ (Upper.vertexBounds (26+j.val)).2.lo ∧ (Upper.vertexBounds (26+j.val)).2.hi ≤ 1 :=
    by decide +kernel
  exact ⟨le_trans (by exact_mod_cast (hg i).1) hw.1.1,
    le_trans (by exact_mod_cast (hg i).2.1) hw.2.1,
    le_trans hw.2.2 (by exact_mod_cast (hg i).2.2)⟩

private theorem qordered {i j : Fin 4} (hij : i<j) : qangle i ≤ qangle j := by
  have hi := (Upper.enclose Root.coordinates coordinates_spec.1).2 (26+(Upper.base i).val)
  have hj := (Upper.enclose Root.coordinates coordinates_spec.1).2 (26+(Upper.base j).val)
  rw [Upper.vertex_anchor] at hi hj
  have hg : ∀ k l : Fin 4, k<l →
      (Upper.vertexBounds (26+k.val)).2.hi ≤ (Upper.vertexBounds (26+l.val)).2.lo :=
    by decide +kernel
  have hreal : ((Upper.vertexBounds (26+i.val)).2.hi : ℝ) ≤
      ((Upper.vertexBounds (26+j.val)).2.lo : ℝ) := by exact_mod_cast hg i j hij
  exact Real.arcsin_le_arcsin (hi.2.2.trans (hreal.trans hj.2.1))

private theorem seed_pose (i : Fin 4) : qpoint i = unitAt (qangle i) := by
  have hb := qbounds i
  have hu := (Upper.boundary_geometry_exact Root.coordinates coordinates_spec.1
    (Root.residual_eq_zero coordinates_spec)).1 (Upper.base i)
  change (qpoint i).1^2+(qpoint i).2^2=1 at hu
  apply Prod.ext
  · change (qpoint i).1=Real.cos (Real.arcsin (qpoint i).2)
    rw [Real.cos_arcsin,show 1-(qpoint i).2^2=(qpoint i).1^2 by linarith,
      Real.sqrt_sq hb.1]
  · exact (Real.sin_arcsin (by linarith [hb.2.1]) hb.2.2).symm

/-- Actual anchor phases in radians, with the cut immediately before anchor zero. -/
def rootAnglesImpl : Anchor → ℝ := (fun k => match k.val with
  | 0 => qangle 0
  | 1 => qangle 1
  | 2 => qangle 2
  | 3 => qangle 3
  | 4 => Real.pi-qangle 3
  | 5 => Real.pi-qangle 2
  | 6 => Real.pi-qangle 1
  | 7 => Real.pi-qangle 0
  | 8 => qangle 0+Real.pi
  | 9 => qangle 1+Real.pi
  | 10 => qangle 2+Real.pi
  | 11 => qangle 3+Real.pi
  | 12 => 2*Real.pi-qangle 3
  | 13 => 2*Real.pi-qangle 2
  | 14 => 2*Real.pi-qangle 1
  | _ => 2*Real.pi-qangle 0)
@[simp] theorem rootAnglesImpl_0 : rootAnglesImpl 0 = qangle 0 := rfl
@[simp] theorem rootAnglesImpl_1 : rootAnglesImpl 1 = qangle 1 := rfl
@[simp] theorem rootAnglesImpl_2 : rootAnglesImpl 2 = qangle 2 := rfl
@[simp] theorem rootAnglesImpl_3 : rootAnglesImpl 3 = qangle 3 := rfl
@[simp] theorem rootAnglesImpl_4 : rootAnglesImpl 4 = Real.pi-qangle 3 := rfl
@[simp] theorem rootAnglesImpl_5 : rootAnglesImpl 5 = Real.pi-qangle 2 := rfl
@[simp] theorem rootAnglesImpl_6 : rootAnglesImpl 6 = Real.pi-qangle 1 := rfl
@[simp] theorem rootAnglesImpl_7 : rootAnglesImpl 7 = Real.pi-qangle 0 := rfl
@[simp] theorem rootAnglesImpl_8 : rootAnglesImpl 8 = qangle 0+Real.pi := rfl
@[simp] theorem rootAnglesImpl_9 : rootAnglesImpl 9 = qangle 1+Real.pi := rfl
@[simp] theorem rootAnglesImpl_10 : rootAnglesImpl 10 = qangle 2+Real.pi := rfl
@[simp] theorem rootAnglesImpl_11 : rootAnglesImpl 11 = qangle 3+Real.pi := rfl
@[simp] theorem rootAnglesImpl_12 : rootAnglesImpl 12 = 2*Real.pi-qangle 3 := rfl
@[simp] theorem rootAnglesImpl_13 : rootAnglesImpl 13 = 2*Real.pi-qangle 2 := rfl
@[simp] theorem rootAnglesImpl_14 : rootAnglesImpl 14 = 2*Real.pi-qangle 1 := rfl
@[simp] theorem rootAnglesImpl_15 : rootAnglesImpl 15 = 2*Real.pi-qangle 0 := rfl
def rootAngles : Anchor → ℝ := rootAnglesImpl

private theorem y_pose (i : Fin 4) : reflectY (qpoint i) = unitAt (Real.pi-qangle i) := by
  rw [seed_pose i]
  simp [reflectY,unitAt,Real.cos_pi_sub,Real.sin_pi_sub]

private theorem opposite_pose (i : Fin 4) : antipode (qpoint i) = unitAt (qangle i+Real.pi) := by
  rw [seed_pose i]
  simp [antipode,unitAt,Real.cos_add_pi,Real.sin_add_pi]

private theorem x_pose (i : Fin 4) : reflectX (qpoint i) = unitAt (2*Real.pi-qangle i) := by
  rw [seed_pose i]
  simp [reflectX,unitAt,Real.cos_two_pi_sub,Real.sin_two_pi_sub]

theorem root_angle_coordinates (i : Anchor) :
    rootNodes Root.coordinates (anchorNode i) = unitAt (rootAngles i) := by
  rw [rootNodes,positions_anchor]
  fin_cases i
  · exact seed_pose 0
  · exact seed_pose 1
  · exact seed_pose 2
  · exact seed_pose 3
  · exact y_pose 3
  · exact y_pose 2
  · exact y_pose 1
  · exact y_pose 0
  · exact opposite_pose 0
  · exact opposite_pose 1
  · exact opposite_pose 2
  · exact opposite_pose 3
  · exact x_pose 3
  · exact x_pose 2
  · exact x_pose 1
  · exact x_pose 0

private def successorAngle (i : Anchor) : ℝ :=
  rootAngles (Upper.next i) + if i=15 then 2*Real.pi else 0

private theorem successor_pose (i : Anchor) :
    DiskCovering.N26.Root.anchors (Upper.next i) = unitAt (successorAngle i) := by
  have h := root_angle_coordinates (Upper.next i)
  rw [rootNodes,positions_anchor] at h
  change DiskCovering.N26.Root.anchors (Upper.next i) = unitAt (rootAngles (Upper.next i)) at h
  rw [h]
  by_cases hh : i=15 <;> simp [successorAngle,hh,unitAt,Real.cos_add_two_pi,Real.sin_add_two_pi]

private theorem forward_gap (i : Anchor) :
    0 ≤ successorAngle i-rootAngles i ∧ successorAngle i-rootAngles i ≤ Real.pi := by
  have ha : 0 ≤ qangle 0 := Real.arcsin_nonneg.mpr (qbounds 0).2.1
  have hb := qordered (by decide : (0:Fin 4)<1)
  have hc := qordered (by decide : (1:Fin 4)<2)
  have hd := qordered (by decide : (2:Fin 4)<3)
  have he : qangle 3 ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  fin_cases i <;> constructor <;> norm_num [successorAngle,Upper.next,Geometry.FiniteComplex.FiniteRadialFan.next,rootAngles] <;>
    linarith [Real.pi_pos]

private theorem chord (a b : ℝ) :
    sqDist (unitAt a) (unitAt b) = 4*(Real.sin ((b-a)/2))^2 := by
  have h := Real.cos_two_mul ((b-a)/2)
  rw [show 2*((b-a)/2)=b-a by ring,Real.cos_sub] at h
  dsimp [sqDist,unitAt]
  nlinarith only [h,Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq b,
    Real.sin_sq_add_cos_sq ((b-a)/2)]

private theorem common_center {p q c : Point} {t : ℝ}
    (hp : sqDist p c = t) (hq : sqDist q c = t) :
    sqDist p q ≤ 4*t := by
  have hn := sqNorm_nonneg (vadd (vsub p c) (vsub q c))
  dsimp [sqNorm,vadd,vsub] at hn
  dsimp [sqDist] at hp hq ⊢
  nlinarith only [hn,hp,hq]

private def gap (i : Anchor) := (successorAngle i-rootAngles i)/(2*Real.pi)

private theorem gap_bounds (i : Anchor) : 0≤gap i ∧ gap i≤(Response.cap : ℝ) := by
  have hp : 0<2*Real.pi := by positivity
  obtain ⟨hf,hu⟩ := forward_gap i
  refine ⟨div_nonneg hf hp.le,?_⟩
  have rods := (Upper.boundary_geometry_exact Root.coordinates coordinates_spec.1
    (Root.residual_eq_zero coordinates_spec)).2
  have hi := common_center (rods i).2 (rods (Upper.next i)).1
  have ha := root_angle_coordinates i
  rw [rootNodes,positions_anchor] at ha
  change DiskCovering.N26.Root.anchors i = unitAt (rootAngles i) at ha
  change sqDist (DiskCovering.N26.Root.anchors i) (DiskCovering.N26.Root.anchors (Upper.next i)) ≤ _ at hi
  rw [ha,successor_pose,chord] at hi
  have ht : radius^2=Root.coordinates 2 := Real.sq_sqrt (Real.sqrt_pos.mp radius_pos).le
  have hs : Real.sin ((successorAngle i-rootAngles i)/2) ≤ radius := by
    nlinarith only [ht,hi,radius_nonneg]
  have hcap : 0≤(Response.cap:ℝ) := by norm_num [Response.cap]
  have angle : (successorAngle i-rootAngles i)/2 ≤ Real.pi*(Response.cap:ℝ) := by
    by_contra! hn
    have hl := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi/2) ≤ Real.pi*(Response.cap:ℝ) by
        linarith [mul_nonneg Real.pi_pos.le hcap,Real.pi_pos])
      (by linarith : (successorAngle i-rootAngles i)/2 ≤ Real.pi/2) hn
    exact (not_lt_of_ge (hs.trans (radius_le_workingUpper.trans workingUpper_le_sin_physicalCap))) hl
  apply (div_le_iff₀ hp).2
  linarith only [angle]

set_option maxHeartbeats 2000000 in
theorem root_physical_gaps : Response.PhysicalGaps rootAngles := by
  refine ⟨rootAngles 0,gap,gap_bounds,?_,?_⟩
  · simp [gap,div_eq_mul_inv,←Finset.sum_mul,successorAngle,Upper.next,Geometry.FiniteComplex.FiniteRadialFan.next,
      rootAngles,Fin.sum_univ_succ]
    field_simp [Real.pi_ne_zero]; ring
  · intro j
    fin_cases j <;>
      norm_num [gap,successorAngle,Upper.next,Geometry.FiniteComplex.FiniteRadialFan.next,rootAngles,Fin.sum_univ_succ] <;>
      field_simp [Real.pi_ne_zero] <;> ring

theorem actual_root_angles : ∃ θ : Anchor → ℝ,
    (∀ j, rootNodes Root.coordinates (anchorNode j) = unitAt (θ j)) ∧ Response.PhysicalGaps θ :=
  ⟨rootAngles,root_angle_coordinates,root_physical_gaps⟩

end
end DiskCovering.N26.Lower.Candidate
