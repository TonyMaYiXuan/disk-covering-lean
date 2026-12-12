module

public import DiskCovering.N26.Lower.Residual.StarMultiplicity

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi
open DiskCovering.N26.Lower.Residual.Star.Envelope Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def ownerLabel (i : Fin C.cycle.length) := (C.support i).owner
def shellRadius (i : Fin C.cycle.length) := length (scaledSite D.center (C.cycle.vertex i))
def ownerRadius (o : Fin D.B) := length (scaledSite D.center (D.boundary.owner o))
def deepDist (z : Fin D.m) (i : Fin C.cycle.length) :=
  length (vsub (scaledSite D.center (C.cycle.vertex i)) (scaledSite D.center z))
def nearFlag (z : Fin D.m) (i : Fin C.cycle.length) : Bool :=
  decide (C.cycle.vertex i ∈ neighbors D.center z)

theorem radius_upper (i : Fin D.m) : length (scaledSite D.center i)≤427/100 := by
  rw [scaled_length]
  have h : length (D.center i)≤1 := by
    have hi := D.radial_wall i
    rw [←length_sq] at hi
    by_contra! bad
    nlinarith only [hi,sq_nonneg D.rho,mul_self_lt_mul_self zero_le_one bad]
  apply (div_le_iff₀ workingUpper_pos).2
  exact h.trans (by norm_num [workingUpper])

theorem original_owner_range (o : Fin D.B) : ownerRadius (D:=D) o∈Set.Icc (326/100:ℝ) (427/100) := by
  refine ⟨?_,radius_upper _⟩
  change _ ≤ length (scaledSite D.center _)
  rw [scaled_length]
  apply (le_div_iff₀ workingUpper_pos).2
  have h := boundary_center_far D.covering ((D.boundary.owner_range (D.boundary.owner o)).2 ⟨o,rfl⟩)
  have v : 326/100*workingUpper≤1-workingUpper := by norm_num [workingUpper]
  exact v.trans ((sub_le_sub_left D.rho_lt.le 1).trans h)

theorem original_shell_range (j : Fin C.cycle.length) :
    shellRadius C j∈Set.Icc (126/100:ℝ) (427/100) := by
  refine ⟨?_,radius_upper _⟩
  change _ ≤ length (scaledSite D.center _)
  rw [scaled_length]
  apply (le_div_iff₀ workingUpper_pos).2
  have h := shell_far D.covering (cycle_shell D C j)
  have v : 126/100*workingUpper≤1-3*workingUpper := by norm_num [workingUpper]
  have rho : D.rho ≤ workingUpper := D.rho_lt.le
  exact v.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left rho (by norm_num : (0:ℝ) ≤ 3)) 1).trans h)

def shellSlot (i : Fin C.cycle.length) (second : Bool) : Fin C.cycle.length :=
  if second then finRotate C.cycle.length i else i

theorem three_rods (i : Fin C.cycle.length) (d : Bool) :
    sqDist (site C (shellSlot C i d)) (witness C i) ≤ workingUpper^2 ∧
      sqDist (D.center (D.boundary.owner (ownerLabel C i))) (witness C i) ≤ workingUpper^2 := by
  let cov := Geometry.Radial.RadialNormalization.covers_mono_radius D.covering D.rho_lt.le
  constructor <;> rw [sqDist_swap] <;> apply cell_distance_le cov <;>
    apply (C.support i).outside.witness_mem D.normalizedCover.no_three_collinear <;>
    rw [(C.support i).outside_eq] <;> cases d <;> simp [shellSlot,ownerLabel]

def originalAssociation {z : Fin D.m} (hz : deepSites D.center={z}) (i : Fin C.cycle.length) (d : Bool) :
    Association := by
  let j := shellSlot C i d
  let X := scaledSite D.center z
  let V := scaledSite D.center (C.cycle.vertex j)
  let W := witness C i
  let O := D.center (D.boundary.owner (ownerLabel C i))
  let T := site C j
  have rods := three_rods C i d
  have ur := workingUpper_pos
  have rodW := length_le_radius_of_sqDist_le ur.le rods.2
  have rodS := length_le_radius_of_sqDist_le ur.le rods.1
  have wo : length O-workingUpper≤length W := by
    have ht := length_vsub_triangle O W (0,0)
    rw [length_vsub_zero,length_vsub_zero] at ht
    linarith only [ht,rodW]
  have os : length O-2*workingUpper≤length T := by
    have ht := length_vsub_triangle W T (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap W T] at ht
    linarith only [ht,rodS,wo]
  have zr := deep_radius D le_rfl hz
  have xcap : length X ≤ (E:ℝ) := zr.trans (by norm_num [E,workingUpper])
  refine ⟨ownerRadius (D:=D) (ownerLabel C i),shellRadius C j,length X,deepDist C z j,
    nearFlag C z j,W,T,original_owner_range _,original_shell_range C j,⟨length_nonneg _,xcap⟩,
    ?_,scaled_length _ _,?_,rods.1,?_,?_⟩
  · change |length V-length (vsub V X)|≤length X
    have h₁ := length_vsub_triangle V X (0,0)
    have h₂ := length_vsub_triangle V (0,0) X
    rw [length_vsub_zero,length_vsub_zero] at h₁
    rw [length_vsub_zero,length_zero_vsub] at h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · dsimp only [ownerRadius]
    rw [scaled_length]
    change workingUpper*(length O/workingUpper-1)≤length W
    have eq : workingUpper*(length O/workingUpper-1)=length O-workingUpper := by
      field_simp [ur.ne']
    exact eq ▸ wo
  · dsimp only [ownerRadius,shellRadius]
    rw [scaled_length,scaled_length]
    change length O/workingUpper-2≤length T/workingUpper
    calc
      length O/workingUpper-2 = (length O-2*workingUpper)/workingUpper := by
        rw [sub_div,mul_div_cancel_right₀ _ ur.ne']
      _ ≤ _ := div_le_div_of_nonneg_right os ur.le
  · intro hn
    have hnear : C.cycle.vertex j∈neighbors D.center z := of_decide_eq_true hn
    exact neighbor_distance D le_rfl hnear

theorem endpoint_winding :
    2*Real.pi ≤ ∑ i : Fin C.cycle.length,
      (angle (witness C i) (site C i)+angle (witness C i) (site C (finRotate _ i))) := by
  have W := DiskCovering.N26.Lower.Residual.ShellTurns.winding C
  have compare (x y : Point) : Geometry.Basic.SignedAngle.turn x y*(2*Real.pi)≤angle x y := by
    unfold Geometry.Basic.SignedAngle.turn
    rw [div_mul_cancel₀ _ (by positivity : (2*Real.pi)≠0)]
    rw [←Geometry.Basic.SignedAngle.abs_value]
    exact le_abs_self _
  have each (i : Fin C.cycle.length) :
      (first C i+second C i)*(2*Real.pi) ≤ angle (witness C i) (site C i)+
        angle (witness C i) (site C (finRotate _ i)) := by
    rw [add_mul,angle_symm (witness C i) (site C i)]
    exact add_le_add (compare _ _) (compare _ _)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  rw [←Finset.sum_mul] at sum
  linarith only [sum,mul_le_mul_of_nonneg_right W (by positivity : 0≤2*Real.pi)]

end
end DiskCovering.N26.Lower.Residual.Star
