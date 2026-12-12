module

public import DiskCovering.N22.Lower.Classification.SelectedSupport

@[expose] public section

/-!
The polar order in the two one-interior-site branches is derived from the
actual supported edges.  First, both endpoints of every edge lie in its
actual outside witness disk, whose center is farther than `sqrt 2 * U` from
the origin.  Their dot product is therefore positive.  For a cycle with at
most eight edges the signed angular sum is less than four pi.  Together
with the already proved positive integral holonomy this forces one turn.

The final phase coordinates retain the original vertex labels.  Their
strict increase in D1 and D3 follows from the positive-edge subfamily
census, without a polygonal Jordan assumption.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm sqNorm_nonneg vadd vsub)

open Geometry.Rod.AngularHolonomy

open Geometry.Basic.VectorAngle Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.FiniteComplex.FiniteSectorPacking Geometry.Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

/-- A disk seen under an angle strictly smaller than a right angle has
positive dot product between any two of its points.  The proof is purely
algebraic and includes arbitrary unequal endpoint distances. -/
theorem disk_two_point_dot_pos {x y w : Point} {R : ℝ}
    (hw : 2*R^2 < sqNorm w)
    (hx : sqDist x w ≤ R^2) (hy : sqDist y w ≤ R^2) :
    0 < dot x y := by
  by_contra! hxy
  let S := sqNorm x+sqNorm y
  let A := sqNorm w-R^2
  let p := vadd x y
  have hS : 0 ≤ S := add_nonneg (sqNorm_nonneg _) (sqNorm_nonneg _)
  have hA : R^2 < A := by dsimp [A]; linarith
  have hAp : 0 < A := lt_of_le_of_lt (sq_nonneg R) hA
  have hpNorm : sqNorm p = S+2*dot x y := by
    dsimp [p, S, sqNorm, vadd, dot]
    ring
  have hrods : sqDist x w+sqDist y w = S+2*sqNorm w-2*dot w p := by
    dsimp [S, p, sqDist, sqNorm, dot, vadd]
    ring
  have hlow : S+2*A ≤ 2*dot w p := by dsimp [A]; linarith
  have hdot : 0 < dot w p := by linarith
  have hgram := Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq w p
  have hbound : (dot w p)^2 ≤ sqNorm w*S := by
    have hmult := mul_le_mul_of_nonneg_left
      (show sqNorm p ≤ S by rw [hpNorm]; linarith) (sqNorm_nonneg w)
    nlinarith [sq_nonneg (cross w p)]
  have hsq : (S+2*A)^2 ≤ 4*sqNorm w*S := by
    have hprod := mul_nonneg (sub_nonneg.mpr hlow)
      (show 0 ≤ 2*dot w p+(S+2*A) by positivity)
    nlinarith
  have hA2 : R^4 < A^2 := by
    have hprod := mul_pos (sub_pos.mpr hA)
      (show 0 < A+R^2 by positivity)
    nlinarith
  have hident : (S+2*A)^2-4*sqNorm w*S =
      (S-2*R^2)^2+4*(A^2-R^4) := by
    dsimp [A]
    ring
  nlinarith [sq_nonneg (S-2*R^2)]

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem outside_witness_norm_gt_two_U_sq (i : Fin C.cycle.length) :
    2*DiskCovering.N22.Lower.Residual.U^2 < sqNorm (C.outsideWitness i) := by
  have hu : 0 < DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hT := D.ownerDistance_ge_five_halves (C.support i).owner
  have hlen := C.outside_witness_length_lower i
  have hrad : (3/2 : ℝ)*DiskCovering.N22.Lower.Residual.U ≤ length (C.outsideWitness i) := by
    nlinarith
  have hs := length_sq (C.outsideWitness i)
  have hprod := mul_nonneg (sub_nonneg.mpr hrad)
    (add_nonneg (length_nonneg (C.outsideWitness i)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) hu.le))
  nlinarith [sq_pos_of_pos hu]

theorem edge_dot_positive (i : Fin C.cycle.length) :
    0 < dot (C.edgeStart i) (C.edgeEnd i) :=
  disk_two_point_dot_pos (C.outside_witness_norm_gt_two_U_sq i)
    (C.outside_witness_rods i).1 (C.outside_witness_rods i).2.1

theorem edge_endpoint_lengths_positive (i : Fin C.cycle.length) :
    0 < length (C.edgeStart i) ∧ 0 < length (C.edgeEnd i) := by
  have hz : length (0,0) < 1-3*D.rho := by
    have hzero : length (0,0)=0 := by simp [length, sqNorm]
    rw [hzero]
    linarith [D.rho_third]
  constructor
  · simpa [edgeStart, vsub] using (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_relative_nonzero D) C.cycle hz i
  · simpa [edgeEnd, vsub] using
      (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_relative_nonzero D) C.cycle hz (finRotate C.cycle.length i)

theorem edge_angle_lt_pi_div_two (i : Fin C.cycle.length) :
    angle (C.edgeStart i) (C.edgeEnd i) < Real.pi/2 := by
  unfold angle
  exact Real.arccos_lt_pi_div_two.mpr
    (div_pos (C.edge_dot_positive i)
      (mul_pos (C.edge_endpoint_lengths_positive i).1
        (C.edge_endpoint_lengths_positive i).2))

theorem edge_signed_angle_lt_pi_div_two (i : Fin C.cycle.length) :
    signedAngle (C.edgeStart i) (C.edgeEnd i) < Real.pi/2 :=
  (signedAngle_bounds _ _).2.trans_lt (C.edge_angle_lt_pi_div_two i)

/-- The selected actual cycle with at most eight edges has winding exactly
one.  No assumption on the signs of its individual increments is needed. -/
theorem origin_full_turn_of_length_le_eight (hk : C.cycle.length ≤ 8) :
    (∑ i : Fin C.cycle.length,
      signedAngle (C.edgeStart i) (C.edgeEnd i)) = 2*Real.pi := by
  have hz : length (0,0) < 1-3*D.rho := by
    have hzero : length (0,0)=0 := by simp [length, sqNorm]
    rw [hzero]
    linarith [D.rho_third]
  obtain ⟨z,hzsum⟩ := Geometry.Rod.AngularHolonomy.angular_sum_integer
    (fun i => vsub (D.center (C.cycle.vertex i)) (0,0))
    ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_relative_nonzero D) C.cycle hz) ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_collinear_angle_zero D) C.cycle hz)
  have hsum : (∑ i : Fin C.cycle.length,
      signedAngle (C.edgeStart i) (C.edgeEnd i))=(z : ℝ)*(2*Real.pi) := by
    simpa [vsub, edgeStart, edgeEnd] using hzsum
  have hupper : (∑ i : Fin C.cycle.length,
      signedAngle (C.edgeStart i) (C.edgeEnd i)) <
      (C.cycle.length : ℝ)*(Real.pi/2) := by
    calc
      _ < ∑ _i : Fin C.cycle.length, Real.pi/2 := by
        apply Finset.sum_lt_sum
        · intro i _
          exact (C.edge_signed_angle_lt_pi_div_two i).le
        · exact ⟨⟨0,C.cycle.length_pos⟩,Finset.mem_univ _,
            C.edge_signed_angle_lt_pi_div_two _⟩
      _ = _ := by simp
  have hkR : (C.cycle.length : ℝ) ≤ 8 := by exact_mod_cast hk
  have hfour : (∑ i : Fin C.cycle.length,
      signedAngle (C.edgeStart i) (C.edgeEnd i)) < 4*Real.pi := by
    nlinarith [Real.pi_pos]
  have hlower : 2*Real.pi ≤ ∑ i : Fin C.cycle.length,
      signedAngle (C.edgeStart i) (C.edgeEnd i) := C.origin_angular_lower_explicit
  have hzlo : (1 : ℝ) ≤ z := by nlinarith [Real.pi_pos]
  have hzhi : (z : ℝ) < 2 := by nlinarith [Real.pi_pos]
  have hzlo' : (1 : ℤ) ≤ z := by exact_mod_cast hzlo
  have hzhi' : z < (2 : ℤ) := by exact_mod_cast hzhi
  have hzone : z=1 := by omega
  simpa [hzone] using hsum

def phaseIndex (j : ℕ) : Fin C.cycle.length :=
  ⟨j%C.cycle.length, Nat.mod_lt _ C.cycle.length_pos⟩

theorem phaseIndex_value (i : Fin C.cycle.length) : C.phaseIndex i.val=i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem phaseIndex_next (j : ℕ) :
    C.phaseIndex (j+1)=finRotate C.cycle.length (C.phaseIndex j) := by
  apply Fin.ext
  rw [finRotate_val]
  change (j+1)%C.cycle.length = (j%C.cycle.length+1)%C.cycle.length
  rw [Nat.mod_add_mod]

def phaseBase : ℝ := Classical.choose
  (exists_phase (C.edge_endpoint_lengths_positive (C.phaseIndex 0)).1)

theorem phaseBase_represents :
    C.edgeStart (C.phaseIndex 0)=
      polarPoint (length (C.edgeStart (C.phaseIndex 0))) C.phaseBase :=
  (Classical.choose_spec
    (exists_phase (C.edge_endpoint_lengths_positive (C.phaseIndex 0)).1)).2

def liftedPhase (j : ℕ) : ℝ := C.phaseBase+
  ∑ k∈Finset.range j, signedAngle (C.edgeStart (C.phaseIndex k))
    (C.edgeEnd (C.phaseIndex k))

theorem liftedPhase_zero : C.liftedPhase 0=C.phaseBase := by simp [liftedPhase]

theorem liftedPhase_step (j : ℕ) :
    C.liftedPhase (j+1)=C.liftedPhase j+
      signedAngle (C.edgeStart (C.phaseIndex j)) (C.edgeEnd (C.phaseIndex j)) := by
  simp [liftedPhase, Finset.sum_range_succ, add_assoc]

theorem liftedPhase_represents (j : ℕ) :
    C.edgeStart (C.phaseIndex j)=
      polarPoint (length (C.edgeStart (C.phaseIndex j))) (C.liftedPhase j) := by
  induction j with
  | zero => simpa only [C.liftedPhase_zero] using C.phaseBase_represents
  | succ j ih =>
      rw [C.liftedPhase_step, C.phaseIndex_next]
      change C.edgeEnd (C.phaseIndex j)=_
      apply second_endpoint_signed_phase (C.edge_endpoint_lengths_positive _).1 _ ih
      intro hzero
      have hz : length (0,0) < 1-3*D.rho := by
        have hzero : length (0,0)=0 := by simp [length, sqNorm]
        rw [hzero]
        linarith [D.rho_third]
      simpa [edgeStart, edgeEnd, vsub] using
        (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_collinear_angle_zero D) C.cycle hz (C.phaseIndex j)
          (by simpa [edgeStart, edgeEnd, vsub] using hzero)

theorem liftedPhase_full_turn (hk : C.cycle.length ≤ 8) :
    C.liftedPhase C.cycle.length=C.phaseBase+2*Real.pi := by
  unfold liftedPhase
  congr 1
  rw [← C.origin_full_turn_of_length_le_eight hk]
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => signedAngle (C.edgeStart (C.phaseIndex k))
      (C.edgeEnd (C.phaseIndex k))) C.cycle.length]
  apply Finset.sum_congr rfl
  intro i _
  rw [C.phaseIndex_value]

theorem liftedPhase_strictMono
    (hpositive : ∀ i, 0 < cross (C.edgeStart i) (C.edgeEnd i)) :
    StrictMono C.liftedPhase := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [C.liftedPhase_step, signedAngle_of_pos (hpositive _)]
  linarith [(angle_pos_lt_pi_of_cross_pos (hpositive (C.phaseIndex j))).1]

/-- Actual vertex coordinates in the polar order used by D1. -/
theorem thirteen_eight_polar_order (hB : D.B=13) (hk : C.cycle.length=8) :
    StrictMono C.liftedPhase ∧
      C.liftedPhase C.cycle.length=C.phaseBase+2*Real.pi ∧
      ∀ i : Fin C.cycle.length,
        C.edgeStart i=polarPoint (length (C.edgeStart i)) (C.liftedPhase i.val) := by
  refine ⟨C.liftedPhase_strictMono (C.all_positive_of_thirteen_eight hB hk),
    C.liftedPhase_full_turn (by omega), ?_⟩
  intro i
  simpa only [C.phaseIndex_value] using C.liftedPhase_represents i.val

/-- Actual vertex coordinates in the polar order used by D3. -/
theorem fourteen_seven_polar_order (hB : D.B=14) (hk : C.cycle.length=7) :
    StrictMono C.liftedPhase ∧
      C.liftedPhase C.cycle.length=C.phaseBase+2*Real.pi ∧
      ∀ i : Fin C.cycle.length,
        C.edgeStart i=polarPoint (length (C.edgeStart i)) (C.liftedPhase i.val) := by
  refine ⟨C.liftedPhase_strictMono (C.all_positive_of_fourteen_seven hB hk),
    C.liftedPhase_full_turn (by omega), ?_⟩
  intro i
  simpa only [C.phaseIndex_value] using C.liftedPhase_represents i.val

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
