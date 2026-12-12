module

public import DiskCovering.N23.Lower.Candidate.RootStress
public import DiskCovering.N23.Lower.Candidate.AngleSimplex
public import DiskCovering.N23.Upper.Incidence
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N23.Lower.Candidate.RootStress
meta import DiskCovering.N23.Upper.Incidence
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! A genuine ordered lift of the same fifteen boundary anchors.  The seven
upper anchors have positive y and strictly decreasing x.  Reflection gives
the lower half, including both closing gaps.  One common rotation puts the
first anchor at angle zero; it acts on all sixty-one physical points. -/

namespace DiskCovering.N23.Lower.Candidate.RootAngles
open Root (U boundary candidateAngleCap radius_lt_U radius_pos realization upperRadiusQ)
open Geometry.Basic (Rotation cross dot sqDist_eq sqNorm)
open Energy.Graph (divergence scalarDivergence weightedForce)
open Geometry.Circle (mirror)
open scoped BigOperators
open DiskCovering.N23.Lower.Candidate.Network DiskCovering.N23.Lower.Candidate.GeometryBounds Geometry.Wheel.PolarChordDistance
noncomputable section

def upperIndex (i : Fin 7) : Fin 15 := ⟨i.val,by omega⟩
def upperPoint (i : Fin 7) : Point := (Upper.rawAt Root.exactRoot).w i
def upperAngle (i : Fin 7) : ℝ := Real.arccos (upperPoint i).1

theorem upperPoint_binding (i : Fin 7) : upperPoint i = boundary (upperIndex i) := by
  rw [boundary,← Upper.raw_boundary_binding]
  fin_cases i <;> rfl

def orderCheck : Bool := decide (
  (∀ i : Fin 7, 0 < (boundaryBox (upperIndex i)).2.lo) ∧
  (∀ i : Fin 6, (boundaryBox ⟨i.val+1,by omega⟩).1.hi <
    (boundaryBox ⟨i.val,by omega⟩).1.lo) ∧ (boundaryBox 6).1.hi < 0)

theorem order_checked : orderCheck = true := by native_decide

theorem upper_y_pos (i : Fin 7) : 0 < (upperPoint i).2 := by
  have hp : (0 : ℝ) < (boundaryBox (upperIndex i)).2.lo := by
    exact_mod_cast (of_decide_eq_true order_checked).1 i
  rw [upperPoint_binding]
  exact hp.trans_le (boundaryBox_contains Root.exactRoot Root.exactRoot_isRoot.1 (upperIndex i)).2.1

theorem upper_x_step (i : Fin 6) :
    (upperPoint ⟨i.val+1,by omega⟩).1 < (upperPoint ⟨i.val,by omega⟩).1 := by
  have hq : (boundaryBox ⟨i.val+1,by omega⟩).1.hi < (boundaryBox ⟨i.val,by omega⟩).1.lo :=
    (of_decide_eq_true order_checked).2.1 i
  have h : ((boundaryBox ⟨i.val+1,by omega⟩).1.hi : ℝ) <
      (boundaryBox ⟨i.val,by omega⟩).1.lo := by exact_mod_cast hq
  rw [upperPoint_binding,upperPoint_binding]
  exact lt_of_le_of_lt
    (boundaryBox_contains Root.exactRoot Root.exactRoot_isRoot.1 _).1.2
    (h.trans_le (boundaryBox_contains Root.exactRoot Root.exactRoot_isRoot.1 _).1.1)

theorem last_x_neg : (upperPoint 6).1 < 0 := by
  have hu : ((boundaryBox 6).1.hi : ℝ) < 0 := by
    exact_mod_cast (of_decide_eq_true order_checked).2.2
  rw [upperPoint_binding]
  exact (boundaryBox_contains Root.exactRoot Root.exactRoot_isRoot.1 _).1.2.trans_lt hu

theorem upper_unit (i : Fin 7) : sqNorm (upperPoint i) = 1 :=
  (Upper.raw_boundary_and_primitives Root.exactRoot Root.exactRoot_isRoot.1).1 i

private theorem semicircle_angle (p : Point) (hp : sqNorm p = 1) (hy : 0 < p.2) :
    0 < Real.arccos p.1 ∧ Real.arccos p.1 < Real.pi ∧
      polarPoint 1 (Real.arccos p.1) = p := by
  have hs : p.1^2+p.2^2=1 := hp
  have hxx : -1 ≤ p.1 ∧ p.1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg p.2,sq_nonneg (p.1+1),sq_nonneg (p.1-1)]
  have hc : Real.cos (Real.arccos p.1) = p.1 := Real.cos_arccos hxx.1 hxx.2
  have hsin : Real.sin (Real.arccos p.1) = p.2 := by
    rw [Real.sin_arccos,show 1-p.1^2=p.2^2 by nlinarith,
      Real.sqrt_sq_eq_abs,abs_of_pos hy]
  have h0 := Real.arccos_nonneg p.1
  have hπ := Real.arccos_le_pi p.1
  have hlo : 0 < Real.arccos p.1 := by
    by_contra! hn
    have he := le_antisymm hn h0
    rw [he,Real.sin_zero] at hsin
    linarith only [hsin,hy]
  have hhi : Real.arccos p.1 < Real.pi := by
    by_contra! hn
    have he := le_antisymm hπ hn
    rw [he,Real.sin_pi] at hsin
    linarith only [hsin,hy]
  exact ⟨hlo,hhi,Prod.ext (by simpa [polarPoint] using hc)
    (by simpa [polarPoint] using hsin)⟩

theorem upper_spec (i : Fin 7) :
    0 < upperAngle i ∧ upperAngle i < Real.pi ∧ polarPoint 1 (upperAngle i) = upperPoint i :=
  semicircle_angle _ (upper_unit i) (upper_y_pos i)

theorem upper_cos (i : Fin 7) : Real.cos (upperAngle i) = (upperPoint i).1 := by
  simpa [polarPoint] using congrArg Prod.fst (upper_spec i).2.2

theorem upper_sin (i : Fin 7) : Real.sin (upperAngle i) = (upperPoint i).2 := by
  simpa [polarPoint] using congrArg Prod.snd (upper_spec i).2.2

theorem upper_angle_step (i : Fin 6) :
    upperAngle ⟨i.val,by omega⟩ < upperAngle ⟨i.val+1,by omega⟩ := by
  have h0 := upper_spec (⟨i.val,by omega⟩ : Fin 7)
  have h1 := upper_spec (⟨i.val+1,by omega⟩ : Fin 7)
  have hx := upper_x_step i
  by_contra! hn
  rcases lt_or_eq_of_le hn with hlt | heq
  · have hc := Real.cos_lt_cos_of_nonneg_of_le_pi h1.1.le h0.2.1.le hlt
    rw [upper_cos,upper_cos] at hc
    linarith only [hc,hx]
  · have he := congrArg Real.cos heq
    rw [upper_cos,upper_cos] at he
    linarith only [he,hx]

theorem last_angle_gt_half_pi : Real.pi/2 < upperAngle 6 := by
  by_contra! hn
  have hc := Real.cos_nonneg_of_mem_Icc
    (show upperAngle 6 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [(upper_spec 6).1,Real.pi_pos],hn⟩)
  rw [upper_cos] at hc
  linarith only [hc,last_x_neg]

def rawAngle : ℕ → ℝ
  | 0 => upperAngle 0 | 1 => upperAngle 1 | 2 => upperAngle 2
  | 3 => upperAngle 3 | 4 => upperAngle 4 | 5 => upperAngle 5 | 6 => upperAngle 6
  | 7 => 2*Real.pi-upperAngle 6 | 8 => 2*Real.pi-upperAngle 5
  | 9 => 2*Real.pi-upperAngle 4 | 10 => 2*Real.pi-upperAngle 3
  | 11 => 2*Real.pi-upperAngle 2 | 12 => 2*Real.pi-upperAngle 1
  | 13 => 2*Real.pi-upperAngle 0 | 14 => 2*Real.pi | _ => 2*Real.pi+upperAngle 0

def theta (i : Anchor) : ℝ := rawAngle i.val-upperAngle 0
def radianGap (i : Anchor) : ℝ := rawAngle (i.val+1)-rawAngle i.val
def gap (i : Anchor) : ℝ := radianGap i/(2*Real.pi)

theorem radianGap_pos (i : Anchor) : 0 < radianGap i := by
  have hs₀ : upperAngle 0 < upperAngle 1 := upper_angle_step 0
  have hs₁ : upperAngle 1 < upperAngle 2 := upper_angle_step 1
  have hs₂ : upperAngle 2 < upperAngle 3 := upper_angle_step 2
  have hs₃ : upperAngle 3 < upperAngle 4 := upper_angle_step 3
  have hs₄ : upperAngle 4 < upperAngle 5 := upper_angle_step 4
  have hs₅ : upperAngle 5 < upperAngle 6 := upper_angle_step 5
  have h0 := (upper_spec 0).1
  have h6 := (upper_spec 6).2.1
  fin_cases i <;> norm_num [radianGap,rawAngle] <;>
    linarith only [hs₀,hs₁,hs₂,hs₃,hs₄,hs₅,h0,h6,Real.pi_pos]

theorem radianGap_lt_pi (i : Anchor) : radianGap i < Real.pi := by
  have hs := upper_spec
  have hl := last_angle_gt_half_pi
  fin_cases i <;> norm_num [radianGap,rawAngle] <;>
    linarith [(hs 0).1,(hs 0).2.1,(hs 1).1,(hs 1).2.1,
      (hs 2).1,(hs 2).2.1,(hs 3).1,(hs 3).2.1,
      (hs 4).1,(hs 4).2.1,(hs 5).1,(hs 5).2.1,(hs 6).1,(hs 6).2.1]

theorem radianGap_sum : (∑ i : Anchor, radianGap i) = 2*Real.pi := by
  simp [radianGap,rawAngle,Fin.sum_univ_succ]
  ring

theorem raw_represents (i : Anchor) : polarPoint 1 (rawAngle i.val) = boundary i := by
  rw [boundary,← Upper.raw_boundary_binding]
  fin_cases i <;>
    simp [rawAngle,Upper.RawChart.boundary,polarPoint,Real.cos_sub,Real.sin_sub,
      Real.cos_two_pi,Real.sin_two_pi,upper_cos,upper_sin,upperPoint,mirror]

theorem raw_next_represents (i : Anchor) :
    polarPoint 1 (rawAngle (i.val+1)) = boundary (Upper.nextIndex i) := by
  by_cases hi : i.val < 14
  · have hj : i.val+1 < 15 := by omega
    simpa only [Upper.nextIndex,Nat.mod_eq_of_lt hj] using raw_represents (⟨i.val+1,hj⟩ : Anchor)
  · have he : i.val = 14 := by omega
    rw [he]
    simpa [Upper.nextIndex,he,rawAngle,polarPoint,Real.cos_add,Real.sin_add] using raw_represents 0

theorem cap_cos_checked : Exact.Interval.RationalTrig.checkCosTurn candidateAngleCap 0 (7/8) = true := by
  native_decide

theorem cap_margin : 2*radius^2+Real.cos (2*Real.pi*(candidateAngleCap : ℝ)) < 1 := by
  have hc := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ cap_cos_checked).2
  have hm : 2*U^2+(7/8 : ℝ) < 1 := by norm_num [U,upperRadiusQ]
  have hs : radius^2 < U^2 := by
    nlinarith [radius_pos,radius_lt_U]
  have hc' : Real.cos (2*Real.pi*(candidateAngleCap : ℝ)) ≤ (7/8 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hc
  linarith only [hc',hm,hs]

theorem radianGap_le_cap (i : Anchor) :
    radianGap i ≤ 2*Real.pi*(candidateAngleCap : ℝ) := by
  have hd := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (Upper.boundary_next_owner_contact i).le
    (Upper.boundary_owner_contact (Upper.nextIndex i)).le
  have he : sqDist (boundary i) (boundary (Upper.nextIndex i)) =
      2-2*Real.cos (radianGap i) := by
    rw [← raw_represents i,← raw_next_represents i,sqDist_eq,
      sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint]
    dsimp [radianGap]
    ring
  rw [he] at hd
  by_contra! hn
  have hcap : 0 ≤ 2*Real.pi*(candidateAngleCap : ℝ) := by
    have hp : (0 : ℝ) ≤ (candidateAngleCap : ℝ) := by norm_num [candidateAngleCap]
    positivity
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hcap (radianGap_lt_pi i).le hn
  nlinarith only [hc,hd,cap_margin]

theorem gap_nonneg (i : Anchor) : 0 ≤ gap i :=
  div_nonneg (radianGap_pos i).le (by positivity)

theorem gap_le_cap (i : Anchor) : gap i ≤ (candidateAngleCap : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*Real.pi)).mpr
  simpa only [mul_comm (candidateAngleCap : ℝ)] using radianGap_le_cap i

theorem gap_sum : (∑ i : Anchor, gap i) = 1 := by
  unfold gap
  rw [← Finset.sum_div,radianGap_sum,div_self (by positivity : 2*Real.pi ≠ 0)]

def rootSimplex : Anchor → ℝ := DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps gap

theorem rootSimplex_mem : DiskCovering.N23.Lower.Candidate.AngleSimplex.Simplex rootSimplex :=
  DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps_mem gap gap_le_cap gap_sum

theorem theta_prefix (j : Anchor) :
    theta j = 2*Real.pi*(∑ i : Anchor, if i<j then gap i else 0) := by
  have hp : (∑ i : Anchor, if i<j then radianGap i else 0) = theta j := by
    simpa only [Fin.lt_def,Geometry.Radial.BoundaryPhase.gap,radianGap,theta,
      show rawAngle 0 = upperAngle 0 from rfl] using
      Geometry.Radial.BoundaryPhase.prefix_gap 15 rawAngle j.val j.isLt.le
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Anchor, if i<j then radianGap i else 0 := hp.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · dsimp only [gap]
        field_simp [Real.pi_ne_zero]
      · simp

theorem root_angle (i : Anchor) : DiskCovering.N23.Lower.Candidate.AngleSimplex.angle rootSimplex i = theta i := by
  rw [rootSimplex,DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps_angle,theta_prefix]

def rootRotation : Rotation := Geometry.Basic.Rotation.align (boundary 0)
  (by rw [Upper.boundary_unit]; norm_num)

def rootPoint (v : Vertex) : Point := rootRotation.apply (realization v)
def rootReindexed (v : Fin (15+46)) : Point := rootPoint (toOriginal v)

theorem normalized_represents (i : Anchor) :
    rootRotation.apply (boundary i) = (Real.cos (theta i),Real.sin (theta i)) := by
  have h0 := raw_represents 0
  have hi := raw_represents i
  have hc0 := congrArg Prod.fst h0
  have hs0 := congrArg Prod.snd h0
  have hci := congrArg Prod.fst hi
  have hsi := congrArg Prod.snd hi
  simp only [polarPoint,one_mul] at hc0 hs0
  change Real.cos (upperAngle 0) = (boundary 0).1 at hc0
  change Real.sin (upperAngle 0) = (boundary 0).2 at hs0
  simp only [polarPoint,one_mul] at hci hsi
  ext <;> simp only [rootRotation,Geometry.Basic.Rotation.apply,Geometry.Basic.Rotation.align,Upper.boundary_unit,
    Real.sqrt_one,div_one,theta,Real.cos_sub,Real.sin_sub,hc0,hs0,hci,hsi] <;> ring

theorem root_anchor (i : Anchor) :
    rootPoint (rawAnchor i) =
      (Real.cos (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle rootSimplex i),Real.sin (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle rootSimplex i)) := by
  rw [rootPoint,DiskCovering.N23.Lower.Candidate.RootStress.point_anchor,root_angle]
  exact normalized_represents i

theorem root_reindexed_anchor (i : Anchor) :
    rootReindexed (Fin.castAdd 46 i) =
      (Real.cos (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle rootSimplex i),Real.sin (DiskCovering.N23.Lower.Candidate.AngleSimplex.angle rootSimplex i)) := by
  rw [rootReindexed,original_anchor]
  exact root_anchor i

theorem root_contact (e : Rod) :
    sqDist (rootPoint (rawEdge e).1) (rootPoint (rawEdge e).2) = radius^2 := by
  simpa only [rootPoint,Geometry.Basic.Rotation.sqDist_apply] using DiskCovering.N23.Lower.Candidate.RootStress.root_contact e

theorem root_reindexed_contact (e : Rod) :
    sqDist (rootReindexed (edges e).1) (rootReindexed (edges e).2) = radius^2 := by
  simpa only [rootReindexed,edges,to_from] using root_contact e

theorem root_free_balance (v : Vertex) (hv : v.val < 46) :
    divergence (fun e : Rod => (rawEdge e).1) (fun e => (rawEdge e).2)
      (weightedForce rawEdge DiskCovering.N23.Lower.Candidate.RootStress.exactWeight rootPoint) v = (0,0) := by
  change divergence (fun e : Rod => (rawEdge e).1) (fun e => (rawEdge e).2)
    (weightedForce rawEdge DiskCovering.N23.Lower.Candidate.RootStress.exactWeight
      (fun u => rootRotation.apply (realization u))) v = (0,0)
  rw [Energy.Graph.Stationarity.weightedDivergence_rotation,DiskCovering.N23.Lower.Candidate.RootStress.exact_free_balance v hv]
  simp [Geometry.Basic.Rotation.apply]

theorem root_boundary_tangent (i : Anchor) :
    dot (divergence (fun e : Rod => (rawEdge e).1) (fun e => (rawEdge e).2)
      (weightedForce rawEdge DiskCovering.N23.Lower.Candidate.RootStress.exactWeight rootPoint) (rawAnchor i))
      (Energy.Graph.Stationarity.tangent (rootPoint (rawAnchor i))) = 0 := by
  have he (p f : Point) : dot f (Energy.Graph.Stationarity.tangent p) = cross p f := by
    dsimp [dot,cross,Energy.Graph.Stationarity.tangent]; ring
  simp only [he,rootPoint]
  change cross (rootRotation.apply (realization (rawAnchor i)))
    (divergence (fun e : Rod => (rawEdge e).1) (fun e => (rawEdge e).2)
      (weightedForce rawEdge DiskCovering.N23.Lower.Candidate.RootStress.exactWeight
        (fun u => rootRotation.apply (realization u))) (rawAnchor i)) = 0
  rw [Energy.Graph.Stationarity.weightedDivergence_rotation,DiskCovering.N23.Lower.Candidate.RootStress.point_anchor,
    Energy.Graph.Stationarity.rotation_cross,← he]
  exact DiskCovering.N23.Lower.Candidate.RootStress.exact_boundary_tangent i

theorem reindexed_divergence (v : Fin (15+46)) :
    divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges DiskCovering.N23.Lower.Candidate.RootStress.exactWeight rootReindexed) v =
    divergence (fun e : Rod => (rawEdge e).1) (fun e => (rawEdge e).2)
      (weightedForce rawEdge DiskCovering.N23.Lower.Candidate.RootStress.exactWeight rootPoint) (toOriginal v) := by
  have he (u : Vertex) : fromOriginal u = v ↔ u = toOriginal v := by
    constructor
    · intro h
      simpa only [to_from] using congrArg toOriginal h
    · intro h
      rw [h,from_to]
  simp only [divergence,scalarDivergence,edges,weightedForce,rootReindexed,
    to_from,he]

theorem root_reindexed_free_balance (v : Free) :
    divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges DiskCovering.N23.Lower.Candidate.RootStress.exactWeight rootReindexed) (Fin.natAdd 15 v) =
        (0,0) := by
  rw [reindexed_divergence]
  apply root_free_balance
  have hn : ¬(Fin.natAdd 15 v).val < 15 := by
    rw [Fin.val_natAdd]
    omega
  unfold toOriginal
  rw [dite_eq_right hn]
  change 15+v.val-15 < 46
  omega

theorem root_reindexed_boundary_tangent (i : Anchor) :
    dot (divergence (fun e : Rod => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges DiskCovering.N23.Lower.Candidate.RootStress.exactWeight rootReindexed) (Fin.castAdd 46 i))
      (Energy.Graph.Stationarity.tangent (rootReindexed (Fin.castAdd 46 i))) = 0 := by
  simpa only [reindexed_divergence,rootReindexed,original_anchor] using
    root_boundary_tangent i

/-- The exact candidate is itself a physical member of the full competing
angle domain, after one rotation of all of its points. -/
def rootGapped : GappedRealization radius where
  point := rootPoint
  gap := gap
  gap_nonneg := gap_nonneg
  gap_le := gap_le_cap
  gap_sum := gap_sum
  anchor := by
    intro i
    simpa only [rootSimplex,DiskCovering.N23.Lower.Candidate.AngleSimplex.ofGaps_angle] using root_anchor i
  rods := by
    intro e
    change Real.sqrt (sqDist (rootPoint (rawEdge e).1) (rootPoint (rawEdge e).2)) ≤ radius
    rw [root_contact,Real.sqrt_sq_eq_abs,abs_of_pos radius_pos]

end
end DiskCovering.N23.Lower.Candidate.RootAngles
