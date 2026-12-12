module

public import DiskCovering.N21.Lower.Classification.SupportedCore
public import DiskCovering.N21.Lower.Classification.AnchorTransport
public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.CentralPatch.DiskRayCone

@[expose] public section

/-!
An actual closed polygon with positive full angular resource meets every
positive ray.  Real phase lifts are constructed along its actual edges.
A finite first crossing, rather than a presumed convexity or a Jordan
classification, supplies the segment point on each ray.  This is the
geometric input needed before grouping different edges by one physical
support owner.
-/

namespace DiskCovering.N21.Lower.Classification.RayCoverage
open Geometry.Basic (blend cross length vadd vsmul)

open Geometry.Basic.VectorAngle Geometry.FiniteComplex.FiniteSectorPacking Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.UnitDiskVoronoi Geometry.Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

private theorem lift_path {n : ℕ} (x : Fin (n+1) → Point)
    (hx : ∀ i, 0 < length (x i)) (α : ℝ)
    (hα : x 0 = polarPoint (length (x 0)) α) :
    ∃ a : Fin (n+1) → ℝ, a 0 = α ∧
      (∀ i, x i = polarPoint (length (x i)) (a i)) ∧
      ∀ i : Fin n, a i.succ-a i.castSucc =
        Geometry.Basic.SignedAngle.value (x i.castSucc) (x i.succ) := by
  revert x hx α hα
  induction n with
  | zero =>
    intro x hx α hα
    refine ⟨fun _ => α, rfl, ?_, fun i => Fin.elim0 i⟩
    intro i
    have hi : i = 0 := by apply Fin.ext; have := i.isLt; omega
    subst i
    exact hα
  | succ n ih =>
    intro x hx α hα
    let δ := Geometry.Basic.SignedAngle.value (x 0) (x (0 : Fin (n+1)).succ)
    have hnext : x (0 : Fin (n+1)).succ =
        polarPoint (length (x (0 : Fin (n+1)).succ)) (α+δ) :=
      Geometry.Basic.SignedAngle.second_endpoint_phase (hx 0) hα
    obtain ⟨b, hb0, hb, hstep⟩ := ih (fun i => x i.succ)
      (fun i => hx i.succ) (α+δ) hnext
    refine ⟨Fin.cons α b, rfl, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hα
      · exact hb j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hz : (0 : Fin (n+1)).castSucc = (0 : Fin (n+2)) := Fin.ext rfl
        simpa only [hz, Fin.cons_zero, Fin.cons_succ, hb0, add_sub_cancel_left] using
          (show δ = Geometry.Basic.SignedAngle.value (x 0) (x (0 : Fin (n+1)).succ) from rfl)
      · have hc : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
        simpa only [hc, Fin.cons_succ] using hstep j

private theorem forward_crossing {n : ℕ} (a : Fin (n+1) → ℝ) {y : ℝ}
    (hstart : a 0 < y) (hend : y ≤ a (Fin.last n)) :
    ∃ i : Fin n, a i.castSucc < y ∧ y ≤ a i.succ := by
  revert a y
  induction n with
  | zero =>
    intro a y hstart hend
    have hzero : Fin.last 0 = 0 := rfl
    rw [hzero] at hend
    exact False.elim ((not_lt_of_ge hend) hstart)
  | succ n ih =>
    intro a y hstart hend
    by_cases hfirst : y ≤ a (0 : Fin (n+1)).succ
    · exact ⟨0, hstart, hfirst⟩
    · obtain ⟨i, hi, hi'⟩ := ih (fun j => a j.succ)
        (lt_of_not_ge hfirst) hend
      exact ⟨i.succ, hi, hi'⟩

private def closePath {n : ℕ} (hn : 0 < n) (v : Fin n → Point)
    (i : Fin (n+1)) : Point :=
  if h : i.val < n then v ⟨i.val, h⟩ else v ⟨0, hn⟩

private theorem closePath_left {n : ℕ} (hn : 0 < n) (v : Fin n → Point)
    (i : Fin n) : closePath hn v i.castSucc = v i := by
  simp [closePath, i.isLt]

private theorem closePath_right {n : ℕ} (hn : 0 < n) (v : Fin n → Point)
    (i : Fin n) : closePath hn v i.succ = v (finRotate n i) := by
  unfold closePath
  split_ifs with hi
  · apply congrArg v
    apply Fin.ext
    simp only [Fin.val_succ] at hi ⊢
    rw [finRotate_val, Nat.mod_eq_of_lt hi]
  · apply congrArg v
    apply Fin.ext
    simp only [Fin.val_succ] at hi ⊢
    rw [finRotate_val]
    have he : i.val+1=n := by omega
    simp [he]

/-- Translate the requested direction by one integral number of turns into
the half-open interval after an arbitrary starting phase. -/
private theorem phase_after (α t : ℝ) :
    ∃ η : ℝ, α < η ∧ η ≤ α+2*Real.pi ∧
      unit η = boundaryPoint t := by
  let θ := 2*Real.pi*t
  let k : ℤ := ⌊(α-θ)/(2*Real.pi)⌋
  let η := θ+((k+1 : ℤ) : ℝ)*(2*Real.pi)
  have hp : 0 < 2*Real.pi := by positivity
  have hk0 : (k : ℝ) ≤ (α-θ)/(2*Real.pi) := Int.floor_le _
  have hk1 : (α-θ)/(2*Real.pi) < (k : ℝ)+1 := Int.lt_floor_add_one _
  have h0 := (le_div_iff₀ hp).mp hk0
  have h1 := (div_lt_iff₀ hp).mp hk1
  refine ⟨η, ?_, ?_, ?_⟩
  · dsimp [η]
    push_cast
    linarith
  · dsimp [η]
    push_cast
    linarith
  · simp only [η, unit, polarPoint, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, one_mul, θ, boundaryPoint]

/-- No convexity assumption is made about the polygon.  Its actual
principal angle increments alone produce a real point of one actual edge
on every positive ray. -/
theorem ray_meets_cycle {n : ℕ} (hn : 0 < n) (v : Fin n → Point)
    (hv : ∀ i, 0 < length (v i))
    (hzero : ∀ i, cross (v i) (v (finRotate n i)) = 0 →
      angle (v i) (v (finRotate n i)) = 0)
    (hturn : 2*Real.pi ≤ ∑ i, Geometry.Basic.SignedAngle.value (v i) (v (finRotate n i)))
    (t : ℝ) :
    ∃ i : Fin n, ∃ s q : ℝ, 0 < s ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧
      blend q (v i) (v (finRotate n i)) = vsmul s (boundaryPoint t) := by
  let x := closePath hn v
  have hx (i : Fin (n+1)) : 0 < length (x i) := by
    dsimp [x, closePath]
    split_ifs <;> apply hv
  obtain ⟨α, _, hα⟩ := exists_phase (hx 0)
  obtain ⟨a, ha0, hrep, hstep⟩ := lift_path x hx α hα
  have hsteps (i : Fin n) : a i.succ-a i.castSucc =
      Geometry.Basic.SignedAngle.value (v i) (v (finRotate n i)) := by
    simpa only [x, closePath_left, closePath_right] using hstep i
  have hsum : (∑ i, Geometry.Basic.SignedAngle.value (v i) (v (finRotate n i))) =
      a (Fin.last n)-a 0 := by
    calc
      _ = ∑ i : Fin n, if i.val < (Fin.last n).val then
          a i.succ-a i.castSucc else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ite_eq_left (show i.val < (Fin.last n).val by simp)]
        exact (hsteps i).symm
      _ = _ := DiskCovering.N21.Lower.Classification.AnchorTransport.prefix_telescope a (Fin.last n)
  obtain ⟨η, hη0, hη1, hunit⟩ := phase_after (a 0) t
  have hηend : η ≤ a (Fin.last n) := by linarith [hturn, hsum]
  obtain ⟨i, hleft, hright⟩ := forward_crossing a hη0 hηend
  have hrepLeft : v i = polarPoint (length (v i)) (a i.castSucc) := by
    simpa only [x, closePath_left] using hrep i.castSucc
  have hrepRight : v (finRotate n i) =
      polarPoint (length (v (finRotate n i))) (a i.succ) := by
    simpa only [x, closePath_right] using hrep i.succ
  by_cases he : η = a i.succ
  · refine ⟨i, length (v (finRotate n i)), 0, hv _, by norm_num, ?_⟩
    have hp : v (finRotate n i) =
        vsmul (length (v (finRotate n i))) (unit η) := by
      calc
        _ = polarPoint (length (v (finRotate n i))) (a i.succ) := hrepRight
        _ = _ := by
          rw [he]
          apply Prod.ext <;> simp only [unit, polarPoint, vsmul, one_mul]
    simpa only [blend, zero_mul, sub_zero, one_mul, zero_add, hunit] using hp
  · have hright' : η < a i.succ := lt_of_le_of_ne hright he
    have hδ : 0 < Geometry.Basic.SignedAngle.value (v i) (v (finRotate n i)) := by
      linarith [hsteps i]
    have hc : 0 < cross (v i) (v (finRotate n i)) := by
      by_contra! hc
      rcases lt_or_eq_of_le hc with hc | hc
      · have hangle := (angle_mem_Icc (v i) (v (finRotate n i))).1
        simp only [Geometry.Basic.SignedAngle.value, not_le_of_gt hc, ite_false] at hδ
        linarith
      · simp only [Geometry.Basic.SignedAngle.value, hc, le_refl, ite_true, hzero i hc] at hδ
        exact (lt_irrefl 0) hδ
    have hδeq : Geometry.Basic.SignedAngle.value (v i) (v (finRotate n i)) =
        angle (v i) (v (finRotate n i)) := by
      simp only [Geometry.Basic.SignedAngle.value, hc.le, ite_true]
    have hcone := unit_mem_positiveCone hc hrepLeft
      (show η ∈ Set.Ioo (a i.castSucc)
        (a i.castSucc+angle (v i) (v (finRotate n i))) from
        ⟨hleft, by linarith [hsteps i, hδeq]⟩)
    obtain ⟨q, s, hq, hs, hp⟩ := positiveCone_as_open_segment hcone
    refine ⟨i, 1/s, q, one_div_pos.mpr hs, ⟨hq.1.le, hq.2.le⟩, ?_⟩
    have hinv : blend q (v i) (v (finRotate n i)) = vsmul (1/s) (unit η) := by
      rw [hp]
      apply Prod.ext <;> dsimp [blend, vadd, vsmul] <;>
        field_simp [ne_of_gt hs]
    rwa [hunit] at hinv

end
end DiskCovering.N21.Lower.Classification.RayCoverage

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (blend cross length sqNorm vsmul vsub)

open Geometry.Basic.VectorAngle
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem origin_edge_signedAngle (i : Fin C.cycle.length) :
    Geometry.Basic.SignedAngle.value (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) =
    signedAngle (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) := by
  have hz : length (0,0) < 1-3*D.rho := by
    have hpos : (0 : ℝ) < 1-3*D.rho := by linarith [D.rho_third hR]
    simpa [length, sqNorm] using hpos
  have hzero := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_collinear_angle_zero D) C.cycle hz i
  let a := D.center (C.cycle.vertex i)
  let b := D.center (C.cycle.vertex (finRotate C.cycle.length i))
  change Geometry.Basic.SignedAngle.value a b = signedAngle a b
  have hz' : cross a b = 0 → angle a b = 0 := by
    simpa only [vsub, sub_zero] using hzero
  rcases lt_trichotomy (cross a b) 0 with hn | he | hp
  · simp only [Geometry.Basic.SignedAngle.value, signedAngle, ite_eq_right (not_le_of_gt hn),
      ite_eq_right (not_lt_of_ge hn.le), ite_eq_left hn]
  · simp [Geometry.Basic.SignedAngle.value, signedAngle, he, hz' he]
  · simp [Geometry.Basic.SignedAngle.value, signedAngle, hp, hp.le]

include hR in
/-- The core obtained from the original cover meets every ray at a point
of an actual directed edge.  No direction-cover certificate is supplied. -/
theorem actual_ray_coverage (t : ℝ) :
    ∃ i : Fin C.cycle.length, ∃ s q : ℝ, 0 < s ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧
      blend q (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) =
          vsmul s (Geometry.UnitDiskVoronoi.boundaryPoint t) := by
  have hz : length (0,0) < 1-3*D.rho := by
    have hpos : (0 : ℝ) < 1-3*D.rho := by linarith [D.rho_third hR]
    simpa [length, sqNorm] using hpos
  apply DiskCovering.N21.Lower.Classification.RayCoverage.ray_meets_cycle C.cycle.length_pos
    (fun i => D.center (C.cycle.vertex i))
  · intro i
    simpa only [vsub, sub_zero] using (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_relative_nonzero D) C.cycle hz i
  · intro i hi
    have hh := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_collinear_angle_zero D) C.cycle hz i
    simp only [vsub, sub_zero] at hh
    exact hh hi
  · simpa only [C.origin_edge_signedAngle hR] using C.origin_angular_lower_explicit hR

end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
