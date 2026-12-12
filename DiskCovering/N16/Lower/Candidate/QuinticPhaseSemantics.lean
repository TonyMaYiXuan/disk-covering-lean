module

public import DiskCovering.N16.Lower.Candidate.QuinticSemantics
meta import DiskCovering.N16.Lower.Candidate.QuinticSemantics
public import DiskCovering.N16.Lower.Candidate.Input
meta import DiskCovering.N16.Lower.Candidate.Input
public import DiskCovering.N16.Lower.Candidate.Geometry
meta import DiskCovering.N16.Lower.Candidate.Geometry
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics

open DiskCovering.N16.Root

noncomputable section

open scoped BigOperators
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.Input
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticSemantics

abbrev ModeIndex := Fin 2278
abbrev AnchorIndex := Fin 12

def modeTail (m : ModeIndex) (i : AnchorIndex) : Int :=
  ∑ j : AnchorIndex, if i.val < j.val then (modes m).frequency j else 0

def modeTailMin (m : ModeIndex) : Int :=
  (List.finRange 12).foldl
    (fun z i => min z (modeTail m (Fin.ofNat 12 i))) (modeTail m 0)

def modeTailMax (m : ModeIndex) : Int :=
  (List.finRange 12).foldl
    (fun z i => max z (modeTail m (Fin.ofNat 12 i))) (modeTail m 0)

def modeRadiusNat (m : ModeIndex) : Nat :=
  (modeTailMax m - modeTailMin m).toNat

def modeCenter (m : ModeIndex) : ℚ :=
  ((modeTailMin m : ℚ) + modeTailMax m) / 2

def modePhase (m : ModeIndex) : ℚ :=
  (DiskCovering.N16.Lower.Candidate.Input.cap : ℚ) *
    (∑ i : AnchorIndex, (i.val : ℚ) * (modes m).frequency i -
      12 * modeCenter m)

def modeParitySign (m : ModeIndex) : Int :=
  if (modeTailMin m + modeTailMax m) % 2 = 0 then 1 else -1

def modeVertex (m : ModeIndex) (i : AnchorIndex) : ℝ :=
  DiskCovering.N16.Lower.Candidate.simplexSurplus *
    ((modeCenter m : ℝ) - (modeTail m i : ℝ))

def modeRadius (m : ModeIndex) : ℝ := (modeRadiusNat m : ℝ)

def modeVertexBoundCheck : Bool :=
  allFin (fun p : ModeIndex × AnchorIndex =>
    decide (|modeCenter p.1 - (modeTail p.1 p.2 : ℚ)| ≤
      (modeRadiusNat p.1 : ℚ) / 2))

def modeVertexShapeCheck : Bool :=
  allFin (fun p : ModeIndex × AnchorIndex =>
    let m := p.1
    let i := p.2
    let sign : Int :=
      if ((modes m).positive / 2^i.val) % 2 = 1 then 1
      else if ((modes m).negative / 2^i.val) % 2 = 1 then -1
      else 0
    decide (2 * (modeCenter m - (modeTail m i : ℚ)) =
      (sign : ℚ) * modeRadiusNat m))

def modeMetadataCheck : Bool :=
  allFin (fun m : ModeIndex =>
    decide (
      (∑ i : AnchorIndex, (modes m).frequency i) = 0 ∧
      (∑ i : AnchorIndex, Int.natAbs ((modes m).frequency i)) ≤ 4 ∧
      modeRadiusNat m ≤ 2 ∧
      modeRadiusNat m = (modes m).radius.val ∧
      (∀ i : AnchorIndex,
        ((modes m).positive / 2^i.val) % 2 = 1 ↔
          modeTail m i < modeCenter m) ∧
      (∀ i : AnchorIndex,
        ((modes m).negative / 2^i.val) % 2 = 1 ↔
          modeTail m i > modeCenter m)))

theorem modeMetadataCheck_true : modeMetadataCheck = true := by
  native_decide

theorem mode_metadata (m : ModeIndex) :
    (∑ i : AnchorIndex, (modes m).frequency i) = 0 ∧
    (∑ i : AnchorIndex, Int.natAbs ((modes m).frequency i)) ≤ 4 ∧
    modeRadiusNat m ≤ 2 ∧
    modeRadiusNat m = (modes m).radius.val ∧
    (∀ i : AnchorIndex,
      ((modes m).positive / 2^i.val) % 2 = 1 ↔
        modeTail m i < modeCenter m) ∧
    (∀ i : AnchorIndex,
      ((modes m).negative / 2^i.val) % 2 = 1 ↔
        modeTail m i > modeCenter m) := by
  have hcheck : allFin (fun m : ModeIndex =>
    (∑ i : AnchorIndex, (modes m).frequency i) = 0 ∧
    (∑ i : AnchorIndex, Int.natAbs ((modes m).frequency i)) ≤ 4 ∧
    modeRadiusNat m ≤ 2 ∧
    modeRadiusNat m = (modes m).radius.val ∧
    (∀ i : AnchorIndex,
      ((modes m).positive / 2^i.val) % 2 = 1 ↔
        modeTail m i < modeCenter m) ∧
    (∀ i : AnchorIndex,
      ((modes m).negative / 2^i.val) % 2 = 1 ↔
        modeTail m i > modeCenter m)) = true := by
    simpa [modeMetadataCheck] using modeMetadataCheck_true
  have h := (allFin_eq_true_iff (P := fun m : ModeIndex =>
    (∑ i : AnchorIndex, (modes m).frequency i) = 0 ∧
    (∑ i : AnchorIndex, Int.natAbs ((modes m).frequency i)) ≤ 4 ∧
    modeRadiusNat m ≤ 2 ∧
    modeRadiusNat m = (modes m).radius.val ∧
    (∀ i : AnchorIndex,
      ((modes m).positive / 2^i.val) % 2 = 1 ↔
        modeTail m i < modeCenter m) ∧
    (∀ i : AnchorIndex,
      ((modes m).negative / 2^i.val) % 2 = 1 ↔
        modeTail m i > modeCenter m))).mp hcheck
  exact h m

theorem modeVertexBoundCheck_true : modeVertexBoundCheck = true := by
  native_decide

theorem modeVertexShapeCheck_true : modeVertexShapeCheck = true := by
  native_decide

theorem mode_vertex_half_radius (m : ModeIndex) (i : AnchorIndex) :
    |(modeCenter m : ℝ) - (modeTail m i : ℝ)| ≤ modeRadius m / 2 := by
  have hcheck : allFin (fun p : ModeIndex × AnchorIndex =>
      |modeCenter p.1 - (modeTail p.1 p.2 : ℚ)| ≤
        (modeRadiusNat p.1 : ℚ) / 2) = true := by
    simpa [modeVertexBoundCheck] using modeVertexBoundCheck_true
  have h := (allFin_eq_true_iff (P := fun p : ModeIndex × AnchorIndex =>
      |modeCenter p.1 - (modeTail p.1 p.2 : ℚ)| ≤
        (modeRadiusNat p.1 : ℚ) / 2)).mp hcheck (m, i)
  have hR :
      |((modeCenter m - (modeTail m i : ℚ) : ℚ) : ℝ)| ≤
        (((modeRadiusNat m : ℚ) / 2 : ℚ) : ℝ) := by
    exact_mod_cast h
  simpa [modeRadius] using hR

theorem mode_vertex_shape (m : ModeIndex) (i : AnchorIndex) :
    2 * (modeCenter m : ℝ) - 2 * (modeTail m i : ℝ) =
      (if ((modes m).positive / 2^i.val) % 2 = 1 then (1 : ℝ)
       else if ((modes m).negative / 2^i.val) % 2 = 1 then -1 else 0) *
        modeRadius m := by
  have hcheck : allFin (fun p : ModeIndex × AnchorIndex =>
      let m := p.1
      let i := p.2
      let sign : Int :=
        if ((modes m).positive / 2^i.val) % 2 = 1 then 1
        else if ((modes m).negative / 2^i.val) % 2 = 1 then -1
        else 0
      2 * (modeCenter m - (modeTail m i : ℚ)) =
        (sign : ℚ) * modeRadiusNat m) = true := by
    simpa [modeVertexShapeCheck] using modeVertexShapeCheck_true
  have h := (allFin_eq_true_iff (P := fun p : ModeIndex × AnchorIndex =>
      let m := p.1
      let i := p.2
      let sign : Int :=
        if ((modes m).positive / 2^i.val) % 2 = 1 then 1
        else if ((modes m).negative / 2^i.val) % 2 = 1 then -1
        else 0
      2 * (modeCenter m - (modeTail m i : ℚ)) =
        (sign : ℚ) * modeRadiusNat m)).mp hcheck (m, i)
  have hR := congrArg (fun x : ℚ => (x : ℝ)) h
  by_cases hp : ((modes m).positive / 2^i.val) % 2 = 1
  · simp [modeRadius, hp] at hR ⊢
    nlinarith [hR]
  · by_cases hn : ((modes m).negative / 2^i.val) % 2 = 1
    · simp [modeRadius, hp, hn] at hR ⊢
      nlinarith [hR]
    · simp [modeRadius, hp, hn] at hR ⊢
      nlinarith [hR]

theorem mode_vertex_bound (m : ModeIndex) (i : AnchorIndex) :
    |modeVertex m i| ≤ DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2 := by
  have hs : 0 ≤ DiskCovering.N16.Lower.Candidate.simplexSurplus := by
    dsimp [DiskCovering.N16.Lower.Candidate.simplexSurplus, DiskCovering.N16.Lower.Candidate.Input.cap]
    have hpi := Real.pi_lt_d20
    nlinarith
  rw [modeVertex]
  rw [abs_mul, abs_of_nonneg hs]
  calc
    _ ≤ DiskCovering.N16.Lower.Candidate.simplexSurplus * (modeRadius m / 2) :=
      mul_le_mul_of_nonneg_left (mode_vertex_half_radius m i) hs
    _ = DiskCovering.N16.Lower.Candidate.simplexSurplus * modeRadius m / 2 := by ring

theorem prefix_sum (f : AnchorIndex → ℝ) (j : AnchorIndex) :
    (∑ i : AnchorIndex, if i.val < j.val then f i else 0) =
      ∑ i ∈ Finset.range j.val, f (Fin.ofNat 12 i) := by
  rw [show (∑ i : AnchorIndex, if i.val < j.val then f i else 0) =
      ∑ i ∈ Finset.range 12, if i < j.val then f (Fin.ofNat 12 i) else 0 by
        simpa using Fin.sum_univ_eq_sum_range
          (fun i : Nat => if i < j.val then f (Fin.ofNat 12 i) else 0) 12]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  have hj := j.isLt
  omega

theorem angle_reconstruction (θ : DiskCovering.N16.Lower.Candidate.Angle) (hzero : θ 0 = 0)
    (j : AnchorIndex) :
    θ j = (j.val : ℝ) * (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) -
      DiskCovering.N16.Lower.Candidate.simplexSurplus *
        ∑ i : AnchorIndex,
          if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0 := by
  have hgap := DiskCovering.N16.Lower.Candidate.gap_sum θ hzero
  have hsurplus : 0 < DiskCovering.N16.Lower.Candidate.simplexSurplus := by
    dsimp [DiskCovering.N16.Lower.Candidate.simplexSurplus, DiskCovering.N16.Lower.Candidate.Input.cap]
    have hpi := Real.pi_lt_d20
    nlinarith
  have hangle : θ j =
      ∑ i : AnchorIndex, if i.val < j.val then DiskCovering.N16.Lower.Candidate.gap θ i else 0 := by
    have hprefix := prefix_sum (fun k : AnchorIndex => DiskCovering.N16.Lower.Candidate.gap θ k) j
    rw [hprefix]
    have hsub : ∀ i : AnchorIndex,
        DiskCovering.N16.Lower.Candidate.gap θ i = DiskCovering.N16.Lower.Candidate.extendedAngle θ (i.val+1) -
          DiskCovering.N16.Lower.Candidate.extendedAngle θ i.val := by
      intro i; rfl
    simp_rw [hsub]
    let diffCast : Nat → ℝ := fun i =>
      DiskCovering.N16.Lower.Candidate.extendedAngle θ (↑(Fin.ofNat 12 i) + 1) -
        DiskCovering.N16.Lower.Candidate.extendedAngle θ ↑(Fin.ofNat 12 i)
    let diffNat : Nat → ℝ := fun i =>
      DiskCovering.N16.Lower.Candidate.extendedAngle θ (i + 1) - DiskCovering.N16.Lower.Candidate.extendedAngle θ i
    have hsumcast :
        (∑ i ∈ Finset.range j.val, diffCast i) =
        ∑ i ∈ Finset.range j.val, diffNat i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi12 : i < 12 := lt_trans (Finset.mem_range.mp hi) j.isLt
      simp [diffCast, diffNat, Fin.ofNat, Nat.mod_eq_of_lt hi12]
    rw [hsumcast, Finset.sum_range_sub]
    simp [DiskCovering.N16.Lower.Candidate.extendedAngle, hzero, j.isLt]
  have hcap : (∑ i : AnchorIndex,
      if i.val < j.val then (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) else 0) =
      (j.val : ℝ) * (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) := by
    rw [prefix_sum (fun _ : AnchorIndex => (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ)) j]
    simp
  rw [hangle]
  let gapTerm : AnchorIndex → ℝ := fun i =>
    (if i.val < j.val then (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) else 0) -
      DiskCovering.N16.Lower.Candidate.simplexSurplus *
        (if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)
  calc
    _ = ∑ i : AnchorIndex, gapTerm i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val < j.val
      · simp only [gapTerm, ite_eq_left h, DiskCovering.N16.Lower.Candidate.simplexCoordinate]
        dsimp [DiskCovering.N16.Lower.Candidate.gap]
        field_simp [ne_of_gt hsurplus]
        ring
      · simp only [gapTerm, ite_eq_right h]
        ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcap]

theorem mode_phase_affine (m : ModeIndex) (θ : DiskCovering.N16.Lower.Candidate.Angle)
    (hθ : DiskCovering.N16.Lower.Candidate.OrderedDomain θ) :
    ∑ i : AnchorIndex, ((modes m).frequency i : ℝ) * θ i =
      (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) *
          ∑ i : AnchorIndex, ((modes m).frequency i : ℝ) * (i.val : ℝ) -
        DiskCovering.N16.Lower.Candidate.simplexSurplus * (modeCenter m : ℝ) +
        ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * modeVertex m i := by
  have hzero := hθ.1
  have hsum := (mode_metadata m).1
  have hrecon := fun i => angle_reconstruction θ hzero i
  have hsurplus : 0 < DiskCovering.N16.Lower.Candidate.simplexSurplus := by
    dsimp [DiskCovering.N16.Lower.Candidate.simplexSurplus, DiskCovering.N16.Lower.Candidate.Input.cap]
    have hpi := Real.pi_lt_d20
    nlinarith
  have hswap :
      (∑ j : AnchorIndex, ((modes m).frequency j : ℝ) *
        (∑ i : AnchorIndex,
          if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)) =
      ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * modeTail m i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [modeTail, Finset.mul_sum, mul_ite, ite_mul, mul_comm]
  have hscaled :
      (∑ j : AnchorIndex, ((modes m).frequency j : ℝ) *
        (DiskCovering.N16.Lower.Candidate.simplexSurplus *
          ∑ i : AnchorIndex,
            if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)) =
      DiskCovering.N16.Lower.Candidate.simplexSurplus *
        (∑ j : AnchorIndex, ((modes m).frequency j : ℝ) *
          (∑ i : AnchorIndex,
            if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)) := by
    calc
      _ = ∑ j : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexSurplus *
          (((modes m).frequency j : ℝ) *
            (∑ i : AnchorIndex,
              if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.mul_sum]
  have hfirst :
      (∑ i : AnchorIndex, ((modes m).frequency i : ℝ) *
        ((i.val : ℝ) * (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ))) =
      (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) *
        ∑ i : AnchorIndex, ((modes m).frequency i : ℝ) * (i.val : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsimplex := (DiskCovering.N16.Lower.Candidate.outer_to_simplex
    hsurplus (DiskCovering.N16.Lower.Candidate.ordered_in_outer hθ)).2
  calc
    _ = ∑ i : AnchorIndex, ((modes m).frequency i : ℝ) *
        ((i.val : ℝ) * (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) -
          DiskCovering.N16.Lower.Candidate.simplexSurplus *
            ∑ j : AnchorIndex,
              if j.val < i.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ j else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrecon i]
    _ = (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) *
          ∑ i : AnchorIndex, ((modes m).frequency i : ℝ) * (i.val : ℝ) -
        DiskCovering.N16.Lower.Candidate.simplexSurplus *
          ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * modeTail m i := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hfirst, hscaled, hswap]
    _ = _ := by
      simp_rw [modeVertex, mul_sub]
      have hcenter :
          (∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
            (DiskCovering.N16.Lower.Candidate.simplexSurplus * (modeCenter m : ℝ))) =
          DiskCovering.N16.Lower.Candidate.simplexSurplus * (modeCenter m : ℝ) := by
        rw [← Finset.sum_mul, hsimplex]
        ring
      have htail :
          (∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
            (DiskCovering.N16.Lower.Candidate.simplexSurplus * (modeTail m i : ℝ))) =
          DiskCovering.N16.Lower.Candidate.simplexSurplus *
            ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
              (modeTail m i : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [Finset.sum_sub_distrib, hcenter, htail]
      ring

end
end DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
