module

public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
public import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

namespace DiskCovering.Geometry.Rod.RodAngleCertificate
open DiskCovering.Geometry.Basic (length length_vsub_swap sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi

def pathCheck (rods : List (Nat × Nat)) (steps first last : Nat) (path : List Nat) : Bool :=
  decide (path.length = steps + 1) && decide (path.getD 0 0 = first) &&
  decide (path.getD steps 0 = last) &&
  (List.range steps).all fun i =>
    let u := path.getD i 0
    let v := path.getD (i + 1) 0
    decide (u = v ∨ (u, v) ∈ rods ∨ (v, u) ∈ rods)

/-- A checked walk uses only the actual rods, including when a certificate
stores a rod in the opposite orientation. -/
theorem path_sound {rods : List (Nat × Nat)} {steps first last : Nat} {path : List Nat}
    {point : Nat → Point} {ρ : ℝ}
    (hr : 0 ≤ ρ) (actual : ∀ e ∈ rods, length (vsub (point e.1) (point e.2)) ≤ ρ)
    (checked : pathCheck rods steps first last path = true) :
    length (vsub (point first) (point last)) ≤ (steps : ℝ) * ρ := by
  simp only [pathCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
  obtain ⟨_, head, tail, edges⟩ := checked
  have step (i : Fin steps) :
      length (vsub (point (path.getD i.val 0)) (point (path.getD (i.val + 1) 0))) ≤ ρ := by
    have hi := List.all_eq_true.mp edges i.val (List.mem_range.mpr i.isLt)
    simp only [decide_eq_true_eq] at hi
    rcases hi with same | forward | backward
    · rw [same]
      simpa [vsub, length, sqNorm] using hr
    · exact actual _ forward
    · rw [length_vsub_swap]
      exact actual _ backward
  have bound := FiniteComplex.FiniteRodArc.fin_rodPath_distance
    (fun i : Fin (steps + 1) => point (path.getD i.val 0)) ρ step
  simpa only [Fin.val_zero, Fin.val_last, head, tail] using bound

structure Window where
  start : ℤ
  span : Nat
  steps : Nat
  path : List Nat
  cap : ℚ

def Window.stop (w : Window) : ℤ := w.start + (w.span : ℤ)

def Window.check (rods : List (Nat × Nat)) (anchorNode : ℤ → Nat) (gap : ℚ) (w : Window) : Bool :=
  pathCheck rods w.steps (anchorNode w.start) (anchorNode w.stop) w.path &&
  decide (0 ≤ w.cap ∧ w.cap ≤ 1 / 2 ∧ (w.span : ℚ) * gap < 1 - w.cap)

theorem lift_span (θ : ℤ → ℝ) (gap : ℝ)
    (gaps : ∀ i, 0 ≤ θ (i + 1) - θ i ∧ θ (i + 1) - θ i ≤ gap)
    (start : ℤ) (span : Nat) :
    0 ≤ θ (start + (span : ℤ)) - θ start ∧
      θ (start + (span : ℤ)) - θ start ≤ (span : ℝ) * gap := by
  induction span with
  | zero => simp
  | succ n ih =>
    have next := gaps (start + (n : ℤ))
    push_cast
    rw [← add_assoc]
    constructor <;> linarith [ih.1, ih.2, next.1, next.2]

/-- Apply a checked path to the actual lifted turns and anchors. -/
theorem window_sound {rods : List (Nat × Nat)} {anchorNode : ℤ → Nat} {gap : ℚ}
    {w : Window} {point : Nat → Point} {θ : ℤ → ℝ} {ρ upper : ℝ}
    (h : w.check rods anchorNode gap = true)
    (hr : 0 ≤ ρ) (hrUpper : ρ ≤ upper)
    (actual : ∀ e ∈ rods, length (vsub (point e.1) (point e.2)) ≤ ρ)
    (anchors : ∀ i, point (anchorNode i) = boundaryPoint (θ i))
    (gaps : ∀ i, 0 ≤ θ (i + 1) - θ i ∧ θ (i + 1) - θ i ≤ (gap : ℝ))
    (margin : (w.steps : ℝ) * upper < 2 * Real.sin (Real.pi * (w.cap : ℝ))) :
    θ w.stop - θ w.start ≤ (w.cap : ℝ) := by
  simp only [Window.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have chord := path_sound hr actual h.1
  rw [anchors, anchors] at chord
  have span := lift_span θ (gap : ℝ) gaps w.start w.span
  have cap0 : (0 : ℝ) ≤ (w.cap : ℝ) := by exact_mod_cast h.2.1
  have capHalf : (w.cap : ℝ) ≤ 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le.mpr h.2.2.1 : (w.cap : ℝ) ≤ ((1 / 2 : ℚ) : ℝ))
  have size : (w.span : ℝ) * (gap : ℝ) < 1 - (w.cap : ℝ) := by
    exact_mod_cast h.2.2.2
  have short : θ w.stop - θ w.start < 1 - (w.cap : ℝ) := span.2.trans_lt size
  exact (FiniteComplex.FiniteRodArc.shortArc_of_rod_length w.steps upper (w.cap : ℝ) ρ
    (θ w.start) (θ w.stop) cap0 capHalf hrUpper span.1 (by linarith) short chord
    margin).le

/-- Soundness on the entire list of windows of one original row. The
numerical margin can be supplied by a rational sine bound for each cap. -/
theorem windows_sound {rods : List (Nat × Nat)} {anchorNode : ℤ → Nat} {gap : ℚ}
    {windows : List Window} {point : Nat → Point} {θ : ℤ → ℝ} {ρ upper : ℝ}
    (checked : windows.all (Window.check rods anchorNode gap) = true)
    (hr : 0 ≤ ρ) (hrUpper : ρ ≤ upper)
    (actual : ∀ e ∈ rods, length (vsub (point e.1) (point e.2)) ≤ ρ)
    (anchors : ∀ i, point (anchorNode i) = boundaryPoint (θ i))
    (gaps : ∀ i, 0 ≤ θ (i + 1) - θ i ∧ θ (i + 1) - θ i ≤ (gap : ℝ))
    (margin : ∀ w ∈ windows, (w.steps : ℝ) * upper < 2 * Real.sin (Real.pi * (w.cap : ℝ))) :
    ∀ w ∈ windows, θ w.stop - θ w.start ≤ (w.cap : ℝ) := by
  intro w hw
  have h := List.all_eq_true.mp checked w hw
  exact window_sound h hr hrUpper actual anchors gaps (margin w hw)

open Exact.Root.IntegerDifferenceClosure

/-- Translate a checked lifted window into an edge on the actual scaled
coordinates. The offset records the integer turns removed by the lift. -/
theorem edge_of_window (θ : Nat → ℝ) (lift : ℤ → ℝ) (e : Edge) (w : Window)
    {scale offset : ℝ} (nonneg : 0 ≤ scale)
    (binding : θ e.target - θ e.source = scale * (lift w.stop - lift w.start - offset))
    (weight : scale * ((w.cap : ℝ) - offset) ≤ (e.weight : ℝ))
    (window : lift w.stop - lift w.start ≤ (w.cap : ℝ)) :
    θ e.target - θ e.source ≤ (e.weight : ℝ) := by
  rw [binding]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right window offset) nonneg).trans weight

def matrixCheck {b : Nat} (top : ℤ) (edges : List Edge) (target : Fin b → Fin b → ℤ) : Bool :=
  let closed := run (B := b) top edges
  (List.finRange b).all fun i => (List.finRange b).all fun j =>
    decide (matrixGet top closed i j ≤ target i j)

/-- The seed and each verified edge concern the same angular coordinates
that the certificate reads. One check recovers every target matrix entry. -/
theorem matrix_sound {b : Nat} {top : ℤ} {edges : List Edge} {target : Fin b → Fin b → ℤ}
    (θ : Nat → ℝ) (checked : matrixCheck top edges target = true)
    (seed : ∀ i j : Fin b, θ j.val - θ i.val ≤ (top : ℝ))
    (edgeBounds : ∀ e ∈ edges, θ e.target - θ e.source ≤ (e.weight : ℝ)) :
    ∀ i j : Fin b, θ j.val - θ i.val ≤ (target i j : ℝ) := by
  intro i j
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked i (List.mem_finRange i))
    j (List.mem_finRange j)
  have cmp : matrixGet top (run (B := b) top edges) i j ≤ target i j := of_decide_eq_true h
  exact (sound top edges θ seed edgeBounds i j).trans (by exact_mod_cast cmp)

/-- Interpret the original checked edge records on the same angular
coordinates before reading the complete closed matrix. -/
theorem matrix_sound_of_checked_edges {b : Nat} {top : ℤ} {EdgeRow : Type*}
    {edges : List EdgeRow} {target : Fin b → Fin b → ℤ} (θ : Nat → ℝ)
    (toEdge : EdgeRow → Edge) {edgeCheck : EdgeRow → Bool}
    (edgesChecked : edges.all edgeCheck = true)
    (checked : matrixCheck top (edges.map toEdge) target = true)
    (seed : ∀ i j : Fin b, θ j.val - θ i.val ≤ (top : ℝ))
    (edgeSound : ∀ e ∈ edges, edgeCheck e = true →
      θ (toEdge e).target - θ (toEdge e).source ≤ ((toEdge e).weight : ℝ)) :
    ∀ i j : Fin b, θ j.val - θ i.val ≤ (target i j : ℝ) := by
  apply matrix_sound θ checked seed
  intro edge mem
  obtain ⟨row, original, rfl⟩ := List.mem_map.mp mem
  exact edgeSound row original (List.all_eq_true.mp edgesChecked row original)

end DiskCovering.Geometry.Rod.RodAngleCertificate
