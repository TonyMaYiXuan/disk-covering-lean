module

public import DiskCovering.N23.Lower.Certificates.AngularCheck
public import DiskCovering.N23.Lower.Certificates.Geometry
public import DiskCovering.N23.Lower.Residual.DBM

@[expose] public section

/-! The two terminal angular contradictions use the same physical source
assignment as the area certificates.  Only the four already proved rod
margins are reused from Residual.DBM; no residual source table is imported. -/
namespace DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)

open Exact.Root.IntegerDifferenceClosure DiskCovering.Geometry.UnitDiskVoronoi

abbrev cap (steps : ℕ) : ℚ := (capNumerator steps : ℚ) / angleDenominator

noncomputable section

private theorem cap_range {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 8) :
    0 ≤ cap m ∧ cap m ≤ 1 / 2 := by
  rcases hm with rfl | rfl | rfl | rfl <;>
    norm_num [cap, capNumerator, angleDenominator]

private theorem rod_margin {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 8) :
    (m : ℝ) * U < 2 * Real.sin (Real.pi * (cap m : ℝ)) := by
  have h := Residual.DBM.rod_margin hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    simpa only [cap, capNumerator, angleDenominator, Residual.DBM.cap,
      DiskCovering.N23.Lower.Residual.capNumerator, DiskCovering.N23.Lower.Residual.angleDenominator] using h

private theorem length_rods {s : Source} {r : ℝ} (G : Geometry s r) (hr : 0 ≤ r) :
    ∀ e ∈ s.rods, length (vsub (G.point e.1) (G.point e.2)) ≤ r := by
  intro e he
  have hs : length (vsub (G.point e.1) (G.point e.2))^2 =
      sqDist (G.point e.1) (G.point e.2) := length_sq _
  nlinarith [G.rods e he, length_nonneg (vsub (G.point e.1) (G.point e.2))]

private theorem window_edge_bound {s : Source} {r : ℝ} (G : Geometry s r)
    (hr : 0 ≤ r) (hrU : r ≤ U) (w : Window)
    (checked : w.check s = true) :
    (angleDenominator : ℝ) * G.lift (w.target : ℤ) -
        (angleDenominator : ℝ) * G.lift (w.source : ℤ) ≤ (w.toEdge.weight : ℝ) := by
  have h :
      (w.source < s.boundary ∧ w.target < s.boundary ∧
        0 < w.span ∧ w.span < s.boundary ∧ w.wrap ≤ 1 ∧
        w.source + w.span = w.target + w.wrap * s.boundary ∧
        (w.steps = 2 ∨ w.steps = 4 ∨ w.steps = 6 ∨ w.steps = 8) ∧
        w.capNumerator = capNumerator w.steps) ∧
      DiskCovering.Geometry.Rod.RodAngleCertificate.pathCheck s.rods w.steps w.source w.target w.path = true ∧
      (w.span : ℚ) * gapCap < 1 - (w.capNumerator : ℚ) / angleDenominator := by
    simpa only [Window.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using checked
  rcases h with ⟨⟨hsrc, htgt, hspan0, hspan, hwrap, hsum, hm, hcap⟩, hpath, hguard⟩
  have hstart : G.anchorNode w.toWindow.start = w.source := G.anchor_base ⟨w.source, hsrc⟩
  have hstop : w.toWindow.stop = (w.target : ℤ) + (w.wrap : ℤ) * (s.boundary : ℤ) := by
    change (w.source : ℤ) + (w.span : ℤ) = _
    exact_mod_cast hsum
  have hnode : G.anchorNode w.toWindow.stop = w.target := by
    rw [hstop]
    have hw : w.wrap = 0 ∨ w.wrap = 1 := by omega
    rcases hw with hz | ho
    · simpa [hz] using G.anchor_base ⟨w.target, htgt⟩
    · simp only [ho, Nat.cast_one, one_mul, G.anchor_period]
      exact G.anchor_base ⟨w.target, htgt⟩
  have hlift : G.lift w.toWindow.stop = G.lift (w.target : ℤ) + (w.wrap : ℝ) := by
    rw [hstop]
    have hw : w.wrap = 0 ∨ w.wrap = 1 := by omega
    rcases hw with hz | ho
    · simp [hz]
    · simp [ho, G.period]
  have hwindow : w.toWindow.check s.rods G.anchorNode gapCap = true := by
    have hcapRange := cap_range hm
    simp only [DiskCovering.Geometry.Rod.RodAngleCertificate.Window.check, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · change DiskCovering.Geometry.Rod.RodAngleCertificate.pathCheck s.rods w.steps
        (G.anchorNode w.toWindow.start) (G.anchorNode w.toWindow.stop) w.path = true
      rwa [hstart, hnode]
    · simpa only [Window.toWindow, hcap, cap] using
        (show 0 ≤ cap w.steps ∧ cap w.steps ≤ 1 / 2 ∧
          (w.span : ℚ) * gapCap < 1 - cap w.steps from
          ⟨hcapRange.1, hcapRange.2, by simpa only [cap, hcap] using hguard⟩)
  have hbound := DiskCovering.Geometry.Rod.RodAngleCertificate.window_sound hwindow hr hrU
    (length_rods G hr) G.anchors G.gaps (by
      simpa only [Window.toWindow, hcap, cap] using rod_margin hm)
  rw [hlift] at hbound
  have hscaled := mul_le_mul_of_nonneg_left hbound
    (show (0 : ℝ) ≤ angleDenominator by norm_num [angleDenominator])
  simp only [Window.toWindow, Window.toEdge, Rat.cast_div, Rat.cast_natCast,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hscaled ⊢
  norm_num [angleDenominator] at hscaled ⊢
  nlinarith

/-- The guarded DBM is sound on the full physical phase domain. -/
theorem excludes_windows (s : Source) (windows : List Window)
    (checked : checkWindows s windows = true) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (G : Geometry s r) : False := by
  have h : s.check = true ∧ 0 < s.boundary ∧
      windows.all (Window.check s) = true ∧
      ∃ i : Fin s.boundary, matrixGet (angleDenominator : ℤ) (closed s windows) i i < 0 := by
    simpa only [checkWindows, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using checked
  let theta : ℕ → ℝ := fun i => (angleDenominator : ℝ) * G.lift (i : ℤ)
  have seed (i j : Fin s.boundary) : theta j.val - theta i.val ≤ (angleDenominator : ℤ) := by
    have hi := G.first_period i
    have hj := G.first_period j
    dsimp [theta]
    norm_num [angleDenominator] at *
    nlinarith
  have edgeBounds : ∀ e ∈ edges s windows, theta e.target - theta e.source ≤ (e.weight : ℝ) := by
    intro e he
    rcases List.mem_append.mp he with order | window
    · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp order
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      have hji : j < i := List.mem_range.mp hj
      have hgap := DiskCovering.Geometry.Rod.RodAngleCertificate.lift_span G.lift (gapCap : ℝ) G.gaps (j : ℤ) (i - j)
      have hsum : (j : ℤ) + ((i - j : ℕ) : ℤ) = (i : ℤ) := by omega
      rw [hsum] at hgap
      dsimp [theta]
      norm_num [angleDenominator]
      nlinarith [hgap.1]
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp window
      exact window_edge_bound G hr hrU w (List.all_eq_true.mp h.2.2.1 w hw)
  have hclosed := Exact.Root.IntegerDifferenceClosure.sound (B := s.boundary)
    (angleDenominator : ℤ) (edges s windows) theta seed edgeBounds
  obtain ⟨i, hi⟩ := h.2.2.2
  have hnonneg := hclosed i i
  have hnegative : (matrixGet (angleDenominator : ℤ) (closed s windows) i i : ℝ) < 0 := by
    exact_mod_cast hi
  change theta i.val - theta i.val ≤
    (matrixGet (angleDenominator : ℤ) (closed s windows) i i : ℝ) at hnonneg
  linarith

theorem excludes (record : Record) (checked : check record = true) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (G : Geometry record.source r) : False :=
  excludes_windows record.source record.windows checked hr hrU G

theorem excludes_of_certified {s : Source} (certified : CertifiedSource s) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (G : Geometry s r) : False := by
  obtain ⟨record, checked, hsource⟩ := certified
  subst s
  exact excludes record checked hr hrU G

end
end DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular
