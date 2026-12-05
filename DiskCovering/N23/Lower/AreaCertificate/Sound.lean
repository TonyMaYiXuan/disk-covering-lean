module

public import DiskCovering.N23.Lower.AreaCertificate.Check
public import DiskCovering.N23.Lower.AreaCertificate.Geometry
public import DiskCovering.N23.Lower.Geometry.ConvexWindingBounds

@[expose] public section

/-! Soundness is independent of every actual certificate block.  Both sides
refer to the same rods, unit anchors and once-around lifted cycle. -/
namespace DiskCovering.N23.AreaCertificate

open scoped BigOperators
open Energy RoundedSchur

noncomputable section

private theorem supported_outside (s : Source) (table : RoundedSchur.Table)
    (hsupport : ∀ i j : Fin s.nodeCount,
      (s.boundary ≤ i.val ∨ s.boundary ≤ j.val) →
        RoundedSchur.tableView table i j = 0)
    (i j : Fin s.nodeCount)
    (h : i ∉ Set.range (anchorIndex s) ∨ j ∉ Set.range (anchorIndex s)) :
    (RoundedSchur.tableView table i j : ℝ) = 0 := by
  have outside (v : Fin s.nodeCount) (hv : v ∉ Set.range (anchorIndex s)) :
      s.boundary ≤ v.val := by
    by_contra hn
    have hlt : v.val < s.boundary := lt_of_not_ge hn
    exact hv ⟨⟨v.val, hlt⟩, by apply Fin.ext; rfl⟩
  rw [hsupport i j (h.elim (fun hi => Or.inl (outside i hi))
    (fun hj => Or.inr (outside j hj)))]
  norm_num

/-- The checked area upper bound holds for the same original node positions.
The hypotheses are actual rod inequalities and unit-circle anchors. -/
theorem upper_of_checked (s : Source) (a : AreaData)
    (checked : areaCheck s a = true) (point : ℕ → Point) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U)
    (rods : ∀ e ∈ s.rods, sqDist (point e.1) (point e.2) ≤ r^2)
    (unit : ∀ i : Fin s.boundary, sqNorm (point i.val) = 1) :
    ConvexWindingArea.windingArea next (a.chordPrice : ℝ) (fun i : Fin s.boundary => point i.val) <
      (lowerBound a : ℝ) := by
  have hparts : inputCheck s a = true ∧
      (match responseTable s a with
      | none => false
      | some table => terminalCheck s a table) = true := by
    exact Bool.and_eq_true_iff.mp checked
  have hinput : s.check = true ∧
      (0 < a.grid ∧ work % a.grid = 0 ∧
        a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary ∧
        (a.chordPrice = 0 ∨ (a.chordPrice = 14 / 25 ∧ s.boundary = 14))) ∧
      (RoundedSchur.WellFormed (input s a) ∧
        (∑ i, ∑ j, input s a i j) ≤ 2 * cost a ∧
        (∀ i j, input s a i j ≠ 0 →
          (i.val, j.val) ∈ s.rods ∨ (j.val, i.val) ∈ s.rods)) := by
    simpa only [inputCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hparts.1
  cases hout : responseTable s a with
  | none => simp only [hout, Bool.false_eq_true, and_false] at hparts
  | some table =>
    have ht : terminalCheck s a table = true := by
      simpa only [hout] using hparts.2
    have hterminal :
        (∀ i j : Fin s.nodeCount,
          (s.boundary ≤ i.val ∨ s.boundary ≤ j.val) →
            RoundedSchur.tableView table i j = 0) ∧
        GramDomination.check (matrix s a table) (gram s a table) = true ∧
        upperRadiusQ^2 * (cost a : ℚ) + ∑ i, prices s a i <
          (work : ℚ) * lowerBound a := by
      simpa only [terminalCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using ht
    let z : Fin s.nodeCount → Point := fun i => point i.val
    have hW : RoundedSchur.WellFormed (RoundedSchur.tableView
        (n := s.nodeCount) (RoundedSchur.tableOfMatrix (input s a))) := by
      rw [RoundedSchur.tableView_ofMatrix]
      exact hinput.2.2.1
    have hrun := RoundedSchur.runIndicesTable_sound a.pivots
      (RoundedSchur.tableOfMatrix (input s a)) table hW hout
    have henergy := hrun.2 z
    rw [RoundedSchur.tableView_ofMatrix] at henergy
    have horiginal := PatchSchurResponse.input_energy_le (input s a) (cost a) z r
      hinput.2.2.2.1 (by
        intro i j hij
        rcases hinput.2.2.2.2 i j hij with forward | backward
        · exact rods _ forward
        · have hdist : sqDist (point i.val) (point j.val) =
              sqDist (point j.val) (point i.val) := by
            unfold sqDist
            ring
          rw [hdist]
          exact rods _ backward)
    have hrestrict := CircleAnchorArea.restrict_response (anchorIndex s)
      (RoundedSchur.realMatrix (RoundedSchur.tableView table)) z
      (supported_outside s table hterminal.1)
    have hresp : networkEnergy (fun i j => (response s table i j : ℝ))
        (fun i : Fin s.boundary => point i.val) ≤ (cost a : ℝ) * r^2 := by
      have hbound := henergy.trans horiginal
      have hanchors : z ∘ (anchorIndex s) = (fun i : Fin s.boundary => point i.val) := rfl
      rw [hrestrict, hanchors] at hbound
      simpa only [response, RoundedSchur.realMatrix, Rat.cast_natCast] using hbound
    have hsym : ∀ i j, response s table i j = response s table j i := by
      intro i j
      exact congrArg ((↑) : ℕ → ℚ) (hrun.1.1 (anchorIndex s i) (anchorIndex s j))
    have harea := ConvexWindingArea.windingArea_le_of_quad next (work : ℚ) a.chordPrice
      (response s table) (prices s a) (fun i : Fin s.boundary => point i.val)
      hsym unit (GramDomination.check_sound _ _ hterminal.2.1)
    have hbudget : U^2 * (cost a : ℝ) + ∑ i, (prices s a i : ℝ) <
        (work : ℝ) * (lowerBound a : ℝ) := by
      have hh := (Rat.cast_lt (K := ℝ)).mpr hterminal.2.2
      simpa only [U, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_sum, Rat.cast_natCast] using hh
    have hsquare : r^2 ≤ U^2 := by nlinarith [U_pos]
    have hcost := mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg (cost a))
    have hwork : (0 : ℝ) < work := by norm_num [work]
    have hscaled : (work : ℝ) * ConvexWindingArea.windingArea next (a.chordPrice : ℝ)
        (fun i : Fin s.boundary => point i.val) < (work : ℝ) * (lowerBound a : ℝ) := by
      simp only [Rat.cast_natCast] at harea
      nlinarith
    exact (mul_lt_mul_iff_right₀ hwork).mp hscaled

/-- The finite gate only chooses between the two proved continuous lower
bounds; it cannot provide a lower bound as an unchecked certificate field. -/
theorem lower_of_checked (s : Source) (a : AreaData)
    (checked : areaCheck s a = true) {r : ℝ} (G : Geometry s r) :
    (lowerBound a : ℝ) < ConvexWindingArea.windingArea next (a.chordPrice : ℝ)
      (fun i : Fin s.boundary => G.point i.val) := by
  have hinput : inputCheck s a = true := (Bool.and_eq_true_iff.mp checked).1
  have hparts : s.check = true ∧
      (0 < a.grid ∧ work % a.grid = 0 ∧
        a.rodUnits.length = s.rods.length ∧ a.anchorUnits.length = s.boundary ∧
        (a.chordPrice = 0 ∨ (a.chordPrice = 14 / 25 ∧ s.boundary = 14))) ∧
      (RoundedSchur.WellFormed (input s a) ∧
        (∑ i, ∑ j, input s a i j) ≤ 2 * cost a ∧
        (∀ i j, input s a i j ≠ 0 →
          (i.val, j.val) ∈ s.rods ∨ (j.val, i.val) ∈ s.rods)) := by
    simpa only [inputCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hinput
  have hmode := hparts.2.1.2.2.2.2
  rcases s with ⟨b, centers, faces⟩
  change a.chordPrice = 0 ∨ (a.chordPrice = 14 / 25 ∧ b = 14) at hmode
  rcases hmode with hzero | ⟨hprice, rfl⟩
  · have hl := ConvexWindingBounds.area_lower next
      (fun i : Fin b => G.point i.val) (Geometry.angle G) (Geometry.gap G)
      (Geometry.anchor_binding G) (Geometry.angle_gap G)
      (Geometry.gap_mem G) (Geometry.gap_sum G)
    simpa only [lowerBound, hzero, ite_true, Rat.cast_zero,
      ConvexWindingArea.windingArea, zero_div, zero_mul, add_zero] using hl
  · have hl := ConvexWindingBounds.windingArea_lower next
      (fun i : Fin 14 => G.point i.val) (Geometry.angle G) (Geometry.gap G)
      (Geometry.anchor_binding G) (Geometry.angle_gap G) (Geometry.angle_cos_gap G)
      (Geometry.gap_mem G) (Geometry.gap_sum G)
    have hn : a.chordPrice ≠ 0 := by rw [hprice]; norm_num
    rw [lowerBound, ite_eq_right hn, hprice]
    exact hl

/-- A checked finite source excludes one complete physical assignment. -/
theorem excludes (record : Record) (checked : check record = true) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (G : Geometry record.source r) : False := by
  have hi := upper_of_checked record.source record.area checked G.point hr hrU
    G.rods (Geometry.anchor_unit G)
  have lo := lower_of_checked record.source record.area checked G
  exact (not_lt_of_ge hi.le) lo

theorem excludes_of_certified {s : Source} (certified : CertifiedSource s) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (G : Geometry s r) : False := by
  obtain ⟨record, hcheck, hsource⟩ := certified
  subst s
  exact excludes record hcheck hr hrU G

end
end DiskCovering.N23.AreaCertificate
