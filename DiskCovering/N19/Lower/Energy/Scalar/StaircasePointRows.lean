module

public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles
public import DiskCovering.N19.Lower.Energy.Scalar.StaircaseData
public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import DiskCovering.N19.Lower.Exact.CheckedRowPairs

@[expose] public section

/-!
Pure rational checking of the ORIGINAL staircase rows, including the true
concentric-circle potentials.  Parameters are computed from the original
role, majorant flag, anchor and radius endpoints.  They are not supplied by
the numerical witness.  Thus a witness cannot silently substitute a new
anchor, a different formula, or a smaller radial rectangle.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.StaircaseInput DiskCovering.N19.Lower.Energy.Scalar.StaircasePointCore DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles
open DiskCovering.Exact.Interval

structure CircleCertificate where
  upper : ℚ
  angle : AngleCertificate
  deriving DecidableEq, Repr

def circleRatio (q d : ℚ) : ℚ := (d ^ 2 + q ^ 2 - 1) / (2 * d * q)

def CircleFacts (q d : ℚ) (c : CircleCertificate) : Prop :=
  0 < q ∧ q ≤ 1 ∧ 0 < d ∧
  if d + q ≤ 1 then 1 ≤ c.upper
  else if 1 + q ≤ d then 0 ≤ c.upper
  else checkAngle .acos (pointBounds (circleRatio q d)) c.angle = true ∧ c.angle.upper ≤ c.upper

instance (q d : ℚ) (c : CircleCertificate) : Decidable (CircleFacts q d c) := by
  unfold CircleFacts
  infer_instance

def checkCircle (q d : ℚ) (c : CircleCertificate) : Bool := decide (CircleFacts q d c)

theorem circle_sound {q d : ℚ} {c : CircleCertificate}
    (hc : checkCircle q d c = true) :
    Geometry.Circle.CircleDiskCapacity.capacity (q : ℝ) (d : ℝ) ≤ (c.upper : ℝ) := by
  obtain ⟨hq, hq1, hd, hcase⟩ := (of_decide_eq_true hc : CircleFacts q d c)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hfull : d + q ≤ 1
  · simp only [hfull, ite_true] at hcase
    rw [Geometry.Circle.CircleDiskCapacity.capacity_full hqR hdR (by exact_mod_cast hfull)]
    exact_mod_cast hcase
  · simp only [hfull, ite_false] at hcase
    by_cases hempty : 1 + q ≤ d
    · simp only [hempty, ite_true] at hcase
      rw [Geometry.Circle.CircleDiskCapacity.capacity_empty hqR hdR (by exact_mod_cast hempty)]
      exact_mod_cast hcase
    · simp only [hempty, ite_false] at hcase
      have hv := angle_sound hcase.1 (pointBounds_contains (circleRatio q d))
      have hu : (c.angle.upper : ℝ) ≤ c.upper := by exact_mod_cast hcase.2
      apply le_trans ?_ hu
      simpa only [circleRatio, angleValue, Geometry.Circle.CircleDiskCapacity.capacity,
        Geometry.Circle.CircleDiskCapacity.width, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, one_pow] using hv

def tests : Family → List (ℚ × ℚ)
  | .b12k7 => [(1 / 10, 418 / 10000), (1 / 3, 990 / 10000), (7 / 10, 879 / 10000)]
  | .b13k5 => [(3 / 10, 1 / 25)]
  | .b12k6 => [(1 / 4, 24633 / 10^6), (2 / 5, 46726 / 10^6), (13 / 20, 51479 / 10^6)]

noncomputable def potentialList (ts : List (ℚ × ℚ)) (d : ℝ) : ℝ :=
  (ts.map (fun qw => (qw.2 : ℝ) * Geometry.Circle.CircleDiskCapacity.capacity (qw.1 : ℝ) d)).sum

noncomputable def potential (family : Family) (d : ℝ) : ℝ := potentialList (tests family) d

def coverageUpper : List (ℚ × ℚ) → List CircleCertificate → ℚ
  | [], _ => 0
  | _, [] => 0
  | qw :: ts, c :: cs => qw.2 * c.upper + coverageUpper ts cs

def checkCoverage (d : ℚ) : List (ℚ × ℚ) → List CircleCertificate → Bool
  | [], [] => true
  | qw :: ts, c :: cs => decide (0 ≤ qw.2) && checkCircle qw.1 d c && checkCoverage d ts cs
  | _, _ => false

theorem coverage_sound {d : ℚ} {ts : List (ℚ × ℚ)} {cs : List CircleCertificate}
    (hc : checkCoverage d ts cs = true) {x : ℝ} (hd : (d : ℝ) ≤ x) :
    potentialList ts x ≤ (coverageUpper ts cs : ℝ) := by
  induction ts generalizing cs with
  | nil => cases cs <;> simp_all [checkCoverage, coverageUpper, potentialList]
  | cons qw ts ih =>
      cases cs with
      | nil => simp [checkCoverage] at hc
      | cons c cs =>
          obtain ⟨hfirst, hrest⟩ := Bool.and_eq_true_iff.mp hc
          obtain ⟨hw, hcircle⟩ := Bool.and_eq_true_iff.mp hfirst
          have hwQ : 0 ≤ qw.2 := of_decide_eq_true hw
          have hwR : (0 : ℝ) ≤ qw.2 := by exact_mod_cast hwQ
          have hf : CircleFacts qw.1 d c := of_decide_eq_true hcircle
          have hq : (0 : ℝ) < qw.1 := by exact_mod_cast hf.1
          have hq1 : (qw.1 : ℝ) ≤ 1 := by exact_mod_cast hf.2.1
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hf.2.2.1
          have hmono := Geometry.Circle.CircleDiskCapacity.capacity_antitone hq hq1 hd0 hd
          have hterm := mul_le_mul_of_nonneg_left (hmono.trans (circle_sound hcircle)) hwR
          have htail := ih hrest
          simpa only [potentialList, List.map_cons, List.sum_cons, coverageUpper,
            Rat.cast_add, Rat.cast_mul] using add_le_add hterm htail

def checkEmpty (cutoff : ℚ) (ts : List (ℚ × ℚ)) : Bool :=
  ts.all (fun qw => decide (0 < qw.1 ∧ 0 ≤ qw.2 ∧ 1 + qw.1 ≤ cutoff))

theorem empty_sound {cutoff : ℚ} {ts : List (ℚ × ℚ)} (hc : checkEmpty cutoff ts = true)
    {x : ℝ} (hx : (cutoff : ℝ) ≤ x) : potentialList ts x = 0 := by
  unfold potentialList
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨qw, hqw, rfl⟩ := List.mem_map.mp hy
  have h := List.all_eq_true.mp hc qw hqw
  obtain ⟨hq, _hw, hfrom⟩ := of_decide_eq_true h
  have hqR : (0 : ℝ) < qw.1 := by exact_mod_cast hq
  have hfR : (1 : ℝ) + qw.1 ≤ cutoff := by exact_mod_cast hfrom
  have hx0 : 0 < x := by linarith
  rw [Geometry.Circle.CircleDiskCapacity.capacity_empty hqR hx0 (by linarith), mul_zero]

def coefficient : Family → CapacityRole → ℚ
  | .b13k5, .blockEndpoint => 2 / 5
  | .b13k5, .markedEndpoint => 3 / 5
  | _, _ => 1

def price : Family → CapacityRole → ℚ
  | .b12k7, _ => 7 / 2
  | .b13k5, .ordinaryEdge => 17 / 15
  | .b13k5, .blockEndpoint => 1 / 3
  | .b13k5, _ => 4 / 5
  | .b12k6, _ => 23093 / 10000

def intercept : Family → CapacityRole → ℚ
  | .b12k7, _ => 45183 / 100000
  | .b13k5, .ordinaryEdge => 6393 / 25000
  | .b13k5, .blockEndpoint => 12119 / 100000
  | .b13k5, _ => 10827 / 50000
  | .b12k6, .ordinaryEdge => 34879 / 100000
  | .b12k6, _ => 4481 / 10000

def roleKind (role : CapacityRole) (majorant : Bool) : Kind :=
  if majorant then (if role = .ordinaryEdge then .F else .G)
  else match role with
    | .ordinaryEdge => .E
    | .blockEndpoint | .linkedEndpoint => .EG
    | .markedEndpoint => .M

def cellParameters (role : CapacityRole) (row : Cell) : Parameters :=
  ⟨roleKind role row.majorant, row.anchor, row.range.upper, row.range.upper⟩

def tailParameters (role : CapacityRole) (row : Tail) : Parameters :=
  ⟨if role = .ordinaryEdge then .F else .G, row.anchor, 0, 0⟩

def rectangleParameters (row : RectangleRow) : Parameters :=
  ⟨match row.kind with | .EG => .EG | .M => .M | .N => .N,
    row.anchor, row.range.first.upper, row.range.second.upper⟩

structure RowCertificate where
  point : Certificate
  left : List CircleCertificate
  right : List CircleCertificate
  error : ℚ
  deriving DecidableEq, Repr

def checkCell (family : Family) (role : CapacityRole) (row : Cell) (c : RowCertificate) : Bool :=
  DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles.check (cellParameters role row) c.point &&
  checkCoverage row.range.lower (tests family) c.left &&
  decide (c.right = []) &&
  checkLine (coefficient family role) (price family role) (intercept family role)
    (coverageUpper (tests family) c.left) c.error (cellParameters role row) c.point

def checkTail (family : Family) (role : CapacityRole) (row : Tail) (c : RowCertificate) : Bool :=
  DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles.check (tailParameters role row) c.point &&
  checkEmpty row.from (tests family) && decide (c.left = [] ∧ c.right = []) &&
  checkLine (coefficient family role) (price family role) (intercept family role)
    0 c.error (tailParameters role row) c.point

def checkRectangle (row : RectangleRow) (c : RowCertificate) : Bool :=
  DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles.check (rectangleParameters row) c.point &&
  checkCoverage row.range.first.lower (tests .b12k6) c.left &&
  checkCoverage row.range.second.lower (tests .b12k6) c.right &&
  checkLine 1 (23093 / 10000) (4481 / 10000)
    (coverageUpper (tests .b12k6) c.left + coverageUpper (tests .b12k6) c.right)
    c.error (rectangleParameters row) c.point

theorem cell_sound {family : Family} {role : CapacityRole} {row : Cell} {c : RowCertificate}
    (hc : checkCell family role row c = true) {a d : ℝ}
    (ha : a ∈ targetDomain (cellParameters role row)) (hd : (row.range.lower : ℝ) ≤ d) :
    (coefficient family role : ℝ) * target (cellParameters role row) a +
      (price family role : ℝ) * a + potential family d ≤ (intercept family role : ℝ) := by
  obtain ⟨h123, hline⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h12, _hright⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hpoint, hcoverage⟩ := Bool.and_eq_true_iff.mp h12
  exact line_sound hpoint hline ha (coverage_sound hcoverage hd)

theorem tail_sound {family : Family} {role : CapacityRole} {row : Tail} {c : RowCertificate}
    (hc : checkTail family role row c = true) {a d : ℝ}
    (ha : a ∈ Set.Icc 0 A) (hd : (row.from : ℝ) ≤ d) :
    (coefficient family role : ℝ) * target (tailParameters role row) a +
      (price family role : ℝ) * a + potential family d ≤ (intercept family role : ℝ) := by
  obtain ⟨h123, hline⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h12, _hempty⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hpoint, hcoverage⟩ := Bool.and_eq_true_iff.mp h12
  have hdomain : a ∈ targetDomain (tailParameters role row) := by
    cases role <;> simpa [tailParameters, targetDomain] using ha
  apply line_sound hpoint hline hdomain
  have hzero := empty_sound hcoverage hd
  simpa only [potential, Rat.cast_zero] using hzero.le

theorem rectangle_sound {row : RectangleRow} {c : RowCertificate}
    (hc : checkRectangle row c = true) {a d z : ℝ}
    (ha : a ∈ DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles.linkedDomain (row.range.first.upper : ℝ) (row.range.second.upper : ℝ))
    (hd : (row.range.first.lower : ℝ) ≤ d) (hz : (row.range.second.lower : ℝ) ≤ z) :
    target (rectangleParameters row) a + (23093 / 10000 : ℝ) * a +
      (potential .b12k6 d + potential .b12k6 z) ≤ 4481 / 10000 := by
  obtain ⟨h123, hline⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h12, hright⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hpoint, hleft⟩ := Bool.and_eq_true_iff.mp h12
  have hdomain : a ∈ targetDomain (rectangleParameters row) := by
    cases h : row.kind <;> simp only [rectangleParameters, h, targetDomain]
    · exact ⟨ha.1, ha.2.1⟩
    · exact ⟨ha.1, ha.2.2⟩
    · exact ha
  have hresource := add_le_add (coverage_sound hleft hd) (coverage_sound hright hz)
  have hout := line_sound hpoint hline hdomain (by
    simpa only [Rat.cast_add] using hresource)
  simpa only [potential, Rat.cast_one, one_mul, Rat.cast_div, Rat.cast_ofNat] using hout

/-- Recursive checks compare against every original row, in source order.
Length mismatch is rejected rather than truncating a zip. -/
abbrev checkCells (family : Family) (role : CapacityRole) : List Cell → List RowCertificate → Bool :=
  DiskCovering.N19.Lower.Exact.IndexedBlocks.checkPairs (checkCell family role)

abbrev checkRectangles : List RectangleRow → List RowCertificate → Bool :=
  DiskCovering.N19.Lower.Exact.IndexedBlocks.checkPairs checkRectangle

theorem checked_cell {family : Family} {role : CapacityRole} {rows : List Cell} {cs : List RowCertificate}
    (hc : checkCells family role rows cs = true) {row : Cell} (hrow : row ∈ rows) :
    ∃ c, checkCell family role row c = true :=
  DiskCovering.N19.Lower.Exact.IndexedBlocks.exists_of_checkPairs hc hrow

theorem checked_rectangle {rows : List RectangleRow} {cs : List RowCertificate}
    (hc : checkRectangles rows cs = true) {row : RectangleRow} (hrow : row ∈ rows) :
    ∃ c, checkRectangle row c = true :=
  DiskCovering.N19.Lower.Exact.IndexedBlocks.exists_of_checkPairs hc hrow

end DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows
