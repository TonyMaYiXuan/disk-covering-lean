module

public import DiskCovering.N17.Lower.Classification.ActualScalarAlgebra
meta import DiskCovering.N17.Lower.Classification.ActualScalarAlgebra
public import DiskCovering.N17.Lower.Classification.ActualPriceGeometry
meta import DiskCovering.N17.Lower.Classification.ActualPriceGeometry

@[expose] public section

/-! From actual collar geometry to the 415 scalar dispatch rows.

The input below records the real boundary partition, five BII witnesses,
finite face-chain angle identities, and the geometric short-arc budgets.
It contains no F/G/Q price inequalities and no weighted-row validity
field. Its construction from a competitor is a separate topological
theorem: in particular `route_chain`, `fan_arc`, and `ear_arc` cannot be
obtained from `scalarCheck`.
-/

namespace DiskCovering.N17.Lower.Classification.ActualScalar
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.ActualPrice ActualPriceInput.ActualPrice DiskCovering.Geometry.Basic.AngleIncrement

noncomputable section

def responsibility (turn : ℕ → ℝ) (g : ℕ) : ℝ :=
  (turn (g + 1) - turn g) / (2 * Real.pi)

def increment (core : ℕ → Point) (i : ℕ) : ℝ :=
  signedIncrement (core i) (core ((i + 1) % 5)) / (2 * Real.pi)

def earResponsibility (turn : ℕ → ℝ) (m : ℕ) : ℝ :=
  sumOn (earBlock m) (responsibility turn)

/-- Geometric input in owner-start angle coordinates.  In the original
rod numbering anchor `j` is AFTER owner `j`; consequently a direct
`LiftedRealization` is shifted once before filling this record. -/
structure CollarGeometry (p : Parameter) (ρ : ℝ) where
  turn : ℕ → ℝ
  owner : ℕ → ℂ
  core : ℕ → Point
  witness : ℕ → ℂ
  radius_nonneg : 0 ≤ ρ
  radius_upper : ρ < (U : ℝ)
  parameter_mem : p ∈ domain
  period : turn 12 = turn 0 + 2 * Real.pi
  ordered : ∀ i j, i ≤ j → j ≤ 12 → turn i ≤ turn j
  arc_upper : ∀ g < 12, responsibility turn g ≤ (193 / 2000 : ℝ)
  anchor_left : ∀ g < 12, ‖pointComplex (circlePoint (turn g)) - owner g‖ ≤ ρ
  anchor_right : ∀ g < 12, ‖pointComplex (circlePoint (turn (g + 1))) - owner g‖ ≤ ρ
  first_rod : ∀ i < 5, ‖pointComplex (core i) - witness i‖ ≤ ρ
  second_rod : ∀ i < 5, ‖pointComplex (core ((i + 1) % 5)) - witness i‖ ≤ ρ
  guard_rod : ∀ i < 5, ‖witness i - owner (guard p i)‖ ≤ ρ
  winding : 1 ≤ sumOn (List.range 5) (increment core)
  route_chain : ∀ i len shift g₀ g₁,
    primitiveCheck p (.route i len shift g₀ g₁) = true →
    sumOn (List.range len) (fun j => increment core ((i + j) % 5)) =
      (Complex.arg (pointComplex (circlePoint (turn (g₀ + 1))) / owner g₀) -
        Complex.arg (pointComplex (core i) / owner g₀)) / (2 * Real.pi) +
      sumOn (List.range (shift - 1))
        (fun h => responsibility turn ((g₀ + h + 1) % 12)) +
      (Complex.arg (pointComplex (core ((i + len) % 5)) / owner g₁) -
        Complex.arg (pointComplex (circlePoint (turn g₁)) / owner g₁)) / (2 * Real.pi)
  fan_arc : ∀ i ns, primitiveCheck p (.fanArc i ns) = true →
    sumOn ns (responsibility turn) ≤ (3533 / 10000 : ℝ)
  ear_arc : ∀ m, m < 12 → m ∈ earMiddle p →
    sortedFace ((m + 11) % 12) m ((m + 1) % 12) ∈ fullFaces p →
    earResponsibility turn m ≤ (2037 / 10000 : ℝ)
  ear_anchors : ∀ i m, i < 5 → m < 12 → m ∈ earMiddle p →
    guard p i ∈ earBlock m → guard p i ≠ m →
    sortedFace ((m + 11) % 12) m ((m + 1) % 12) ∈ fullFaces p →
    ∃ θ₀ θ₁ : ℝ,
      Real.cos (θ₁ - θ₀) = Real.cos (2 * Real.pi * earResponsibility turn m) ∧
      ‖pointComplex (circlePoint θ₀) - owner (guard p i)‖ ≤ ρ ∧
      ‖pointComplex (circlePoint θ₁) - owner (guard p i)‖ ≤ 3 * ρ

private def actualGuardCheck : Bool := domain.all (fun p =>
  (List.range 5).all (fun i => decide (guard p i < 12)))

private theorem actualGuardCheck_true : actualGuardCheck = true := by native_decide

theorem guard_lt_of_mem {p : Parameter} (hp : p ∈ domain) {i : ℕ} (hi : i < 5) :
    guard p i < 12 := by
  have hp' := List.all_eq_true.mp actualGuardCheck_true p hp
  exact of_decide_eq_true (List.all_eq_true.mp hp' i (List.mem_range.mpr hi))

theorem sum_turn_difference (turn : ℕ → ℝ) (n : ℕ) :
    sumOn (List.range n) (fun j => turn (j + 1) - turn j) = turn n - turn 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, sumOn_append, ih]
      simp only [sumOn_cons, sumOn_nil, add_zero]
      ring

namespace CollarGeometry

variable {p : Parameter} {ρ : ℝ} (G : CollarGeometry p ρ)

def arc (g : ℕ) : ℝ := responsibility G.turn g
def delta (i : ℕ) : ℝ := increment G.core i
def window (i : ℕ) : ℝ := ownerWindow ‖G.owner (guard p i)‖

def column (j : ℕ) : ℝ :=
  if j < 12 then G.arc j
  else if j < 17 then G.delta (j - 12)
  else if j < 22 then G.window (j - 17)
  else 0

theorem column_arc {g : ℕ} (hg : g < 12) : G.column g = G.arc g := by simp [column, hg]

theorem column_delta {i : ℕ} (hi : i < 5) : G.column (12 + i) = G.delta i := by
  simp [column, show ¬12 + i < 12 by omega, show 12 + i < 17 by omega]

theorem column_window {i : ℕ} (hi : i < 5) : G.column (17 + i) = G.window i := by
  simp [column, show ¬17 + i < 12 by omega, show ¬17 + i < 17 by omega,
    show 17 + i < 22 by omega]

theorem column_zero {j : ℕ} (hj : 22 ≤ j) : G.column j = 0 := by
  simp [column, show ¬j < 12 by omega, show ¬j < 17 by omega, show ¬j < 22 by omega]

theorem arc_nonneg {g : ℕ} (hg : g < 12) : 0 ≤ G.arc g := by
  apply div_nonneg
  · exact sub_nonneg.mpr (G.ordered g (g + 1) (by omega) (by omega))
  · positivity

theorem arc_sum : sumOn (List.range 12) G.arc = 1 := by
  have he : G.arc = fun j => (2 * Real.pi)⁻¹ * (G.turn (j + 1) - G.turn j) := by
    funext j
    dsimp [arc, responsibility]
    ring
  rw [he, sumOn_mul, sum_turn_difference, G.period]
  field_simp [ne_of_gt Real.pi_pos]
  ring

theorem arc_bounds {g : ℕ} (hg : g < 12) :
    0 ≤ G.arc g ∧ G.arc g ≤ (193 / 2000 : ℝ) :=
  ⟨G.arc_nonneg hg, G.arc_upper g hg⟩

theorem arc_gap (g : ℕ) :
    G.turn (g + 1) - G.turn g = 2 * Real.pi * G.arc g := by
  dsimp [arc, responsibility]
  field_simp [ne_of_gt Real.pi_pos]

theorem point_close {i : ℕ} (hi : i < 5) :
    ‖pointComplex (G.core i) - G.owner (guard p i)‖ ≤ 2 * ρ := by
  have ht := norm_add_le (pointComplex (G.core i) - G.witness i)
    (G.witness i - G.owner (guard p i))
  have he : (pointComplex (G.core i) - G.witness i) +
      (G.witness i - G.owner (guard p i)) =
      pointComplex (G.core i) - G.owner (guard p i) := by ring
  rw [he] at ht
  linarith [G.first_rod i hi, G.guard_rod i hi]

theorem next_close {i : ℕ} (hi : i < 5) :
    ‖pointComplex (G.core ((i + 1) % 5)) - G.owner (guard p i)‖ ≤ 2 * ρ := by
  have ht := norm_add_le (pointComplex (G.core ((i + 1) % 5)) - G.witness i)
    (G.witness i - G.owner (guard p i))
  have he : (pointComplex (G.core ((i + 1) % 5)) - G.witness i) +
      (G.witness i - G.owner (guard p i)) =
      pointComplex (G.core ((i + 1) % 5)) - G.owner (guard p i) := by ring
  rw [he] at ht
  linarith [G.second_rod i hi, G.guard_rod i hi]

theorem route_bound {i len shift g₀ g₁ : ℕ}
    (hc : primitiveCheck p (.route i len shift g₀ g₁) = true) :
    sumOn (List.range len) (fun j => G.delta ((i + j) % 5)) ≤
      G.window i / 2 + G.window ((i + len - 1) % 5) / 2 +
      sumOn (List.range (shift - 1)) (fun h => G.arc ((g₀ + h + 1) % 12)) := by
  have h : i < 5 ∧ 2 ≤ len ∧ len ≤ 5 ∧ g₀ = guard p i ∧
      g₁ = guard p ((i + len - 1) % 5) ∧ 0 < shift ∧ shift < 12 ∧
      shift = (g₁ + 12 - g₀) % 12 := of_decide_eq_true hc
  have hg₀ : g₀ < 12 := by
    rw [h.2.2.2.1]
    exact guard_lt_of_mem G.parameter_mem h.1
  have hilast : (i + len - 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hg₁ : g₁ < 12 := by
    rw [h.2.2.2.2.1]
    exact guard_lt_of_mem G.parameter_mem hilast
  have hfirst := endpoint_window G.radius_nonneg G.radius_upper
    (pointComplex_circle_norm (G.turn (g₀ + 1))) (G.anchor_right g₀ hg₀)
    (by simpa only [h.2.2.2.1] using G.point_close h.1)
  have hend : (((i + len - 1) % 5) + 1) % 5 = (i + len) % 5 := by omega
  have hlast := endpoint_window G.radius_nonneg G.radius_upper
    (pointComplex_circle_norm (G.turn g₁)) (G.anchor_left g₁ hg₁)
    (by simpa only [h.2.2.2.2.1, hend] using G.next_close hilast)
  have hf := (le_abs_self _).trans hfirst
  have hl : Complex.arg (pointComplex (G.core ((i + len) % 5)) / G.owner g₁) -
      Complex.arg (pointComplex (circlePoint (G.turn g₁)) / G.owner g₁) ≤
      Real.pi * ownerWindow ‖G.owner g₁‖ := by
    have hb := (abs_le.mp hlast).1
    linarith
  have hfdiv := (div_le_div_of_nonneg_right hf (by positivity : 0 ≤ 2 * Real.pi))
  have hldiv := (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ 2 * Real.pi))
  have he (w : ℝ) : Real.pi * w / (2 * Real.pi) = w / 2 := by
    field_simp [ne_of_gt Real.pi_pos]
  rw [he] at hfdiv hldiv
  have hc' := G.route_chain i len shift g₀ g₁ hc
  change sumOn (List.range len) (fun j => G.delta ((i + j) % 5)) = _ at hc'
  dsimp [window, arc]
  rw [← h.2.2.2.1, ← h.2.2.2.2.1]
  linarith

theorem ear_nonneg {m : ℕ} (hm : m < 12) : 0 ≤ earResponsibility G.turn m := by
  dsimp [earResponsibility, earBlock, sumOn]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_nonneg (G.arc_nonneg (Nat.mod_lt _ (by norm_num)))
    (add_nonneg (G.arc_nonneg hm) (G.arc_nonneg (Nat.mod_lt _ (by norm_num))))

end CollarGeometry

deriving instance ReflBEq for PriceKind
deriving instance LawfulBEq for PriceKind

theorem priceLookup_spec (prices : List Price) (kind : PriceKind) (slope upper : ℚ)
    (h : priceLookup prices kind slope = some upper) :
    ∃ p ∈ prices, p.kind = kind ∧ p.price = slope ∧ p.upper = upper := by
  induction prices with
  | nil => simp [priceLookup] at h
  | cons p ps ih =>
      by_cases hp : (p.kind == kind && p.price == slope) = true
      · have hk : p.kind = kind := by
          exact eq_of_beq (Bool.and_eq_true_iff.mp hp).1
        have hs : p.price = slope := by
          simpa only [beq_iff_eq] using (Bool.and_eq_true_iff.mp hp).2
        have hu : p.upper = upper := by
          simpa [priceLookup, List.find?, hp] using h
        exact ⟨p, by simp, hk, hs, hu⟩
      · have ht : priceLookup ps kind slope = some upper := by
          simpa [priceLookup, List.find?, hp] using h
        obtain ⟨a, ha, hk, hs, hu⟩ := ih ht
        exact ⟨a, List.mem_cons_of_mem _ ha, hk, hs, hu⟩

theorem outerNeighbor_lt {p : Parameter} {i g : ℕ}
    (hg : g ∈ outerNeighbors p i) : g < 12 := by
  obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp hg
  exact of_decide_eq_true (List.mem_filter.mp hgf).2

theorem earBlock_lt {m j : ℕ} (hm : m < 12) (hj : j ∈ earBlock m) : j < 12 := by
  simp only [earBlock, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact Nat.mod_lt _ (by norm_num)
  · exact hm
  · exact Nat.mod_lt _ (by norm_num)

namespace CollarGeometry
open DiskCovering.Geometry.Basic (length)

variable {p : Parameter} {ρ : ℝ} (G : CollarGeometry p ρ)

theorem primitiveValue_f {i g : ℕ} (hi : i < 5) (hg : g < 12) (k : ℚ) :
    primitiveValue (.f i g k) G.column = (k : ℝ) * G.arc g + G.delta i := by
  simp only [primitiveValue, primitiveTerms, sparseValue, sumOn, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one, one_mul, add_zero]
  rw [G.column_arc hg, G.column_delta hi]

theorem primitiveValue_j {i g : ℕ} (hi : i < 5) (hg : g < 12) (k : ℚ) :
    primitiveValue (.j i g k) G.column = 2 * (k : ℝ) * G.arc g + G.window i := by
  simp only [primitiveValue, primitiveTerms, sparseValue, sumOn, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one, one_mul, add_zero,
    Rat.cast_mul, Rat.cast_ofNat]
  rw [G.column_arc hg, G.column_window hi]

theorem primitiveValue_route {i len shift g₀ g₁ : ℕ} (hi : i < 5) :
    primitiveValue (.route i len shift g₀ g₁) G.column =
      sumOn (List.range len) (fun j => G.delta ((i + j) % 5)) -
      G.window i / 2 - G.window ((i + len - 1) % 5) / 2 -
      sumOn (List.range (shift - 1)) (fun h => G.arc ((g₀ + h + 1) % 12)) := by
  have hd : sumOn (List.range len) (fun j => G.column (12 + (i + j) % 5)) =
      sumOn (List.range len) (fun j => G.delta ((i + j) % 5)) := by
    apply sumOn_congr
    intro j hj
    exact G.column_delta (Nat.mod_lt _ (by norm_num))
  have ha : sumOn (List.range (shift - 1)) (fun h => G.column ((g₀ + h + 1) % 12)) =
      sumOn (List.range (shift - 1)) (fun h => G.arc ((g₀ + h + 1) % 12)) := by
    apply sumOn_congr
    intro j hj
    exact G.column_arc (Nat.mod_lt _ (by norm_num))
  simp only [primitiveValue, primitiveTerms, sparseValue_append, sparseValue_map]
  rw [hd, ha]
  simp only [sparseValue, sumOn, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [G.column_window hi, G.column_window (Nat.mod_lt _ (by norm_num))]
  push_cast
  ring

theorem primitiveValue_fan {i : ℕ} {ns : List ℕ} (hns : ∀ j ∈ ns, j < 12) :
    primitiveValue (.fanArc i ns) G.column = sumOn ns G.arc := by
  change sparseValue (ns.map (fun j => (j, (1 : ℚ)))) G.column = _
  rw [sparseValue_map]
  simp only [Rat.cast_one, one_mul]
  exact sumOn_congr ns (fun j hj => G.column_arc (hns j hj))

theorem primitiveValue_q {i m : ℕ} (hi : i < 5) (hm : m < 12) (k : ℚ) :
    primitiveValue (.q i m k) G.column =
      (k : ℝ) * earResponsibility G.turn m + G.delta i := by
  have hs : sumOn (earBlock m) G.column = earResponsibility G.turn m := by
    exact sumOn_congr _ (fun j hj => G.column_arc (earBlock_lt hm hj))
  simp only [primitiveValue, primitiveTerms, sparseValue_append, sparseValue_map]
  rw [hs]
  simp only [sparseValue, sumOn, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Rat.cast_one, one_mul, add_zero]
  rw [G.column_delta hi]

theorem primitiveValue_ear {m : ℕ} (hm : m < 12) (block : List ℕ) :
    primitiveValue (.earArc m block) G.column = earResponsibility G.turn m := by
  change sparseValue ((earBlock m).map (fun j => (j, (1 : ℚ)))) G.column = _
  rw [sparseValue_map]
  simp only [Rat.cast_one, one_mul]
  exact sumOn_congr _ (fun j hj => G.column_arc (earBlock_lt hm hj))

/-- All six checked primitive kinds receive their actual continuous
meaning. The price rows are derived from real owner/witness geometry. -/
theorem primitive_bound (r : Primitive) (upper : ℚ)
    (hc : primitiveCheck p r = true)
    (hu : primitiveRhs actualPrices r = some upper) :
    primitiveValue r G.column ≤ (upper : ℝ) := by
  cases r with
  | f i g k =>
      have h : i < 5 ∧ g = guard p i ∧ 0 ≤ k := of_decide_eq_true hc
      rcases h with ⟨hi, rfl, hk⟩
      have hg := guard_lt_of_mem G.parameter_mem hi
      obtain ⟨price, hprice, hkind, hslope, hupper⟩ :=
        priceLookup_spec actualPrices .f k upper hu
      have hb := DiskCovering.N17.Lower.Classification.ActualPrice.f_primitive hprice hkind (G.witness i) (G.owner (guard p i))
        G.radius_nonneg G.radius_upper (G.arc_bounds hg) (G.arc_gap (guard p i))
        (G.anchor_left _ hg) (G.anchor_right _ hg)
        (G.first_rod i hi) (G.second_rod i hi) (G.guard_rod i hi)
      rw [hslope, hupper] at hb
      rw [G.primitiveValue_f hi hg]
      change G.delta i + (k : ℝ) * G.arc (guard p i) ≤ (upper : ℝ) at hb
      linarith
  | j i g k =>
      have h : i < 5 ∧ g = guard p i ∧ 0 ≤ k := of_decide_eq_true hc
      rcases h with ⟨hi, rfl, hk⟩
      have hg := guard_lt_of_mem G.parameter_mem hi
      obtain ⟨price, hprice, hkind, hslope, hupper⟩ :=
        priceLookup_spec actualPrices .g (1 + 2 * k) upper hu
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hslopeR : (price.price : ℝ) = 1 + 2 * (k : ℝ) := by exact_mod_cast hslope
      have hb := g_window_price hprice hkind (G.owner (guard p i)) hkR hslopeR
        ⟨(G.arc_bounds hg).1, (G.arc_bounds hg).2.trans (by norm_num)⟩
        (G.arc_gap (guard p i)) ((G.anchor_left _ hg).trans G.radius_upper.le)
        ((G.anchor_right _ hg).trans G.radius_upper.le)
      rw [hupper] at hb
      rw [G.primitiveValue_j hi hg]
      change G.window i + 2 * (k : ℝ) * G.arc (guard p i) ≤ (upper : ℝ) at hb
      linarith
  | route i len shift g₀ g₁ =>
      have h : i < 5 ∧ 2 ≤ len ∧ len ≤ 5 ∧ g₀ = guard p i ∧
          g₁ = guard p ((i + len - 1) % 5) ∧ 0 < shift ∧ shift < 12 ∧
          shift = (g₁ + 12 - g₀) % 12 := of_decide_eq_true hc
      have hu' : upper = 0 := (Option.some.inj hu).symm
      rw [hu', G.primitiveValue_route h.1]
      have hb := G.route_bound hc
      norm_num
      linarith
  | fanArc i ns =>
      have hs := (Bool.and_eq_true_iff.mp hc).2
      have hns : ∀ j ∈ ns, j < 12 := by
        intro j hj
        have hm : j ∈ outerNeighbors p i := by
          simpa only [List.contains_iff_mem] using List.all_eq_true.mp hs j hj
        exact outerNeighbor_lt hm
      have hu' : upper = 3533 / 10000 := (Option.some.inj hu).symm
      rw [hu', G.primitiveValue_fan hns]
      norm_num
      exact G.fan_arc i ns hc
  | q i m k =>
      have h : i < 5 ∧ 0 < k ∧ m < 12 ∧ m ∈ earMiddle p ∧
          guard p i ∈ earBlock m ∧ guard p i ≠ m ∧
          sortedFace ((m + 11) % 12) m ((m + 1) % 12) ∈ fullFaces p :=
        of_decide_eq_true hc
      obtain ⟨price, hprice, hkind, hslope, hupper⟩ :=
        priceLookup_spec actualPrices .q k upper hu
      obtain ⟨θ₀, θ₁, hcos, hnear, hfar⟩ := G.ear_anchors i m h.1 h.2.2.1
        h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
      have hh : 0 ≤ earResponsibility G.turn m ∧
          earResponsibility G.turn m ≤ (2037 / 10000 : ℝ) :=
        ⟨G.ear_nonneg h.2.2.1, G.ear_arc m h.2.2.1 h.2.2.2.1 h.2.2.2.2.2.2⟩
      have hb := q_primitive_of_cos hprice hkind (G.witness i) (G.owner (guard p i))
        G.radius_nonneg G.radius_upper hh hcos hnear hfar
        (G.first_rod i h.1) (G.second_rod i h.1) (G.guard_rod i h.1)
      rw [hslope, hupper] at hb
      rw [G.primitiveValue_q h.1 h.2.2.1]
      change G.delta i + (k : ℝ) * earResponsibility G.turn m ≤ (upper : ℝ) at hb
      linarith
  | earArc m block =>
      have h : m < 12 ∧ m ∈ earMiddle p ∧ block.length = 3 ∧
          block.toFinset = (earBlock m).toFinset ∧
          sortedFace ((m + 11) % 12) m ((m + 1) % 12) ∈ fullFaces p :=
        of_decide_eq_true hc
      have hu' : upper = 2037 / 10000 := (Option.some.inj hu).symm
      rw [hu', G.primitiveValue_ear h.1]
      norm_num
      exact G.ear_arc m h.1 h.2.1 h.2.2.2.2

include G in
/-- The literal scalar check now contradicts genuine collar geometry.
No separate hypothesis asserting the validity of its scalar rows remains. -/
theorem scalarCheck_excludes (role : ScalarCertificate) (edgeShift ownerShift : ℕ) (reflected : Bool)
    (hc : scalarCheck actualPrices p role edgeShift ownerShift reflected = true) : False := by
  apply scalarCheck_algebra actualPrices p role edgeShift ownerShift reflected hc G.column
    (fun j hj => G.column_zero hj)
  · intro j hj
    rw [G.column_arc hj]
    exact G.arc_bounds hj
  · calc
      sumOn (List.range 12) G.column = sumOn (List.range 12) G.arc := by
        exact sumOn_congr _ (fun j hj => G.column_arc (List.mem_range.mp hj))
      _ = 1 := G.arc_sum
  · have he : sumOn (List.range 5) (fun j => G.column (12 + j)) =
        sumOn (List.range 5) G.delta := by
      exact sumOn_congr _ (fun j hj => G.column_delta (List.mem_range.mp hj))
    rw [he]
    exact G.winding
  · intro t ht
    have h := hc
    simp only [scalarCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    have hall : (mappedTerms role edgeShift ownerShift reflected).all
        (fun t => decide (0 < t.weight) && primitiveCheck p t.row &&
          (primitiveRhs actualPrices t.row).isSome) = true := by tauto
    have hs := List.all_eq_true.mp hall t ht
    have hrow : primitiveCheck p t.row = true := by
      simp only [Bool.and_eq_true] at hs
      tauto
    have hsome : (primitiveRhs actualPrices t.row).isSome = true :=
      (Bool.and_eq_true_iff.mp hs).2
    cases hu : primitiveRhs actualPrices t.row with
    | none => simp [hu] at hsome
    | some upper =>
        simpa only [hu, Option.getD_some] using G.primitive_bound t.row upper hrow hu

end CollarGeometry

end
end DiskCovering.N17.Lower.Classification.ActualScalar
