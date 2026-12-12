module

public import DiskCovering.N29.Lower.Residual.Orbit00Data
public import DiskCovering.N29.Lower.Energy.SignedRoundedSchur
meta import DiskCovering.N29.Lower.Residual.Orbit00Data
meta import DiskCovering.N29.Lower.Energy.SignedRoundedSchur

@[expose] public section

/-! 85 original points: 17 actual anchors, 29 centers, 39 actual face witnesses.
The sign-free initial weights are rounded down in units of 2^(-64). -/
namespace DiskCovering.N29.Lower.Residual.Receiver00
open DiskCovering.Energy.Graph (edgeNetwork weightedEnergy)

open scoped BigOperators
open DiskCovering.Energy DiskCovering.Energy.Graph

abbrev Anchor := Fin 17
abbrev Node := Fin 85
abbrev Rod := Fin 151
abbrev PairIndex := Anchor × Anchor

def physicalEdge (e : Rod) := rods.get e
def anchor (i : Anchor) : Node := ⟨i.val, by omega⟩
def next (i : Anchor) : Anchor := i + 1
def responseEdge (p : PairIndex) := (anchor p.1, anchor p.2)

def scaledWeight (e : Rod) : Int :=
  ↑(rodPrice.get e * graphScale / denominator)

def keptWeight (p : PairIndex) : Int :=
  if p.1 < p.2 then (conductance.getD p.1.val #[]).getD p.2.val 0 else 0

/-- Finite graph representation with the same pair of orientations as edgeNetwork. -/
def graph {E : Type*} [Fintype E] (es : E → Node × Node) (w : E → Int)
    (i j : Node) : Int :=
  ∑ e, if (es e).1 ≠ (es e).2 then
    (if (es e).1 = i ∧ (es e).2 = j then w e else 0) +
    (if (es e).1 = j ∧ (es e).2 = i then w e else 0)
    else 0

theorem graph_cast {E : Type*} [Fintype E] (es : E → Node × Node) (w : E → Int) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix (graph es w) = edgeNetwork es (fun e => (w e : ℝ)) := by
  funext i j
  unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix graph edgeNetwork
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp only [Int.cast_add, Int.cast_zero]

def graphCertificate : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 85 where
  boundary := 17
  pivots := ((List.range 68).reverse.map (· + 17))
  input := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph physicalEdge scaledWeight)
  output := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph responseEdge keptWeight)

/-- Starting row, all 68 actual positive pivots and every terminal coefficient. -/
theorem graphCertificate_check : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 graphCertificate = true := by native_decide

theorem response_le_original (z : Node → Point) :
    weightedEnergy responseEdge (fun p => (keptWeight p : ℝ)) z ≤
      weightedEnergy physicalEdge (fun e => (scaledWeight e : ℝ)) z := by
  have hc := graphCertificate_check
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at hc
  have h := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound graphCertificate hc z z (fun _ _ => rfl)
  simpa only [graphCertificate, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix, graph_cast,
    networkEnergy_edgeNetwork] using h

def faceNode (f : Fin 39) : Node := ⟨46 + f.val, by omega⟩
def centerNode (v : Fin 29) : Node := ⟨17 + v.val, by omega⟩

def faceVertex (table : Vector (Fin 29 × Fin 29 × Fin 29) 39)
    (f : Fin 39) (slot : Fin 3) : Fin 29 :=
  let t := table.get f
  if slot = 0 then t.1 else if slot = 1 then t.2.1 else t.2.2

/-- Reconstruct each original rod from its face-slot or its handover/owner. -/
def edgeOfFaces (table : Vector (Fin 29 × Fin 29 × Fin 29) 39) (e : Rod) : Node × Node :=
  if h : e.val < 117 then
    let f : Fin 39 := ⟨e.val / 3, by omega⟩
    let k : Fin 3 := ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩
    (centerNode (faceVertex table f k), faceNode f)
  else
    let i : Anchor := ⟨(e.val-117)/2, by omega⟩
    let j := if (e.val-117) % 2 = 0 then i else next i
    (⟨29+j.val, by omega⟩, anchor i)

def labelledEdge := edgeOfFaces faces

theorem physicalEdge_identity : ∀ e, physicalEdge e = labelledEdge e := by native_decide

def price (i : Anchor) : ℚ := (anchorPrice.get i : ℚ) / denominator

def rodBudget : ℚ :=
  ((∑ e : Rod, (rodPrice.get e : ℚ)) / denominator) * endpoint^2

theorem budget_identity : rodBudget + (∑ i : Anchor, price i) = -strictMargin := by
  native_decide

theorem budget_neg : rodBudget + (∑ i : Anchor, price i) < 0 := by
  rw [budget_identity]
  decide +kernel

noncomputable def response (q : Anchor → Point) : ℝ :=
  ∑ p : PairIndex, ((keptWeight p : ℝ) / graphScale) * sqDist (q p.1) (q p.2)

/-- The same physical z supplies every face witness, center and retained anchor. -/
theorem response_bound {z : Node → Point} {r : ℝ} (hr : 0 ≤ r)
    (hU : r ≤ (endpoint : ℝ))
    (hrods : ∀ e : Rod, sqDist (z (labelledEdge e).1) (z (labelledEdge e).2) ≤ r^2) :
    response (fun i => z (anchor i)) ≤ (rodBudget : ℝ) := by
  have h := response_le_original z
  have hScale : (0 : ℝ) < graphScale := by norm_num [graphScale]
  have hDen : (0 : ℝ) < denominator := by norm_num [denominator]
  have hp (e : Rod) : (0 : ℝ) ≤ (scaledWeight e : ℝ) := by
    simp only [scaledWeight, Int.cast_natCast]
    exact Nat.cast_nonneg _
  have hf (e : Rod) : (scaledWeight e : ℝ) * (denominator : ℝ) ≤
      (rodPrice.get e : ℝ) * graphScale := by
    simp only [scaledWeight, Int.cast_natCast]
    exact_mod_cast Nat.div_mul_le_self (rodPrice.get e * graphScale) denominator
  have hs (e : Rod) : (scaledWeight e : ℝ) ≤
      (rodPrice.get e : ℝ) / denominator * graphScale := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hDen]
    exact hf e
  have hrad : r^2 ≤ (endpoint : ℝ)^2 := pow_le_pow_left₀ hr hU 2
  have hweight : weightedEnergy physicalEdge (fun e => (scaledWeight e : ℝ)) z ≤
      ∑ e : Rod, ((rodPrice.get e : ℝ) / denominator * graphScale) * (endpoint : ℝ)^2 := by
    apply Finset.sum_le_sum
    intro e _
    have hedge := hrods e
    rw [← physicalEdge_identity e] at hedge
    exact (mul_le_mul_of_nonneg_left (hedge.trans hrad)
      (hp e)).trans (mul_le_mul_of_nonneg_right (hs e) (sq_nonneg _))
  have hleft : response (fun i => z (anchor i)) * graphScale =
      weightedEnergy responseEdge (fun p => (keptWeight p : ℝ)) z := by
    unfold response weightedEnergy responseEdge
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    field_simp [ne_of_gt hScale]
  have hright : (∑ e : Rod,
      ((rodPrice.get e : ℝ) / denominator * graphScale) * (endpoint : ℝ)^2) =
      (rodBudget : ℝ) * graphScale := by
    simp only [rodBudget, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_pow, ← Finset.sum_mul, ← Finset.sum_div]
    ring
  apply (mul_le_mul_iff_left₀ hScale).mp
  rw [hleft, ← hright]
  exact h.trans hweight

end DiskCovering.N29.Lower.Residual.Receiver00
