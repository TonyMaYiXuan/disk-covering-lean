module

public import DiskCovering.N30.Lower.B18.Four.Data
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.RodResponse
meta import DiskCovering.N30.Lower.B18.Four.Data
meta import DiskCovering.N30.Lower.Classification.UnifiedKernels.RodResponse

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice
open Energy.Graph (weightedEnergy)

open DiskCovering.Energy Energy.Graph
open scoped BigOperators

abbrev Bank := Fin 4
abbrev Wires (k : Bank) := Fin (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).rods.size
abbrev Chords (k : Bank) := Fin (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).supports.size

def rod (k : Bank) (i : Wires k) := (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).rods[i.val]
def term (k : Bank) (i : Chords k) := (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).supports[i.val]
def price (k : Bank) (i : Wires k) :=
  1000000 * (rod k i).price / (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).budget

def edges (k : Bank) (i : Wires k) : Fin 88 × Fin 88 :=
  (Fin.ofNat 88 (rod k i).src, Fin.ofNat 88 (rod k i).dst)

def first (a : ℕ) := a % 18
def steps (a : ℕ) := a / 18 + 1
def last (a : ℕ) := (first a + steps a) % 18

def pairs (k : Bank) (i : Chords k) : Fin 88 × Fin 88 :=
  (Fin.ofNat 88 (first (term k i).arc), Fin.ofNat 88 (last (term k i).arc))

def response (k : Bank) (i : Chords k) := (term k i).conduct

/-- Read each pivot sum once and reuse it for the entire elimination table. -/
private def eliminateTable {n : Nat} (t : Energy.Graph.RoundedSchur.Table) (p : Fin n)
    (denominator : Nat) : Energy.Graph.RoundedSchur.Table :=
  let W := Energy.Graph.RoundedSchur.tableView t
  Energy.Graph.RoundedSchur.tableOfMatrix (fun i j =>
    if i = p ∨ j = p ∨ i = j then 0 else W i j + W i p * W p j / denominator)

private def runSchur (n : Nat) : List Nat → Energy.Graph.RoundedSchur.Table → Option Energy.Graph.RoundedSchur.Table
  | [], t => some t
  | pivot :: rest, t =>
    if hp : pivot < n then
      let p : Fin n := ⟨pivot, hp⟩
      let denominator := Energy.Graph.RoundedSchur.total (Energy.Graph.RoundedSchur.tableView t) p
      if 0 < denominator then runSchur n rest (eliminateTable t p denominator) else none
    else none

private theorem runSchur_eq (n : Nat) (pivots : List Nat) (t : Energy.Graph.RoundedSchur.Table) :
    runSchur n pivots t = Energy.Graph.RoundedSchur.runIndicesTable (n := n) pivots t := by
  induction pivots generalizing t with
  | nil => rfl
  | cons pivot rest ih =>
    simp only [runSchur, Energy.Graph.RoundedSchur.runIndicesTable]
    split
    · split
      · exact ih _
      · rfl
    · rfl

def SchurValid (k : Bank) : Prop :=
  Energy.Graph.RoundedSchur.runIndicesTable (n := 88) (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).pivots
    (Energy.Graph.RoundedSchur.tableOfMatrix (Classification.UnifiedKernels.RodResponse.natEdgeNetwork (edges k) (price k))) =
    some (Energy.Graph.RoundedSchur.tableOfMatrix (Classification.UnifiedKernels.RodResponse.natEdgeNetwork (pairs k) (response k)))

instance (k : Bank) : Decidable (SchurValid k) := by
  unfold SchurValid
  infer_instance

private def checkSchur (k : Bank) : Bool :=
  decide (runSchur 88 (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).pivots
    (Energy.Graph.RoundedSchur.tableOfMatrix (Classification.UnifiedKernels.RodResponse.natEdgeNetwork (edges k) (price k))) =
    some (Energy.Graph.RoundedSchur.tableOfMatrix (Classification.UnifiedKernels.RodResponse.natEdgeNetwork (pairs k) (response k))))

theorem schur_valid : ∀ k : Bank, SchurValid k := by
  have checked : ∀ k : Bank, checkSchur k = true := by native_decide
  intro k
  have h := checked k
  unfold checkSchur at h
  rw [runSchur_eq] at h
  exact of_decide_eq_true h

theorem price_total : ∀ k : Bank, (∑ i, price k i) ≤ 1000000 := by native_decide

theorem energy_upper (k : Bank) (z : Fin 88 → Point) (r : ℝ)
    (original : ∀ i, sqDist (z (edges k i).1) (z (edges k i).2) ≤ r ^ 2) :
    weightedEnergy (pairs k) (fun i => (response k i : ℝ)) z ≤ 1000000 * r ^ 2 := by
  have bound := Classification.UnifiedKernels.RodResponse.weighted_response_le_budget
    (edges k) (price k) (pairs k) (response k) (DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.packet k).pivots
    (schur_valid k) z (fun _ => r ^ 2) original
  rw [← Finset.sum_mul] at bound
  have total : (∑ i, (price k i : ℝ)) ≤ 1000000 := by exact_mod_cast price_total k
  exact bound.trans (mul_le_mul_of_nonneg_right total (sq_nonneg r))

def turn (n : ℕ) : ℚ := (n : ℚ) / 1000000
def slope (s : DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.Support) : ℚ := (s.slope : ℚ) / 10^12
def intercept (s : DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.Support) : ℚ := (s.intercept : ℚ) / 10^18

def sample (i : ℕ) : Energy.Graph.RoundedSchurAngles.Sample :=
  let s := DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.samples[i]!
  ⟨turn s.tick, ⟨(s.sinLo : ℚ)/10^14, (s.sinHi : ℚ)/10^14⟩,
    ⟨(s.cosLo : ℚ)/10^14, (s.cosHi : ℚ)/10^14⟩⟩

def certificate (s : DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.Support) : Energy.Graph.RoundedSchurAngles.Certificate :=
  let p : Energy.Graph.RoundedSchurAngles.Piece := ⟨sample s.tangent, sample s.left, sample s.right⟩
  ⟨p, p, p⟩

def checkLine (s : DiskCovering.N30.Lower.B18.Four.B18Actual.FourData.Support) :=
  Energy.Graph.RoundedSchurAngles.check 1 (slope s) (intercept s) (turn s.lowerTick) (turn s.upperTick) (certificate s)

theorem line_checks : ∀ (k : Bank) (i : Chords k), checkLine (term k i) = true := by
  native_decide

theorem line_lower (k : Bank) (i : Chords k) {x : ℝ}
    (inside : (turn (term k i).lowerTick : ℝ) ≤ x ∧ x ≤ (turn (term k i).upperTick : ℝ)) :
    (slope (term k i) : ℝ) * x + (intercept (term k i) : ℝ) ≤ Energy.Graph.RoundedSchurAngles.energy 1 x :=
  by simpa only [Rat.cast_one] using
    Energy.Graph.RoundedSchurAngles.sound _ _ _ _ _ _ (line_checks k i) inside

end DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice
