module

public import DiskCovering.Energy.Graph.GraphSchurElimination
public import DiskCovering.Exact.Interval.GapAngleBox

@[expose] public section

/-! Exact rational Schur replay and its geometric semantics.  The input
contains rational graph weights and vertex numbers only.  All positivity,
symmetry, pivot and equality tests are executable finite rational tests. -/

namespace DiskCovering.N12.Lower.Residual
open Energy.Graph (edgeNetwork)
open scoped BigOperators
open DiskCovering

def QNetwork (n : ℕ) := Fin n → Fin n → ℚ

def networkValid {n : ℕ} (W : QNetwork n) : Bool :=
  haveI : DecidablePred (fun i : Fin n => ∀ j : Fin n, W i j = W j i) :=
    fun _ => Fintype.decidableForallFintype
  haveI : DecidablePred (fun i : Fin n => ∀ j : Fin n, 0 ≤ W i j) :=
    fun _ => Fintype.decidableForallFintype
  decide ((∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧
    (∀ i j, 0 ≤ W i j))

def qTotal {n : ℕ} (W : QNetwork n) (p : Fin n) : ℚ := ∑ i, W p i

def qSchur {n : ℕ} (W : QNetwork n) (p : Fin n) : QNetwork n :=
  let total := qTotal W p
  let inverse := total⁻¹
  fun i j => if i = p ∨ j = p ∨ i = j then 0
    else W i j + (W i p * W p j) * inverse

/-- Materialization prevents exponential reevaluation of a nested Schur
expression. Its extensional equality is proved, so this is only a computing
representation choice. -/
def freeze {n : ℕ} (W : QNetwork n) : QNetwork n :=
  let data := Array.ofFn (fun i : Fin n => Array.ofFn (fun j : Fin n => W i j))
  fun i j => ((data[i.val]?.getD #[])[j.val]?).getD 0

theorem freeze_eq {n : ℕ} (W : QNetwork n) : freeze W = W := by
  funext i j
  simp [freeze]

/-- Zero-degree vertices are skipped.  Their removal does not change an
energy, and a later support check tests that no free vertex survives. -/
def qEliminate {n : ℕ} (W : QNetwork n) (p : Fin n) : QNetwork n :=
  if qTotal W p = 0 then W else freeze (qSchur W p)

def replay {n : ℕ} (W : QNetwork n) : List (Fin n) → QNetwork n
  | [] => W
  | p :: ps => replay (qEliminate W p) ps

def replayCheck {n : ℕ} (W : QNetwork n) : List (Fin n) → Bool
  | [] => networkValid W
  | p :: ps => networkValid W &&
      decide (qTotal W p = 0 ∨ 0 < qTotal W p) &&
      replayCheck (qEliminate W p) ps

noncomputable def realNetwork {n : ℕ} (W : QNetwork n) : Fin n → Fin n → ℝ :=
  fun i j => (W i j : ℝ)

theorem networkValid_sound {n : ℕ} {W : QNetwork n}
    (h : networkValid W = true) :
    (∀ i j, realNetwork W i j = realNetwork W j i) ∧
    (∀ i, realNetwork W i i = 0) ∧
    (∀ i j, 0 ≤ realNetwork W i j) := by
  let : DecidablePred (fun i : Fin n => ∀ j : Fin n, W i j = W j i) :=
    fun _ => Fintype.decidableForallFintype
  let : DecidablePred (fun i : Fin n => ∀ j : Fin n, 0 ≤ W i j) :=
    fun _ => Fintype.decidableForallFintype
  unfold networkValid at h
  obtain ⟨hs,hd,hn⟩ := of_decide_eq_true h
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact congrArg ((↑) : ℚ → ℝ) (hs i j)
  · intro i
    simp only [realNetwork, hd i, Rat.cast_zero]
  · intro i j
    change (0 : ℝ) ≤ (W i j : ℝ)
    exact_mod_cast hn i j

theorem realNetwork_qSchur {n : ℕ} (W : QNetwork n) (p : Fin n) :
    realNetwork (qSchur W p) = Energy.Graph.schurEliminate (realNetwork W) p := by
  funext i j
  by_cases h : i = p ∨ j = p ∨ i = j
  · simp [qSchur, realNetwork, Energy.Graph.schurEliminate, h]
  · simp [qSchur, realNetwork, Energy.Graph.schurEliminate, qTotal,
      Energy.Graph.networkTotal, h, Rat.cast_sum, div_eq_mul_inv]

theorem qEliminate_energy_le {n : ℕ} (W : QNetwork n) (p : Fin n)
    (z : Fin n → Point) (hvalid : networkValid W = true)
    (hpivot : qTotal W p = 0 ∨ 0 < qTotal W p) :
    Energy.Graph.networkEnergy (realNetwork (qEliminate W p)) z ≤
      Energy.Graph.networkEnergy (realNetwork W) z := by
  by_cases hz : qTotal W p = 0
  · simp [qEliminate, hz]
  · have hp : 0 < qTotal W p := hpivot.resolve_left hz
    have hpR : 0 < Energy.Graph.networkTotal (realNetwork W) p := by
      have h : (0 : ℝ) < (qTotal W p : ℝ) := by exact_mod_cast hp
      simpa [qTotal, Energy.Graph.networkTotal, realNetwork] using h
    obtain ⟨hs,hd,hn⟩ := networkValid_sound hvalid
    rw [qEliminate, ite_eq_right hz, freeze_eq, realNetwork_qSchur]
    exact Energy.Graph.schurEliminate_energy_le _ _ _ hs hd hn hpR

/-- Every accepted rational elimination chain lowers the actual geometric
network energy for every position map, not merely for sampled anchors. -/
theorem replay_energy_le {n : ℕ} (W : QNetwork n) (ps : List (Fin n))
    (hcheck : replayCheck W ps = true) (z : Fin n → Point) :
    Energy.Graph.networkEnergy (realNetwork (replay W ps)) z ≤
      Energy.Graph.networkEnergy (realNetwork W) z := by
  induction ps generalizing W with
  | nil => exact le_rfl
  | cons p ps ih =>
      have hs : networkValid W = true ∧
          (qTotal W p = 0 ∨ 0 < qTotal W p) ∧
          replayCheck (qEliminate W p) ps = true := by
        simpa only [replayCheck, Bool.and_eq_true, decide_eq_true_eq,
          and_assoc] using hcheck
      exact (ih (qEliminate W p) hs.2.2).trans
        (qEliminate_energy_le W p z hs.1 hs.2.1)

def edgeNetworkQ {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (weight : Fin e → ℚ) : QNetwork n := fun i j =>
  ∑ k, if (edges k).1 ≠ (edges k).2 then
    (if (edges k).1 = i ∧ (edges k).2 = j then weight k else 0) +
    (if (edges k).1 = j ∧ (edges k).2 = i then weight k else 0)
  else 0

theorem realNetwork_edgeNetworkQ {n e : ℕ}
    (edges : Fin e → Fin n × Fin n) (weight : Fin e → ℚ) :
    realNetwork (edgeNetworkQ edges weight) =
      Energy.Graph.edgeNetwork edges (fun k => (weight k : ℝ)) := by
  funext i j
  simp only [realNetwork, edgeNetworkQ, Energy.Graph.edgeNetwork, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> push_cast <;> rfl

/-- A normalized nonnegative stress row bounds its geometric energy by
the common squared rod bound. -/
theorem network_energy_le_rod_bound {n e : ℕ}
    (edges : Fin e → Fin n × Fin n) (weight : Fin e → ℚ)
    (z : Fin n → Point) (s : ℝ)
    (hweights : (∀ k, 0 ≤ weight k) ∧ ∑ k, weight k = 1)
    (hrods : ∀ k, sqDist (z (edges k).1) (z (edges k).2) ≤ s^2) :
    Energy.Graph.networkEnergy (realNetwork (edgeNetworkQ edges weight)) z ≤ s^2 := by
  rw [realNetwork_edgeNetworkQ, Energy.Graph.networkEnergy_edgeNetwork]
  have hsum : (∑ k, (weight k : ℝ)) = 1 := by exact_mod_cast hweights.2
  calc
    _ ≤ ∑ k, (weight k : ℝ) * s^2 := by
      apply Finset.sum_le_sum
      intro k _
      have hk : (0 : ℝ) ≤ (weight k : ℝ) := by exact_mod_cast hweights.1 k
      exact mul_le_mul_of_nonneg_left (hrods k) hk
    _ = s^2 := by rw [← Finset.sum_mul, hsum, one_mul]

theorem replay_energy_le_rod_bound {n e : ℕ}
    (edges : Fin e → Fin n × Fin n) (weight : Fin e → ℚ)
    (ps : List (Fin n)) (z : Fin n → Point) (s : ℝ)
    (hcheck : replayCheck (edgeNetworkQ edges weight) ps = true)
    (hweights : (∀ k, 0 ≤ weight k) ∧ ∑ k, weight k = 1)
    (hrods : ∀ k, sqDist (z (edges k).1) (z (edges k).2) ≤ s^2) :
    Energy.Graph.networkEnergy (realNetwork (replay (edgeNetworkQ edges weight) ps)) z ≤ s^2 :=
  (replay_energy_le _ _ hcheck z).trans
    (network_energy_le_rod_bound edges weight z s hweights hrods)

end DiskCovering.N12.Lower.Residual
