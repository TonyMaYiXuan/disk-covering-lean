module

public import DiskCovering.Energy.Graph.GraphSchurElimination
public import DiskCovering.Energy.Graph.IntervalMatrixPositive
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-!
Exact, executable star elimination for the N21 residual networks.

Every matrix entry is rational.  The only input to the semantic theorem is
the actual finite edge list, its actual weights, and an entrywise comparison
with the result of the same elimination.  No real-valued premise is stored
in the certificate.  Isolated vertices are harmless: a nonpositive pivot is
left unchanged, and the final comparison still has to be checked.
-/

namespace DiskCovering.N21.Lower.Residual.Network
open Energy.Graph (edgeNetwork weightedEnergy weightedEnergy_le)

open scoped BigOperators
open DiskCovering.Energy Energy.Graph

abbrev Mat (n : ℕ) := Fin n → Fin n → ℚ

def Good {n : ℕ} (W : Mat n) : Prop :=
  (∀ i j, W i j = W j i) ∧ (∀ i, W i i = 0) ∧
    (∀ i j, 0 ≤ W i j)

instance {n : ℕ} (W : Mat n) : Decidable (Good W) := by
  unfold Good
  infer_instance

def total {n : ℕ} (W : Mat n) (p : Fin n) : ℚ := ∑ j, W p j

def edgeMatrix {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (weight : Fin e → ℚ) : Mat n := fun i j =>
  ∑ k, if (edges k).1 ≠ (edges k).2 then
    (if (edges k).1 = i ∧ (edges k).2 = j then weight k else 0) +
    (if (edges k).1 = j ∧ (edges k).2 = i then weight k else 0)
  else 0

def rawStep {n : ℕ} (W : Mat n) (p : Fin n) : Mat n :=
  let d := total W p
  fun i j => if i = p ∨ j = p ∨ i = j then 0
    else W i j + W i p * W p j / d

def step {n : ℕ} (W : Mat n) (p : Fin n) : Mat n :=
  if 0 < total W p then rawStep W p else W

def replay {n : ℕ} : List (Fin n) → Mat n → Mat n
  | [], W => W
  | p :: ps, W => replay ps (step W p)

/-- Cache one pivot total and its divided row before building the next
matrix.  Division is performed n times per pivot rather than once for
each matrix cell; the result still denotes exactly `step`. -/
def stepData {n : ℕ} (W : Mat n) (p : Fin n) : Array (Array ℚ) :=
  let d := total W p
  if 0 < d then
    let column := Array.ofFn (fun i => W i p)
    let row := Array.ofFn (fun j => W p j / d)
    Energy.Graph.IntervalMatrixPositive.matrixData fun i j =>
      if i = p ∨ j = p ∨ i = j then 0
      else W i j + column.getD i.val 0 * row.getD j.val 0
  else Energy.Graph.IntervalMatrixPositive.matrixData W

/-- The computational state is an array, rather than a matrix-shaped
function which can replay all earlier eliminations on every lookup. -/
def replayArray {n : ℕ} : List (Fin n) → Array (Array ℚ) → Array (Array ℚ)
  | [], a => a
  | p :: ps, a => replayArray ps
      (stepData (Energy.Graph.IntervalMatrixPositive.matrixRead 0 a) p)

theorem read_matrixData {n : ℕ} (W : Mat n) :
    (Energy.Graph.IntervalMatrixPositive.matrixRead 0
      (Energy.Graph.IntervalMatrixPositive.matrixData W) : Mat n) = W := by
  funext i j
  exact Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData 0 W i j

theorem read_stepData {n : ℕ} (W : Mat n) (p : Fin n) :
    (Energy.Graph.IntervalMatrixPositive.matrixRead 0 (stepData W p) : Mat n) = step W p := by
  funext i j
  by_cases hp : 0 < total W p
  · simp [stepData, step, hp, rawStep,
      Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData, mul_div_assoc]
  · simp [stepData, step, hp, Energy.Graph.IntervalMatrixPositive.matrixRead_matrixData]

/-- Every intermediate array denotes the original rational Schur replay.
This is uniform in the input matrix and the elimination order. -/
theorem replayArray_read {n : ℕ} (ps : List (Fin n))
    (a : Array (Array ℚ)) :
    (Energy.Graph.IntervalMatrixPositive.matrixRead 0 (replayArray ps a) : Mat n) =
      replay ps (Energy.Graph.IntervalMatrixPositive.matrixRead 0 a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
      rw [replayArray, ih, read_stepData]
      rfl

noncomputable def castMat {n : ℕ} (W : Mat n) : Fin n → Fin n → ℝ :=
  fun i j => (W i j : ℝ)

theorem edgeMatrix_cast {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (weight : Fin e → ℚ) :
    castMat (edgeMatrix edges weight) =
      Energy.Graph.edgeNetwork edges (fun k => (weight k : ℝ)) := by
  funext i j
  simp only [castMat, edgeMatrix, Energy.Graph.edgeNetwork, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

theorem rawStep_good {n : ℕ} {W : Mat n} (hW : Good W)
    (p : Fin n) (hp : 0 < total W p) : Good (rawStep W p) := by
  rcases hW with ⟨hs, hd, hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = p ∨ j = p ∨ i = j
    · have h' : j = p ∨ i = p ∨ j = i := by aesop
      simp only [rawStep, ite_eq_left h, ite_eq_left h']
    · have h' : ¬ (j = p ∨ i = p ∨ j = i) := by aesop
      simp only [rawStep, ite_eq_right h, ite_eq_right h']
      rw [hs j i, hs j p, hs p i]
      ring
  · intro i
    simp [rawStep]
  · intro i j
    unfold rawStep
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hn i j) (div_nonneg (mul_nonneg (hn i p) (hn p j)) hp.le)

theorem step_good {n : ℕ} {W : Mat n} (hW : Good W) (p : Fin n) :
    Good (step W p) := by
  unfold step
  split_ifs with hp
  · exact rawStep_good hW p hp
  · exact hW

theorem rawStep_cast {n : ℕ} (W : Mat n) (p : Fin n) :
    castMat (rawStep W p) = schurEliminate (castMat W) p := by
  funext i j
  simp only [rawStep, castMat, schurEliminate, networkTotal, total]
  split_ifs <;> simp [Rat.cast_sum]

theorem step_energy_le {n : ℕ} {W : Mat n} (hW : Good W)
    (p : Fin n) (z : Fin n → Point) :
    networkEnergy (castMat (step W p)) z ≤ networkEnergy (castMat W) z := by
  unfold step
  split_ifs with hp
  · rw [rawStep_cast]
    apply schurEliminate_energy_le
    · intro i j
      change (W i j : ℝ) = (W j i : ℝ)
      exact_mod_cast hW.1 i j
    · intro i
      change (W i i : ℝ) = 0
      exact_mod_cast hW.2.1 i
    · intro i j
      change (0 : ℝ) ≤ (W i j : ℝ)
      exact_mod_cast hW.2.2 i j
    · change 0 < ∑ j, (W p j : ℝ)
      exact_mod_cast hp
  · exact le_rfl

theorem replay_good {n : ℕ} (ps : List (Fin n)) {W : Mat n}
    (hW : Good W) : Good (replay ps W) := by
  induction ps generalizing W with
  | nil => exact hW
  | cons p ps ih => exact ih (step_good hW p)

theorem replay_energy_le {n : ℕ} (ps : List (Fin n)) {W : Mat n}
    (hW : Good W) (z : Fin n → Point) :
    networkEnergy (castMat (replay ps W)) z ≤ networkEnergy (castMat W) z := by
  induction ps generalizing W with
  | nil => exact le_rfl
  | cons p ps ih =>
      exact (ih (step_good hW p)).trans (step_energy_le hW p z)

theorem networkEnergy_mono {n : ℕ} {A B : Fin n → Fin n → ℝ}
    (h : ∀ i j, A i j ≤ B i j) (z : Fin n → Point) :
    networkEnergy A z ≤ networkEnergy B z := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right (h i j)
  unfold sqDist
  positivity

/-- The proposed lower response is checked against the actual eliminated
network.  `order` may be any finite sequence; soundness does not require
that the producer chose an efficient order or eliminated every free point. -/
structure Certificate (n e : ℕ) where
  edges : Fin e → Fin n × Fin n
  weight : Fin e → ℚ
  order : List (Fin n)
  lower : Mat n

def check {n e : ℕ} (c : Certificate n e) : Bool :=
  let weights := Array.ofFn c.weight
  let weight : Fin e → ℚ := fun k => weights.getD k.val 0
  let a := Energy.Graph.IntervalMatrixPositive.matrixData (edgeMatrix c.edges weight)
  let W : Mat n := Energy.Graph.IntervalMatrixPositive.matrixRead 0 a
  let result := replayArray c.order a
  let R : Mat n := Energy.Graph.IntervalMatrixPositive.matrixRead 0 result
  let lowerData := Energy.Graph.IntervalMatrixPositive.matrixData c.lower
  let L : Mat n := Energy.Graph.IntervalMatrixPositive.matrixRead 0 lowerData
  decide ((∀ k, 0 ≤ weight k) ∧ (∑ k, weight k = 1) ∧
    Good W ∧
    (∀ i j, 0 ≤ L i j) ∧
    (∀ i j, L i j ≤ R i j))

/-- An actual finite rational check implies the lower network energy bound
for every placement of the same physical vertices. -/
theorem sound {n e : ℕ} (c : Certificate n e) (hc : check c = true)
    (z : Fin n → Point) (t : ℝ)
    (hrods : ∀ k, sqDist (z (c.edges k).1) (z (c.edges k).2) ≤ t) :
    networkEnergy (castMat c.lower) z ≤ t := by
  have h : (∀ k, 0 ≤ c.weight k) ∧ (∑ k, c.weight k = 1) ∧
      Good (edgeMatrix c.edges c.weight) ∧
      (∀ i j, 0 ≤ c.lower i j) ∧
      (∀ i j, c.lower i j ≤ replay c.order (edgeMatrix c.edges c.weight) i j) := by
    have hw : (fun k : Fin e => (Array.ofFn c.weight).getD k.val 0) = c.weight := by
      funext k
      simp
    have hw_apply (k : Fin e) : (Array.ofFn c.weight).getD k.val 0 = c.weight k := by
      simp
    simpa only [check, hw, hw_apply, replayArray_read, read_matrixData,
      decide_eq_true_eq] using hc
  rcases h with ⟨hw, hs, hG, _, hl⟩
  calc
    _ ≤ networkEnergy (castMat (replay c.order (edgeMatrix c.edges c.weight))) z :=
      networkEnergy_mono (fun i j => by
        change (c.lower i j : ℝ) ≤ (replay c.order (edgeMatrix c.edges c.weight) i j : ℝ)
        exact_mod_cast hl i j) z
    _ ≤ networkEnergy (castMat (edgeMatrix c.edges c.weight)) z :=
      replay_energy_le c.order hG z
    _ = Energy.Graph.weightedEnergy c.edges (fun k => (c.weight k : ℝ)) z := by
      rw [edgeMatrix_cast, networkEnergy_edgeNetwork]
    _ ≤ t := Energy.Graph.weightedEnergy_le c.edges (fun k => (c.weight k : ℝ)) z t
      (fun k => by exact_mod_cast hw k) (by exact_mod_cast hs) hrods

/-- Equal rational edge matrices give the same energy on every placement.
Parallel edges are added and loops contribute zero, so this also transports
a response whose boundary labels have been identified. -/
theorem weightedEnergy_eq_of_edgeMatrix_eq {n e₁ e₂ : ℕ}
    (edges₁ : Fin e₁ → Fin n × Fin n) (weights₁ : Fin e₁ → ℚ)
    (edges₂ : Fin e₂ → Fin n × Fin n) (weights₂ : Fin e₂ → ℚ)
    (h : edgeMatrix edges₁ weights₁ = edgeMatrix edges₂ weights₂)
    (z : Fin n → Point) :
    weightedEnergy edges₁ (fun k => (weights₁ k : ℝ)) z =
      weightedEnergy edges₂ (fun k => (weights₂ k : ℝ)) z := by
  calc
    _ = networkEnergy (castMat (edgeMatrix edges₁ weights₁)) z := by
      rw [edgeMatrix_cast, networkEnergy_edgeNetwork]
    _ = networkEnergy (castMat (edgeMatrix edges₂ weights₂)) z := by rw [h]
    _ = _ := by rw [edgeMatrix_cast, networkEnergy_edgeNetwork]

/-- A single checked role network can serve many physical networks.  The
same map acts on every rod endpoint, face witness and boundary endpoint.
It need not be injective: zero steps and repeated physical owners are
handled by pulling back the one actual placement, not by choosing new
independent points.  Each use retains the role network's own checked
normalization and all its rods. -/
theorem sound_mapped_pairs {n m e p : ℕ}
    (c : Certificate n e) (hc : check c = true)
    (pairs : Fin p → Fin n × Fin n) (coefficients : Fin p → ℚ)
    (hlower : c.lower = edgeMatrix pairs coefficients)
    (φ : Fin n → Fin m) (z : Fin m → Point) (t : ℝ)
    (hrods : ∀ k,
      sqDist (z (φ (c.edges k).1)) (z (φ (c.edges k).2)) ≤ t) :
    weightedEnergy (fun k => (φ (pairs k).1, φ (pairs k).2))
      (fun k => (coefficients k : ℝ)) z ≤ t := by
  have h := sound c hc (fun i => z (φ i)) t hrods
  rw [hlower, edgeMatrix_cast, networkEnergy_edgeNetwork] at h
  exact h

theorem edgeMatrix_symmetric {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (weight : Fin e → ℚ) : ∀ i j, edgeMatrix edges weight i j = edgeMatrix edges weight j i := by
  intro i j
  unfold edgeMatrix
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> ring

theorem edgeMatrix_diagonal {n e : ℕ} (edges : Fin e → Fin n × Fin n)
    (weight : Fin e → ℚ) : ∀ i, edgeMatrix edges weight i i = 0 := by
  intro i
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : (edges k).1 = (edges k).2
  · simp only [h, ne_eq, not_true_eq_false, ite_false]
  · have hn : ¬ ((edges k).1 = i ∧ (edges k).2 = i) := by
      rintro ⟨ha,hb⟩
      exact h (ha.trans hb.symm)
    simp only [h, ne_eq, not_false_eq_true, ite_true, hn, ite_false, zero_add]

/-- Reconstruct a symmetric zero-diagonal network from a complete, unique
list of unordered pairs.  The finite pair-list obligation is independent
of every conductance and of every physical anchor identification. -/
theorem reconstruct_of_pairs {n p : ℕ} (pairs : Fin p → Fin n × Fin n)
    (ordered : ∀ k, (pairs k).1 < (pairs k).2)
    (complete : ∀ i j : Fin n, i < j → ∃! k, pairs k = (i,j))
    (W : Mat n) (hsym : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0) :
    edgeMatrix pairs (fun k => W (pairs k).1 (pairs k).2) = W := by
  have hself (k : Fin p) : (pairs k).1 ≠ (pairs k).2 := ne_of_lt (ordered k)
  have forward (i j : Fin n) (hij : i < j) :
      (∑ k, if (pairs k).1 = i ∧ (pairs k).2 = j then
        W (pairs k).1 (pairs k).2 else 0) = W i j := by
    obtain ⟨k,hk,hunique⟩ := complete i j hij
    rw [Finset.sum_eq_single k]
    · simp only [hk, and_self, ite_true]
    · intro b _ hbk
      have hn : ¬ ((pairs b).1 = i ∧ (pairs b).2 = j) := by
        rintro ⟨ha,hb⟩
        exact hbk (hunique b (Prod.ext ha hb))
      simp only [hn, ite_false]
    · intro hn
      exact (hn (Finset.mem_univ k)).elim
  have absent (i j : Fin n) (hij : ¬ i < j) :
      (∑ k, if (pairs k).1 = i ∧ (pairs k).2 = j then
        W (pairs k).1 (pairs k).2 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hn : ¬ ((pairs k).1 = i ∧ (pairs k).2 = j) := by
      rintro ⟨ha,hb⟩
      exact hij (ha ▸ hb ▸ ordered k)
    simp only [hn, ite_false]
  funext i j
  unfold edgeMatrix
  calc
    _ = ∑ k, ((if (pairs k).1 = i ∧ (pairs k).2 = j then
          W (pairs k).1 (pairs k).2 else 0) +
        (if (pairs k).1 = j ∧ (pairs k).2 = i then
          W (pairs k).1 (pairs k).2 else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact ite_eq_left (hself k)
    _ = (∑ k, if (pairs k).1 = i ∧ (pairs k).2 = j then
          W (pairs k).1 (pairs k).2 else 0) +
        (∑ k, if (pairs k).1 = j ∧ (pairs k).2 = i then
          W (pairs k).1 (pairs k).2 else 0) := Finset.sum_add_distrib
    _ = W i j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [forward i j hij, absent j i (not_lt_of_ge hij.le), add_zero]
      · subst j
        rw [absent i i (lt_irrefl i), zero_add, hdiag]
      · rw [absent i j (not_lt_of_ge hij.le), forward j i hij, zero_add, hsym]

end DiskCovering.N21.Lower.Residual.Network
