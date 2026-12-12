module

public import DiskCovering.Energy.Graph.GraphEnergy
public import DiskCovering.Geometry.Rod.IndexedRodTable
public import Mathlib.Tactic
public import DiskCovering.Energy.Analytic.AnchoredTaylor
public import DiskCovering.Exact.Interval.GapAngleBox
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Energy.Graph.GramDomination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Energy.Harmonic.DirichletResponse
public import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique

@[expose] public section

section
/-! The actual 93-rod candidate network. The 21 triples are fixed directly by the
exact certificate input. In Lean the triples themselves, not their digest or
count, determine every rod endpoint. All three rods at a face use one
common physical witness. No symmetry is assumed of a realization. -/
namespace DiskCovering.N27.Lower.Candidate
open Energy.Graph (weightedEnergy weightedEnergy_le)
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)
open scoped BigOperators

abbrev Anchor := Fin 15
abbrev Center := Fin 27
abbrev Face := Fin 21
abbrev Vertex := Anchor ⊕ (Center ⊕ Face)
abbrev Rod := (Anchor × Fin 2) ⊕ (Face × Fin 3)

def faceCorner : Face → Fin 3 → Center := (fun | 0 => ![0, 14, 18] | 1 => ![0, 18, 19] | 2 => ![1, 2, 20] | 3 => ![1, 19, 20] | 4 => ![3, 20, 21] | 5 => ![4, 5, 21] | 6 => ![5, 21, 22] | 7 => ![6, 7, 23] | 8 => ![6, 22, 23] | 9 => ![8, 23, 24] | 10 => ![9, 10, 24] | 11 => ![10, 24, 25] | 12 => ![11, 12, 26] | 13 => ![11, 25, 26] | 14 => ![13, 18, 26] | 15 => ![15, 16, 19] | 16 => ![15, 17, 25] | 17 => ![15, 18, 26] | 18 => ![16, 17, 22] | 19 => ![16, 20, 21] | _ => ![17, 23, 24])

def nextOwner (i : Anchor) : Anchor :=
  ⟨(i.val + 1) % 15, Nat.mod_lt _ (by decide)⟩

def owner (i : Anchor) : Center := ⟨i.val, by omega⟩

def boundaryCenter (i : Anchor) (j : Fin 2) : Center :=
  if j = 0 then owner i else owner (nextOwner i)

def endpoints : Rod → Vertex × Vertex
  | .inl (i, j) => (.inl i, .inr (.inl (boundaryCenter i j)))
  | .inr (f, j) => (.inr (.inr f), .inr (.inl (faceCorner f j)))

-- Keep the original names used by the response certificates. The numerical
-- row is defined with the physical network so both consumers use this input.
namespace Response

def vertexIndex : Vertex → Fin 63
  | .inl i => Fin.castAdd 48 i
  | .inr (.inl i) => Fin.natAdd 15 (Fin.castAdd 21 i)
  | .inr (.inr f) => Fin.natAdd 15 (Fin.natAdd 27 f)

def vertexAtIndex (v : Fin 63) : Vertex :=
  Fin.addCases Sum.inl
    (fun j => Sum.inr (Fin.addCases Sum.inl Sum.inr j)) v

@[simp] theorem vertexAtIndex_vertexIndex (v : Vertex) :
    vertexAtIndex (vertexIndex v) = v := by
  rcases v with i | (i | f) <;> simp [vertexIndex, vertexAtIndex]

@[simp] theorem vertexIndex_vertexAtIndex (v : Fin 63) :
    vertexIndex (vertexAtIndex v) = v := by
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i; simp [vertexIndex, vertexAtIndex]
  · intro j
    refine Fin.addCases (m := 27) (n := 21) ?_ ?_ j
    · intro i; simp [vertexIndex, vertexAtIndex]
    · intro f; simp [vertexIndex, vertexAtIndex]

theorem vertexIndex_injective : Function.Injective vertexIndex := by
  intro u v h
  simpa using congrArg vertexAtIndex h

@[simp] theorem vertexIndex_eq (u v : Vertex) : vertexIndex u = vertexIndex v ↔ u = v :=
  vertexIndex_injective.eq_iff

/-- Index the endpoints of the original rod in the anchor, center, face order. -/
def indexedEndpoints (e : Rod) : Fin 63 × Fin 63 :=
  (vertexIndex (endpoints e).1, vertexIndex (endpoints e).2)

end Response

/-- Centers, anchors, and face witnesses belong to one realization. -/
structure Realization where
  anchors : Anchor → Point
  centers : Center → Point
  witnesses : Face → Point

namespace Realization

def position (p : Realization) : Vertex → Point
  | .inl i => p.anchors i
  | .inr (.inl i) => p.centers i
  | .inr (.inr f) => p.witnesses f

end Realization

namespace Response

noncomputable def indexedPosition (p : Realization) (v : Fin 63) : Point :=
  p.position (vertexAtIndex v)

private def indexedFaces : List (Fin 3 → Center) := List.ofFn faceCorner

private def faceSites (face : Fin 3 → Center) : List ℕ :=
  List.ofFn fun j => (face j).val

/-- The original rod order is kept. Each numbered row belongs to the common
incidence table, whose enumeration order is immaterial for this check. -/
private theorem indexedEndpoints_mem : ∀ e : Rod,
    ((indexedEndpoints e).1.val, (indexedEndpoints e).2.val) ∈
      Geometry.Rod.IndexedRodTable.orderedEdges 15 27 indexedFaces faceSites Prod.mk := by
  decide +kernel

end Response

namespace Realization

/-- Exactly the geometrical common-witness hypotheses needed by the
candidate topology; the boundary angles are unrestricted here. -/
def Admissible (p : Realization) (s : ℝ) : Prop :=
  (∀ i, sqDist (p.anchors i) (p.centers (owner i)) ≤ s^2 ∧
    sqDist (p.anchors i) (p.centers (owner (nextOwner i))) ≤ s^2) ∧
  (∀ f j, sqDist (p.witnesses f) (p.centers (faceCorner f j)) ≤ s^2)

/-- Separate accessors to ease transport from an arbitrary strict cover. -/
theorem admissible_of_rods (p : Realization) (s : ℝ)
    (ha : ∀ i j, sqDist (p.anchors i) (p.centers (boundaryCenter i j)) ≤ s^2)
    (hf : ∀ f j, sqDist (p.witnesses f) (p.centers (faceCorner f j)) ≤ s^2) :
    p.Admissible s := by
  constructor
  · intro i
    constructor
    · simpa [boundaryCenter] using ha i 0
    · simpa [boundaryCenter] using ha i 1
  · exact hf

theorem rod_bound {p : Realization} {s : ℝ} (h : p.Admissible s) (e : Rod) :
    sqDist (p.position (endpoints e).1) (p.position (endpoints e).2) ≤ s^2 := by
  let node (v : ℕ) := if hv : v < 63 then DiskCovering.N27.Lower.Candidate.Response.indexedPosition p ⟨v, hv⟩ else (0, 0)
  have atVertex (v : Vertex) : node (DiskCovering.N27.Lower.Candidate.Response.vertexIndex v).val = p.position v := by
    simp only [node, dite_eq_left (DiskCovering.N27.Lower.Candidate.Response.vertexIndex v).isLt, DiskCovering.N27.Lower.Candidate.Response.indexedPosition]
    exact congrArg p.position (DiskCovering.N27.Lower.Candidate.Response.vertexAtIndex_vertexIndex v)
  have anchor (i : Anchor) : node i.val = p.anchors i := atVertex (.inl i)
  have center (i : Center) : node (15 + i.val) = p.centers i := atVertex (.inr (.inl i))
  have witness (f : Face) : node (15 + 27 + f.val) = p.witnesses f := by
    simpa only [DiskCovering.N27.Lower.Candidate.Response.vertexIndex, Fin.val_natAdd, Nat.add_assoc, position] using
      atVertex (.inr (.inr f))
  have length_le_abs {a b : Point} (h : sqDist a b ≤ s^2) :
      length (vsub a b) ≤ |s| := by
    apply length_le_of_sq_le (abs_nonneg s)
    change sqDist a b ≤ |s|^2
    simpa only [sq_abs] using h
  have hlength := Geometry.Rod.IndexedRodTable.length_le 15 27 DiskCovering.N27.Lower.Candidate.Response.indexedFaces DiskCovering.N27.Lower.Candidate.Response.faceSites
    Prod.mk node |s| (fun _ _ => rfl)
    (fun i => by
      change length (vsub (node i.val) (node (15 + (owner i).val))) ≤ |s|
      rw [anchor i, center (owner i)]
      exact length_le_abs (h.1 i).1)
    (fun i => by
      change length (vsub (node i.val) (node (15 + (owner (nextOwner i)).val))) ≤ |s|
      rw [anchor i, center (owner (nextOwner i))]
      exact length_le_abs (h.1 i).2)
    (fun i v hv => by
      let f : Face := ⟨i.val, by simpa [DiskCovering.N27.Lower.Candidate.Response.indexedFaces] using i.isLt⟩
      have row : DiskCovering.N27.Lower.Candidate.Response.indexedFaces[i] = faceCorner f := by
        have hi : i.val < (List.ofFn faceCorner).length := i.isLt
        exact List.getElem_ofFn hi
      rw [row] at hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      rw [witness f, center (faceCorner f j)]
      exact length_le_abs (h.2 f j))
    ((Geometry.Rod.IndexedRodTable.mem_orderedEdges _ _ _ _ _ _).mp (DiskCovering.N27.Lower.Candidate.Response.indexedEndpoints_mem e))
  change length (vsub (node (DiskCovering.N27.Lower.Candidate.Response.vertexIndex (endpoints e).1).val)
    (node (DiskCovering.N27.Lower.Candidate.Response.vertexIndex (endpoints e).2).val)) ≤ |s| at hlength
  simp only [atVertex] at hlength
  change sqNorm (vsub (p.position (endpoints e).1) (p.position (endpoints e).2)) ≤ s^2
  rw [← length_sq, ← sq_abs s]
  exact pow_le_pow_left₀ (length_nonneg _) hlength 2

noncomputable def energy (p : Realization) (w : Rod → ℝ) : ℝ :=
  weightedEnergy endpoints w p.position

/-- A normalized nonnegative actual 93-rod stress yields E ≤ s².
This works for arbitrary nonsymmetric center positions. In particular,
independently chosen witnesses for different arms cannot satisfy this
interface: every face has a single `p.witnesses f`. -/
theorem energy_le_sq {p : Realization} {s : ℝ} (h : p.Admissible s)
    (w : Rod → ℝ) (hw : ∀ e, 0 ≤ w e) (hnorm : ∑ e, w e = 1) :
    p.energy w ≤ s^2 :=
  weightedEnergy_le endpoints w p.position (s^2) hw hnorm (rod_bound h)

/-- This final algebraic implication requires an actual lower-energy
proof. It does not declare that a given unverified stress is valid. -/
theorem radius_le_of_energy_lower {p : Realization} {r s : ℝ}
    (_hr : 0 ≤ r) (hs : 0 ≤ s) (h : p.Admissible s)
    (w : Rod → ℝ) (hw : ∀ e, 0 ≤ w e) (hnorm : ∑ e, w e = 1)
    (hlower : r^2 ≤ p.energy w) : r ≤ s := by
  have hupper := energy_le_sq h w hw hnorm
  nlinarith

end Realization

/-- A finite structural check of actual triples; no geometric conclusion
is encoded in this Boolean. -/
def checkTopology : Bool :=
  decide (Function.Injective faceCorner) &&
    decide (∀ f, Function.Injective (faceCorner f))

theorem checkTopology_eq_true : checkTopology = true := by decide

theorem faceCorner_injective : Function.Injective faceCorner := by
  have h : Function.Injective faceCorner ∧
      (∀ f, Function.Injective (faceCorner f)) := by
    simpa only [checkTopology, Bool.and_eq_true, decide_eq_true_eq]
      using checkTopology_eq_true
  exact h.1

theorem corners_distinct (f : Face) : Function.Injective (faceCorner f) := by
  have h : Function.Injective faceCorner ∧
      (∀ f, Function.Injective (faceCorner f)) := by
    simpa only [checkTopology, Bool.and_eq_true, decide_eq_true_eq]
      using checkTopology_eq_true
  exact h.2 f

theorem vertex_card : Fintype.card Vertex = 63 := by decide
theorem rod_card : Fintype.card Rod = 93 := by decide



end DiskCovering.N27.Lower.Candidate
end

section
/-!
# The full closed candidate angle domain

This is the continuous soundness layer for the actual 105 pair bounds and
14-dimensional rational matrix.  It keeps one common vector of fifteen
gaps, their exact sum `2*pi`, one common root angle vector, and the exact
zero angular gradient.  None of those equalities is replaced by interval
overlap.  The source-specific root stress and Schur identities must still
be supplied when applying `radius_lower_of_full_angle_support`.
-/
namespace DiskCovering.N27.Lower.Candidate.FullAngle

open scoped BigOperators
open DiskCovering.Exact Exact.Interval Exact.Certificate

def gapCap : ℚ := 465791 / 1000000
def margin : ℚ := 1 / 100000
def piLo : ℚ := 3141592653589 / 1000000000000
def piHi : ℚ := 314159265359 / 100000000000

theorem pi_bounds : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ) := by
  constructor
  · have h := Real.pi_gt_d20
    norm_num [piLo] at ⊢
    linarith
  · have h := Real.pi_lt_d20
    norm_num [piHi] at ⊢
    linarith

def gapBox : GapAngleBox 15 := ⟨fun _ => 0, fun _ => gapCap⟩

noncomputable section

/-- This is the whole closed angle polytope, not a neighborhood of the root. -/
def FullDomain (g : Fin 15 → ℝ) : Prop :=
  (∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ)) ∧ ∑ i, g i = 2 * Real.pi

def angles (g : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  Exact.Interval.GapAngleBox.segmentSumR g 0 i.val

@[simp] theorem angles_zero (g : Fin 15 → ℝ) : angles g 0 = 0 := by
  change (∑ k : Fin 15, if 0 ≤ k.val ∧ k.val < 0 then g k else 0) = 0
  simp

/-- The variables of every pair are differences of one shared angle vector. -/
theorem angles_sub {g : Fin 15 → ℝ} {i j : Fin 15} (hij : i < j) :
    angles g j - angles g i = Exact.Interval.GapAngleBox.segmentSumR g i.val j.val := by
  unfold angles Exact.Interval.GapAngleBox.segmentSumR
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  change (if 0 ≤ k.val ∧ k.val < j.val then g k else 0) -
      (if 0 ≤ k.val ∧ k.val < i.val then g k else 0) =
    (if i.val ≤ k.val ∧ k.val < j.val then g k else 0)
  have h := hij
  change i.val < j.val at h
  by_cases hi : k.val < i.val
  · have hj : k.val < j.val := lt_trans hi h
    have hni : ¬ i.val ≤ k.val := by omega
    simp [hi, hj, hni]
  · by_cases hj : k.val < j.val
    · have hik : i.val ≤ k.val := by omega
      simp [hi, hj, hik]
    · simp [hi, hj]

end

/-- Each rational field is checked arithmetically; its enclosure of the
actual root or conductance is kept as a separate real statement. -/
structure PairBounds where
  left : Fin 15
  right : Fin 15
  alphaLo : ℚ
  alphaHi : ℚ
  kLo : ℚ
  kHi : ℚ
  cosLo : ℚ
  cosHi : ℚ
  sinLo : ℚ
  sinHi : ℚ
  lo : ℚ
  hi : ℚ
  nonnegativeSine : Bool
  coefficient : ℚ
  deriving DecidableEq, Repr

namespace PairBounds

def width (p : PairBounds) : ℚ := max (-p.lo) p.hi

def minorant (p : PairBounds) : ℚ :=
  p.cosLo - max p.cosHi 0 * p.width^2 / 12 -
    if p.nonnegativeSine then p.sinHi * p.hi / 3 else p.sinLo * p.lo / 3

def weightedMinorant (p : PairBounds) : ℚ :=
  if 0 ≤ p.minorant then p.kLo * p.minorant else p.kHi * p.minorant

def segmentBounds (p : PairBounds) : ℚ × ℚ :=
  Exact.Interval.GapAngleBox.pairSegmentBounds gapBox (2*piLo) (2*piHi) p.left.val p.right.val

def Valid (p : PairBounds) : Prop :=
  p.left < p.right ∧ p.alphaLo ≤ p.alphaHi ∧
  0 ≤ p.kLo ∧ p.kLo ≤ p.kHi ∧
  p.cosLo ≤ p.cosHi ∧ p.sinLo ≤ p.sinHi ∧
  p.lo ≤ 0 ∧ 0 ≤ p.hi ∧
  (if p.nonnegativeSine then 0 ≤ p.sinLo else p.sinHi ≤ 0) ∧
  p.lo ≤ p.segmentBounds.1 - p.alphaHi ∧
  p.segmentBounds.2 - p.alphaLo ≤ p.hi ∧
  p.coefficient ≤ p.weightedMinorant

instance (p : PairBounds) : Decidable p.Valid := by
  unfold Valid
  infer_instance

noncomputable section

def Encloses (p : PairBounds) (k a : ℝ) : Prop :=
  (p.alphaLo : ℝ) ≤ a ∧ a ≤ (p.alphaHi : ℝ) ∧
  (p.kLo : ℝ) ≤ k ∧ k ≤ (p.kHi : ℝ) ∧
  (p.cosLo : ℝ) ≤ Real.cos a ∧ Real.cos a ≤ (p.cosHi : ℝ) ∧
  (p.sinLo : ℝ) ≤ Real.sin a ∧ Real.sin a ≤ (p.sinHi : ℝ)

private theorem cast_max (a b : ℚ) : ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
  · have h' : b ≤ a := (lt_of_not_ge h).le
    rw [max_eq_left h', max_eq_left (by exact_mod_cast h')]

theorem shift_bounds {p : PairBounds} (hp : p.Valid)
    {g : Fin 15 → ℝ} (hg : FullDomain g) {k a : ℝ} (ha : p.Encloses k a) :
    (p.lo : ℝ) ≤ (angles g p.right - angles g p.left) - a ∧
      (angles g p.right - angles g p.left) - a ≤ (p.hi : ℝ) := by
  rcases hp with ⟨hij, _, _, _, _, _, _, _, _, hlo, hhi, _⟩
  have hb : gapBox.Contains g := by
    simpa [Exact.Interval.GapAngleBox.contains_iff, gapBox] using hg.1
  have hslo : ((2*piLo : ℚ) : ℝ) ≤ ∑ i, g i := by
    rw [hg.2]
    push_cast
    linarith [pi_bounds.1]
  have hshi : (∑ i, g i) ≤ ((2*piHi : ℚ) : ℝ) := by
    rw [hg.2]
    push_cast
    linarith [pi_bounds.2]
  have hs := Exact.Interval.GapAngleBox.segment_bounds_of_box_sum gapBox (2*piLo) (2*piHi)
    g p.left.val p.right.val hb hslo hshi
  change (p.segmentBounds.1 : ℝ) ≤ _ ∧ _ ≤ (p.segmentBounds.2 : ℝ) at hs
  have hlo' : (p.lo : ℝ) ≤ (p.segmentBounds.1 : ℝ) - (p.alphaHi : ℝ) := by
    exact_mod_cast hlo
  have hhi' : (p.segmentBounds.2 : ℝ) - (p.alphaLo : ℝ) ≤ (p.hi : ℝ) := by
    exact_mod_cast hhi
  rw [angles_sub hij]
  constructor <;> linarith [ha.1, ha.2.1, hs.1, hs.2]

/-- The checked signed coefficient is a valid one-sided Taylor support
coefficient even when it is negative. -/
theorem pair_support {p : PairBounds} (hp : p.Valid) {k a t : ℝ}
    (ha : p.Encloses k a) (htlo : (p.lo : ℝ) ≤ t) (hthi : t ≤ (p.hi : ℝ)) :
    (p.coefficient : ℝ) * t^2 ≤ k * Energy.Analytic.AnchoredTaylor.remainder a t := by
  rcases hp with ⟨_, _, hk0, _, _, _, hlo0, hhi0, hsign, _, _, hcoef⟩
  rcases ha with ⟨_, _, hklo, hkhi, hclo, hchi, hslo, hshi⟩
  have hlo0' : (p.lo : ℝ) ≤ 0 := by exact_mod_cast hlo0
  have hhi0' : (0 : ℝ) ≤ p.hi := by exact_mod_cast hhi0
  have hwidth : |t| ≤ (p.width : ℝ) := by
    rw [width, cast_max]
    push_cast
    exact abs_le.mpr ⟨by linarith [le_max_left (-(p.lo : ℝ)) (p.hi : ℝ)],
      hthi.trans (le_max_right _ _)⟩
  have hminor : (p.minorant : ℝ) * t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder a t := by
    cases hbool : p.nonnegativeSine with
    | false =>
        have hsign' : (p.sinHi : ℝ) ≤ 0 := by
          have : p.sinHi ≤ 0 := by simpa [hbool] using hsign
          exact_mod_cast this
        have h := Energy.Analytic.AnchoredTaylor.pair_lower_nonpos_sine hclo hchi
          (hshi.trans hsign') hslo hwidth htlo hthi hlo0' hhi0'
        simpa [minorant, hbool, cast_max] using h
    | true =>
        have hsign' : (0 : ℝ) ≤ p.sinLo := by
          have : 0 ≤ p.sinLo := by simpa [hbool] using hsign
          exact_mod_cast this
        have h := Energy.Analytic.AnchoredTaylor.pair_lower_nonneg_sine hclo hchi
          (hsign'.trans hslo) hshi hwidth htlo hthi hlo0' hhi0'
        simpa [minorant, hbool, cast_max] using h
  have hk : 0 ≤ k := (by exact_mod_cast hk0 : (0 : ℝ) ≤ p.kLo).trans hklo
  have he := Energy.Analytic.AnchoredTaylor.weighted_pair_lower hk hklo hkhi hminor
  have hcast : (p.weightedMinorant : ℝ) =
      Energy.Analytic.AnchoredTaylor.coefficientLower (p.kLo : ℝ) (p.kHi : ℝ) (p.minorant : ℝ) := by
    unfold weightedMinorant Energy.Analytic.AnchoredTaylor.coefficientLower
    by_cases hm : 0 ≤ p.minorant
    · have hm' : (0 : ℝ) ≤ p.minorant := by exact_mod_cast hm
      simp [hm, hm', Rat.cast_mul]
    · have hm' : ¬ (0 : ℝ) ≤ p.minorant := by exact_mod_cast hm
      simp [hm, hm', Rat.cast_mul]
  have hc : (p.coefficient : ℝ) ≤ (p.weightedMinorant : ℝ) := by exact_mod_cast hcoef
  rw [hcast] at hc
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg t)).trans he

end
end PairBounds

def groundIncidence (p : PairBounds) (i : Fin 14) : ℚ :=
  (if p.right = i.succ then 1 else 0) - (if p.left = i.succ then 1 else 0)

def groundMatrix (b : Fin 105 → PairBounds) (i j : Fin 14) : ℚ :=
  ∑ e, (b e).coefficient * groundIncidence (b e) i * groundIncidence (b e) j

def shiftedMatrix (b : Fin 105 → PairBounds) (i j : Fin 14) : ℚ :=
  groundMatrix b i j - if i = j then margin else 0

def check (b : Fin 105 → PairBounds) (gram : Energy.Graph.GramDomination.Certificate 14 14) : Bool :=
  decide (∀ e, (b e).Valid) && Energy.Graph.GramDomination.check (shiftedMatrix b) gram

/-- Independent finite trigonometric certificates.  These reduce the real
enclosure obligations to the alpha and conductance intervals alone. -/
def checkTrig (b : Fin 105 → PairBounds) : Bool :=
  decide (∀ e,
    Exact.Interval.RationalTrig.checkCosRadian (((b e).alphaLo+(b e).alphaHi)/2)
      ((b e).cosLo+((b e).alphaHi-(b e).alphaLo)/2)
      ((b e).cosHi-((b e).alphaHi-(b e).alphaLo)/2) = true ∧
    Exact.Interval.RationalTrig.checkSinRadian (((b e).alphaLo+(b e).alphaHi)/2)
      ((b e).sinLo+((b e).alphaHi-(b e).alphaLo)/2)
      ((b e).sinHi-((b e).alphaHi-(b e).alphaLo)/2) = true)

noncomputable section

theorem encloses_of_checkTrig (b : Fin 105 → PairBounds)
    (hc : checkTrig b = true) (e : Fin 105) {k a : ℝ}
    (ha : ((b e).alphaLo : ℝ) ≤ a ∧ a ≤ ((b e).alphaHi : ℝ))
    (hk : ((b e).kLo : ℝ) ≤ k ∧ k ≤ ((b e).kHi : ℝ)) :
    (b e).Encloses k a := by
  unfold checkTrig at hc
  have hs := (of_decide_eq_true hc) e
  let q : ℚ := ((b e).alphaLo+(b e).alphaHi)/2
  let ε : ℚ := ((b e).alphaHi-(b e).alphaLo)/2
  have hdom : q-ε ≤ (b e).alphaLo ∧ (b e).alphaHi ≤ q+ε := by
    dsimp [q, ε]
    constructor <;> linarith
  have hcos := Exact.Interval.ScalarTrigInterval.cos_contains
    (a := ⟨(b e).alphaLo, (b e).alphaHi⟩)
    (b := ⟨(b e).cosLo, (b e).cosHi⟩)
    q ε ((b e).cosLo+ε) ((b e).cosHi-ε) hs.1 hdom
    (by constructor <;> dsimp <;> linarith) ha
  have hsin := Exact.Interval.ScalarTrigInterval.sin_contains
    (a := ⟨(b e).alphaLo, (b e).alphaHi⟩)
    (b := ⟨(b e).sinLo, (b e).sinHi⟩)
    q ε ((b e).sinLo+ε) ((b e).sinHi-ε) hs.2 hdom
    (by constructor <;> dsimp <;> linarith) ha
  exact ⟨ha.1, ha.2, hk.1, hk.2, hcos.1, hcos.2, hsin.1, hsin.2⟩

private theorem incidence_action (p : PairBounds) (v : Fin 15 → ℝ) (hzero : v 0 = 0) :
    (∑ i : Fin 14, (groundIncidence p i : ℝ) * v i.succ) = v p.right - v p.left := by
  have hfull : (∑ i : Fin 15,
      ((if p.right = i then (1 : ℝ) else 0) - (if p.left = i then 1 else 0)) * v i) =
      v p.right - v p.left := by
    simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ] at hfull
  have hcast (i : Fin 14) : (groundIncidence p i : ℝ) =
      (if p.right = i.succ then 1 else 0) - (if p.left = i.succ then 1 else 0) := by
    unfold groundIncidence
    split_ifs <;> norm_num
  simp only [hcast]
  simpa only [hzero, mul_zero, zero_add] using hfull

private theorem diagonal_quad (x : Fin 14 → ℝ) :
    Energy.Graph.GramDomination.quad (fun i j : Fin 14 => if i = j then (margin : ℝ) else 0) x =
      (margin : ℝ) * ∑ i, (x i)^2 := by
  simp [Energy.Graph.GramDomination.quad, ite_mul, Finset.mul_sum, pow_two, mul_assoc]

theorem matrix_lower_of_check (b : Fin 105 → PairBounds)
    (gram : Energy.Graph.GramDomination.Certificate 14 14) (hc : check b gram = true)
    (v : Fin 15 → ℝ) (hzero : v 0 = 0) :
    (1/100000 : ℝ) * ∑ i : Fin 14, (v i.succ)^2 ≤
      ∑ e, ((b e).coefficient : ℝ) * (v (b e).right - v (b e).left)^2 := by
  have hgram : Energy.Graph.GramDomination.check (shiftedMatrix b) gram = true :=
    (Bool.and_eq_true_iff.mp hc).2
  let x : Fin 14 → ℝ := fun i => v i.succ
  have hp := Energy.Graph.GramDomination.check_sound (shiftedMatrix b) gram hgram x
  have hshift : (fun i j => (shiftedMatrix b i j : ℝ)) =
      (fun i j => (groundMatrix b i j : ℝ) -
        (if i = j then (margin : ℝ) else 0)) := by
    ext i j
    by_cases h : i = j <;> simp [shiftedMatrix, h]
  rw [hshift, Energy.Graph.GramDomination.quad_sub, diagonal_quad] at hp
  have hid := Energy.Graph.GramDomination.quad_gram_identity
    (fun i j => (groundMatrix b i j : ℝ))
    (fun e i => (groundIncidence (b e) i : ℝ))
    (fun e => ((b e).coefficient : ℝ))
    (by intro i j; simp [groundMatrix]) x
  have hterms : (∑ e, ((b e).coefficient : ℝ) *
        (∑ i, (groundIncidence (b e) i : ℝ) * x i)^2) =
      ∑ e, ((b e).coefficient : ℝ) * (v (b e).right - v (b e).left)^2 := by
    apply Finset.sum_congr rfl
    intro e he
    rw [show (∑ i, (groundIncidence (b e) i : ℝ) * x i) =
      v (b e).right - v (b e).left from incidence_action (b e) v hzero]
  rw [hid, hterms] at hp
  simpa [margin, x] using sub_nonneg.mp hp

def pairAngles (b : Fin 105 → PairBounds) (θ : Fin 15 → ℝ) (e : Fin 105) : ℝ :=
  θ (b e).right - θ (b e).left

def angularGradient (b : Fin 105 → PairBounds) (k a : Fin 105 → ℝ) (i : Fin 15) : ℝ :=
  ∑ e, 2*k e*Real.sin (a e) *
    ((if (b e).right = i then 1 else 0) - (if (b e).left = i then 1 else 0))

theorem linear_zero_of_gradient_zero (b : Fin 105 → PairBounds)
    (k a : Fin 105 → ℝ) (hgradient : ∀ i, angularGradient b k a i = 0)
    (v : Fin 15 → ℝ) :
    (∑ e, 2*k e*Real.sin (a e)*(v (b e).right-v (b e).left)) = 0 := by
  have ha (e : Fin 105) :
      (v (b e).right-v (b e).left) =
      ∑ i : Fin 15, ((if (b e).right = i then (1 : ℝ) else 0) -
        (if (b e).left = i then 1 else 0))*v i := by
    simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
  simp_rw [ha, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ i, angularGradient b k a i * v i) = 0
  simp [hgradient]

/-- Continuous full-domain quadratic support, after the actual real
conductances, root angles, and exact stationary gradient have been bound.
This theorem handles the closed polytope including zero gaps. -/
theorem full_angle_support (b : Fin 105 → PairBounds)
    (gram : Energy.Graph.GramDomination.Certificate 14 14) (hc : check b gram = true)
    (k : Fin 105 → ℝ) (θstar : Fin 15 → ℝ)
    (hstar0 : θstar 0 = 0)
    (henclose : ∀ e, (b e).Encloses (k e) (pairAngles b θstar e))
    (hgradient : ∀ i, angularGradient b k (pairAngles b θstar) i = 0)
    (g : Fin 15 → ℝ) (hg : FullDomain g) :
    Energy.Analytic.AnchoredTaylor.pairEnergy k (pairAngles b θstar) +
      (1/100000 : ℝ) * ∑ i : Fin 14, (angles g i.succ - θstar i.succ)^2 ≤
        Energy.Analytic.AnchoredTaylor.pairEnergy k (pairAngles b (angles g)) := by
  have hvalid : ∀ e, (b e).Valid := by
    simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hc).1
  let v : Fin 15 → ℝ := fun i => angles g i - θstar i
  let a : Fin 105 → ℝ := pairAngles b θstar
  let t : Fin 105 → ℝ := fun e => v (b e).right - v (b e).left
  have hv0 : v 0 = 0 := by simp [v, hstar0]
  have hquad := matrix_lower_of_check b gram hc v hv0
  have hlinear := linear_zero_of_gradient_zero b k a hgradient v
  have hpair (e : Fin 105) :
      ((b e).coefficient : ℝ)*(t e)^2 ≤ k e*Energy.Analytic.AnchoredTaylor.remainder (a e) (t e) := by
    have hs := PairBounds.shift_bounds (hvalid e) hg (henclose e)
    have ht : t e = (angles g (b e).right - angles g (b e).left) - a e := by
      dsimp [t, v, a, pairAngles]
      ring
    rw [ht]
    exact PairBounds.pair_support (hvalid e) (henclose e) hs.1 hs.2
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hpair e)
  have ha (e : Fin 105) : a e + t e = pairAngles b (angles g) e := by
    dsimp [a, t, v, pairAngles]
    ring
  have henergy : (∑ e, k e * Energy.Analytic.AnchoredTaylor.remainder (a e) (t e)) =
      Energy.Analytic.AnchoredTaylor.pairEnergy k (pairAngles b (angles g)) -
        Energy.Analytic.AnchoredTaylor.pairEnergy k a := by
    have hid (e : Fin 105) : k e * Energy.Analytic.AnchoredTaylor.remainder (a e) (t e) =
        2*k e*(1-Real.cos (a e+t e)) -
          2*k e*(1-Real.cos (a e)) - 2*k e*Real.sin (a e)*t e := by
      unfold Energy.Analytic.AnchoredTaylor.remainder
      ring
    simp_rw [hid, ha]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    change Energy.Analytic.AnchoredTaylor.pairEnergy k (pairAngles b (angles g)) -
      Energy.Analytic.AnchoredTaylor.pairEnergy k a - (∑ e, 2*k e*Real.sin (a e)*t e) = _
    have hz : (∑ e, 2*k e*Real.sin (a e)*t e) = 0 := hlinear
    rw [hz, sub_zero]
  rw [henergy] at hsum
  change (1/100000 : ℝ) * ∑ i : Fin 14, (angles g i.succ - θstar i.succ)^2 ≤
      ∑ e, ((b e).coefficient : ℝ)*(t e)^2 at hquad
  linarith

/-- The last implication to a competing radius.  All rods refer to the
same `p`; `hschur` is the actual response-energy inequality, not a numerical
check flag.  The remaining source binding must establish its hypotheses. -/
theorem radius_lower_of_full_angle_support (b : Fin 105 → PairBounds)
    (gram : Energy.Graph.GramDomination.Certificate 14 14) (hc : check b gram = true)
    (k : Fin 105 → ℝ) (θstar : Fin 15 → ℝ) (hstar0 : θstar 0 = 0)
    (henclose : ∀ e, (b e).Encloses (k e) (pairAngles b θstar e))
    (hgradient : ∀ i, angularGradient b k (pairAngles b θstar) i = 0)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrootEnergy : Energy.Analytic.AnchoredTaylor.pairEnergy k (pairAngles b θstar) = r^2)
    (p : Realization) (hp : p.Admissible s)
    (w : Rod → ℝ) (hw : ∀ e, 0 ≤ w e) (hnorm : ∑ e, w e = 1)
    (g : Fin 15 → ℝ) (hg : FullDomain g)
    (hschur : Energy.Analytic.AnchoredTaylor.pairEnergy k (pairAngles b (angles g)) ≤ p.energy w) :
    r ≤ s := by
  have hl := full_angle_support b gram hc k θstar hstar0 henclose hgradient g hg
  rw [hrootEnergy] at hl
  have hn : 0 ≤ (1/100000 : ℝ)*∑ i : Fin 14, (angles g i.succ-θstar i.succ)^2 := by
    positivity
  exact DiskCovering.N27.Lower.Candidate.Realization.radius_le_of_energy_lower hr hs hp w hw hnorm
    (by linarith)






end
end DiskCovering.N27.Lower.Candidate.FullAngle
end

section
/-! Actual B15 retained graph: 24 annular and 13 central faces.  The
permutation is copied from the source's explicit vertex_map_to_source,
then checked on all 37 faces and all 21 selected candidate triples. -/
namespace DiskCovering.N27.Lower.Candidate.SurvivorData

def toCandidate : Fin 27 → Fin 27 := (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 18 | 16 => 19 | 17 => 20 | 18 => 21 | 19 => 22 | 20 => 23 | 21 => 24 | 22 => 25 | 23 => 26 | 24 => 15 | 25 => 16 | _ => 17)
def fromCandidate : Fin 27 → Fin 27 := (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 24 | 16 => 25 | 17 => 26 | 18 => 15 | 19 => 16 | 20 => 17 | 21 => 18 | 22 => 19 | 23 => 20 | 24 => 21 | 25 => 22 | _ => 23)
def faces : Fin 37 → Fin 3 → Fin 27 := (fun | 0 => ![13, 14, 15] | 1 => ![14, 0, 15] | 2 => ![16, 15, 0] | 3 => ![0, 1, 16] | 4 => ![17, 16, 1] | 5 => ![1, 2, 17] | 6 => ![2, 3, 17] | 7 => ![18, 17, 3] | 8 => ![3, 4, 18] | 9 => ![4, 5, 18] | 10 => ![19, 18, 5] | 11 => ![5, 6, 19] | 12 => ![20, 19, 6] | 13 => ![6, 7, 20] | 14 => ![7, 8, 20] | 15 => ![21, 20, 8] | 16 => ![8, 9, 21] | 17 => ![9, 10, 21] | 18 => ![22, 21, 10] | 19 => ![10, 11, 22] | 20 => ![23, 22, 11] | 21 => ![11, 12, 23] | 22 => ![12, 13, 23] | 23 => ![15, 23, 13] | 24 => ![16, 17, 25] | 25 => ![17, 18, 25] | 26 => ![18, 19, 25] | 27 => ![19, 20, 26] | 28 => ![20, 21, 26] | 29 => ![21, 22, 26] | 30 => ![22, 23, 24] | 31 => ![23, 15, 24] | 32 => ![15, 16, 24] | 33 => ![16, 25, 24] | 34 => ![19, 26, 25] | 35 => ![22, 24, 26] | _ => ![25, 26, 24])
def originalFaces : Fin 37 → Fin 3 → Fin 27 := (fun | 0 => ![0, 1, 19] | 1 => ![0, 14, 18] | 2 => ![0, 18, 19] | 3 => ![1, 2, 20] | 4 => ![1, 19, 20] | 5 => ![2, 3, 20] | 6 => ![3, 4, 21] | 7 => ![3, 20, 21] | 8 => ![4, 5, 21] | 9 => ![5, 6, 22] | 10 => ![5, 21, 22] | 11 => ![6, 7, 23] | 12 => ![6, 22, 23] | 13 => ![7, 8, 23] | 14 => ![8, 9, 24] | 15 => ![8, 23, 24] | 16 => ![9, 10, 24] | 17 => ![10, 11, 25] | 18 => ![10, 24, 25] | 19 => ![11, 12, 26] | 20 => ![11, 25, 26] | 21 => ![12, 13, 26] | 22 => ![13, 14, 18] | 23 => ![13, 18, 26] | 24 => ![15, 16, 17] | 25 => ![15, 16, 19] | 26 => ![15, 17, 25] | 27 => ![15, 18, 19] | 28 => ![15, 18, 26] | 29 => ![15, 25, 26] | 30 => ![16, 17, 22] | 31 => ![16, 19, 20] | 32 => ![16, 20, 21] | 33 => ![16, 21, 22] | 34 => ![17, 22, 23] | 35 => ![17, 23, 24] | _ => ![17, 24, 25])
def faceIndex : Fin 37 → Fin 37 := (fun | 0 => 22 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 4 | 5 => 3 | 6 => 5 | 7 => 7 | 8 => 6 | 9 => 8 | 10 => 10 | 11 => 9 | 12 => 12 | 13 => 11 | 14 => 13 | 15 => 15 | 16 => 14 | 17 => 16 | 18 => 18 | 19 => 17 | 20 => 20 | 21 => 19 | 22 => 21 | 23 => 23 | 24 => 31 | 25 => 32 | 26 => 33 | 27 => 34 | 28 => 35 | 29 => 36 | 30 => 29 | 31 => 28 | 32 => 27 | 33 => 25 | 34 => 30 | 35 => 26 | _ => 24)
def tightFace : Fin 21 → Fin 37 := (fun | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 7 | 5 => 9 | 6 => 10 | 7 => 13 | 8 => 12 | 9 => 15 | 10 => 17 | 11 => 18 | 12 => 21 | 13 => 20 | 14 => 23 | 15 => 33 | 16 => 35 | 17 => 31 | 18 => 34 | 19 => 25 | _ => 28)
def tightCorner : Fin 21 → Fin 3 → Fin 3 := (fun | 0 => ![1, 0, 2] | 1 => ![2, 1, 0] | 2 => ![0, 1, 2] | 3 => ![2, 1, 0] | 4 => ![2, 1, 0] | 5 => ![0, 1, 2] | 6 => ![2, 1, 0] | 7 => ![0, 1, 2] | 8 => ![2, 1, 0] | 9 => ![2, 1, 0] | 10 => ![0, 1, 2] | 11 => ![2, 1, 0] | 12 => ![0, 1, 2] | 13 => ![2, 1, 0] | 14 => ![2, 0, 1] | 15 => ![2, 1, 0] | 16 => ![1, 2, 0] | 17 => ![2, 1, 0] | 18 => ![2, 1, 0] | 19 => ![2, 0, 1] | _ => ![2, 0, 1])

def check : Bool := decide (
  (∀ i, toCandidate (fromCandidate i) = i) ∧
  (∀ i, fromCandidate (toCandidate i) = i) ∧
  (∀ i : Anchor, fromCandidate (owner i) = owner i) ∧
  Function.Bijective faceIndex ∧
  (∀ f, Finset.univ.image (fun j => toCandidate (faces f j)) =
    Finset.univ.image (originalFaces (faceIndex f))) ∧
  (∀ f j, toCandidate (faces (tightFace f) (tightCorner f j)) = faceCorner f j))

theorem actual_check : check = true := by decide +kernel

theorem to_from (i : Fin 27) : toCandidate (fromCandidate i) = i :=
  (of_decide_eq_true actual_check).1 i

theorem from_to (i : Fin 27) : fromCandidate (toCandidate i) = i :=
  (of_decide_eq_true actual_check).2.1 i

theorem owners_fixed (i : Anchor) : fromCandidate (owner i) = owner i :=
  (of_decide_eq_true actual_check).2.2.1 i

theorem complete_face_binding : Function.Bijective faceIndex ∧
    ∀ f, Finset.univ.image (fun j => toCandidate (faces f j)) =
      Finset.univ.image (originalFaces (faceIndex f)) :=
  ⟨(of_decide_eq_true actual_check).2.2.2.1,
    (of_decide_eq_true actual_check).2.2.2.2.1⟩

theorem tight_binding (f : Face) (j : Fin 3) :
    fromCandidate (faceCorner f j) = faces (tightFace f) (tightCorner f j) := by
  have h := (of_decide_eq_true actual_check).2.2.2.2.2 f j
  have hh := congrArg fromCandidate h
  rw [from_to] at hh
  exact hh.symm

end DiskCovering.N27.Lower.Candidate.SurvivorData
end

section
/-! Actual rational payload reconstructed from the original candidate root
interval, contact list, actual-root 93-rod stress, checked 48-row response,
and all 105 anchor pairs.
The values are rounded outwards to 12 decimal places; the final signed
coefficients are rounded down. Only the arithmetic checks below are claimed
here. ResponseBounds binds these coefficients to the same actual root.
Generated by the offline certificate generator -/
namespace DiskCovering.N27.Lower.Candidate.MinorantData
open scoped BigOperators

def pairs : Fin 105 → DiskCovering.N27.Lower.Candidate.FullAngle.PairBounds := (fun | 0 => ⟨0, 1, (383943497137 / 1000000000000 : ℚ), (191971748569 / 500000000000 : ℚ), (6521840339 / 1000000000000 : ℚ), (326092017 / 50000000000 : ℚ), (927194694557 / 1000000000000 : ℚ), (463597347379 / 500000000000 : ℚ), (374579762033 / 1000000000000 : ℚ), (187289881117 / 500000000000 : ℚ), (-191971748569 / 500000000000 : ℚ), (81847502863 / 1000000000000 : ℚ), true, (5906082127 / 1000000000000 : ℚ)⟩ | 1 => ⟨0, 2, (168927311667 / 200000000000 : ℚ), (824840389 / 976562500 : ℚ), (1090828353 / 1000000000000 : ℚ), (545414177 / 500000000000 : ℚ), (66400308241 / 100000000000 : ℚ), (664003082611 / 1000000000000 : ℚ), (373864917539 / 500000000000 : ℚ), (747729835279 / 1000000000000 : ℚ), (-308367125579 / 500000000000 : ℚ), (17389088333 / 200000000000 : ℚ), true, (677716131 / 1000000000000 : ℚ)⟩ | 2 => ⟨0, 3, (1249758544057 / 1000000000000 : ℚ), (624879272029 / 500000000000 : ℚ), (348318093 / 500000000000 : ℚ), (696636187 / 1000000000000 : ℚ), (315551491077 / 1000000000000 : ℚ), (157775745639 / 500000000000 : ℚ), (474454227567 / 500000000000 : ℚ), (189781691067 / 200000000000 : ℚ), (-6950815461 / 12500000000 : ℚ), (147614455943 / 1000000000000 : ℚ), true, (36326747 / 200000000000 : ℚ)⟩ | 3 => ⟨0, 4, (342090321051 / 200000000000 : ℚ), (213806450657 / 125000000000 : ℚ), (370216989 / 1000000000000 : ℚ), (37021699 / 100000000000 : ℚ), (-69600878839 / 500000000000 : ℚ), (-139201757477 / 1000000000000 : ℚ), (990264040793 / 1000000000000 : ℚ), (495132020497 / 500000000000 : ℚ), (-275483649039 / 500000000000 : ℚ), (30542478949 / 200000000000 : ℚ), true, (-70196951 / 1000000000000 : ℚ)⟩ | 4 => ⟨0, 5, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (912190523 / 1000000000000 : ℚ), (228047631 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-16183161 / 31250000000 : ℚ)⟩ | 5 => ⟨0, 6, (247833859953 / 100000000000 : ℚ), (2478338599531 / 1000000000000 : ℚ), (166410419 / 1000000000000 : ℚ), (8320521 / 50000000000 : ℚ), (-39399646859 / 50000000000 : ℚ), (-787992936979 / 1000000000000 : ℚ), (30784213933 / 50000000000 : ℚ), (615684278861 / 1000000000000 : ℚ), (-387272292353 / 1000000000000 : ℚ), (31640740047 / 100000000000 : ℚ), true, (-141936211 / 1000000000000 : ℚ)⟩ | 6 => ⟨0, 7, (2939031660729 / 1000000000000 : ℚ), (293903166073 / 100000000000 : ℚ), (68548389 / 500000000000 : ℚ), (137096779 / 1000000000000 : ℚ), (-244888643447 / 250000000000 : ℚ), (-979554573587 / 1000000000000 : ℚ), (40235723991 / 200000000000 : ℚ), (50294655039 / 250000000000 : ℚ), (-23885897097 / 62500000000 : ℚ), (321505339271 / 1000000000000 : ℚ), true, (-8578099 / 62500000000 : ℚ)⟩ | 7 => ⟨0, 8, (66883072929 / 20000000000 : ℚ), (3344153646451 / 1000000000000 : ℚ), (68548389 / 500000000000 : ℚ), (137096779 / 1000000000000 : ℚ), (-244888643447 / 250000000000 : ℚ), (-979554573587 / 1000000000000 : ℚ), (-50294655039 / 250000000000 : ℚ), (-40235723991 / 200000000000 : ℚ), (-321505339273 / 1000000000000 : ℚ), (7643487071 / 20000000000 : ℚ), false, (-8578099 / 62500000000 : ℚ)⟩ | 8 => ⟨0, 9, (59450729807 / 15625000000 : ℚ), (3804846707649 / 1000000000000 : ℚ), (166410419 / 1000000000000 : ℚ), (8320521 / 50000000000 : ℚ), (-39399646859 / 50000000000 : ℚ), (-787992936979 / 1000000000000 : ℚ), (-615684278861 / 1000000000000 : ℚ), (-30784213933 / 50000000000 : ℚ), (-316407400471 / 1000000000000 : ℚ), (189097799 / 488281250 : ℚ), false, (-141936211 / 1000000000000 : ℚ)⟩ | 9 => ⟨0, 10, (2094395102393 / 500000000000 : ℚ), (4188790204787 / 1000000000000 : ℚ), (912190523 / 1000000000000 : ℚ), (228047631 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (-173205080777 / 200000000000 : ℚ), (-216506350921 / 250000000000 : ℚ), (-234559897609 / 1000000000000 : ℚ), (234559897607 / 500000000000 : ℚ), false, (-16183161 / 31250000000 : ℚ)⟩ | 10 => ⟨0, 11, (4572733701923 / 1000000000000 : ℚ), (1143183425481 / 250000000000 : ℚ), (370216989 / 1000000000000 : ℚ), (37021699 / 100000000000 : ℚ), (-69600878839 / 500000000000 : ℚ), (-139201757477 / 1000000000000 : ℚ), (-495132020497 / 500000000000 : ℚ), (-990264040793 / 1000000000000 : ℚ), (-76356197373 / 500000000000 : ℚ), (550967298077 / 1000000000000 : ℚ), false, (-70196951 / 1000000000000 : ℚ)⟩ | 11 => ⟨0, 12, (2516713381561 / 500000000000 : ℚ), (5033426763123 / 1000000000000 : ℚ), (348318093 / 500000000000 : ℚ), (696636187 / 1000000000000 : ℚ), (315551491077 / 1000000000000 : ℚ), (157775745639 / 500000000000 : ℚ), (-189781691067 / 200000000000 : ℚ), (-474454227567 / 500000000000 : ℚ), (-29522891189 / 200000000000 : ℚ), (278032618439 / 500000000000 : ℚ), false, (36326747 / 200000000000 : ℚ)⟩ | 12 => ⟨0, 13, (5438548748843 / 1000000000000 : ℚ), (1359637187211 / 250000000000 : ℚ), (1090828353 / 1000000000000 : ℚ), (545414177 / 500000000000 : ℚ), (66400308241 / 100000000000 : ℚ), (664003082611 / 1000000000000 : ℚ), (-747729835279 / 1000000000000 : ℚ), (-373864917539 / 500000000000 : ℚ), (-43472720833 / 500000000000 : ℚ), (616734251157 / 1000000000000 : ℚ), false, (677716131 / 1000000000000 : ℚ)⟩ | 13 => ⟨0, 14, (2949620905021 / 500000000000 : ℚ), (5899241810043 / 1000000000000 : ℚ), (6521840339 / 1000000000000 : ℚ), (326092017 / 50000000000 : ℚ), (927194694557 / 1000000000000 : ℚ), (463597347379 / 500000000000 : ℚ), (-187289881117 / 500000000000 : ℚ), (-374579762033 / 1000000000000 : ℚ), (-16369500573 / 200000000000 : ℚ), (191971748569 / 500000000000 : ℚ), false, (5906082127 / 1000000000000 : ℚ)⟩ | 14 => ⟨1, 2, (230346530599 / 500000000000 : ℚ), (460693061199 / 1000000000000 : ℚ), (181955651 / 40000000000 : ℚ), (1137222819 / 250000000000 : ℚ), (174950117 / 195312500 : ℚ), (895744599241 / 1000000000000 : ℚ), (444569019411 / 1000000000000 : ℚ), (111142254903 / 250000000000 : ℚ), (-460693061199 / 1000000000000 : ℚ), (2548969401 / 500000000000 : ℚ), true, (3999142039 / 1000000000000 : ℚ)⟩ | 15 => ⟨1, 3, (865815046919 / 1000000000000 : ℚ), (21645376173 / 25000000000 : ℚ), (339489541 / 1000000000000 : ℚ), (169744771 / 500000000000 : ℚ), (324009785929 / 500000000000 : ℚ), (648019572059 / 1000000000000 : ℚ), (380811841401 / 500000000000 : ℚ), (761623683003 / 1000000000000 : ℚ), (-318956369871 / 500000000000 : ℚ), (65766953081 / 1000000000000 : ℚ), true, (51716817 / 250000000000 : ℚ)⟩ | 16 => ⟨1, 4, (663254054059 / 500000000000 : ℚ), (1326508108119 / 1000000000000 : ℚ), (20407451 / 125000000000 : ℚ), (163259609 / 1000000000000 : ℚ), (120932868837 / 500000000000 : ℚ), (1934925903 / 8000000000 : ℚ), (121288715771 / 125000000000 : ℚ), (970309726369 / 1000000000000 : ℚ), (-632814800941 / 1000000000000 : ℚ), (35432445941 / 500000000000 : ℚ), true, (1721361 / 50000000000 : ℚ)⟩ | 17 => ⟨1, 5, (342090321051 / 200000000000 : ℚ), (213806450657 / 125000000000 : ℚ), (370216989 / 1000000000000 : ℚ), (37021699 / 100000000000 : ℚ), (-69600878839 / 500000000000 : ℚ), (-139201757477 / 1000000000000 : ℚ), (990264040793 / 1000000000000 : ℚ), (495132020497 / 500000000000 : ℚ), (-275483649039 / 500000000000 : ℚ), (30542478949 / 200000000000 : ℚ), true, (-70196951 / 1000000000000 : ℚ)⟩ | 18 => ⟨1, 6, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (2807849 / 50000000000 : ℚ), (56156981 / 1000000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-31880971 / 1000000000000 : ℚ)⟩ | 19 => ⟨1, 7, (2555088163591 / 1000000000000 : ℚ), (319386020449 / 125000000000 : ℚ), (20265337 / 500000000000 : ℚ), (1621227 / 40000000000 : ℚ), (-52055022769 / 62500000000 : ℚ), (-832880364103 / 1000000000000 : ℚ), (276726534151 / 500000000000 : ℚ), (553453068503 / 1000000000000 : ℚ), (-232010928207 / 500000000000 : ℚ), (239657836409 / 1000000000000 : ℚ), true, (-4443649 / 125000000000 : ℚ)⟩ | 20 => ⟨1, 8, (46253283583 / 15625000000 : ℚ), (2960210149313 / 1000000000000 : ℚ), (38877047 / 1000000000000 : ℚ), (4859631 / 125000000000 : ℚ), (-491797621799 / 500000000000 : ℚ), (-983595243397 / 1000000000000 : ℚ), (90194784957 / 500000000000 : ℚ), (36077914023 / 200000000000 : ℚ), (-80670568427 / 200000000000 : ℚ), (2346303521 / 7812500000 : ℚ), true, (-7788269 / 200000000000 : ℚ)⟩ | 21 => ⟨1, 9, (3420903210511 / 1000000000000 : ℚ), (213806450657 / 62500000000 : ℚ), (10096951 / 250000000000 : ℚ), (8077561 / 200000000000 : ℚ), (-38449829659 / 40000000000 : ℚ), (-480622870637 / 500000000000 : ℚ), (-275692990017 / 1000000000000 : ℚ), (-34461623727 / 125000000000 : ℚ), (-199127451667 / 500000000000 : ℚ), (305424789489 / 1000000000000 : ℚ), false, (-40300747 / 1000000000000 : ℚ)⟩ | 22 => ⟨1, 10, (59450729807 / 15625000000 : ℚ), (3804846707649 / 1000000000000 : ℚ), (166410419 / 1000000000000 : ℚ), (8320521 / 50000000000 : ℚ), (-39399646859 / 50000000000 : ℚ), (-787992936979 / 1000000000000 : ℚ), (-615684278861 / 1000000000000 : ℚ), (-30784213933 / 50000000000 : ℚ), (-316407400471 / 1000000000000 : ℚ), (189097799 / 488281250 : ℚ), false, (-141936211 / 1000000000000 : ℚ)⟩ | 23 => ⟨1, 11, (2094395102393 / 500000000000 : ℚ), (4188790204787 / 1000000000000 : ℚ), (2807849 / 50000000000 : ℚ), (56156981 / 1000000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (-173205080777 / 200000000000 : ℚ), (-216506350921 / 250000000000 : ℚ), (-234559897609 / 1000000000000 : ℚ), (234559897607 / 500000000000 : ℚ), false, (-31880971 / 1000000000000 : ℚ)⟩ | 24 => ⟨1, 12, (72648176031 / 15625000000 : ℚ), (929896653197 / 200000000000 : ℚ), (78547711 / 1000000000000 : ℚ), (306827 / 3906250000 : ℚ), (-31432117519 / 500000000000 : ℚ), (-62864234837 / 1000000000000 : ℚ), (-199604417603 / 200000000000 : ℚ), (-499011043907 / 500000000000 : ℚ), (-229461958807 / 1000000000000 : ℚ), (3704826047 / 7812500000 : ℚ), false, (-10933863 / 1000000000000 : ℚ)⟩ | 25 => ⟨1, 13, (2527302625853 / 500000000000 : ℚ), (5054605251707 / 1000000000000 : ℚ), (22524731 / 250000000000 : ℚ), (3603957 / 40000000000 : ℚ), (167787835719 / 500000000000 : ℚ), (335575671639 / 1000000000000 : ℚ), (-471006626509 / 500000000000 : ℚ), (-942013252817 / 1000000000000 : ℚ), (-168792944529 / 1000000000000 : ℚ), (267443374147 / 500000000000 : ℚ), false, (4947749 / 200000000000 : ℚ)⟩ | 26 => ⟨1, 14, (689412289113 / 125000000000 : ℚ), (1103059662581 / 200000000000 : ℚ), (83155323 / 500000000000 : ℚ), (166310647 / 1000000000000 : ℚ), (1438760007 / 2000000000 : ℚ), (719380003701 / 1000000000000 : ℚ), (-173654184113 / 250000000000 : ℚ), (-694616736251 / 1000000000000 : ℚ), (-163695005727 / 1000000000000 : ℚ), (67498085887 / 125000000000 : ℚ), false, (22085997 / 200000000000 : ℚ)⟩ | 27 => ⟨2, 3, (405121985721 / 1000000000000 : ℚ), (202560992861 / 500000000000 : ℚ), (5060991483 / 1000000000000 : ℚ), (1265247871 / 250000000000 : ℚ), (229763581391 / 250000000000 : ℚ), (183810865153 / 200000000000 : ℚ), (394130874707 / 1000000000000 : ℚ), (98532718727 / 250000000000 : ℚ), (-202560992861 / 500000000000 : ℚ), (60669014279 / 1000000000000 : ℚ), true, (4547371309 / 1000000000000 : ℚ)⟩ | 28 => ⟨2, 4, (865815046919 / 1000000000000 : ℚ), (21645376173 / 25000000000 : ℚ), (339489541 / 1000000000000 : ℚ), (169744771 / 500000000000 : ℚ), (324009785929 / 500000000000 : ℚ), (648019572059 / 1000000000000 : ℚ), (380811841401 / 500000000000 : ℚ), (761623683003 / 1000000000000 : ℚ), (-318956369871 / 500000000000 : ℚ), (65766953081 / 1000000000000 : ℚ), true, (51716817 / 250000000000 : ℚ)⟩ | 29 => ⟨2, 5, (1249758544057 / 1000000000000 : ℚ), (624879272029 / 500000000000 : ℚ), (348318093 / 500000000000 : ℚ), (696636187 / 1000000000000 : ℚ), (315551491077 / 1000000000000 : ℚ), (157775745639 / 500000000000 : ℚ), (474454227567 / 500000000000 : ℚ), (189781691067 / 200000000000 : ℚ), (-6950815461 / 12500000000 : ℚ), (147614455943 / 1000000000000 : ℚ), true, (36326747 / 200000000000 : ℚ)⟩ | 30 => ⟨2, 6, (816851020597 / 500000000000 : ℚ), (326740408239 / 200000000000 : ℚ), (78547711 / 1000000000000 : ℚ), (306827 / 3906250000 : ℚ), (-31432117519 / 500000000000 : ℚ), (-62864234837 / 1000000000000 : ℚ), (499011043907 / 500000000000 : ℚ), (199604417603 / 200000000000 : ℚ), (-474217734017 / 1000000000000 : ℚ), (114730979403 / 500000000000 : ℚ), true, (-10933863 / 1000000000000 : ℚ)⟩ | 31 => ⟨2, 7, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (48777267 / 1000000000000 : ℚ), (12194317 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-13845711 / 500000000000 : ℚ)⟩ | 32 => ⟨2, 8, (1249758544057 / 500000000000 : ℚ), (499903417623 / 200000000000 : ℚ), (22308611 / 500000000000 : ℚ), (44617223 / 1000000000000 : ℚ), (-200213628233 / 250000000000 : ℚ), (-800854512731 / 1000000000000 : ℚ), (598858955979 / 1000000000000 : ℚ), (29942947809 / 50000000000 : ℚ), (-408450780937 / 1000000000000 : ℚ), (147614455943 / 500000000000 : ℚ), true, (-19180677 / 500000000000 : ℚ)⟩ | 33 => ⟨2, 9, (46253283583 / 15625000000 : ℚ), (2960210149313 / 1000000000000 : ℚ), (38877047 / 1000000000000 : ℚ), (4859631 / 125000000000 : ℚ), (-491797621799 / 500000000000 : ℚ), (-983595243397 / 1000000000000 : ℚ), (90194784957 / 500000000000 : ℚ), (36077914023 / 200000000000 : ℚ), (-80670568427 / 200000000000 : ℚ), (2346303521 / 7812500000 : ℚ), true, (-7788269 / 200000000000 : ℚ)⟩ | 34 => ⟨2, 10, (66883072929 / 20000000000 : ℚ), (3344153646451 / 1000000000000 : ℚ), (68548389 / 500000000000 : ℚ), (137096779 / 1000000000000 : ℚ), (-244888643447 / 250000000000 : ℚ), (-979554573587 / 1000000000000 : ℚ), (-50294655039 / 250000000000 : ℚ), (-40235723991 / 200000000000 : ℚ), (-321505339273 / 1000000000000 : ℚ), (7643487071 / 20000000000 : ℚ), false, (-8578099 / 62500000000 : ℚ)⟩ | 35 => ⟨2, 11, (3728097143587 / 1000000000000 : ℚ), (932024285897 / 250000000000 : ℚ), (20265337 / 500000000000 : ℚ), (1621227 / 40000000000 : ℚ), (-52055022769 / 62500000000 : ℚ), (-832880364103 / 1000000000000 : ℚ), (-553453068503 / 1000000000000 : ℚ), (-276726534151 / 500000000000 : ℚ), (-23965783641 / 100000000000 : ℚ), (464021856413 / 1000000000000 : ℚ), false, (-4443649 / 125000000000 : ℚ)⟩ | 36 => ⟨2, 12, (2094395102393 / 500000000000 : ℚ), (4188790204787 / 1000000000000 : ℚ), (48777267 / 1000000000000 : ℚ), (12194317 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (-173205080777 / 200000000000 : ℚ), (-216506350921 / 250000000000 : ℚ), (-234559897609 / 1000000000000 : ℚ), (234559897607 / 500000000000 : ℚ), false, (-13845711 / 500000000000 : ℚ)⟩ | 37 => ⟨2, 13, (4593912190507 / 1000000000000 : ℚ), (1148478047627 / 250000000000 : ℚ), (53975219 / 1000000000000 : ℚ), (2698761 / 50000000000 : ℚ), (-59099906467 / 500000000000 : ℚ), (-118199812733 / 1000000000000 : ℚ), (-248247457747 / 250000000000 : ℚ), (-992989830787 / 1000000000000 : ℚ), (-17389088333 / 100000000000 : ℚ), (529788809493 / 1000000000000 : ℚ), false, (-9486529 / 1000000000000 : ℚ)⟩ | 38 => ⟨2, 14, (2527302625853 / 500000000000 : ℚ), (5054605251707 / 1000000000000 : ℚ), (22524731 / 250000000000 : ℚ), (3603957 / 40000000000 : ℚ), (167787835719 / 500000000000 : ℚ), (335575671639 / 1000000000000 : ℚ), (-471006626509 / 500000000000 : ℚ), (-942013252817 / 1000000000000 : ℚ), (-168792944529 / 1000000000000 : ℚ), (267443374147 / 500000000000 : ℚ), false, (4947749 / 200000000000 : ℚ)⟩ | 39 => ⟨3, 4, (230346530599 / 500000000000 : ℚ), (460693061199 / 1000000000000 : ℚ), (181955651 / 40000000000 : ℚ), (1137222819 / 250000000000 : ℚ), (174950117 / 195312500 : ℚ), (895744599241 / 1000000000000 : ℚ), (444569019411 / 1000000000000 : ℚ), (111142254903 / 250000000000 : ℚ), (-460693061199 / 1000000000000 : ℚ), (2548969401 / 500000000000 : ℚ), true, (3999142039 / 1000000000000 : ℚ)⟩ | 40 => ⟨3, 5, (168927311667 / 200000000000 : ℚ), (824840389 / 976562500 : ℚ), (1090828353 / 1000000000000 : ℚ), (545414177 / 500000000000 : ℚ), (66400308241 / 100000000000 : ℚ), (664003082611 / 1000000000000 : ℚ), (373864917539 / 500000000000 : ℚ), (747729835279 / 1000000000000 : ℚ), (-308367125579 / 500000000000 : ℚ), (17389088333 / 200000000000 : ℚ), true, (677716131 / 1000000000000 : ℚ)⟩ | 41 => ⟨3, 6, (1228580055473 / 1000000000000 : ℚ), (614290027737 / 500000000000 : ℚ), (22524731 / 250000000000 : ℚ), (3603957 / 40000000000 : ℚ), (167787835719 / 500000000000 : ℚ), (335575671639 / 1000000000000 : ℚ), (942013252817 / 1000000000000 : ℚ), (471006626509 / 500000000000 : ℚ), (-66860843537 / 125000000000 : ℚ), (168792944527 / 1000000000000 : ℚ), true, (4947749 / 200000000000 : ℚ)⟩ | 42 => ⟨3, 7, (1689273116671 / 1000000000000 : ℚ), (824840389 / 488281250 : ℚ), (53975219 / 1000000000000 : ℚ), (2698761 / 50000000000 : ℚ), (-59099906467 / 500000000000 : ℚ), (-118199812733 / 1000000000000 : ℚ), (992989830787 / 1000000000000 : ℚ), (248247457747 / 250000000000 : ℚ), (-264894404747 / 500000000000 : ℚ), (173890883329 / 1000000000000 : ℚ), true, (-9486529 / 1000000000000 : ℚ)⟩ | 43 => ⟨3, 8, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (48777267 / 1000000000000 : ℚ), (12194317 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-13845711 / 500000000000 : ℚ)⟩ | 44 => ⟨3, 9, (2555088163591 / 1000000000000 : ℚ), (319386020449 / 125000000000 : ℚ), (20265337 / 500000000000 : ℚ), (1621227 / 40000000000 : ℚ), (-52055022769 / 62500000000 : ℚ), (-832880364103 / 1000000000000 : ℚ), (276726534151 / 500000000000 : ℚ), (553453068503 / 1000000000000 : ℚ), (-232010928207 / 500000000000 : ℚ), (239657836409 / 1000000000000 : ℚ), true, (-4443649 / 125000000000 : ℚ)⟩ | 45 => ⟨3, 10, (2939031660729 / 1000000000000 : ℚ), (293903166073 / 100000000000 : ℚ), (68548389 / 500000000000 : ℚ), (137096779 / 1000000000000 : ℚ), (-244888643447 / 250000000000 : ℚ), (-979554573587 / 1000000000000 : ℚ), (40235723991 / 200000000000 : ℚ), (50294655039 / 250000000000 : ℚ), (-23885897097 / 62500000000 : ℚ), (321505339271 / 1000000000000 : ℚ), true, (-8578099 / 62500000000 : ℚ)⟩ | 46 => ⟨3, 11, (1661487578933 / 500000000000 : ℚ), (3322975157867 / 1000000000000 : ℚ), (38877047 / 1000000000000 : ℚ), (4859631 / 125000000000 : ℚ), (-491797621799 / 500000000000 : ℚ), (-983595243397 / 1000000000000 : ℚ), (-36077914023 / 200000000000 : ℚ), (-90194784957 / 500000000000 : ℚ), (-300326850689 / 1000000000000 : ℚ), (201676421067 / 500000000000 : ℚ), false, (-7788269 / 200000000000 : ℚ)⟩ | 47 => ⟨3, 12, (756733643813 / 200000000000 : ℚ), (1891834109533 / 500000000000 : ℚ), (22308611 / 500000000000 : ℚ), (44617223 / 1000000000000 : ℚ), (-200213628233 / 250000000000 : ℚ), (-800854512731 / 1000000000000 : ℚ), (-29942947809 / 50000000000 : ℚ), (-598858955979 / 1000000000000 : ℚ), (-18451806993 / 62500000000 : ℚ), (81690156187 / 200000000000 : ℚ), false, (-19180677 / 500000000000 : ℚ)⟩ | 48 => ⟨3, 13, (2094395102393 / 500000000000 : ℚ), (4188790204787 / 1000000000000 : ℚ), (48777267 / 1000000000000 : ℚ), (12194317 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (-173205080777 / 200000000000 : ℚ), (-216506350921 / 250000000000 : ℚ), (-234559897609 / 1000000000000 : ℚ), (234559897607 / 500000000000 : ℚ), false, (-13845711 / 500000000000 : ℚ)⟩ | 49 => ⟨3, 14, (72648176031 / 15625000000 : ℚ), (929896653197 / 200000000000 : ℚ), (78547711 / 1000000000000 : ℚ), (306827 / 3906250000 : ℚ), (-31432117519 / 500000000000 : ℚ), (-62864234837 / 1000000000000 : ℚ), (-199604417603 / 200000000000 : ℚ), (-499011043907 / 500000000000 : ℚ), (-229461958807 / 1000000000000 : ℚ), (3704826047 / 7812500000 : ℚ), false, (-10933863 / 1000000000000 : ℚ)⟩ | 50 => ⟨4, 5, (383943497137 / 1000000000000 : ℚ), (191971748569 / 500000000000 : ℚ), (6521840339 / 1000000000000 : ℚ), (326092017 / 50000000000 : ℚ), (927194694557 / 1000000000000 : ℚ), (463597347379 / 500000000000 : ℚ), (374579762033 / 1000000000000 : ℚ), (187289881117 / 500000000000 : ℚ), (-191971748569 / 500000000000 : ℚ), (81847502863 / 1000000000000 : ℚ), true, (5906082127 / 1000000000000 : ℚ)⟩ | 51 => ⟨4, 6, (30715479771 / 40000000000 : ℚ), (191971748569 / 250000000000 : ℚ), (83155323 / 500000000000 : ℚ), (166310647 / 1000000000000 : ℚ), (1438760007 / 2000000000 : ℚ), (719380003701 / 1000000000000 : ℚ), (694616736251 / 1000000000000 : ℚ), (173654184113 / 250000000000 : ℚ), (-269992343549 / 500000000000 : ℚ), (6547800229 / 40000000000 : ℚ), true, (22085997 / 200000000000 : ℚ)⟩ | 52 => ⟨4, 7, (1228580055473 / 1000000000000 : ℚ), (614290027737 / 500000000000 : ℚ), (22524731 / 250000000000 : ℚ), (3603957 / 40000000000 : ℚ), (167787835719 / 500000000000 : ℚ), (335575671639 / 1000000000000 : ℚ), (942013252817 / 1000000000000 : ℚ), (471006626509 / 500000000000 : ℚ), (-66860843537 / 125000000000 : ℚ), (168792944527 / 1000000000000 : ℚ), true, (4947749 / 200000000000 : ℚ)⟩ | 53 => ⟨4, 8, (816851020597 / 500000000000 : ℚ), (326740408239 / 200000000000 : ℚ), (78547711 / 1000000000000 : ℚ), (306827 / 3906250000 : ℚ), (-31432117519 / 500000000000 : ℚ), (-62864234837 / 1000000000000 : ℚ), (499011043907 / 500000000000 : ℚ), (199604417603 / 200000000000 : ℚ), (-474217734017 / 1000000000000 : ℚ), (114730979403 / 500000000000 : ℚ), true, (-10933863 / 1000000000000 : ℚ)⟩ | 54 => ⟨4, 9, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (2807849 / 50000000000 : ℚ), (56156981 / 1000000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-31880971 / 1000000000000 : ℚ)⟩ | 55 => ⟨4, 10, (247833859953 / 100000000000 : ℚ), (2478338599531 / 1000000000000 : ℚ), (166410419 / 1000000000000 : ℚ), (8320521 / 50000000000 : ℚ), (-39399646859 / 50000000000 : ℚ), (-787992936979 / 1000000000000 : ℚ), (30784213933 / 50000000000 : ℚ), (615684278861 / 1000000000000 : ℚ), (-387272292353 / 1000000000000 : ℚ), (31640740047 / 100000000000 : ℚ), true, (-141936211 / 1000000000000 : ℚ)⟩ | 56 => ⟨4, 11, (715570524167 / 250000000000 : ℚ), (2862282096669 / 1000000000000 : ℚ), (10096951 / 250000000000 : ℚ), (8077561 / 200000000000 : ℚ), (-38449829659 / 40000000000 : ℚ), (-480622870637 / 500000000000 : ℚ), (34461623727 / 125000000000 : ℚ), (275692990017 / 1000000000000 : ℚ), (-305424789491 / 1000000000000 : ℚ), (99563725833 / 250000000000 : ℚ), true, (-40300747 / 1000000000000 : ℚ)⟩ | 57 => ⟨4, 12, (1661487578933 / 500000000000 : ℚ), (3322975157867 / 1000000000000 : ℚ), (38877047 / 1000000000000 : ℚ), (4859631 / 125000000000 : ℚ), (-491797621799 / 500000000000 : ℚ), (-983595243397 / 1000000000000 : ℚ), (-36077914023 / 200000000000 : ℚ), (-90194784957 / 500000000000 : ℚ), (-300326850689 / 1000000000000 : ℚ), (201676421067 / 500000000000 : ℚ), false, (-7788269 / 200000000000 : ℚ)⟩ | 58 => ⟨4, 13, (3728097143587 / 1000000000000 : ℚ), (932024285897 / 250000000000 : ℚ), (20265337 / 500000000000 : ℚ), (1621227 / 40000000000 : ℚ), (-52055022769 / 62500000000 : ℚ), (-832880364103 / 1000000000000 : ℚ), (-553453068503 / 1000000000000 : ℚ), (-276726534151 / 500000000000 : ℚ), (-23965783641 / 100000000000 : ℚ), (464021856413 / 1000000000000 : ℚ), false, (-4443649 / 125000000000 : ℚ)⟩ | 59 => ⟨4, 14, (2094395102393 / 500000000000 : ℚ), (4188790204787 / 1000000000000 : ℚ), (2807849 / 50000000000 : ℚ), (56156981 / 1000000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (-173205080777 / 200000000000 : ℚ), (-216506350921 / 250000000000 : ℚ), (-234559897609 / 1000000000000 : ℚ), (234559897607 / 500000000000 : ℚ), false, (-31880971 / 1000000000000 : ℚ)⟩ | 60 => ⟨5, 6, (383943497137 / 1000000000000 : ℚ), (191971748569 / 500000000000 : ℚ), (6521840339 / 1000000000000 : ℚ), (326092017 / 50000000000 : ℚ), (927194694557 / 1000000000000 : ℚ), (463597347379 / 500000000000 : ℚ), (374579762033 / 1000000000000 : ℚ), (187289881117 / 500000000000 : ℚ), (-191971748569 / 500000000000 : ℚ), (81847502863 / 1000000000000 : ℚ), true, (5906082127 / 1000000000000 : ℚ)⟩ | 61 => ⟨5, 7, (168927311667 / 200000000000 : ℚ), (824840389 / 976562500 : ℚ), (1090828353 / 1000000000000 : ℚ), (545414177 / 500000000000 : ℚ), (66400308241 / 100000000000 : ℚ), (664003082611 / 1000000000000 : ℚ), (373864917539 / 500000000000 : ℚ), (747729835279 / 1000000000000 : ℚ), (-308367125579 / 500000000000 : ℚ), (17389088333 / 200000000000 : ℚ), true, (677716131 / 1000000000000 : ℚ)⟩ | 62 => ⟨5, 8, (1249758544057 / 1000000000000 : ℚ), (624879272029 / 500000000000 : ℚ), (348318093 / 500000000000 : ℚ), (696636187 / 1000000000000 : ℚ), (315551491077 / 1000000000000 : ℚ), (157775745639 / 500000000000 : ℚ), (474454227567 / 500000000000 : ℚ), (189781691067 / 200000000000 : ℚ), (-6950815461 / 12500000000 : ℚ), (147614455943 / 1000000000000 : ℚ), true, (36326747 / 200000000000 : ℚ)⟩ | 63 => ⟨5, 9, (342090321051 / 200000000000 : ℚ), (213806450657 / 125000000000 : ℚ), (370216989 / 1000000000000 : ℚ), (37021699 / 100000000000 : ℚ), (-69600878839 / 500000000000 : ℚ), (-139201757477 / 1000000000000 : ℚ), (990264040793 / 1000000000000 : ℚ), (495132020497 / 500000000000 : ℚ), (-275483649039 / 500000000000 : ℚ), (30542478949 / 200000000000 : ℚ), true, (-70196951 / 1000000000000 : ℚ)⟩ | 64 => ⟨5, 10, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (912190523 / 1000000000000 : ℚ), (228047631 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-16183161 / 31250000000 : ℚ)⟩ | 65 => ⟨5, 11, (247833859953 / 100000000000 : ℚ), (2478338599531 / 1000000000000 : ℚ), (166410419 / 1000000000000 : ℚ), (8320521 / 50000000000 : ℚ), (-39399646859 / 50000000000 : ℚ), (-787992936979 / 1000000000000 : ℚ), (30784213933 / 50000000000 : ℚ), (615684278861 / 1000000000000 : ℚ), (-387272292353 / 1000000000000 : ℚ), (31640740047 / 100000000000 : ℚ), true, (-141936211 / 1000000000000 : ℚ)⟩ | 66 => ⟨5, 12, (2939031660729 / 1000000000000 : ℚ), (293903166073 / 100000000000 : ℚ), (68548389 / 500000000000 : ℚ), (137096779 / 1000000000000 : ℚ), (-244888643447 / 250000000000 : ℚ), (-979554573587 / 1000000000000 : ℚ), (40235723991 / 200000000000 : ℚ), (50294655039 / 250000000000 : ℚ), (-23885897097 / 62500000000 : ℚ), (321505339271 / 1000000000000 : ℚ), true, (-8578099 / 62500000000 : ℚ)⟩ | 67 => ⟨5, 13, (66883072929 / 20000000000 : ℚ), (3344153646451 / 1000000000000 : ℚ), (68548389 / 500000000000 : ℚ), (137096779 / 1000000000000 : ℚ), (-244888643447 / 250000000000 : ℚ), (-979554573587 / 1000000000000 : ℚ), (-50294655039 / 250000000000 : ℚ), (-40235723991 / 200000000000 : ℚ), (-321505339273 / 1000000000000 : ℚ), (7643487071 / 20000000000 : ℚ), false, (-8578099 / 62500000000 : ℚ)⟩ | 68 => ⟨5, 14, (59450729807 / 15625000000 : ℚ), (3804846707649 / 1000000000000 : ℚ), (166410419 / 1000000000000 : ℚ), (8320521 / 50000000000 : ℚ), (-39399646859 / 50000000000 : ℚ), (-787992936979 / 1000000000000 : ℚ), (-615684278861 / 1000000000000 : ℚ), (-30784213933 / 50000000000 : ℚ), (-316407400471 / 1000000000000 : ℚ), (189097799 / 488281250 : ℚ), false, (-141936211 / 1000000000000 : ℚ)⟩ | 69 => ⟨6, 7, (230346530599 / 500000000000 : ℚ), (460693061199 / 1000000000000 : ℚ), (181955651 / 40000000000 : ℚ), (1137222819 / 250000000000 : ℚ), (174950117 / 195312500 : ℚ), (895744599241 / 1000000000000 : ℚ), (444569019411 / 1000000000000 : ℚ), (111142254903 / 250000000000 : ℚ), (-460693061199 / 1000000000000 : ℚ), (2548969401 / 500000000000 : ℚ), true, (3999142039 / 1000000000000 : ℚ)⟩ | 70 => ⟨6, 8, (865815046919 / 1000000000000 : ℚ), (21645376173 / 25000000000 : ℚ), (339489541 / 1000000000000 : ℚ), (169744771 / 500000000000 : ℚ), (324009785929 / 500000000000 : ℚ), (648019572059 / 1000000000000 : ℚ), (380811841401 / 500000000000 : ℚ), (761623683003 / 1000000000000 : ℚ), (-318956369871 / 500000000000 : ℚ), (65766953081 / 1000000000000 : ℚ), true, (51716817 / 250000000000 : ℚ)⟩ | 71 => ⟨6, 9, (663254054059 / 500000000000 : ℚ), (1326508108119 / 1000000000000 : ℚ), (20407451 / 125000000000 : ℚ), (163259609 / 1000000000000 : ℚ), (120932868837 / 500000000000 : ℚ), (1934925903 / 8000000000 : ℚ), (121288715771 / 125000000000 : ℚ), (970309726369 / 1000000000000 : ℚ), (-632814800941 / 1000000000000 : ℚ), (35432445941 / 500000000000 : ℚ), true, (1721361 / 50000000000 : ℚ)⟩ | 72 => ⟨6, 10, (342090321051 / 200000000000 : ℚ), (213806450657 / 125000000000 : ℚ), (370216989 / 1000000000000 : ℚ), (37021699 / 100000000000 : ℚ), (-69600878839 / 500000000000 : ℚ), (-139201757477 / 1000000000000 : ℚ), (990264040793 / 1000000000000 : ℚ), (495132020497 / 500000000000 : ℚ), (-275483649039 / 500000000000 : ℚ), (30542478949 / 200000000000 : ℚ), true, (-70196951 / 1000000000000 : ℚ)⟩ | 73 => ⟨6, 11, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (2807849 / 50000000000 : ℚ), (56156981 / 1000000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-31880971 / 1000000000000 : ℚ)⟩ | 74 => ⟨6, 12, (2555088163591 / 1000000000000 : ℚ), (319386020449 / 125000000000 : ℚ), (20265337 / 500000000000 : ℚ), (1621227 / 40000000000 : ℚ), (-52055022769 / 62500000000 : ℚ), (-832880364103 / 1000000000000 : ℚ), (276726534151 / 500000000000 : ℚ), (553453068503 / 1000000000000 : ℚ), (-232010928207 / 500000000000 : ℚ), (239657836409 / 1000000000000 : ℚ), true, (-4443649 / 125000000000 : ℚ)⟩ | 75 => ⟨6, 13, (46253283583 / 15625000000 : ℚ), (2960210149313 / 1000000000000 : ℚ), (38877047 / 1000000000000 : ℚ), (4859631 / 125000000000 : ℚ), (-491797621799 / 500000000000 : ℚ), (-983595243397 / 1000000000000 : ℚ), (90194784957 / 500000000000 : ℚ), (36077914023 / 200000000000 : ℚ), (-80670568427 / 200000000000 : ℚ), (2346303521 / 7812500000 : ℚ), true, (-7788269 / 200000000000 : ℚ)⟩ | 76 => ⟨6, 14, (3420903210511 / 1000000000000 : ℚ), (213806450657 / 62500000000 : ℚ), (10096951 / 250000000000 : ℚ), (8077561 / 200000000000 : ℚ), (-38449829659 / 40000000000 : ℚ), (-480622870637 / 500000000000 : ℚ), (-275692990017 / 1000000000000 : ℚ), (-34461623727 / 125000000000 : ℚ), (-199127451667 / 500000000000 : ℚ), (305424789489 / 1000000000000 : ℚ), false, (-40300747 / 1000000000000 : ℚ)⟩ | 77 => ⟨7, 8, (405121985721 / 1000000000000 : ℚ), (202560992861 / 500000000000 : ℚ), (5060991483 / 1000000000000 : ℚ), (1265247871 / 250000000000 : ℚ), (229763581391 / 250000000000 : ℚ), (183810865153 / 200000000000 : ℚ), (394130874707 / 1000000000000 : ℚ), (98532718727 / 250000000000 : ℚ), (-202560992861 / 500000000000 : ℚ), (60669014279 / 1000000000000 : ℚ), true, (4547371309 / 1000000000000 : ℚ)⟩ | 78 => ⟨7, 9, (865815046919 / 1000000000000 : ℚ), (21645376173 / 25000000000 : ℚ), (339489541 / 1000000000000 : ℚ), (169744771 / 500000000000 : ℚ), (324009785929 / 500000000000 : ℚ), (648019572059 / 1000000000000 : ℚ), (380811841401 / 500000000000 : ℚ), (761623683003 / 1000000000000 : ℚ), (-318956369871 / 500000000000 : ℚ), (65766953081 / 1000000000000 : ℚ), true, (51716817 / 250000000000 : ℚ)⟩ | 79 => ⟨7, 10, (1249758544057 / 1000000000000 : ℚ), (624879272029 / 500000000000 : ℚ), (348318093 / 500000000000 : ℚ), (696636187 / 1000000000000 : ℚ), (315551491077 / 1000000000000 : ℚ), (157775745639 / 500000000000 : ℚ), (474454227567 / 500000000000 : ℚ), (189781691067 / 200000000000 : ℚ), (-6950815461 / 12500000000 : ℚ), (147614455943 / 1000000000000 : ℚ), true, (36326747 / 200000000000 : ℚ)⟩ | 80 => ⟨7, 11, (816851020597 / 500000000000 : ℚ), (326740408239 / 200000000000 : ℚ), (78547711 / 1000000000000 : ℚ), (306827 / 3906250000 : ℚ), (-31432117519 / 500000000000 : ℚ), (-62864234837 / 1000000000000 : ℚ), (499011043907 / 500000000000 : ℚ), (199604417603 / 200000000000 : ℚ), (-474217734017 / 1000000000000 : ℚ), (114730979403 / 500000000000 : ℚ), true, (-10933863 / 1000000000000 : ℚ)⟩ | 81 => ⟨7, 12, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (48777267 / 1000000000000 : ℚ), (12194317 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-13845711 / 500000000000 : ℚ)⟩ | 82 => ⟨7, 13, (1249758544057 / 500000000000 : ℚ), (499903417623 / 200000000000 : ℚ), (22308611 / 500000000000 : ℚ), (44617223 / 1000000000000 : ℚ), (-200213628233 / 250000000000 : ℚ), (-800854512731 / 1000000000000 : ℚ), (598858955979 / 1000000000000 : ℚ), (29942947809 / 50000000000 : ℚ), (-408450780937 / 1000000000000 : ℚ), (147614455943 / 500000000000 : ℚ), true, (-19180677 / 500000000000 : ℚ)⟩ | 83 => ⟨7, 14, (46253283583 / 15625000000 : ℚ), (2960210149313 / 1000000000000 : ℚ), (38877047 / 1000000000000 : ℚ), (4859631 / 125000000000 : ℚ), (-491797621799 / 500000000000 : ℚ), (-983595243397 / 1000000000000 : ℚ), (90194784957 / 500000000000 : ℚ), (36077914023 / 200000000000 : ℚ), (-80670568427 / 200000000000 : ℚ), (2346303521 / 7812500000 : ℚ), true, (-7788269 / 200000000000 : ℚ)⟩ | 84 => ⟨8, 9, (230346530599 / 500000000000 : ℚ), (460693061199 / 1000000000000 : ℚ), (181955651 / 40000000000 : ℚ), (1137222819 / 250000000000 : ℚ), (174950117 / 195312500 : ℚ), (895744599241 / 1000000000000 : ℚ), (444569019411 / 1000000000000 : ℚ), (111142254903 / 250000000000 : ℚ), (-460693061199 / 1000000000000 : ℚ), (2548969401 / 500000000000 : ℚ), true, (3999142039 / 1000000000000 : ℚ)⟩ | 85 => ⟨8, 10, (168927311667 / 200000000000 : ℚ), (824840389 / 976562500 : ℚ), (1090828353 / 1000000000000 : ℚ), (545414177 / 500000000000 : ℚ), (66400308241 / 100000000000 : ℚ), (664003082611 / 1000000000000 : ℚ), (373864917539 / 500000000000 : ℚ), (747729835279 / 1000000000000 : ℚ), (-308367125579 / 500000000000 : ℚ), (17389088333 / 200000000000 : ℚ), true, (677716131 / 1000000000000 : ℚ)⟩ | 86 => ⟨8, 11, (1228580055473 / 1000000000000 : ℚ), (614290027737 / 500000000000 : ℚ), (22524731 / 250000000000 : ℚ), (3603957 / 40000000000 : ℚ), (167787835719 / 500000000000 : ℚ), (335575671639 / 1000000000000 : ℚ), (942013252817 / 1000000000000 : ℚ), (471006626509 / 500000000000 : ℚ), (-66860843537 / 125000000000 : ℚ), (168792944527 / 1000000000000 : ℚ), true, (4947749 / 200000000000 : ℚ)⟩ | 87 => ⟨8, 12, (1689273116671 / 1000000000000 : ℚ), (824840389 / 488281250 : ℚ), (53975219 / 1000000000000 : ℚ), (2698761 / 50000000000 : ℚ), (-59099906467 / 500000000000 : ℚ), (-118199812733 / 1000000000000 : ℚ), (992989830787 / 1000000000000 : ℚ), (248247457747 / 250000000000 : ℚ), (-264894404747 / 500000000000 : ℚ), (173890883329 / 1000000000000 : ℚ), true, (-9486529 / 1000000000000 : ℚ)⟩ | 88 => ⟨8, 13, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (48777267 / 1000000000000 : ℚ), (12194317 / 250000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-13845711 / 500000000000 : ℚ)⟩ | 89 => ⟨8, 14, (2555088163591 / 1000000000000 : ℚ), (319386020449 / 125000000000 : ℚ), (20265337 / 500000000000 : ℚ), (1621227 / 40000000000 : ℚ), (-52055022769 / 62500000000 : ℚ), (-832880364103 / 1000000000000 : ℚ), (276726534151 / 500000000000 : ℚ), (553453068503 / 1000000000000 : ℚ), (-232010928207 / 500000000000 : ℚ), (239657836409 / 1000000000000 : ℚ), true, (-4443649 / 125000000000 : ℚ)⟩ | 90 => ⟨9, 10, (383943497137 / 1000000000000 : ℚ), (191971748569 / 500000000000 : ℚ), (6521840339 / 1000000000000 : ℚ), (326092017 / 50000000000 : ℚ), (927194694557 / 1000000000000 : ℚ), (463597347379 / 500000000000 : ℚ), (374579762033 / 1000000000000 : ℚ), (187289881117 / 500000000000 : ℚ), (-191971748569 / 500000000000 : ℚ), (81847502863 / 1000000000000 : ℚ), true, (5906082127 / 1000000000000 : ℚ)⟩ | 91 => ⟨9, 11, (30715479771 / 40000000000 : ℚ), (191971748569 / 250000000000 : ℚ), (83155323 / 500000000000 : ℚ), (166310647 / 1000000000000 : ℚ), (1438760007 / 2000000000 : ℚ), (719380003701 / 1000000000000 : ℚ), (694616736251 / 1000000000000 : ℚ), (173654184113 / 250000000000 : ℚ), (-269992343549 / 500000000000 : ℚ), (6547800229 / 40000000000 : ℚ), true, (22085997 / 200000000000 : ℚ)⟩ | 92 => ⟨9, 12, (1228580055473 / 1000000000000 : ℚ), (614290027737 / 500000000000 : ℚ), (22524731 / 250000000000 : ℚ), (3603957 / 40000000000 : ℚ), (167787835719 / 500000000000 : ℚ), (335575671639 / 1000000000000 : ℚ), (942013252817 / 1000000000000 : ℚ), (471006626509 / 500000000000 : ℚ), (-66860843537 / 125000000000 : ℚ), (168792944527 / 1000000000000 : ℚ), true, (4947749 / 200000000000 : ℚ)⟩ | 93 => ⟨9, 13, (816851020597 / 500000000000 : ℚ), (326740408239 / 200000000000 : ℚ), (78547711 / 1000000000000 : ℚ), (306827 / 3906250000 : ℚ), (-31432117519 / 500000000000 : ℚ), (-62864234837 / 1000000000000 : ℚ), (499011043907 / 500000000000 : ℚ), (199604417603 / 200000000000 : ℚ), (-474217734017 / 1000000000000 : ℚ), (114730979403 / 500000000000 : ℚ), true, (-10933863 / 1000000000000 : ℚ)⟩ | 94 => ⟨9, 14, (2094395102393 / 1000000000000 : ℚ), (1047197551197 / 500000000000 : ℚ), (2807849 / 50000000000 : ℚ), (56156981 / 1000000000000 : ℚ), (-500000000101 / 1000000000000 : ℚ), (-499999999899 / 1000000000000 : ℚ), (216506350921 / 250000000000 : ℚ), (173205080777 / 200000000000 : ℚ), (-29319987201 / 62500000000 : ℚ), (234559897607 / 1000000000000 : ℚ), true, (-31880971 / 1000000000000 : ℚ)⟩ | 95 => ⟨10, 11, (383943497137 / 1000000000000 : ℚ), (191971748569 / 500000000000 : ℚ), (6521840339 / 1000000000000 : ℚ), (326092017 / 50000000000 : ℚ), (927194694557 / 1000000000000 : ℚ), (463597347379 / 500000000000 : ℚ), (374579762033 / 1000000000000 : ℚ), (187289881117 / 500000000000 : ℚ), (-191971748569 / 500000000000 : ℚ), (81847502863 / 1000000000000 : ℚ), true, (5906082127 / 1000000000000 : ℚ)⟩ | 96 => ⟨10, 12, (168927311667 / 200000000000 : ℚ), (824840389 / 976562500 : ℚ), (1090828353 / 1000000000000 : ℚ), (545414177 / 500000000000 : ℚ), (66400308241 / 100000000000 : ℚ), (664003082611 / 1000000000000 : ℚ), (373864917539 / 500000000000 : ℚ), (747729835279 / 1000000000000 : ℚ), (-308367125579 / 500000000000 : ℚ), (17389088333 / 200000000000 : ℚ), true, (677716131 / 1000000000000 : ℚ)⟩ | 97 => ⟨10, 13, (1249758544057 / 1000000000000 : ℚ), (624879272029 / 500000000000 : ℚ), (348318093 / 500000000000 : ℚ), (696636187 / 1000000000000 : ℚ), (315551491077 / 1000000000000 : ℚ), (157775745639 / 500000000000 : ℚ), (474454227567 / 500000000000 : ℚ), (189781691067 / 200000000000 : ℚ), (-6950815461 / 12500000000 : ℚ), (147614455943 / 1000000000000 : ℚ), true, (36326747 / 200000000000 : ℚ)⟩ | 98 => ⟨10, 14, (342090321051 / 200000000000 : ℚ), (213806450657 / 125000000000 : ℚ), (370216989 / 1000000000000 : ℚ), (37021699 / 100000000000 : ℚ), (-69600878839 / 500000000000 : ℚ), (-139201757477 / 1000000000000 : ℚ), (990264040793 / 1000000000000 : ℚ), (495132020497 / 500000000000 : ℚ), (-275483649039 / 500000000000 : ℚ), (30542478949 / 200000000000 : ℚ), true, (-70196951 / 1000000000000 : ℚ)⟩ | 99 => ⟨11, 12, (230346530599 / 500000000000 : ℚ), (460693061199 / 1000000000000 : ℚ), (181955651 / 40000000000 : ℚ), (1137222819 / 250000000000 : ℚ), (174950117 / 195312500 : ℚ), (895744599241 / 1000000000000 : ℚ), (444569019411 / 1000000000000 : ℚ), (111142254903 / 250000000000 : ℚ), (-460693061199 / 1000000000000 : ℚ), (2548969401 / 500000000000 : ℚ), true, (3999142039 / 1000000000000 : ℚ)⟩ | 100 => ⟨11, 13, (865815046919 / 1000000000000 : ℚ), (21645376173 / 25000000000 : ℚ), (339489541 / 1000000000000 : ℚ), (169744771 / 500000000000 : ℚ), (324009785929 / 500000000000 : ℚ), (648019572059 / 1000000000000 : ℚ), (380811841401 / 500000000000 : ℚ), (761623683003 / 1000000000000 : ℚ), (-318956369871 / 500000000000 : ℚ), (65766953081 / 1000000000000 : ℚ), true, (51716817 / 250000000000 : ℚ)⟩ | 101 => ⟨11, 14, (663254054059 / 500000000000 : ℚ), (1326508108119 / 1000000000000 : ℚ), (20407451 / 125000000000 : ℚ), (163259609 / 1000000000000 : ℚ), (120932868837 / 500000000000 : ℚ), (1934925903 / 8000000000 : ℚ), (121288715771 / 125000000000 : ℚ), (970309726369 / 1000000000000 : ℚ), (-632814800941 / 1000000000000 : ℚ), (35432445941 / 500000000000 : ℚ), true, (1721361 / 50000000000 : ℚ)⟩ | 102 => ⟨12, 13, (405121985721 / 1000000000000 : ℚ), (202560992861 / 500000000000 : ℚ), (5060991483 / 1000000000000 : ℚ), (1265247871 / 250000000000 : ℚ), (229763581391 / 250000000000 : ℚ), (183810865153 / 200000000000 : ℚ), (394130874707 / 1000000000000 : ℚ), (98532718727 / 250000000000 : ℚ), (-202560992861 / 500000000000 : ℚ), (60669014279 / 1000000000000 : ℚ), true, (4547371309 / 1000000000000 : ℚ)⟩ | 103 => ⟨12, 14, (865815046919 / 1000000000000 : ℚ), (21645376173 / 25000000000 : ℚ), (339489541 / 1000000000000 : ℚ), (169744771 / 500000000000 : ℚ), (324009785929 / 500000000000 : ℚ), (648019572059 / 1000000000000 : ℚ), (380811841401 / 500000000000 : ℚ), (761623683003 / 1000000000000 : ℚ), (-318956369871 / 500000000000 : ℚ), (65766953081 / 1000000000000 : ℚ), true, (51716817 / 250000000000 : ℚ)⟩ | _ => ⟨13, 14, (230346530599 / 500000000000 : ℚ), (460693061199 / 1000000000000 : ℚ), (181955651 / 40000000000 : ℚ), (1137222819 / 250000000000 : ℚ), (174950117 / 195312500 : ℚ), (895744599241 / 1000000000000 : ℚ), (444569019411 / 1000000000000 : ℚ), (111142254903 / 250000000000 : ℚ), (-460693061199 / 1000000000000 : ℚ), (2548969401 / 500000000000 : ℚ), true, (3999142039 / 1000000000000 : ℚ)⟩)

def factor : Fin 14 → Fin 14 → ℚ := ![
  ![(1 / 1 : ℚ), (-3999142039 / 9870067133 : ℚ), (-206867268 / 9870067133 : ℚ), (-34427220 / 9870067133 : ℚ), (70196951 / 9870067133 : ℚ), (31880971 / 9870067133 : ℚ), (35549192 / 9870067133 : ℚ), (38941345 / 9870067133 : ℚ), (40300747 / 9870067133 : ℚ), (141936211 / 9870067133 : ℚ), (31880971 / 9870067133 : ℚ), (10933863 / 9870067133 : ℚ), (-24738745 / 9870067133 : ℚ), (-110429985 / 9870067133 : ℚ)],
  ![(0 / 1 : ℚ), (1 / 1 : ℚ), (-45710151686459966549 / 75813929166753575107 : ℚ), (-2179473165568204224 / 75813929166753575107 : ℚ), (-1512009580313808666 / 75813929166753575107 : ℚ), (235414493203264648 / 75813929166753575107 : ℚ), (415482462327915614 / 75813929166753575107 : ℚ), (534361109137480537 / 75813929166753575107 : ℚ), (545522100930117018 / 75813929166753575107 : ℚ), (1922285676322796901 / 75813929166753575107 : ℚ), (478369442934146405 / 75813929166753575107 : ℚ), (317042265320199783 / 75813929166753575107 : ℚ), (-5301077032449698 / 75813929166753575107 : ℚ), (-685798269315807500 / 75813929166753575107 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-313338929051283352304253088885 / 493167067244636215721629128719 : ℚ), (-58271183578542747258706144143 / 493167067244636215721629128719 : ℚ), (-734633834760732989006031759 / 493167067244636215721629128719 : ℚ), (2699876319427136535984684369 / 493167067244636215721629128719 : ℚ), (4636000424861152516555340455 / 493167067244636215721629128719 : ℚ), (5285577585283624815520872182 / 493167067244636215721629128719 : ℚ), (19533434527956229278694477633 / 493167067244636215721629128719 : ℚ), (5218374420233876603562117492 / 493167067244636215721629128719 : ℚ), (4393981577964547849422160113 / 493167067244636215721629128719 : ℚ), (2035535639142094805727671020 / 493167067244636215721629128719 : ℚ), (-2522594603143298001924542579 / 493167067244636215721629128719 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-1577785538175448344370749410191971183667 / 1784686304737494556355329365378411093864 : ℚ), (-4758640133388676977435753283098996171 / 297447717456249092725888227563068515644 : ℚ), (-23987195489813592716511186702111086 / 223085788092186819544416170672301386733 : ℚ), (12693676548876005703065686491035900267 / 1784686304737494556355329365378411093864 : ℚ), (38420849092703210805216116292687184147 / 3569372609474989112710658730756822187728 : ℚ), (1252065197849396965 / 29070018170312050742 : ℚ), (42184512767212872108314246209702529093 / 3569372609474989112710658730756822187728 : ℚ), (18919560694263706253182107206442620629 / 1784686304737494556355329365378411093864 : ℚ), (1618399293773061411183228211007086775 / 223085788092186819544416170672301386733 : ℚ), (343476614954509493889868432787456267 / 297447717456249092725888227563068515644 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-5362397158246720319968384384209991200104834021118 / 5385483919031537284801136153410104952457241989017 : ℚ), (-601090946124017583678926403371102843562876758048 / 5385483919031537284801136153410104952457241989017 : ℚ), (-114305054989684099750925359654512369350655427085 / 5385483919031537284801136153410104952457241989017 : ℚ), (264356394195536359366880068322240961233343802439 / 10770967838063074569602272306820209904914483978034 : ℚ), (737762870458046968629786157831934580624135896988 / 5385483919031537284801136153410104952457241989017 : ℚ), (404107312561948893600865405691104695699520370353 / 10770967838063074569602272306820209904914483978034 : ℚ), (189616033177282017435090147380181960096700828385 / 5385483919031537284801136153410104952457241989017 : ℚ), (166873908015589857758805611862460264851069439412 / 5385483919031537284801136153410104952457241989017 : ℚ), (129205132811018163086288154348599394048712848990 / 5385483919031537284801136153410104952457241989017 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-25150581243267523479058187814902200338819339682849447855420 / 20919590071905242601565338575246166152304183550002851399899 : ℚ), (-1797635696792972917345763906595261010092656335150051059245 / 20919590071905242601565338575246166152304183550002851399899 : ℚ), (1229086591246217570377693931363895069425694340754801809461 / 41839180143810485203130677150492332304608367100005702799798 : ℚ), (4834714747717682516150927584929598206500845763017490685897 / 20919590071905242601565338575246166152304183550002851399899 : ℚ), (2784922672955995513547754786006879738025630607232291132409 / 41839180143810485203130677150492332304608367100005702799798 : ℚ), (1337265852227598721326614621857996667494620821516361191343 / 20919590071905242601565338575246166152304183550002851399899 : ℚ), (1217699310867499918808068093636452013060990251092164197206 / 20919590071905242601565338575246166152304183550002851399899 : ℚ), (997013216771901089780334358751812514547688931831585218433 / 20919590071905242601565338575246166152304183550002851399899 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-103839344899662066742593807667954467236980961725375913963879053460510 / 75545570987836356053316258500528636854665576516874956239885770979009 : ℚ), (-1128944144959126063288104667135828012069219285499066719670810952646 / 75545570987836356053316258500528636854665576516874956239885770979009 : ℚ), (20647346622487220274274015410042967873936242932714125082810123729906 / 75545570987836356053316258500528636854665576516874956239885770979009 : ℚ), (7244666087137029731520230073458363400380828474971150586971014722875 / 75545570987836356053316258500528636854665576516874956239885770979009 : ℚ), (7309594097906537317991211999956590874543731470748973309584702730617 / 75545570987836356053316258500528636854665576516874956239885770979009 : ℚ), (6924853945702914564456353454135452769702620766329112254860900432070 / 75545570987836356053316258500528636854665576516874956239885770979009 : ℚ), (5828950965420211860111705059058988118264799075044343159551185100596 / 75545570987836356053316258500528636854665576516874956239885770979009 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-153437891674016621157735155742710477294829854636889849883276677469248072091808 / 92388502483783287215699726859452188588026921702903826755458832896054271302653 : ℚ), (57946520489255046667433699992962417702746092089193106418396049883809402760383 / 184777004967566574431399453718904377176053843405807653510917665792108542605306 : ℚ), (18001553462743165915312165686888077379419788368008366846629936950067196995353 / 92388502483783287215699726859452188588026921702903826755458832896054271302653 : ℚ), (19424741016547098404123579014231848742696642260483217174276167005588278705794 / 92388502483783287215699726859452188588026921702903826755458832896054271302653 : ℚ), (19096584877247667303390044645741915301350310779723894636911965700086503489521 / 92388502483783287215699726859452188588026921702903826755458832896054271302653 : ℚ), (16570992194457207757413902622728667450530598472841952626252920513866206868188 / 92388502483783287215699726859452188588026921702903826755458832896054271302653 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-1726630673950730715147593678798375768943895252875400188537534516410912576853749881716598 / 1150711258142080757443134721362581536533407839071953221618324549961221615778621039270449 : ℚ), (247950562836324314364897902654747340417078678245324045969060702552244432260339075747405 / 1150711258142080757443134721362581536533407839071953221618324549961221615778621039270449 : ℚ), (303150800484498241999003327096252308826962800162573212981292609257258985145277940012630 / 1150711258142080757443134721362581536533407839071953221618324549961221615778621039270449 : ℚ), (311732553950871453297437943804081261329964237615620505356952704086775289101361061662946 / 1150711258142080757443134721362581536533407839071953221618324549961221615778621039270449 : ℚ), (279701341488083408830755782338314504108463880289591847480894591783849288060441639555820 / 1150711258142080757443134721362581536533407839071953221618324549961221615778621039270449 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-12064775449147350156798840919202975658857421669924095272976831845016100740243554756480864336901832 / 9008093525957987751601253343454298673518159315711896025712340184887677058796436023512716265429165 : ℚ), (467928873481184760741254873042618634761283160971596578224244892652934690567989174124670565387996 / 9008093525957987751601253343454298673518159315711896025712340184887677058796436023512716265429165 : ℚ), (1735820271745259850347060650741903388452569571922220367813532001201298884725410771312922429115896 / 9008093525957987751601253343454298673518159315711896025712340184887677058796436023512716265429165 : ℚ), (429820935015669518151701663153362192642875798175347593240529685894793510748292190552616332754576 / 1801618705191597550320250668690859734703631863142379205142468036977535411759287204702543253085833 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-18302432716823156971767476616953088288191931392388653795870551312970064660931923726954442938796752712211153 / 11487146568469059205568785866603780106118215325566295343675289777625504395925994814668923036786848663741306 : ℚ), (2109704066120190307070034977558596078572817890151010429916965820137562616162502318776640565169521631554017 / 11487146568469059205568785866603780106118215325566295343675289777625504395925994814668923036786848663741306 : ℚ), (2081465246779334264542305126012942741610518558730710950141790614646835358650150453390030107015636607395770 / 5743573284234529602784392933301890053059107662783147671837644888812752197962997407334461518393424331870653 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-8084275655004192796434290583993697251706812987358334445008446387408124752947348149840045330034013192904313241396295 / 4659353563598637762971662859720215648835508384793747568854646133446171318299280361587452861506464212259491844181193 : ℚ), (5067849793665195348532588950010741218430679043698060257426063415188185329845937318374467776626432972748108877139750 / 13978060690795913288914988579160646946506525154381242706563938400338513954897841084762358584519392636778475532543579 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (-3674624346473633733291567213598109944873937443406126521367005838115149503678454505130131942155193267311607463063332450152707 / 1585165240910982910937548007654571962432736312020361925677555690789198190157456886848969587745193407347805585255206446787618 : ℚ)],
  ![(0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ)]]

def pivot : Fin 14 → ℚ := ![(9870067133 / 1000000000000 : ℚ), (75813929166753575107 / 9870067133000000000000 : ℚ), (493167067244636215721629128719 / 75813929166753575107000000000000 : ℚ), (223085788092186819544416170672301386733 / 30822941702789763482601820544937500000000 : ℚ), (5385483919031537284801136153410104952457241989017 / 892343152368747278177664682689205546932000000000000 : ℚ), (20919590071905242601565338575246166152304183550002851399899 / 5385483919031537284801136153410104952457241989017000000000000 : ℚ), (75545570987836356053316258500528636854665576516874956239885770979009 / 20919590071905242601565338575246166152304183550002851399899000000000000 : ℚ), (92388502483783287215699726859452188588026921702903826755458832896054271302653 / 37772785493918178026658129250264318427332788258437478119942885489504500000000000 : ℚ), (1150711258142080757443134721362581536533407839071953221618324549961221615778621039270449 / 369554009935133148862798907437808754352107686811615307021835331584217085210612000000000000 : ℚ), (1801618705191597550320250668690859734703631863142379205142468036977535411759287204702543253085833 / 460284503256832302977253888545032614613363135628781288647329819984488646311448415708179600000000000 : ℚ), (5743573284234529602784392933301890053059107662783147671837644888812752197962997407334461518393424331870653 / 2252023381489496937900313335863574668379539828927974006428085046221919264699109005878179066357291250000000000 : ℚ), (13978060690795913288914988579160646946506525154381242706563938400338513954897841084762358584519392636778475532543579 / 5743573284234529602784392933301890053059107662783147671837644888812752197962997407334461518393424331870653000000000000 : ℚ), (792582620455491455468774003827285981216368156010180962838777845394599095078728443424484793872596703673902792627603223393809 / 582419195449829720371457857465026956104438548099218446106830766680771414787410045198431607688308026532436480522649125000000000 : ℚ), (1641951123118172392034682802180041763112429834501046437456007820368706656494476021346662035586966657090138488888893933551350745641361 / 1188873930683237183203161005740928971824552234015271444258166768091898642618092665136727190808895055510854188941404835090713500000000000 : ℚ)]

def gram : Energy.Graph.GramDomination.Certificate 14 14 := ⟨factor, pivot⟩

end DiskCovering.N27.Lower.Candidate.MinorantData
end

section
/-!
The real Dirichlet response of the actual 93 rods.  The original center and
face identities are retained by a proved bijection with Fin 63.  The finite
pair table is the lexicographic list of every unordered anchor pair.  All
response identities below concern exact real weights and an exact solution
of A*T+F=0; rational intervals never replace those equations.
-/
namespace DiskCovering.N27.Lower.Candidate.Response
open Energy.Graph (divergence scalarDivergence sum_scalarDivergence_mul weightedEnergy weightedEnergy_le_of_harmonic weightedForce)
open Energy.Harmonic (harmonic_edge_difference_unique)
open Geometry.Basic (cross vsmul vsub)
open scoped BigOperators Matrix

abbrev ResponseMatrix := Matrix (Fin 48) (Fin 15) ℝ

/-- The single canonical 105-pair enumeration used by the symbolic bridge. -/
def pairs : Fin 105 → Anchor × Anchor := (fun | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5) | 5 => (0, 6) | 6 => (0, 7) | 7 => (0, 8) | 8 => (0, 9) | 9 => (0, 10) | 10 => (0, 11) | 11 => (0, 12) | 12 => (0, 13) | 13 => (0, 14) | 14 => (1, 2) | 15 => (1, 3) | 16 => (1, 4) | 17 => (1, 5) | 18 => (1, 6) | 19 => (1, 7) | 20 => (1, 8) | 21 => (1, 9) | 22 => (1, 10) | 23 => (1, 11) | 24 => (1, 12) | 25 => (1, 13) | 26 => (1, 14) | 27 => (2, 3) | 28 => (2, 4) | 29 => (2, 5) | 30 => (2, 6) | 31 => (2, 7) | 32 => (2, 8) | 33 => (2, 9) | 34 => (2, 10) | 35 => (2, 11) | 36 => (2, 12) | 37 => (2, 13) | 38 => (2, 14) | 39 => (3, 4) | 40 => (3, 5) | 41 => (3, 6) | 42 => (3, 7) | 43 => (3, 8) | 44 => (3, 9) | 45 => (3, 10) | 46 => (3, 11) | 47 => (3, 12) | 48 => (3, 13) | 49 => (3, 14) | 50 => (4, 5) | 51 => (4, 6) | 52 => (4, 7) | 53 => (4, 8) | 54 => (4, 9) | 55 => (4, 10) | 56 => (4, 11) | 57 => (4, 12) | 58 => (4, 13) | 59 => (4, 14) | 60 => (5, 6) | 61 => (5, 7) | 62 => (5, 8) | 63 => (5, 9) | 64 => (5, 10) | 65 => (5, 11) | 66 => (5, 12) | 67 => (5, 13) | 68 => (5, 14) | 69 => (6, 7) | 70 => (6, 8) | 71 => (6, 9) | 72 => (6, 10) | 73 => (6, 11) | 74 => (6, 12) | 75 => (6, 13) | 76 => (6, 14) | 77 => (7, 8) | 78 => (7, 9) | 79 => (7, 10) | 80 => (7, 11) | 81 => (7, 12) | 82 => (7, 13) | 83 => (7, 14) | 84 => (8, 9) | 85 => (8, 10) | 86 => (8, 11) | 87 => (8, 12) | 88 => (8, 13) | 89 => (8, 14) | 90 => (9, 10) | 91 => (9, 11) | 92 => (9, 12) | 93 => (9, 13) | 94 => (9, 14) | 95 => (10, 11) | 96 => (10, 12) | 97 => (10, 13) | 98 => (10, 14) | 99 => (11, 12) | 100 => (11, 13) | 101 => (11, 14) | 102 => (12, 13) | 103 => (12, 14) | _ => (13, 14))

/-- This only binds a finite table's endpoints; it imposes no geometric
or analytic hypothesis.  It is directly decidable for the actual table. -/
def Matches (b : Fin 105 → DiskCovering.N27.Lower.Candidate.FullAngle.PairBounds) : Prop :=
  ∀ e, (b e).left = (pairs e).1 ∧ (b e).right = (pairs e).2

instance (b : Fin 105 → DiskCovering.N27.Lower.Candidate.FullAngle.PairBounds) : Decidable (Matches b) := by
  unfold Matches
  infer_instance


noncomputable section

@[simp] theorem indexedPosition_anchor (p : Realization) (i : Anchor) :
    indexedPosition p (Fin.castAdd 48 i) = p.anchors i := by
  simp [indexedPosition, vertexAtIndex, DiskCovering.N27.Lower.Candidate.Realization.position]

def force (p : Realization) (w : Rod → ℝ) (v : Vertex) : Point :=
  divergence (fun e => (endpoints e).1) (fun e => (endpoints e).2)
    (weightedForce endpoints w p.position) v

def indexedForce (p : Fin 63 → Point) (w : Rod → ℝ) (v : Fin 63) : Point :=
  divergence (fun e => (indexedEndpoints e).1) (fun e => (indexedEndpoints e).2)
    (weightedForce indexedEndpoints w p) v

@[simp] theorem indexedForce_reindex (p : Realization) (w : Rod → ℝ) (v : Vertex) :
    indexedForce (indexedPosition p) w (vertexIndex v) = force p w v := by
  apply Prod.ext <;>
    simp [indexedForce, force, divergence, scalarDivergence, weightedForce,
      indexedEndpoints, indexedPosition, vertexIndex_eq]

@[simp] theorem indexed_energy (p : Realization) (w : Rod → ℝ) :
    weightedEnergy indexedEndpoints w (indexedPosition p) = p.energy w := by
  simp [weightedEnergy, indexedEndpoints, indexedPosition, DiskCovering.N27.Lower.Candidate.Realization.energy]

def fullResponse (T : ResponseMatrix) : Matrix (Fin 63) Anchor ℝ :=
  Energy.Harmonic.DirichletResponse.fullResponse T

def difference (T : ResponseMatrix) (e : Rod) (i : Anchor) : ℝ :=
  fullResponse T (indexedEndpoints e).1 i - fullResponse T (indexedEndpoints e).2 i

def gram (w : Rod → ℝ) (T : ResponseMatrix) (i j : Anchor) : ℝ :=
  ∑ e, w e * difference T e i * difference T e j

def kappa (w : Rod → ℝ) (T : ResponseMatrix) (i j : Anchor) : ℝ :=
  -gram w T i j

def responsePosition (T : ResponseMatrix) (θ : Anchor → ℝ) : Fin 63 → Point :=
  Energy.Harmonic.DirichletResponse.realization T θ

def anchorSet : Finset (Fin 63) := Finset.univ.image (Fin.castAdd 48)

def Equation (w : Rod → ℝ) (T : ResponseMatrix) : Prop :=
  Energy.Harmonic.DirichletResponse.freeLaplacian (a := 15) (f := 48) indexedEndpoints w * T +
    Energy.Harmonic.DirichletResponse.boundaryBlock (a := 15) (f := 48) indexedEndpoints w = 0

def Nonsingular (w : Rod → ℝ) : Prop :=
  IsUnit (Energy.Harmonic.DirichletResponse.freeLaplacian (a := 15) (f := 48) indexedEndpoints w)


def pairEnergy (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ) : ℝ :=
  Energy.Analytic.AnchoredTaylor.pairEnergy (fun e => kappa w T (pairs e).1 (pairs e).2)
    (fun e => θ (pairs e).2 - θ (pairs e).1)

theorem sum_pairs (f : Anchor → Anchor → ℝ) :
    (∑ e, f (pairs e).1 (pairs e).2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  classical
  have injective : Function.Injective pairs := by decide +kernel
  have image : Finset.univ.image pairs =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Anchor × Anchor => p.1 < p.2) := by
    decide +kernel
  calc
    _ = ∑ p ∈ Finset.univ.image pairs, f p.1 p.2 := by
      symm
      exact Finset.sum_image (fun a _ b _ h => injective h)
    _ = _ := by rw [image, Finset.sum_filter, Finset.sum_product]

/-- A symmetric diagonal-zero sum counts each listed pair exactly twice. -/
theorem two_sum_pairs (f : Anchor → Anchor → ℝ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 * (∑ e, f (pairs e).1 (pairs e).2) = ∑ i, ∑ j, f i j := by
  rw [sum_pairs]
  have ht (i j : Anchor) : f i j =
      (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst j; simp [hdiag]
    · simp [h, not_lt_of_ge h.le, hsym]
  have hsum : (∑ i, ∑ j, f i j) =
      (∑ i, ∑ j, if i < j then f i j else 0) +
      (∑ i, ∑ j, if j < i then f j i else 0) := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then f i j else 0) +
          (if j < i then f j i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact ht i j
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hs := Finset.sum_comm (s := (Finset.univ : Finset Anchor))
    (t := (Finset.univ : Finset Anchor))
    (f := fun i j => if j < i then f j i else 0)
  linarith

theorem gram_symmetric (w : Rod → ℝ) (T : ResponseMatrix) (i j : Anchor) :
    gram w T i j = gram w T j i := by
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem kappa_symmetric (w : Rod → ℝ) (T : ResponseMatrix) (i j : Anchor) :
    kappa w T i j = kappa w T j i := by
  simp only [kappa, gram_symmetric w T i j]

theorem fullResponse_row_sum (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (v : Fin 63) :
    ∑ i, fullResponse T v i = 1 := by
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i; simp [fullResponse, Energy.Harmonic.DirichletResponse.fullResponse]
  · intro k
    unfold Nonsingular at hu
    unfold Equation at hT
    simpa only [fullResponse, Energy.Harmonic.DirichletResponse.fullResponse, Fin.addCases_right] using
      Energy.Harmonic.DirichletResponse.response_row_sum (a := 15) (f := 48) indexedEndpoints w T hu hT k

theorem difference_row_sum (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (e : Rod) :
    ∑ i, difference T e i = 0 := by
  simp only [difference, Finset.sum_sub_distrib,
    fullResponse_row_sum w T hu hT, sub_self]

theorem gram_row_sum (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (i : Anchor) :
    ∑ j, gram w T i j = 0 := by
  unfold gram
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, difference_row_sum w T hu hT, mul_zero]
  simp

theorem energy_gram (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ) :
    weightedEnergy indexedEndpoints w (responsePosition T θ) =
      ∑ i, ∑ j, gram w T i j * Real.cos (θ i - θ j) := by
  let rows : Fin 63 → Anchor → ℝ := fun v i => fullResponse T v i
  change weightedEnergy indexedEndpoints w (Energy.Harmonic.HarmonicFourier.realization rows θ) = _
  unfold weightedEnergy
  simp_rw [Energy.Harmonic.HarmonicFourier.rod_quadratic]
  unfold Energy.Harmonic.HarmonicFourier.quadratic
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [gram, difference, Energy.Harmonic.HarmonicFourier.difference, rows, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem energy_eq_pairEnergy (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (θ : Anchor → ℝ) :
    weightedEnergy indexedEndpoints w (responsePosition T θ) = pairEnergy w T θ := by
  let f : Anchor → Anchor → ℝ := fun i j =>
    2*kappa w T i j*(1-Real.cos (θ j-θ i))
  have cos_swap (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
    rw [show a - b = -(b - a) by ring, Real.cos_neg]
  have hf : ∀ i j, f i j = f j i := by
    intro i j
    dsimp [f]
    rw [kappa_symmetric w T i j, cos_swap (θ j) (θ i)]
  have hd : ∀ i, f i i = 0 := by intro i; simp [f]
  have hp := two_sum_pairs f hf hd
  have ht (i j : Anchor) : f i j =
      2*(gram w T i j*Real.cos (θ i-θ j))-2*gram w T i j := by
    dsimp [f, kappa]
    rw [cos_swap (θ j) (θ i)]
    ring
  have hz : (∑ i, ∑ j, gram w T i j) = 0 := by
    simp [gram_row_sum w T hu hT]
  have he : (∑ i, ∑ j, f i j) =
      2*weightedEnergy indexedEndpoints w (responsePosition T θ) := by
    rw [energy_gram]
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hz]
    ring
  change 2*pairEnergy w T θ = ∑ i, ∑ j, f i j at hp
  rw [he] at hp
  linarith

theorem pairEnergy_matches (b : Fin 105 → DiskCovering.N27.Lower.Candidate.FullAngle.PairBounds) (hb : Matches b)
    (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ) :
    pairEnergy w T θ = Energy.Analytic.AnchoredTaylor.pairEnergy
      (fun e => kappa w T (b e).left (b e).right) (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles b θ) := by
  unfold pairEnergy Energy.Analytic.AnchoredTaylor.pairEnergy DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles
  apply Finset.sum_congr rfl
  intro e _
  simp only [(hb e).1, (hb e).2]

theorem response_free (w : Rod → ℝ) (T : ResponseMatrix) (hT : Equation w T)
    (θ : Anchor → ℝ) :
    ∀ v ∉ anchorSet, indexedForce (responsePosition T θ) w v = (0,0) := by
  intro v
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i hi
    exact False.elim (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · intro i _
    unfold Equation at hT
    exact Energy.Harmonic.DirichletResponse.response_balance (a := 15) (f := 48) indexedEndpoints w T hT θ i

theorem original_free (p : Realization) (w : Rod → ℝ)
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0)) :
    ∀ v ∉ anchorSet, indexedForce (indexedPosition p) w v = (0,0) := by
  intro v
  refine Fin.addCases (m := 15) (n := 48) ?_ ?_ v
  · intro i hi
    exact False.elim (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · intro j _
    refine Fin.addCases (m := 27) (n := 21) ?_ ?_ j
    · intro i
      change indexedForce (indexedPosition p) w (vertexIndex (.inr (.inl i))) = _
      rw [indexedForce_reindex]
      exact hfree (.inl i)
    · intro f
      change indexedForce (indexedPosition p) w (vertexIndex (.inr (.inr f))) = _
      rw [indexedForce_reindex]
      exact hfree (.inr f)

theorem response_anchor_matches (p : Realization) (T : ResponseMatrix)
    (θ : Anchor → ℝ) (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i))) :
    ∀ v ∈ anchorSet, responsePosition T θ v = indexedPosition p v := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  rw [indexedPosition_anchor, ha i]
  exact Energy.Harmonic.DirichletResponse.realization_anchor T θ i

/-- Exact Schur lower bound for any nonsymmetric physical realization.
The same witnesses and centers are kept at every incident rod. -/
theorem pairEnergy_le_actual (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (hw : ∀ e, 0 ≤ w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i))) :
    pairEnergy w T θ ≤ p.energy w := by
  have h := weightedEnergy_le_of_harmonic indexedEndpoints w
    (responsePosition T θ) (indexedPosition p) anchorSet hw
    (response_anchor_matches p T θ ha) (response_free w T hT θ)
  rw [energy_eq_pairEnergy w T hu hT, indexed_energy] at h
  exact h

/-- A balanced physical root has exactly the same boundary energy.
This uses both true harmonic equilibria, not overlapping coordinate boxes. -/
theorem pairEnergy_eq_of_balanced (w : Rod → ℝ) (T : ResponseMatrix)
    (hu : Nonsingular w) (hT : Equation w T) (hw : ∀ e, 0 ≤ w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0)) :
    pairEnergy w T θ = p.energy w := by
  apply le_antisymm (pairEnergy_le_actual w T hu hT hw θ p ha)
  have h := weightedEnergy_le_of_harmonic indexedEndpoints w
    (indexedPosition p) (responsePosition T θ) anchorSet hw
    (fun v hv => (response_anchor_matches p T θ ha v hv).symm)
    (original_free p w hfree)
  rw [energy_eq_pairEnergy w T hu hT, indexed_energy] at h
  exact h

/-- The scalar force of one response column, with the same orientation and
weights as the physical rods. -/
def columnForce (w : Rod → ℝ) (T : ResponseMatrix) (j : Anchor) (v : Fin 63) : ℝ :=
  scalarDivergence (fun e => (indexedEndpoints e).1) (fun e => (indexedEndpoints e).2)
    (fun e => w e*difference T e j) v

theorem columnForce_eq_laplacian (w : Rod → ℝ) (T : ResponseMatrix)
    (j : Anchor) (v : Fin 63) :
    columnForce w T j v =
      ∑ u, Energy.Harmonic.DirichletResponse.laplacian indexedEndpoints w v u*fullResponse T u j := by
  exact (Energy.Harmonic.DirichletResponse.laplacian_action indexedEndpoints w
    (fun u => fullResponse T u j) v).symm

theorem columnForce_free (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (j : Anchor) (i : Fin 48) :
    columnForce w T j (Fin.natAdd 15 i) = 0 := by
  rw [columnForce_eq_laplacian]
  let term : Fin (15 + 48) → ℝ := fun u =>
    Energy.Harmonic.DirichletResponse.laplacian indexedEndpoints w (Fin.natAdd 15 i) u * fullResponse T u j
  change (∑ u, term u) = 0
  rw [Fin.sum_univ_add]
  dsimp only [term]
  have hh := congrFun (congrFun hT i) j
  simpa [fullResponse, Energy.Harmonic.DirichletResponse.fullResponse,
    Energy.Harmonic.DirichletResponse.freeLaplacian, Energy.Harmonic.DirichletResponse.boundaryBlock,
    Matrix.mul_apply, Matrix.add_apply, Matrix.zero_apply, mul_ite, add_comm] using hh

/-- Discrete integration by parts identifies the response Gram coefficient
with the true force at the corresponding fixed anchor. -/
theorem gram_eq_columnForce (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (i j : Anchor) :
    gram w T i j = columnForce w T j (Fin.castAdd 48 i) := by
  have h := sum_scalarDivergence_mul
    (fun e => (indexedEndpoints e).1) (fun e => (indexedEndpoints e).2)
    (fun e => w e*difference T e j) (fun v => fullResponse T v i)
  have hr : (∑ e, w e*difference T e j*
      (fullResponse T (indexedEndpoints e).1 i -
       fullResponse T (indexedEndpoints e).2 i)) = gram w T i j := by
    apply Finset.sum_congr rfl
    intro e _
    dsimp [difference]
    ring
  let term : Fin (15 + 48) → ℝ := fun v => columnForce w T j v * fullResponse T v i
  change (∑ v, term v) = _ at h
  rw [hr, Fin.sum_univ_add] at h
  dsimp only [term] at h
  simpa [fullResponse, Energy.Harmonic.DirichletResponse.fullResponse,
    columnForce_free w T hT, mul_ite] using h.symm

theorem response_force_anchor (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (θ : Anchor → ℝ) (i : Anchor) :
    indexedForce (responsePosition T θ) w (Fin.castAdd 48 i) =
      (∑ j, gram w T i j*Real.cos (θ j), ∑ j, gram w T i j*Real.sin (θ j)) := by
  have hentry (j : Anchor) :
      (∑ u, Energy.Harmonic.DirichletResponse.laplacian indexedEndpoints w (Fin.castAdd 48 i) u *
        fullResponse T u j) = gram w T i j := by
    rw [← columnForce_eq_laplacian, ← gram_eq_columnForce w T hT]
  have hcoord (g : Anchor → ℝ) :
      scalarDivergence (fun e => (indexedEndpoints e).1)
        (fun e => (indexedEndpoints e).2)
        (fun e => w e*((∑ j, fullResponse T (indexedEndpoints e).1 j*g j) -
          ∑ j, fullResponse T (indexedEndpoints e).2 j*g j)) (Fin.castAdd 48 i) =
      ∑ j, gram w T i j*g j := by
    rw [← Energy.Harmonic.DirichletResponse.laplacian_action indexedEndpoints w
      (fun u => ∑ j, fullResponse T u j*g j) (Fin.castAdd 48 i)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ u, Energy.Harmonic.DirichletResponse.laplacian indexedEndpoints w
          (Fin.castAdd 48 i) u*fullResponse T u j)*g j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by simp_rw [hentry]
  exact Prod.ext (hcoord (fun j => Real.cos (θ j))) (hcoord (fun j => Real.sin (θ j)))

def angularGradient (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ)
    (i : Anchor) : ℝ :=
  ∑ e, 2*kappa w T (pairs e).1 (pairs e).2*
    Real.sin (θ (pairs e).2-θ (pairs e).1)*
      ((if (pairs e).2 = i then 1 else 0) - (if (pairs e).1 = i then 1 else 0))

private theorem sin_sub_reverse (a b : ℝ) : Real.sin (a-b) = -Real.sin (b-a) := by
  rw [show a-b = -(b-a) by ring, Real.sin_neg]

/-- The derivative identity is proved algebraically for the whole pair
list.  It is not inferred from a floating optimizer's gradient. -/
theorem angularGradient_eq_gram (w : Rod → ℝ) (T : ResponseMatrix)
    (θ : Anchor → ℝ) (i : Anchor) :
    angularGradient w T θ i = 2*∑ j, gram w T i j*Real.sin (θ j-θ i) := by
  let f : Anchor → Anchor → ℝ := fun a b =>
    2*kappa w T a b*Real.sin (θ b-θ a)*
      ((if b = i then 1 else 0) - (if a = i then 1 else 0))
  have hf : ∀ a b, f a b = f b a := by
    intro a b
    dsimp [f]
    rw [kappa_symmetric w T a b, sin_sub_reverse (θ b) (θ a)]
    ring
  have hd : ∀ a, f a a = 0 := by intro a; simp [f]
  have hpair := two_sum_pairs f hf hd
  change 2*angularGradient w T θ i = ∑ a, ∑ b, f a b at hpair
  let h : Anchor → Anchor → ℝ := fun a b =>
    2*gram w T a b*Real.sin (θ b-θ a)
  have ht (a b : Anchor) : f a b =
      h a b*(if a = i then 1 else 0) - h a b*(if b = i then 1 else 0) := by
    dsimp [f, h, kappa]
    ring
  have hfirst : (∑ a, ∑ b, h a b*(if a = i then 1 else 0)) = ∑ b, h i b := by
    simp [mul_ite]
  have hsecond : (∑ a, ∑ b, h a b*(if b = i then 1 else 0)) = ∑ a, h a i := by
    simp [mul_ite]
  have hreverse (a : Anchor) : h a i = -h i a := by
    dsimp [h]
    rw [gram_symmetric w T a i, sin_sub_reverse (θ i) (θ a)]
    ring
  have hsum : (∑ a, ∑ b, f a b) =
      4*∑ j, gram w T i j*Real.sin (θ j-θ i) := by
    simp_rw [ht, Finset.sum_sub_distrib]
    rw [hfirst, hsecond]
    simp_rw [hreverse, Finset.sum_neg_distrib]
    have he : (∑ b, h i b) = 2*∑ j, gram w T i j*Real.sin (θ j-θ i) := by
      dsimp [h]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    ring
  rw [hsum] at hpair
  linarith

/-- The pair gradient equals twice the tangential physical boundary force. -/
theorem angularGradient_eq_force (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (θ : Anchor → ℝ) (i : Anchor) :
    angularGradient w T θ i =
      2*cross (Real.cos (θ i), Real.sin (θ i))
        (indexedForce (responsePosition T θ) w (Fin.castAdd 48 i)) := by
  rw [angularGradient_eq_gram, response_force_anchor w T hT]
  congr 1
  dsimp [cross]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.sin_sub]
  ring

theorem angularGradient_matches (b : Fin 105 → DiskCovering.N27.Lower.Candidate.FullAngle.PairBounds) (hb : Matches b)
    (w : Rod → ℝ) (T : ResponseMatrix) (θ : Anchor → ℝ) (i : Anchor) :
    angularGradient w T θ i = DiskCovering.N27.Lower.Candidate.FullAngle.angularGradient b
      (fun e => kappa w T (b e).left (b e).right) (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles b θ) i := by
  unfold angularGradient DiskCovering.N27.Lower.Candidate.FullAngle.angularGradient DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles
  apply Finset.sum_congr rfl
  intro e _
  simp only [(hb e).1, (hb e).2]

/-- Exact positive-weight uniqueness transfers every harmonic edge vector
back to the root's actual common center/face realization. -/
theorem response_edge_eq_of_balanced (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (hw : ∀ e, 0 < w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0)) (e : Rod) :
    vsub (responsePosition T θ (indexedEndpoints e).1)
      (responsePosition T θ (indexedEndpoints e).2) =
    vsub (p.position (endpoints e).1) (p.position (endpoints e).2) := by
  have h := harmonic_edge_difference_unique indexedEndpoints w
    (responsePosition T θ) (indexedPosition p) anchorSet hw
    (response_anchor_matches p T θ ha) (response_free w T hT θ)
    (original_free p w hfree) e
  simpa [indexedPosition, indexedEndpoints] using h

theorem response_force_eq_of_balanced (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (hw : ∀ e, 0 < w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0)) (v : Vertex) :
    indexedForce (responsePosition T θ) w (vertexIndex v) = force p w v := by
  have he : weightedForce indexedEndpoints w (responsePosition T θ) =
      weightedForce indexedEndpoints w (indexedPosition p) := by
    funext e
    change vsmul (w e) (vsub _ _) = vsmul (w e) (vsub _ _)
    rw [response_edge_eq_of_balanced w T hT hw θ p ha hfree]
    simp [indexedPosition, indexedEndpoints]
  change divergence (fun e => (indexedEndpoints e).1) (fun e => (indexedEndpoints e).2)
    (weightedForce indexedEndpoints w (responsePosition T θ)) (vertexIndex v) = _
  rw [he]
  exact indexedForce_reindex p w v

/-- This is the exact stationarity bridge consumed by the full-angle
Taylor theorem.  All 48 free balances and all 15 actual tangential forces
are required at the same physical realization. -/
theorem angularGradient_zero_of_balanced (w : Rod → ℝ) (T : ResponseMatrix)
    (hT : Equation w T) (hw : ∀ e, 0 < w e)
    (θ : Anchor → ℝ) (p : Realization)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0))
    (htangent : ∀ i, cross (p.anchors i) (force p w (.inl i)) = 0) (i : Anchor) :
    angularGradient w T θ i = 0 := by
  rw [angularGradient_eq_force w T hT]
  have hf := response_force_eq_of_balanced w T hT hw θ p ha hfree (.inl i)
  change indexedForce (responsePosition T θ) w (Fin.castAdd 48 i) = _ at hf
  rw [hf, ← ha i, htangent i, mul_zero]

/-- Both exact root identities, already in the interface of FullAngle.
Only the finite endpoint table agreement remains to be checked for b. -/
theorem root_pair_data (b : Fin 105 → DiskCovering.N27.Lower.Candidate.FullAngle.PairBounds) (hb : Matches b)
    (w : Rod → ℝ) (T : ResponseMatrix) (hu : Nonsingular w) (hT : Equation w T)
    (hw : ∀ e, 0 < w e) (θ : Anchor → ℝ) (p : Realization) (r : ℝ)
    (ha : ∀ i, p.anchors i = (Real.cos (θ i), Real.sin (θ i)))
    (hfree : ∀ v : Center ⊕ Face, force p w (.inr v) = (0,0))
    (htangent : ∀ i, cross (p.anchors i) (force p w (.inl i)) = 0)
    (henergy : p.energy w = r^2) :
    Energy.Analytic.AnchoredTaylor.pairEnergy (fun e => kappa w T (b e).left (b e).right)
        (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles b θ) = r^2 ∧
      ∀ i, DiskCovering.N27.Lower.Candidate.FullAngle.angularGradient b (fun e => kappa w T (b e).left (b e).right)
        (DiskCovering.N27.Lower.Candidate.FullAngle.pairAngles b θ) i = 0 := by
  constructor
  · rw [← pairEnergy_matches b hb]
    exact (pairEnergy_eq_of_balanced w T hu hT (fun e => (hw e).le) θ p ha hfree).trans henergy
  · intro i
    rw [← angularGradient_matches b hb]
    exact angularGradient_zero_of_balanced w T hT hw θ p ha hfree htangent i



end
end DiskCovering.N27.Lower.Candidate.Response
end
