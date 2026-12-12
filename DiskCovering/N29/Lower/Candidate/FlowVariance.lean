module

public import DiskCovering.N29.Lower.Candidate.FlowBlockData
public import DiskCovering.N29.Root.Input
public import DiskCovering.Energy.Harmonic.HarmonicFlow
meta import DiskCovering.N29.Lower.Candidate.FlowBlockData
meta import DiskCovering.N29.Root.Input
meta import DiskCovering.Energy.Harmonic.HarmonicFlow

@[expose] public section

/-! The N29 potential uses an individual coefficient on each of the original 106 rods.
This continuous piece takes the actual placement, harmonic test placement and the
same boundary anchors. The missing global Hessian proof supplies the gap premise. -/
namespace DiskCovering.N29.Lower.Candidate.FlowVariance
open Energy.Harmonic (harmonic_flow_upper target_variance_term weightedRodLength weightedRodLength_nonneg)
open Energy.Graph (divergence weightedEnergy weightedForce)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)

open scoped BigOperators

abbrev Edge := Fin 106
abbrev Node := Fin 70

def words : Array Int := DiskCovering.N29.Lower.Candidate.FlowBlockData.rodWords.decode.getD #[]
def rodField (e : Edge) (j : Nat) : Int := words.getD (4*e.val+j) 0

def label (u : Int) : Node := if h : u.toNat < 70 then ⟨u.toNat,h⟩ else 0
def edge (e : Edge) : Node × Node := (label (rodField e 0), label (rodField e 1))
def anchors : Finset Node := Finset.univ.filter (fun i => 53 ≤ i.val)

def checkRows : Bool := decide (words.size = 424 ∧ ∀ e : Edge,
    0 ≤ rodField e 0 ∧ rodField e 0 < 29 ∧ 29 ≤ rodField e 1 ∧ rodField e 1 < 70 ∧
    ((edge e).1.val : Int) = rodField e 0 ∧ ((edge e).2.val : Int) = rodField e 1 ∧
    1430 ≤ rodField e 3 ∧ rodField e 3 ≤ 2000)

theorem actual_rows : checkRows = true := by native_decide

/-- Recover each rod from its *independently materialized* original contact.
Slots 0..71 use three center-to-face spokes for the 24 triple contacts.
The last 34 use both centers on each of the 17 outer seam witnesses. -/
def rootContactEndpoints (e : Edge) : Option (Nat × Nat) :=
  if h : e.val < 72 then
    let k : Fin 41 := ⟨e.val / 3,by omega⟩
    match Root.contact k with
    | .triangle a b c =>
      let start := if e.val%3=0 then a else if e.val%3=1 then b else c
      some (start.val,29+k.val)
    | .seam _ _ => none
  else
    let s := (e.val-72)/2
    let k : Fin 41 := ⟨24+s,by dsimp [s]; omega⟩
    match Root.contact k with
    | .seam a b => some ((if (e.val-72)%2=0 then a else b).val,53+s)
    | .triangle _ _ _ => none

theorem physical_root_contact_labels : ∀ e : Edge, rootContactEndpoints e =
    some ((edge e).1.val,(edge e).2.val) := by native_decide

noncomputable def c (e : Edge) : ℝ := (rodField e 3 : ℝ)/10000

theorem coefficient_bounds (e : Edge) : (1430/10000 : ℝ) ≤ c e ∧ c e ≤ 1/5 := by
  have checked := actual_rows
  unfold checkRows at checked
  have h := of_decide_eq_true checked
  obtain ⟨_,_,_,_,_,_,hlo,hhi⟩ := h.2 e
  have hl : (1430 : ℝ) ≤ (rodField e 3 : ℝ) := by exact_mod_cast hlo
  have hu : (rodField e 3 : ℝ) ≤ 2000 := by exact_mod_cast hhi
  unfold c
  constructor <;> linarith

noncomputable def rodLength (a : Node → Point) (e : Edge) : ℝ :=
  length (vsub (a (edge e).1) (a (edge e).2))

noncomputable def potential (w : Edge → ℝ) (a : Node → Point) (r : ℝ) : ℝ :=
  weightedEnergy edge w a - r^2 + ∑ e, w e * (c e / r^2 * (rodLength a e ^ 2-r^2)^2)

private theorem square_length (a : Node → Point) (e : Edge) :
    rodLength a e ^ 2 = sqDist (a (edge e).1) (a (edge e).2) := by
  simpa [rodLength, sqNorm, vsub, sqDist] using
    length_sq (vsub (a (edge e).1) (a (edge e).2))

/-- The actual contact equalities and the exact weight normalization evaluate
the strengthened potential at the root, independently of the number of distinct c's. -/
theorem potential_zero_at_contacts (w : Edge → ℝ) (a : Node → Point) (r : ℝ)
    (hs : ∑ e, w e = 1) (hc : ∀ e, rodLength a e ^ 2 = r^2) :
    potential w a r = 0 := by
  have henergy : weightedEnergy edge w a = r^2 := by
    simp only [weightedEnergy, ← square_length, hc, ← Finset.sum_mul, hs, one_mul]
  simp [potential, henergy, hc]

theorem potential_le_flow (w : Edge → ℝ) (a : Node → Point) {r : ℝ}
    (hr : 0 < r) (hw : ∀ e, 0 ≤ w e) (hs : ∑ e, w e = 1)
    (hb : ∀ e, c e * (rodLength a e + r)^2 ≤ r^2) :
    potential w a r ≤ 2*(weightedEnergy edge w a - r*weightedRodLength edge w a) := by
  have ht (e : Edge) :
      w e * (c e/r^2*(rodLength a e^2-r^2)^2) ≤
        w e*(rodLength a e^2) + w e*r^2 - (2*r)*(w e*rodLength a e) := by
    calc
      _ ≤ w e * (rodLength a e^2+r^2-2*r*rodLength a e) :=
        mul_le_mul_of_nonneg_left (target_variance_term hr (hb e)) (hw e)
      _ = _ := by ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => ht e)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul,
    ← Finset.mul_sum] at h
  change (∑ e, w e * (c e/r^2*(rodLength a e^2-r^2)^2)) ≤
    (∑ e, w e * rodLength a e^2) + r^2 - (2*r) * weightedRodLength edge w a at h
  simp_rw [square_length] at h
  unfold potential weightedEnergy
  simp_rw [square_length]
  linarith

private theorem flow_positive (w : Edge → ℝ) (a : Node → Point) {r : ℝ}
    (hr : 0 < r) (hw : ∀ e, 0 < w e) (hs : ∑ e, w e = 1)
    (hgap : 0 ≤ potential w a r) : 0 < weightedRodLength edge w a := by
  by_contra! h
  have hz : (∑ e, w e * rodLength a e) = 0 :=
    le_antisymm h (weightedRodLength_nonneg edge w a (fun e => (hw e).le))
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg
    (s := (Finset.univ : Finset Edge))
    (f := fun e => w e * rodLength a e)
    (fun e _ => mul_nonneg (hw e).le (length_nonneg _))).mp hz
  have hz' (e : Edge) : rodLength a e = 0 :=
    (mul_eq_zero.mp (hterms e (Finset.mem_univ e))).resolve_left (hw e).ne'
  have he : weightedEnergy edge w a = 0 := by
    simp [weightedEnergy, ← square_length, hz']
  have hterm (e : Edge) :
      w e * (c e/r^2 * (rodLength a e^2-r^2)^2) ≤ w e * ((1/5)*r^2) := by
    apply mul_le_mul_of_nonneg_left _ (hw e).le
    rw [hz' e]
    calc
      _ = c e * r^2 := by field_simp [ne_of_gt hr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (coefficient_bounds e).2 (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hterm e)
  rw [← Finset.sum_mul, hs, one_mul] at hsum
  unfold potential at hgap
  rw [he] at hgap
  nlinarith [sq_pos_of_pos hr]

/-- Full rod-by-rod variance reduction for the actual N29 network. Both
realizations use the same 17 indexed anchors. The true root proof supplies
the weights and budget, and the full angular proof supplies hgap. -/
theorem radius_le_of_potential (w : Edge → ℝ) (a z : Node → Point) {r ρ : ℝ}
    (hr : 0 < r) (hw : ∀ e, 0 < w e) (hs : ∑ e, w e = 1)
    (same : ∀ i ∈ anchors, a i = z i)
    (free : ∀ i ∉ anchors, divergence (fun e => (edge e).1) (fun e => (edge e).2)
      (weightedForce edge w a) i = (0,0))
    (budget : ∀ e, c e*(rodLength a e+r)^2 ≤ r^2)
    (hgap : 0 ≤ potential w a r) (rods : ∀ e, rodLength z e ≤ ρ) :
    r ≤ ρ := by
  have hu := harmonic_flow_upper edge w a z anchors (fun e => (hw e).le) same free rods
  have hg := potential_le_flow w a hr (fun e => (hw e).le) hs budget
  have hp := flow_positive w a hr hw hs hgap
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h hp
  linarith

end DiskCovering.N29.Lower.Candidate.FlowVariance
