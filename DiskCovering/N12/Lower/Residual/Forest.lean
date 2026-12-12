module

public import DiskCovering.Energy.Analytic.CosineBoxCertificate
public import DiskCovering.N12.Lower.Residual.Curvature
public import DiskCovering.N12.Lower.Residual.InputVector

@[expose] public section

/-! A complete closed-domain split forest with a possibly different stress
row at each leaf. This is the semantic replacement for the 131 residual
Python forests. All mathematical leaf assertions are obtained from finite
rational checks and the proved scalar cosine envelope. -/

namespace DiskCovering.N12.Lower.Residual
open scoped BigOperators
open DiskCovering.Exact Exact.Certificate Exact.Interval Exact.Interval.GapAngleBox

def target : ℚ := 814971 / 6250000
def gapCap : ℚ := 73891 / 100000

def initialBox (b : ℕ) : GapAngleBox b := ⟨fun _ => 0, fun _ => gapCap⟩

private theorem tightenExact_stable {n : ℕ} (sumLo sumHi : ℚ)
    (box : GapAngleBox n) (h : tightenOnce? box sumLo sumHi = some box)
    (fuel : Nat) : tightenExact? sumLo sumHi fuel box = some box := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp only [tightenExact?,h,ih]

/-- Store endpoint arrays after every exact contraction, before another
pass reads their sums. The same 64 closed-box passes are preserved. -/
def tightenCached? {n : ℕ} (sumLo sumHi : ℚ) :
    Nat → GapAngleBox n → Option (GapAngleBox n)
  | 0, box => some box
  | fuel + 1, box =>
    match tightenOnce? box sumLo sumHi with
    | none => none
    | some next =>
      if next = box then some box else
        tightenCached? sumLo sumHi fuel (Energy.Analytic.Exact.CosineBoxCertificate.materializeBox next)

theorem tightenCached_eq {n : ℕ} (sumLo sumHi : ℚ) (fuel : Nat)
    (box : GapAngleBox n) :
    tightenCached? sumLo sumHi fuel box = tightenExact? sumLo sumHi fuel box := by
  induction fuel generalizing box with
  | zero => rfl
  | succ fuel ih =>
    cases h : tightenOnce? box sumLo sumHi with
    | none => simp only [tightenCached?, tightenExact?, h]
    | some next =>
      by_cases hsame : next = box
      · subst next
        simp only [tightenCached?,h]
        exact (tightenExact_stable sumLo sumHi box h (fuel+1)).symm
      · simp only [tightenCached?, tightenExact?, h, ite_eq_right hsame, ih,
          Energy.Analytic.Exact.CosineBoxCertificate.materializeBox_eq]

noncomputable def rowEnergy {b m : ℕ} (pairs : Fin m → ℕ × ℕ)
    (weight : Fin m → ℚ) (g : Fin b → ℝ) : ℝ :=
  ∑ j, (weight j : ℝ) *
    (1-Real.cos (segmentSumR g (pairs j).1 (pairs j).2))

def leafTerms {b m : ℕ} (pairs : Fin m → ℕ × ℕ)
    (weight curvature : Fin m → ℚ) (box : GapAngleBox b) : Fin m → Energy.Analytic.Exact.CosineBoxCertificate.Term :=
  fun j =>
    let p := pairSegmentBounds box sumLo sumHi (pairs j).1 (pairs j).2
    ⟨(pairs j).1, (pairs j).2, 0, weight j, curvature j, -p.2, -p.1⟩

def curvatureChecks {b m : ℕ} (pairs : Fin m → ℕ × ℕ)
    (curvature : Fin m → ℚ) (box : GapAngleBox b) : Bool :=
  decide (∀ j,
    let p := pairSegmentBounds box sumLo sumHi (pairs j).1 (pairs j).2
    curvatureCheck p.1 p.2 (curvature j) = true)

theorem curvatureChecks_sound {b m : ℕ} (pairs : Fin m → ℕ × ℕ)
    (weight curvature : Fin m → ℚ) (box : GapAngleBox b)
    (hc : curvatureChecks pairs curvature box = true) :
    ∀ j y, y ∈ Set.Icc ((leafTerms pairs weight curvature box j).domainLo : ℝ)
      (leafTerms pairs weight curvature box j).domainHi →
      ((leafTerms pairs weight curvature box j).curvature : ℝ) ≤ Real.cos y := by
  have h := of_decide_eq_true hc
  intro j y hy
  apply curvatureCheck_negative_sound (h j)
  simpa only [leafTerms, Rat.cast_neg] using hy

theorem leafTerms_energy_eq {b m : ℕ} (pairs : Fin m → ℕ × ℕ)
    (weight curvature : Fin m → ℚ) (box : GapAngleBox b) (g : Fin b → ℝ) :
    Energy.Analytic.Exact.CosineBoxCertificate.energy (leafTerms pairs weight curvature box) g = rowEnergy pairs weight g := by
  unfold Energy.Analytic.Exact.CosineBoxCertificate.energy rowEnergy
  apply Finset.sum_congr rfl
  intro j _
  simp [leafTerms, Energy.Analytic.Exact.CosineBoxCertificate.Term.phase, Real.cos_neg]

def tableCheck {t : ℕ} (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow) : Bool :=
  decide (∀ i, (table i).check = true)

def leafTable {m t : ℕ} (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow)
    (lookup : Fin m → Fin t) : List Energy.Analytic.Exact.CosineBoxCertificate.TrigRow := List.ofFn (fun j => table (lookup j))

theorem leafTable_sound {m t : ℕ} (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow)
    (lookup : Fin m → Fin t) (ht : tableCheck table = true) :
    Energy.Analytic.Exact.CosineBoxCertificate.tableCheck (leafTable table lookup) = true := by
  have h : ∀ i, (table i).check = true := of_decide_eq_true ht
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  exact h (lookup j)

/-- A leaf stores rational data and a row number, never a proposition. -/
inductive ForestTree (b rows m t : ℕ) where
  | leaf : Fin rows → IndexInput m t → VectorInput m → ForestTree b rows m t
  | split : Fin b → ForestTree b rows m t → ForestTree b rows m t →
      ForestTree b rows m t

def ForestTree.check {b rows m t : ℕ} (pairs : Fin m → ℕ × ℕ)
    (weights : Fin rows → Fin m → ℚ) (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow) :
    ForestTree b rows m t → GapAngleBox b → Bool
  | .leaf row lookupInput curvatureInput, box =>
      match lookupInput.decode, curvatureInput.decode with
      | some lookup, some curvature =>
          match tightenCached? sumLo sumHi 64 box with
          | none => true
          | some tight => curvatureChecks pairs curvature tight &&
              Energy.Analytic.Exact.CosineBoxCertificate.leafCheckCached (leafTable table lookup)
                (leafTerms pairs (weights row) curvature tight) tight sumLo sumHi target
      | _, _ => false
  | .split i left right, box =>
      left.check pairs weights table (Energy.Analytic.Exact.CosineBoxCertificate.leftBox box i) &&
      right.check pairs weights table (Energy.Analytic.Exact.CosineBoxCertificate.rightBox box i)

/-- The induction follows both closed children of every split. The sum
constraint and all original coordinates persist along the whole path.
Its existential row is the actual accepted leaf row, not a universal row
assumed to work for the entire topology. -/
theorem ForestTree.sound {b rows m t : ℕ} (pairs : Fin m → ℕ × ℕ)
    (weights : Fin rows → Fin m → ℚ) (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow)
    (ht : tableCheck table = true) (tree : ForestTree b rows m t) :
    ∀ box, tree.check pairs weights table box = true →
      ∀ g : Fin b → ℝ, box.Contains g →
      (sumLo : ℝ) ≤ ∑ i, g i → (∑ i, g i) ≤ (sumHi : ℝ) →
      ∃ row, (target : ℝ) < rowEnergy pairs (weights row) g := by
  induction tree with
  | leaf row lookupInput curvatureInput =>
      intro box hc g hg hsl hsh
      cases hlookup : lookupInput.decode with
      | none => simp only [ForestTree.check, hlookup, Bool.false_eq_true] at hc
      | some lookup =>
          cases hcurvature : curvatureInput.decode with
          | none => simp only [ForestTree.check, hlookup, hcurvature, Bool.false_eq_true] at hc
          | some curvature =>
              cases hbox : tightenCached? sumLo sumHi 64 box with
              | none =>
                  have hnone : tightenExact? sumLo sumHi 64 box = none := by
                    rw [← tightenCached_eq]; exact hbox
                  exact False.elim ((tightenExact_none_empty sumLo sumHi 64 hnone)
                    ⟨g,hg,hsl,hsh⟩)
              | some tight =>
                  have hh : curvatureChecks pairs curvature tight = true ∧
                      Energy.Analytic.Exact.CosineBoxCertificate.leafCheckCached (leafTable table lookup)
                        (leafTerms pairs (weights row) curvature tight)
                        tight sumLo sumHi target = true := by
                    simpa only [ForestTree.check, hlookup, hcurvature, hbox,
                      Bool.and_eq_true] using hc
                  have hexact : tightenExact? sumLo sumHi 64 box = some tight := by
                    rw [← tightenCached_eq]; exact hbox
                  have hleaf : Energy.Analytic.Exact.CosineBoxCertificate.leafCheck
                      (leafTable table lookup) (leafTerms pairs (weights row) curvature tight)
                      tight sumLo sumHi target = true := by
                    rw [← Energy.Analytic.Exact.CosineBoxCertificate.leafCheckCached_eq]
                    exact hh.2
                  have hl := Energy.Analytic.Exact.CosineBoxCertificate.leaf_sound
                    (leafTable table lookup)
                    (leafTerms pairs (weights row) curvature tight) tight sumLo sumHi target
                    (leafTable_sound table lookup ht) hleaf
                    (curvatureChecks_sound pairs (weights row) curvature tight hh.1)
                    (tightenExact_sound sumLo sumHi 64 hexact hg hsl hsh) hsl hsh
                  exact ⟨row, by simpa only [leafTerms_energy_eq] using hl⟩
  | split i left right ihl ihr =>
      intro box hc g hg hsl hsh
      have hh : left.check pairs weights table (Energy.Analytic.Exact.CosineBoxCertificate.leftBox box i) = true ∧
          right.check pairs weights table (Energy.Analytic.Exact.CosineBoxCertificate.rightBox box i) = true := by
        simpa only [ForestTree.check, Bool.and_eq_true] using hc
      rcases Energy.Analytic.Exact.CosineBoxCertificate.split_covers box i hg with hl | hr
      · exact ihl _ hh.1 g hl hsl hsh
      · exact ihr _ hh.2 g hr hsl hsh

theorem ForestTree.full_domain {b rows m t : ℕ} (pairs : Fin m → ℕ × ℕ)
    (weights : Fin rows → Fin m → ℚ) (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow)
    (tree : ForestTree b rows m t)
    (ht : tableCheck table = true)
    (hc : tree.check pairs weights table (initialBox b) = true)
    (g : Fin b → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ))
    (hsum : ∑ i, g i = 2*Real.pi) :
    ∃ row, (target : ℝ) < rowEnergy pairs (weights row) g := by
  have hs := full_sum_bounds hsum
  apply tree.sound pairs weights table ht _ hc g _ hs.1 hs.2
  simpa only [contains_iff, initialBox, Rat.cast_zero] using hg

/-- All graph geometry is exposed in `hnetwork`: each of the finitely
many actual stress rows has its own rigorous network upper bound. -/
theorem full_domain_rod_lower {b rows m t : ℕ} (pairs : Fin m → ℕ × ℕ)
    (weights : Fin rows → Fin m → ℚ) (table : Fin t → Energy.Analytic.Exact.CosineBoxCertificate.TrigRow)
    (tree : ForestTree b rows m t)
    (ht : tableCheck table = true)
    (hc : tree.check pairs weights table (initialBox b) = true)
    (g : Fin b → ℝ) (s : ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ (gapCap : ℝ))
    (hsum : ∑ i, g i = 2*Real.pi)
    (hnetwork : ∀ row, rowEnergy pairs (weights row) g ≤ s^2) :
    (target : ℝ) < s^2 := by
  obtain ⟨row,hr⟩ := tree.full_domain pairs weights table ht hc g hg hsum
  exact hr.trans_le (hnetwork row)

end DiskCovering.N12.Lower.Residual
