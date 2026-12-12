module

public import Mathlib.Tactic
meta import Mathlib.Tactic

@[expose] public section

/-!
Complete finite relabeling lemmas for the partial interfaces.  These act on
the actual cycle labels once the geometric normal form has been proved.
They do not assert that an arbitrary triangulation has that normal form.

The D1 exceptional three-zero interface is retained explicitly.  All
rotations and reflections below are permutations, never identifications of
different physical vertices.  No Lean process was run while authoring.
-/

namespace DiskCovering.N22.Lower.Certificates.CombinatorialCoverage

open scoped BigOperators

def action8 (offset : Fin 8) (reverse : Bool) (i : Fin 8) : Fin 8 :=
  ⟨(if reverse then offset.val+8-i.val else offset.val+i.val)%8,
    Nat.mod_lt _ (by decide)⟩

def action7 (offset : Fin 7) (reverse : Bool) (i : Fin 7) : Fin 7 :=
  ⟨(if reverse then offset.val+7-i.val else offset.val+i.val)%7,
    Nat.mod_lt _ (by decide)⟩

theorem action8_bijective (offset : Fin 8) (reverse : Bool) :
    Function.Bijective (action8 offset reverse) := by
  fin_cases offset <;> cases reverse <;> decide +kernel

theorem action7_bijective (offset : Fin 7) (reverse : Bool) :
    Function.Bijective (action7 offset reverse) := by
  fin_cases offset <;> cases reverse <;> decide +kernel

/-- Numeric enumeration of the same finite gap functions. -/
def gapCode {n b : ℕ} [NeZero b] (code : Fin (b^n)) (i : Fin n) : Fin b :=
  ⟨code.val / b^i.val % b, Nat.mod_lt _ (NeZero.pos b)⟩

theorem forall_gapCode {n b : ℕ} [NeZero b] (P : (Fin n → Fin b) → Prop) :
    (∀ code : Fin (b^n), P (gapCode code)) ↔ ∀ gap, P gap := by
  constructor
  · intro h gap
    have hp := h (finFunctionFinEquiv gap)
    change P (finFunctionFinEquiv.symm (finFunctionFinEquiv gap)) at hp
    rwa [Equiv.symm_apply_apply] at hp
  · intro h code
    exact h _

def d1Zeros (row : Fin 9) : Finset (Fin 8) :=
  if row.val<4 then {0,1} else if row.val<8 then {0,2} else {0,2,5}

def d1Ear : Fin 9 → Fin 8 := ![0,2,3,4,0,3,4,5,1]

def d1Check : Bool := decide (∀ zeros : Finset (Fin 8), ∀ ear : Fin 8,
  3 ≤ zeros.card → ∃ row : Fin 9, ∃ offset : Fin 8, ∃ reverse : Bool,
    action8 offset reverse (d1Ear row)=ear ∧
      ∀ i ∈ d1Zeros row, action8 offset reverse i ∈ zeros)

/-- Once a template ear, a physical ear and an orientation have been chosen,
there is only one possible offset. -/
private def matchingOffset (ear e : Fin 8) (reverse : Bool) : Fin 8 :=
  ⟨(if reverse then ear.val + e.val else ear.val + 8 - e.val) % 8, Nat.mod_lt _ (by decide)⟩

private def aligned (row : Fin 9) (ear : Fin 8) (reverse : Bool) (zeros : Finset (Fin 8)) : Prop :=
  let shift := matchingOffset ear (d1Ear row) reverse
  action8 shift reverse (d1Ear row) = ear ∧ ∀ i ∈ d1Zeros row, action8 shift reverse i ∈ zeros

private instance (row : Fin 9) (ear : Fin 8) (reverse : Bool) (zeros : Finset (Fin 8)) :
    Decidable (aligned row ear reverse zeros) := by unfold aligned; infer_instance

private theorem alignedRow (ear : Fin 8) : ∀ zeros : Finset (Fin 8), 3 ≤ zeros.card →
    ∃ row : Fin 9, aligned row ear false zeros ∨ aligned row ear true zeros := by
  revert ear; native_decide

theorem d1Check_eq_true : d1Check = true := by
  unfold d1Check
  apply decide_eq_true
  intro zeros ear hz
  obtain ⟨row, hf | ht⟩ := alignedRow ear zeros hz
  · exact ⟨row, matchingOffset ear (d1Ear row) false, false, hf⟩
  · exact ⟨row, matchingOffset ear (d1Ear row) true, true, ht⟩

/-- Every real inner ear and every set of at least three zero outer gaps
contains a rotated or reflected copy of one of the nine retained interfaces.
Only the listed zero gaps are retained; the remaining outer faces are free. -/
theorem d1_distinct_complete (zeros : Finset (Fin 8)) (ear : Fin 8)
    (hzeros : 3 ≤ zeros.card) :
    ∃ row : Fin 9, ∃ offset : Fin 8, ∃ reverse : Bool,
      action8 offset reverse (d1Ear row)=ear ∧
        ∀ i ∈ d1Zeros row, action8 offset reverse i ∈ zeros := by
  have checkResult := d1Check_eq_true
  unfold d1Check at checkResult
  exact (of_decide_eq_true checkResult) zeros ear hzeros

def repeatedEar (row : Fin 5) : Fin 8 := ⟨row.val, by omega⟩

/-- Reflection fixes the chosen middle of the repeated pair and covers
every possible true inner ear by exactly the five listed labels. -/
theorem d1_repeated_complete : ∀ ear : Fin 8,
    ∃ row : Fin 5, ∃ reverse : Bool,
      action8 0 reverse (repeatedEar row)=ear := by
  intro ear
  have h : ∃ row : Fin 5, action8 0 false (repeatedEar row) = ear ∨
      action8 0 true (repeatedEar row) = ear := by fin_cases ear <;> decide +kernel
  obtain ⟨row, hf | ht⟩ := h
  · exact ⟨row, false, hf⟩
  · exact ⟨row, true, ht⟩

def fanDistance (distance : Fin 3) : Fin 7 := ⟨distance.val+1, by omega⟩

theorem two_fan_distances_complete : ∀ i j : Fin 7, i ≠ j →
    ∃ distance : Fin 3, ∃ offset : Fin 7, ∃ reverse : Bool,
      action7 offset reverse 0=i ∧
      action7 offset reverse (fanDistance distance)=j := by
  intro i j hij
  have h : i ≠ j → ∃ distance : Fin 3,
      (action7 i false 0 = i ∧ action7 i false (fanDistance distance) = j) ∨
      (action7 i true 0 = i ∧ action7 i true (fanDistance distance) = j) := by
    clear hij
    fin_cases i <;> fin_cases j <;> decide +kernel
  obtain ⟨d, hf | ht⟩ := h hij
  · exact ⟨d, i, false, hf⟩
  · exact ⟨d, i, true, ht⟩

def gapZeros (g : Fin 7 → Fin 3) : Finset (Fin 7) :=
  Finset.univ.filter fun i => g i=0

def gapTwos (g : Fin 7 → Fin 3) : Finset (Fin 7) :=
  Finset.univ.filter fun i => g i=2

def transferPattern (distance : Fin 3) (i : Fin 7) : Fin 3 :=
  if i=0 then 0 else if i=fanDistance distance then 2 else 1

/-- The zero/two identity follows from the actual total number of unused
owners.  This finite statement includes both zero and one outer ear. -/
theorem gap_balance : ∀ g : Fin 7 → Fin 3, ∀ outerEars : Fin 2,
    (∑ i, (g i).val)+outerEars.val=7 →
      (gapZeros g).card=(gapTwos g).card+outerEars.val := by native_decide

theorem no_twos_no_outer_ear : ∀ g : Fin 7 → Fin 3,
    (∑ i, (g i).val)=7 → (gapTwos g).card=0 → ∀ i, g i=1 := by native_decide

/-- The three single-transfer diagrams exhaust the one-zero/one-two case.
The same permutation acts on every entry of the full gap vector. -/
theorem one_transfer_complete : ∀ g : Fin 7 → Fin 3,
    (∑ i, (g i).val)=7 → (gapTwos g).card=1 →
      ∃ distance : Fin 3, ∃ offset : Fin 7, ∃ reverse : Bool,
        ∀ i, g (action7 offset reverse i)=transferPattern distance i := by
  intro g hsum htwo
  have hz : (gapZeros g).card = 1 := by
    simpa [htwo] using gap_balance g 0 (by simpa using hsum)
  obtain ⟨z, hsetZ⟩ := Finset.card_eq_one.mp hz
  obtain ⟨t, hsetT⟩ := Finset.card_eq_one.mp htwo
  have zeroAt (k : Fin 7) : g k = 0 ↔ k = z := by
    calc
      g k = 0 ↔ k ∈ gapZeros g := by simp [gapZeros]
      _ ↔ k = z := by simp [hsetZ]
  have twoAt (k : Fin 7) : g k = 2 ↔ k = t := by
    calc
      g k = 2 ↔ k ∈ gapTwos g := by simp [gapTwos]
      _ ↔ k = t := by simp [hsetT]
  have hzt : z ≠ t := by
    intro he
    have hz' := (zeroAt z).2 rfl
    have ht' := (twoAt z).2 he
    omega
  obtain ⟨d, offset, reverse, hleft, hright⟩ := two_fan_distances_complete z t hzt
  have hinj := (action7_bijective offset reverse).1
  refine ⟨d, offset, reverse, ?_⟩
  intro i
  have h0 : g (action7 offset reverse i) = 0 ↔ i = 0 := by
    rw [zeroAt, ← hleft]
    exact hinj.eq_iff
  have h2 : g (action7 offset reverse i) = 2 ↔ i = fanDistance d := by
    rw [twoAt, ← hright]
    exact hinj.eq_iff
  unfold transferPattern
  split
  · rename_i he
    exact h0.mpr he
  · rename_i hne
    split
    · rename_i he
      exact h2.mpr he
    · rename_i hnt
      have hn0 := mt h0.mp hne
      have hn2 := mt h2.mp hnt
      omega

theorem multiple_twos_select_pair (g : Fin 7 → Fin 3)
    (htwo : 2 ≤ (gapTwos g).card) :
    ∃ distance : Fin 3, ∃ offset : Fin 7, ∃ reverse : Bool,
      g (action7 offset reverse 0)=2 ∧
      g (action7 offset reverse (fanDistance distance))=2 := by
  have hlarge : 1 < (gapTwos g).card := by omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlarge
  obtain ⟨distance, offset, reverse, hleft, hright⟩ :=
    two_fan_distances_complete i j hij
  refine ⟨distance, offset, reverse, ?_, ?_⟩
  · rw [hleft]
    exact (Finset.mem_filter.mp hi).2
  · rw [hright]
    exact (Finset.mem_filter.mp hj).2

/-- Once the geometric far-fan gate has restricted every two-gap to a
neighbor of the actual ear at zero, the single retained ear/fan template
works even when the other neighboring gap is also two. -/
theorem ear_adjacent_fan_complete : ∀ g : Fin 7 → Fin 3,
    g 0=0 → (∃ i, g i=2) → (∀ i, g i=2 → i=1 ∨ i=6) →
      ∃ reverse : Bool, g (action7 0 reverse 0)=0 ∧
        g (action7 0 reverse 1)=2 := by
  intro g hzero hex hnear
  obtain ⟨i, hi⟩ := hex
  rcases hnear i hi with h | h
  · subst i
    exact ⟨false, hzero, hi⟩
  · subst i
    exact ⟨true, hzero, hi⟩

end DiskCovering.N22.Lower.Certificates.CombinatorialCoverage
