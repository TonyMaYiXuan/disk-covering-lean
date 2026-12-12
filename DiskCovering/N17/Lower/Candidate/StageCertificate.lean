module

public import DiskCovering.Exact.Interval.Interval
public import DiskCovering.N17.Lower.Candidate.Physical
public import DiskCovering.N17.Lower.Candidate.LocalizationData

@[expose] public section

namespace DiskCovering.N17.Lower.Candidate.Stages

open scoped BigOperators
open Exact.Interval

structure State where
  phase : Fin 12 → Bounds
  centered : Fin 10 → Bounds
  useCentered : Bool

noncomputable def State.Holds (s : State) (u : Fin 12 → ℝ) : Prop :=
  (∀ i, Contains (s.phase i) (u i)) ∧
    (s.useCentered = true → ∀ i, Contains (s.centered i) (DiskCovering.N17.Lower.Candidate.Reflection.centered u i))

structure Claim where
  centeredIndex : Option (Fin 10)
  upper : Bool
  bound : ℚ
  deriving DecidableEq

noncomputable def Claim.value (c : Claim) (u : Fin 12 → ℝ) : ℝ :=
  let v := match c.centeredIndex with
    | none => u 11
    | some i => DiskCovering.N17.Lower.Candidate.Reflection.centered u i
  if c.upper then v else -v

noncomputable def Claim.Holds (c : Claim) (u : Fin 12 → ℝ) : Prop :=
  c.value u ≤ (c.bound : ℝ)

def Claim.coefficient (c : Claim) (j : ℕ) : ℚ :=
  let sign : ℚ := if c.upper then 1 else -1
  match c.centeredIndex with
  | none => if j < 11 then sign else 0
  | some i => sign * ((if j < i.val+1 then 1 else 0) -
      (if j < 11 then 1/2 else 0))

set_option maxHeartbeats 1000000 in
theorem Claim.value_phase (c : Claim) (a : Fin 12 → ℝ) :
    c.value (DiskCovering.N17.Lower.Candidate.phase a) =
      ∑ j : Fin 12, (c.coefficient j.val : ℝ) * a j := by
  rcases c with ⟨i,s,b⟩
  cases i with
  | none =>
      cases s <;> simp [Claim.value,Claim.coefficient,DiskCovering.N17.Lower.Candidate.phase,
        Fin.sum_univ_succ, Fin.succ]
      ring
  | some i =>
      fin_cases i <;> cases s <;>
        norm_num [Claim.value,Claim.coefficient,DiskCovering.N17.Lower.Candidate.Reflection.centered,DiskCovering.N17.Lower.Candidate.phase,
          Fin.sum_univ_succ, Fin.succ] <;> ring

/-- A checked state reconstructs its ordinary phases from independent
centered coordinates and the span. -/
def State.transportCheck (s : State) : Bool := decide (
  (s.phase 0).lo = 0 ∧ (s.phase 0).hi = 0 ∧
  ∀ i : Fin 10,
    (s.phase ⟨i.val+1,by omega⟩).lo = (s.centered i).lo + (s.phase 11).lo/2 ∧
    (s.phase ⟨i.val+1,by omega⟩).hi = (s.centered i).hi + (s.phase 11).hi/2)

theorem State.holds_of_centered (s : State) (hcheck : s.transportCheck = true)
    (u : Fin 12 → ℝ) (hzero : u 0 = 0)
    (hspan : Contains (s.phase 11) (u 11))
    (hc : ∀ i, Contains (s.centered i) (DiskCovering.N17.Lower.Candidate.Reflection.centered u i)) : s.Holds u := by
  have ht : (s.phase 0).lo = 0 ∧ (s.phase 0).hi = 0 ∧
      ∀ i : Fin 10,
      (s.phase ⟨i.val+1,by omega⟩).lo = (s.centered i).lo+(s.phase 11).lo/2 ∧
      (s.phase ⟨i.val+1,by omega⟩).hi = (s.centered i).hi+(s.phase 11).hi/2 := by
    simpa only [transportCheck,decide_eq_true_eq] using hcheck
  refine ⟨?_, fun _ => hc⟩
  intro i
  by_cases hi0 : i = 0
  · subst i
    simp [Contains,ht.1,ht.2.1,hzero]
  by_cases hi11 : i = 11
  · simpa [hi11] using hspan
  let j : Fin 10 := ⟨i.val-1,by
    have := i.isLt
    have h0 : i.val ≠ 0 := by
      intro he
      exact hi0 (Fin.ext he)
    have h11 : i.val ≠ 11 := by
      intro he
      exact hi11 (Fin.ext he)
    omega⟩
  have hj : (⟨j.val+1,by omega⟩ : Fin 12) = i := by
    apply Fin.ext
    dsimp [j]
    have h0 : i.val ≠ 0 := by
      intro he
      exact hi0 (Fin.ext he)
    omega
  have hlo := (ht.2.2 j).1
  have hhi := (ht.2.2 j).2
  rw [hj] at hlo hhi
  have hcj := hc j
  dsimp [Contains,DiskCovering.N17.Lower.Candidate.Reflection.centered] at hcj
  rw [hj] at hcj
  dsimp [Contains] at hspan ⊢
  rw [hlo,hhi]
  push_cast
  constructor <;> linarith [hcj.1,hcj.2,hspan.1,hspan.2]

def State.reflectionCheck (s : State) : Bool := decide (
  ∀ i, (s.centered (DiskCovering.N17.Lower.Candidate.Reflection.opposite i)).lo = -(s.centered i).hi ∧
    (s.centered (DiskCovering.N17.Lower.Candidate.Reflection.opposite i)).hi = -(s.centered i).lo)

/-- Five universal bounds imply ten independent interval bounds by applying
the five bounds to the reflected second realization. -/
theorem State.centered_of_first_five (s : State) (hs : s.reflectionCheck = true)
    (hfirst : ∀ X : PhysicalRealization, ∀ i : Fin 5,
      Contains (s.centered ⟨i.val,by omega⟩)
        (DiskCovering.N17.Lower.Candidate.Reflection.centered (DiskCovering.N17.Lower.Candidate.phase X.gap) ⟨i.val,by omega⟩)) :
    ∀ X : PhysicalRealization, ∀ i : Fin 10,
      Contains (s.centered i) (DiskCovering.N17.Lower.Candidate.Reflection.centered (DiskCovering.N17.Lower.Candidate.phase X.gap) i) := by
  have hm : ∀ i, (s.centered (DiskCovering.N17.Lower.Candidate.Reflection.opposite i)).lo = -(s.centered i).hi ∧
      (s.centered (DiskCovering.N17.Lower.Candidate.Reflection.opposite i)).hi = -(s.centered i).lo := by
    simpa only [reflectionCheck,decide_eq_true_eq] using hs
  intro X i
  by_cases hi : i.val < 5
  · exact hfirst X ⟨i.val,hi⟩
  · let j : Fin 5 := ⟨9-i.val,by have := i.isLt; omega⟩
    let k : Fin 10 := ⟨j.val,by omega⟩
    have hop : DiskCovering.N17.Lower.Candidate.Reflection.opposite k = i := by
      apply Fin.ext
      dsimp [DiskCovering.N17.Lower.Candidate.Reflection.opposite,k,j]
      have := i.isLt
      omega
    have h := hfirst X.reflect j
    rw [X.reflect_phase,DiskCovering.N17.Lower.Candidate.Reflection.centered_formula _ (DiskCovering.N17.Lower.Candidate.phase_zero X.gap)] at h
    change Contains (s.centered k)
      (-DiskCovering.N17.Lower.Candidate.Reflection.centered (DiskCovering.N17.Lower.Candidate.phase X.gap) (DiskCovering.N17.Lower.Candidate.Reflection.opposite k)) at h
    rw [hop] at h
    have hb := hm k
    rw [hop] at hb
    dsimp [Contains] at h ⊢
    rw [hb.1,hb.2]
    push_cast
    constructor <;> linarith [h.1,h.2]

end DiskCovering.N17.Lower.Candidate.Stages
