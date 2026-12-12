module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.FinRange
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
The surviving vertices of a ten- or eleven-vertex cycle, enumerated in the
original linear order. An omitted vertex is an ear. There are no adjacent
ears, and in the ten-vertex case there are no ears at all.

The two finite gates below range over all 2^10 and 2^11 Boolean functions.
They check the literal filtered list, its actual `get` enumeration and its
actual one/two-step successor. They do not accept an enumeration, a cyclic
ordering, a sum of steps, or a prefix identity as certificate input.

All public statements are consequences of those exact finite identities.
In particular the prefix statement keeps the first actual surviving label;
it does not silently rotate or replace the input cycle.
-/

namespace DiskCovering.N15.Lower.Geometry.FiniteActiveCycle

open scoped BigOperators
open Function

variable {B : ℕ}

def Valid (ear : Fin B → Bool) : Prop :=
  (B = 10 → ∀ b,ear b = false) ∧
    ∀ b,ear b = true → ear (finRotate B b) = false

instance (ear : Fin B → Bool) : Decidable (Valid ear) := by
  unfold Valid
  infer_instance

def activeOwners (ear : Fin B → Bool) : List (Fin B) :=
  (List.finRange B).filter (fun b => !ear b)

def count (ear : Fin B → Bool) : ℕ := (activeOwners ear).length

def enum (ear : Fin B → Bool) (i : Fin (count ear)) : Fin B :=
  (activeOwners ear).get i

def step (ear : Fin B → Bool) (i : Fin (count ear)) : ℕ :=
  if ear (finRotate B (enum ear i)) then 2 else 1

def «prefix» (ear : Fin B → Bool) (i : Fin (count ear)) : ℕ :=
  ∑ j : Fin (count ear),if j < i then step ear j else 0

/-- The total first-label function lets the finite checks include empty
lists. The validity theorem proves that an empty list cannot occur. -/
def firstVal (ear : Fin B → Bool) : ℕ :=
  ((activeOwners ear).head?.map Fin.val).getD 0

/-- Extend the outgoing active-edge label over a deleted ear by using
that ear's original predecessor, the start of its actual bypass edge. -/
def ownerAnchor (ear : Fin B → Bool) (b : Fin B) : Fin B :=
  if ear b then (finRotate B).symm b else b

private def Verified (ear : Fin B → Bool) : Prop :=
  6 ≤ count ear ∧
  StrictMono (enum ear) ∧
  (∀ b : Fin B,(∃ i : Fin (count ear),enum ear i = b) ↔ ear b = false) ∧
  (∀ i : Fin (count ear),
    enum ear (finRotate (count ear) i) =
      (finRotate B)^[step ear i] (enum ear i)) ∧
  (∑ i : Fin (count ear),step ear i) = B ∧
  (∀ i : Fin (count ear),
    (enum ear i).val = (firstVal ear+«prefix» ear i)%B) ∧
  (∀ i : Fin (count ear),«prefix» ear i < B) ∧
  (∀ i : Fin (count ear),i.val = 0 → (enum ear i).val = firstVal ear) ∧
  firstVal ear ≤ 1 ∧ count ear ≤ B ∧
  (∀ b : Fin B,ear (ownerAnchor ear b) = false) ∧
  (∀ b : Fin B,ear b = true →
    ownerAnchor ear b = ownerAnchor ear ((finRotate B).symm b)) ∧
  (∀ i : Fin (count ear),
    ownerAnchor ear ((finRotate B).symm (enum ear i)) =
      enum ear ((finRotate (count ear)).symm i))

private instance (ear : Fin B → Bool) : Decidable (Verified ear) := by
  unfold Verified StrictMono
  infer_instance

/-- The ordinary binary code for the original Boolean ear function. -/
def codeOfEar (ear : Fin B → Bool) : Fin (2^B) :=
  finFunctionFinEquiv (fun b => if ear b then (1 : Fin 2) else 0)

def earOfCode (code : Fin (2^B)) : Fin B → Bool :=
  fun b => (finFunctionFinEquiv.symm code b) == (1 : Fin 2)

@[simp] theorem earOfCode_codeOfEar (ear : Fin B → Bool) :
    earOfCode (codeOfEar ear) = ear := by
  funext b
  unfold earOfCode codeOfEar
  rw [Equiv.symm_apply_apply]
  cases ear b <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ten_gate : ∀ code : Fin (2^10),
    Valid (earOfCode code) → Verified (earOfCode code) := by
  native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem eleven_gate : ∀ code : Fin (2^11),
    Valid (earOfCode code) → Verified (earOfCode code) := by
  native_decide

private theorem verified (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) : Verified ear := by
  rcases hB with rfl | rfl
  · have hg : Valid ear → Verified ear := by
      simpa only [earOfCode_codeOfEar] using ten_gate (codeOfEar ear)
    exact hg h
  · have hg : Valid ear → Verified ear := by
      simpa only [earOfCode_codeOfEar] using eleven_gate (codeOfEar ear)
    exact hg h

theorem count_ge_six (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) : 6 ≤ count ear :=
  (verified hB h).1

theorem count_pos (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) : 0 < count ear := by
  have hc := count_ge_six hB h
  omega

theorem count_le_boundaryCount (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) : count ear ≤ B :=
  (verified hB h).2.2.2.2.2.2.2.2.2.1

theorem enum_strictMono (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) : StrictMono (enum ear) :=
  (verified hB h).2.1

theorem enum_injective (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) : Function.Injective (enum ear) :=
  (enum_strictMono hB h).injective

theorem enum_range (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (b : Fin B) :
    (∃ i : Fin (count ear),enum ear i = b) ↔ ear b = false :=
  (verified hB h).2.2.1 b

theorem enum_active (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (i : Fin (count ear)) :
    ear (enum ear i) = false :=
  (enum_range hB h (enum ear i)).mp ⟨i,rfl⟩

theorem enum_next (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (i : Fin (count ear)) :
    enum ear (finRotate (count ear) i) =
      (finRotate B)^[step ear i] (enum ear i) :=
  (verified hB h).2.2.2.1 i

theorem sum_step (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) :
    (∑ i : Fin (count ear),step ear i) = B :=
  (verified hB h).2.2.2.2.1

theorem prefix_lt_boundaryCount (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (i : Fin (count ear)) : «prefix» ear i < B :=
  (verified hB h).2.2.2.2.2.2.1 i

theorem firstVal_eq_enum (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (h0 : 0 < count ear) :
    firstVal ear = (enum ear ⟨0,h0⟩).val :=
  ((verified hB h).2.2.2.2.2.2.2.1 ⟨0,h0⟩ rfl).symm

theorem firstVal_le_one (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) : firstVal ear ≤ 1 :=
  (verified hB h).2.2.2.2.2.2.2.2.1

/-- Prefix lengths recover the literal original owner label, modulo one
complete original cycle and with its actual first surviving owner. -/
theorem enum_prefix (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (h0 : 0 < count ear)
    (i : Fin (count ear)) :
    (enum ear i).val = ((enum ear ⟨0,h0⟩).val+«prefix» ear i)%B := by
  have hp := (verified hB h).2.2.2.2.2.1 i
  rwa [firstVal_eq_enum hB h h0] at hp

theorem step_one_or_two (ear : Fin B → Bool) (i : Fin (count ear)) :
    step ear i = 1 ∨ step ear i = 2 := by
  unfold step
  cases ear (finRotate B (enum ear i)) <;> simp

theorem step_pos (ear : Fin B → Bool) (i : Fin (count ear)) : 0 < step ear i := by
  rcases step_one_or_two ear i with h | h <;> omega

theorem step_eq_two_iff (ear : Fin B → Bool) (i : Fin (count ear)) :
    step ear i = 2 ↔ ear (finRotate B (enum ear i)) = true := by
  unfold step
  cases ear (finRotate B (enum ear i)) <;> simp

theorem step_eq_one_iff (ear : Fin B → Bool) (i : Fin (count ear)) :
    step ear i = 1 ↔ ear (finRotate B (enum ear i)) = false := by
  unfold step
  cases ear (finRotate B (enum ear i)) <;> simp

theorem prefix_zero {ear : Fin B → Bool} (h0 : 0 < count ear) :
    «prefix» ear ⟨0,h0⟩ = 0 := by
  unfold «prefix»
  apply Finset.sum_eq_zero
  intro j _
  have hj : ¬ j < (⟨0,h0⟩ : Fin (count ear)) := by
    change ¬ j.val < 0
    omega
  simp [hj]

theorem ownerAnchor_active (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (b : Fin B) :
    ear (ownerAnchor ear b) = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ha,_,_⟩ := verified hB h
  exact ha b

theorem ownerAnchor_eq_prev_of_ear (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (b : Fin B) (hb : ear b = true) :
    ownerAnchor ear b = ownerAnchor ear ((finRotate B).symm b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := verified hB h
  exact hp b hb

theorem ownerAnchor_prev_enum (hB : B = 10 ∨ B = 11)
    {ear : Fin B → Bool} (h : Valid ear) (i : Fin (count ear)) :
    ownerAnchor ear ((finRotate B).symm (enum ear i)) =
      enum ear ((finRotate (count ear)).symm i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := verified hB h
  exact he i

/-- Projection to the actual active list. Its only choice is the preimage
of the explicitly defined original owner anchor. -/
noncomputable def project (hB : B = 10 ∨ B = 11) (ear : Fin B → Bool)
    (h : Valid ear) (b : Fin B) : Fin (count ear) :=
  Classical.choose ((enum_range hB h (ownerAnchor ear b)).mpr
    (ownerAnchor_active hB h b))

theorem enum_project (hB : B = 10 ∨ B = 11) (ear : Fin B → Bool)
    (h : Valid ear) (b : Fin B) :
    enum ear (project hB ear h b) = ownerAnchor ear b :=
  Classical.choose_spec ((enum_range hB h (ownerAnchor ear b)).mpr
    (ownerAnchor_active hB h b))

theorem project_enum (hB : B = 10 ∨ B = 11) (ear : Fin B → Bool)
    (h : Valid ear) (i : Fin (count ear)) :
    project hB ear h (enum ear i) = i := by
  apply enum_injective hB h
  rw [enum_project]
  simp only [ownerAnchor,enum_active hB h i,Bool.false_eq_true,ite_false]

theorem project_prev_of_ear (hB : B = 10 ∨ B = 11) (ear : Fin B → Bool)
    (h : Valid ear) (b : Fin B) (hb : ear b = true) :
    project hB ear h b = project hB ear h ((finRotate B).symm b) := by
  apply enum_injective hB h
  rw [enum_project,enum_project]
  exact ownerAnchor_eq_prev_of_ear hB h b hb

theorem project_prev_of_active (hB : B = 10 ∨ B = 11) (ear : Fin B → Bool)
    (h : Valid ear) (b : Fin B) (hb : ear b = false) :
    project hB ear h ((finRotate B).symm b) =
      (finRotate (count ear)).symm (project hB ear h b) := by
  apply enum_injective hB h
  rw [enum_project]
  have he := ownerAnchor_prev_enum hB h (project hB ear h b)
  rw [enum_project] at he
  simpa only [ownerAnchor,hb,Bool.false_eq_true,ite_false] using he

theorem count_ten {ear : Fin 10 → Bool} (h : Valid ear) : count ear = 10 := by
  have he : ear = (fun _ => false) := funext (h.1 rfl)
  simp [count,activeOwners,he]

end DiskCovering.N15.Lower.Geometry.FiniteActiveCycle
