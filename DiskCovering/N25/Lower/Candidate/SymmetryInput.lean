module

public import DiskCovering.N25.Lower.Candidate.SymmetrySound
public import DiskCovering.N25.Lower.Candidate.SymmetryRuntime
public import DiskCovering.N25.Lower.Candidate.SymmetryData
public import DiskCovering.N25.Lower.Candidate.PhaseData

@[expose] public section

/-! Pure assembly of the actual D8 input and parameterized extraction of
its checker facts. This module checks the complete input/consumer interface
without evaluating the 3,504 representative matrices. All original scalar,
identity, coverage, and matrix predicates remain in the gate. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth.Dihedral

def inputOf (a : Array (Array Int)) : DiskCovering.N25.Lower.Candidate.Sixth.Certificate × Certificate :=
  let rounded := a[0]?.getD #[]
  let tables := a[1]?.getD #[]
  let scalar : DiskCovering.N25.Lower.Candidate.Sixth.Certificate :=
    { phase := DiskCovering.N25.Lower.Candidate.PhaseData.phaseWords,
      rounded := Array.ofFn (fun m : Mode =>
        (rounded[3*m.val]?.getD 0,rounded[3*m.val+1]?.getD 0,rounded[3*m.val+2]?.getD 0)),
      tables := Array.ofFn (fun k : Fin 147 =>
        (tables[2*k.val]?.getD 0,tables[2*k.val+1]?.getD 0)),
      trig := DiskCovering.N25.Lower.Candidate.PhaseData.trigWords }
  let transport : Certificate :=
    { modes := (a[2]?.getD #[]).map Int.toNat,
      frequencyFlips := (a[3]?.getD #[]).map (fun n => decide (n < 0)),
      phaseFlips := (a[4]?.getD #[]).map (fun n => decide (n < 0)),
      keys := (a[5]?.getD #[]).map Int.toNat,
      representatives := (a[6]?.getD #[]).map Int.toNat }
  (scalar, transport)

def actualInput : DiskCovering.N25.Lower.Candidate.Sixth.Certificate × Certificate := inputOf DiskCovering.N25.Lower.Candidate.Sixth.SymmetryData.arrays
def symmetricActual : DiskCovering.N25.Lower.Candidate.Sixth.Certificate := actualInput.1
def actualTransport : Certificate := actualInput.2

theorem inputOf_phase (a : Array (Array Int)) :
    (inputOf a).1.phase = DiskCovering.N25.Lower.Candidate.PhaseData.phaseWords := by
  simp only [inputOf]

theorem inputOf_trig (a : Array (Array Int)) :
    (inputOf a).1.trig = DiskCovering.N25.Lower.Candidate.PhaseData.trigWords := by
  simp only [inputOf]

theorem phase_identity_preserved : symmetricActual.phase = DiskCovering.N25.Lower.Candidate.PhaseData.phaseWords :=
  inputOf_phase DiskCovering.N25.Lower.Candidate.Sixth.SymmetryData.arrays

theorem trig_identity_preserved : symmetricActual.trig = DiskCovering.N25.Lower.Candidate.PhaseData.trigWords :=
  inputOf_trig DiskCovering.N25.Lower.Candidate.Sixth.SymmetryData.arrays

def check (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate) : Bool :=
  ((((checkPhase c f && checkTrig c) && checkTables c) && checkRounded c f) && checkBudget c f) &&
    ((checkSymmetry c f s && checkCover s) && checkRepresentatives c f s)

def checkEncodedShape (a : Array (Array Int)) : Bool :=
  decide (a.size = 7 ∧ (a[0]?.getD #[]).size = 7381*3 ∧
    (a[1]?.getD #[]).size = 147*2 ∧
    (a[2]?.getD #[]).size = 16*7381 ∧
    (a[3]?.getD #[]).size = 16*7381 ∧
    (a[4]?.getD #[]).size = 16*7381 ∧
    (a[5]?.getD #[]).size = 3504 ∧
    (a[6]?.getD #[]).size = 3504*6) &&
  decide (∀ j : Fin (16*7381),
    0 ≤ (a[2]?.getD #[])[j.val]?.getD (-1) ∧
    (a[2]?.getD #[])[j.val]?.getD 7381 < 7381 ∧
    ((a[3]?.getD #[])[j.val]?.getD 0 = -1 ∨ (a[3]?.getD #[])[j.val]?.getD 0 = 1) ∧
    ((a[4]?.getD #[])[j.val]?.getD 0 = -1 ∨ (a[4]?.getD #[])[j.val]?.getD 0 = 1)) &&
  decide (∀ j : Fin 3504, 0 ≤ (a[5]?.getD #[])[j.val]?.getD (-1)) &&
  decide (∀ j : Fin (3504*6),
    0 ≤ (a[6]?.getD #[])[j.val]?.getD (-1) ∧
    (a[6]?.getD #[])[j.val]?.getD 16 < 16)

/-- Facts certified by the unchanged scalar, orbit, and matrix predicates. -/
def CheckFacts (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate) : Prop :=
    ((((checkPhase c f = true ∧
      checkTrig c = true) ∧ checkTables c = true) ∧
      checkRounded c f = true) ∧
      checkBudget c f = true) ∧
    ((checkSymmetry c f s = true ∧
      checkCover s = true) ∧
      checkRepresentatives c f s = true)

theorem check_facts (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate)
    (h : check c f s = true) : CheckFacts c f s := by
  simpa only [CheckFacts, check, Bool.and_eq_true_iff] using h

/-- Share one assembled input across all the original finite checks. -/
def gateOf (a : Array (Array Int)) (f : FourierCertificate) : Bool :=
  let input := inputOf a
  checkEncodedShape a && check input.1 f input.2

theorem gate_facts (a : Array (Array Int)) (f : FourierCertificate)
    (h : gateOf a f = true) : CheckFacts (inputOf a).1 f (inputOf a).2 := by
  unfold gateOf at h
  exact check_facts (inputOf a).1 f (inputOf a).2 (Bool.and_eq_true_iff.mp h).2

def actualGate : Bool := gateOf DiskCovering.N25.Lower.Candidate.Sixth.SymmetryData.arrays actualFourier

/-- Check the actual aliases before the expensive finite gate is evaluated. -/
theorem actual_facts_of_gate (h : actualGate = true) :
    CheckFacts symmetricActual actualFourier actualTransport :=
  gate_facts DiskCovering.N25.Lower.Candidate.Sixth.SymmetryData.arrays actualFourier h

/-- The complete actual matrix consumer, checked before numerical acceptance. -/
theorem matrix_lower_of_gate (h : actualGate = true) :
    MatrixLower symmetricActual actualFourier := by
  have facts := actual_facts_of_gate h
  exact representatives_sound symmetricActual actualFourier actualTransport
    facts.2.1.1 facts.2.1.2 facts.2.2

end DiskCovering.N25.Lower.Candidate.Sixth.Dihedral
