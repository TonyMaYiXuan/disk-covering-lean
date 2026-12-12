module

public import DiskCovering.N25.Lower.Candidate.SixthPolar
public import DiskCovering.N25.Lower.Candidate.SixthPrepared
public import DiskCovering.N25.Lower.Candidate.SixthQuadratic
meta import DiskCovering.N25.Lower.Candidate.SixthPolar
meta import DiskCovering.N25.Lower.Candidate.SixthPrepared
meta import DiskCovering.N25.Lower.Candidate.SixthQuadratic

@[expose] public section

/-! D8 transport for the complete sixth-order coefficient family.
The mode action, signed phase action, and representative recovery are checked
against the actual integer/rational providers, rather than inferred from a
representative count or from the symmetry of a displayed drawing. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth.Dihedral

open scoped BigOperators

abbrev Action := Fin 16
abbrev Representative := Fin 3504

def gap (g : Action) (i : Anchor) : Anchor :=
  ⟨(if g.val < 8 then i.val+2*g.val else 32+2*(g.val-8)-i.val)%16,
    Nat.mod_lt _ (by decide)⟩

def anchor (g : Action) (i : Anchor) : Anchor :=
  ⟨(if g.val < 8 then i.val+2*g.val else 33+2*(g.val-8)-i.val)%16,
    Nat.mod_lt _ (by decide)⟩

def inverse (g : Action) : Action :=
  if g.val < 8 then
    ⟨(8-g.val)%8, lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  else g

def indexAction (g : Action) (t : Index) : Index :=
  ⟨Sym.map (gap g) t.1, by
    rw [Finset.mem_sym_iff]
    exact fun i _ => Finset.mem_univ i⟩

/-- The matrix really reselects angular anchor zero; it is not a permutation
of the fifteen free coordinates. -/
def gauge (g : Action) (i j : Fin 15) : ℤ :=
  (if anchor g i.succ = j.succ then 1 else 0) -
    (if anchor g 0 = j.succ then 1 else 0)

def gaugeBound (g : Action) : Matrix (Fin 15) (Fin 15) ℚ :=
  fun i j => 16*(∑ k : Fin 15, (gauge g k i : ℚ)*(gauge g k j : ℚ)) -
    if i = j then 1 else 0

def checkGauge : Bool := checkIndices fun g : Action => Exact.Matrix.RationalLDL.check (gaugeBound g)

theorem gauge_check : checkGauge = true := by native_decide

structure Certificate where
  modes : Array Nat
  frequencyFlips : Array Bool
  phaseFlips : Array Bool
  keys : Array Nat
  representatives : Array Nat
  deriving Repr, DecidableEq

def modeNumber (s : Certificate) (g : Action) (m : Mode) : Nat :=
  s.modes[g.val*7381+m.val]?.getD 7381

def mode (s : Certificate) (g : Action) (m : Mode) : Mode :=
  if h : modeNumber s g m < 7381 then ⟨modeNumber s g m,h⟩ else 0

def frequencyFlip (s : Certificate) (g : Action) (m : Mode) : Bool :=
  s.frequencyFlips[g.val*7381+m.val]?.getD false

def phaseFlip (s : Certificate) (g : Action) (m : Mode) : Bool :=
  s.phaseFlips[g.val*7381+m.val]?.getD false

def polarity (b : Bool) : ℤ := if b then -1 else 1

def SymmetryFacts (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate) : Prop :=
  (∀ g m, modeNumber s g m < 7381 ∧ mode s (inverse g) (mode s g m) = m) ∧
  (∀ m, radiusClass c m < 3) ∧
  (∀ g m i, frequency f (mode s g m) i.succ =
    polarity (frequencyFlip s g m) *
      ∑ j : Fin 15, frequency f m j.succ * gauge g j i) ∧
  (∀ g m i, sign c (mode s g m) (gap g i) =
    polarity (phaseFlip s g m)*sign c m i) ∧
  (∀ g m,
    radiusClass c (mode s g m) = radiusClass c m ∧
    roundedCos c (mode s g m) = roundedCos c m ∧
    roundedSin c (mode s g m) = polarity (phaseFlip s g m)*roundedSin c m ∧
    remainder c (mode s g m) = remainder c m ∧
    coefficientQ f (mode s g m) = coefficientQ f m ∧
    (midpoint c (mode s g m) -
      (polarity (phaseFlip s g m) : ℚ)*midpoint c m).den = 1) ∧
  (∀ r : Fin 3, ∀ p n : Fin 7,
    (table c r.val n.val p.val).1 = (table c r.val p.val n.val).1 ∧
    (table c r.val n.val p.val).2 = -(table c r.val p.val n.val).2)

instance (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate) :
    Decidable (SymmetryFacts c f s) := by unfold SymmetryFacts; infer_instance

def checkSymmetry (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate) : Bool :=
  decide (s.modes.size = 16*7381 ∧ s.frequencyFlips.size = 16*7381 ∧
    s.phaseFlips.size = 16*7381) && decide (SymmetryFacts c f s)

theorem symmetry_facts (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate) (s : Certificate)
    (h : checkSymmetry c f s = true) : SymmetryFacts c f s :=
  of_decide_eq_true ((Bool.and_eq_true_iff.mp h).2)

/-- Base-seven multiplicity encoding is only an efficient lookup key. The
complete recovery gate below compares the original multisets themselves. -/
def indexKey (t : Index) : Nat := (t.1.val.map (fun i => 7^i.val)).sum

def bestAction (t : Index) : Action :=
  (List.finRange 16).foldl (fun best g =>
    if indexKey (indexAction g t) < indexKey (indexAction best t) then g else best) 0

def findKeyAux (keys : Array Nat) (target : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => keys.size
  | fuel+1,lo,hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let value := keys[mid]?.getD 0
      if value = target then mid
      else if value < target then findKeyAux keys target fuel (mid+1) hi
      else findKeyAux keys target fuel lo mid
    else keys.size

def representativeNumber (s : Certificate) (t : Index) : Nat :=
  findKeyAux s.keys (indexKey (indexAction (bestAction t) t)) 32 0 s.keys.size

def representativeOf (s : Certificate) (t : Index) : Representative :=
  if h : representativeNumber s t < 3504 then ⟨representativeNumber s t,h⟩ else 0

def representativeTuple (s : Certificate) (r : Representative) (k : Fin 6) : Anchor :=
  let n := s.representatives[r.val*6+k.val]?.getD 16
  if h : n < 16 then ⟨n,h⟩ else 0

def representativeIndex (s : Certificate) (r : Representative) : Index :=
  tupleIndex (representativeTuple s r)

def witnessAction (t : Index) : Action := inverse (bestAction t)

def checkCover (s : Certificate) : Bool :=
  decide (s.keys.size = 3504 ∧ s.representatives.size = 3504*6 ∧
    ∀ j : Fin (3504*6), s.representatives[j.val]?.getD 16 < 16) &&
  decide (∀ t : Index, representativeNumber s t < 3504 ∧
    indexAction (witnessAction t) (representativeIndex s (representativeOf s t)) = t)

theorem cover (s : Certificate) (hs : checkCover s = true) (t : Index) :
    indexAction (witnessAction t) (representativeIndex s (representativeOf s t)) = t :=
  (of_decide_eq_true ((Bool.and_eq_true_iff.mp hs).2) t).2

def delta : ℚ := 1/100000

/-- This is the only large PSD gate on the D8 route. Shared tables and sparse
events are prepared once; only 3,504 matrices reach the LDL checker. -/
def checkRepresentatives (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate)
    (s : Certificate) : Bool :=
  let rows := sparseEvents f
  let kernels := compiledTables c
  checkIndices fun r : Representative => Exact.Matrix.RationalLDL.check
    (preparedMatrix rows kernels c f (representativeIndex s r) -
      delta • (1 : Matrix (Fin 15) (Fin 15) ℚ))

theorem representative_check (c : DiskCovering.N25.Lower.Candidate.Sixth.Certificate) (f : FourierCertificate)
    (s : Certificate) (hc : checkRepresentatives c f s = true) (r : Representative) :
    Exact.Matrix.RationalLDL.check (coefficientMatrix c f (representativeIndex s r) -
      delta • (1 : Matrix (Fin 15) (Fin 15) ℚ)) = true := by
  simp only [checkRepresentatives, checkIndices_eq_true] at hc
  simpa only [preparedMatrix_eq] using hc r

end DiskCovering.N25.Lower.Candidate.Sixth.Dihedral
