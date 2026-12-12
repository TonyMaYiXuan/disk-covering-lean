module

public import DiskCovering.N30.Lower.B16.Individual.AreaCap
public import DiskCovering.N30.Lower.B16.Individual.SparseSchur
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual
open Geometry.Basic (length)

open DiskCovering.N30.Lower.B16.Individual.Hermitian

/-- All site labels are original sources. Counts below 56 are padded with zero rows. -/
abbrev Site := Fin 56

def site (i : Nat) : Site := ⟨i%56, Nat.mod_lt _ (by decide)⟩

def owner (j : Nat) : Site := site (16 + j%16)
def shell (k j : Nat) : Site := site (32 + j%k)
def witness (k j : Nat) : Site := site (32+k+j)

def digits (k code : Nat) : List Nat :=
  (List.range k).map fun j => code / 4^(k-1-j) % 4

def prefixSum (w : List Nat) (i : Nat) : Nat := (w.take i).sum

def receiver (w : List Nat) (j : Nat) : Nat :=
  ((List.range w.length).takeWhile fun s => decide (prefixSum w (s+1) ≤ j)).length

def diff (i j : Site) : Energy.Graph.IntegerGram.Vector 56 := [(i,1),(j,-1)]

def sourceVectors (k code : Nat) : List (Energy.Graph.IntegerGram.Vector 56) :=
  let w := digits k code
  let tight := (List.range 16).flatMap fun j => [diff (site j) (owner j),diff (site j) (owner (j+1))]
  let faceLegs := (List.range k).flatMap fun i =>
    [diff (witness k i) (shell k i),diff (witness k i) (shell k (i+1)),
     diff (witness k i) (owner (prefixSum w (i+1)))]
  let inward := (List.range 16).map fun j =>
    [(shell k (receiver w j),1),(site j,1),(owner j,-1),(owner (j+1),-1)]
  tight ++ faceLegs ++ inward

structure Row where
  k : Nat
  code : Nat
  orbit : Nat
  debit : Nat
  repair : Nat
  rodPrices : List Int
  diagonals : List Int
  ownerPrice : Nat
  corePrice : Nat

/-- Positions in the original price list, with both switch rods paired
with the receiver at that same switch. -/
inductive RodRole where
  | first (j : Nat) | second (j : Nat)
  | faceFirst (i : Nat) | faceSecond (i : Nat) | faceOwner (i : Nat)
  | reflected (j : Nat)

def roles (k : Nat) : List RodRole :=
  (List.range 16).flatMap (fun j => [.first j,.second j]) ++
    (List.range k).flatMap (fun i => [.faceFirst i,.faceSecond i,.faceOwner i]) ++
    (List.range 16).map .reflected

def RodRole.offset (k : Nat) : RodRole→Nat
  | .first j => 2*j | .second j => 2*j+1
  | .faceFirst i => 32+3*i | .faceSecond i => 32+3*i+1 | .faceOwner i => 32+3*i+2
  | .reflected j => 32+3*k+j

def RodRole.vector (k code : Nat) : RodRole→Energy.Graph.IntegerGram.Vector 56
  | .first j => diff (site j) (owner j)
  | .second j => diff (site j) (owner (j+1))
  | .faceFirst i => diff (witness k i) (shell k i)
  | .faceSecond i => diff (witness k i) (shell k (i+1))
  | .faceOwner i => diff (witness k i) (owner (prefixSum (digits k code) (i+1)))
  | .reflected j => [(shell k (receiver (digits k code) j),1),(site j,1),(owner j,-1),(owner (j+1),-1)]

def Row.weight (r : Row) (t : RodRole) : Int := r.rodPrices[t.offset r.k]?.getD 0

def Row.key (r : Row) := r.k * 4^12 + r.code

abbrev Header := Nat × Nat × Nat

/-- Original shell length, positional receiver word and required same-core debit. -/
def Row.header (r : Row) : Header := (r.k, r.code, r.debit)

def Row.demand (r : Row) : List Nat := (List.range 16).filter fun j => decide (
  r.weight (.first j)+r.weight (.second j)<5*r.weight (.reflected j))

def compensatedKeys : List Nat :=
  [167946410,184722090,184723626,201497194,201500266,203581030,203826790,203842150,207185302]

def Row.roleData (r : Row) : Prop :=
  r.rodPrices=(roles r.k).map r.weight ∧
    sourceVectors r.k r.code=(roles r.k).map (RodRole.vector r.k r.code) ∧
    r.rodPrices.all (fun w => decide (0≤w))=true ∧ r.demand.length≤10 ∧
    (r.key∈compensatedKeys → r.demand=[])

instance (r : Row) : Decidable r.roleData := by unfold Row.roleData; infer_instance

def den : Int := 100000000
def radiusCap : ℚ := 218039432/10^9
def jointFloor : ℚ := 33659/10000

def Row.rods (r : Row) : List (Incidence 56) :=
  (((sourceVectors r.k r.code).zip r.rodPrices).zipIdx).map fun e =>
    ⟨e.2,e.1.1,8*e.1.2⟩

def chordLengths : List (Incidence 56) := (List.range 16).map fun i =>
  ⟨i,diff (site i) (site ((i+1)%16)),-den⟩

def cycleAtoms (n : Nat) (f : Nat → Site) (w : Int) : List (Atom 56) :=
  (List.range n).map fun i => ⟨f i,f ((i+1)%n),0,-2*w⟩

def Row.anchorAtoms (r : Row) : List (Atom 56) :=
  (r.diagonals.zipIdx).map fun d => ⟨site d.2,site d.2,8*(d.1+r.repair),0⟩

def Row.system (r : Row) : System 56 :=
  ⟨r.rods ++ chordLengths, r.anchorAtoms ++ cycleAtoms 16 owner r.ownerPrice ++
    cycleAtoms r.k (shell r.k) r.corePrice ++ cycleAtoms 16 site (-den)⟩

def Row.budget (r : Row) : ℚ :=
  (r.rodPrices.sum : ℚ) + 42*triangleCap*r.ownerPrice +
    ((26-r.k : ℚ)*triangleCap-(r.debit : ℚ)/1000)*r.corePrice

def Row.diagBudget (r : Row) : ℚ := (r.diagonals.sum : ℚ) + 16*(r.repair : ℚ)

def checkRow (r : Row) : Bool :=
  decide (10 ≤ r.k ∧ r.k ≤ 12 ∧ r.code < 4^r.k ∧ (digits r.k r.code).sum=16 ∧
    r.rodPrices.length=48+3*r.k ∧ (r.rodPrices.drop 32).all (fun p => decide (0≤p)) = true ∧
    r.diagonals.length=16 ∧ r.roleData ∧
    radiusCap^2 * max 0 r.budget + r.diagBudget < (den : ℚ)*jointFloor) &&
      r.system.schurCheck

abbrev Checked := {rs : List Row // rs.all checkRow = true}

abbrev ReaderCS (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def requireCS (b : Bool) : ReaderCS Unit := fun c =>
  if b then some ((),c) else none

def readRowScaledCoreCS (scale : Nat) : ReaderCS Row := do
  let k ← Exact.Certificate.CompactStream.readNat
  requireCS (decide (10≤k ∧ k≤12))
  let code ← Exact.Certificate.CompactStream.readNat
  let orbit ← Exact.Certificate.CompactStream.readNat
  let debit ← Exact.Certificate.CompactStream.readNat
  let repair ← Exact.Certificate.CompactStream.readNat
  let rods ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt (48+3*k)
  let diag ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 16
  let x ← Exact.Certificate.CompactStream.readNat
  let y ← Exact.Certificate.CompactStream.readNat
  let sc : Int := (scale : Int)
  return ⟨k,code,orbit,debit,repair*scale,rods.map (· * sc),diag.map (· * sc),x*scale,y*scale⟩

def readRowCS : ReaderCS Row := readRowScaledCoreCS 1

def readRowsCS : StateT Exact.Certificate.CompactStream.Cursor Option (List Row) :=
  Exact.Certificate.CompactStream.readList readRowCS

def decodeCS (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p readRowsCS

def acceptsCS (p : Exact.Certificate.CompactStream.Payload) (headers : List Header) : Bool :=
  match decodeCS p with
  | none => false
  | some rs => decide (rs.map Row.header = headers) && rs.all checkRow

def checkedCS (p : Exact.Certificate.CompactStream.Payload) (headers : List Header)
    (h : acceptsCS p headers = true) : Checked := by
  refine ⟨(decodeCS p).getD [],?_⟩
  cases hr : decodeCS p with
  | none => simp [acceptsCS,hr] at h
  | some rs => rw [acceptsCS,hr] at h; exact (Bool.and_eq_true_iff.mp h).2

def readHeaderCS : ReaderCS Header := do
  let k ← Exact.Certificate.CompactStream.readNat
  let code ← Exact.Certificate.CompactStream.readNat
  let debit ← Exact.Certificate.CompactStream.readNat
  return (k,code,debit)

def decodeHeadersCS (p : Exact.Certificate.CompactStream.Payload) : List Header :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readHeaderCS)).getD []

def readScaledRowCS : ReaderCS Row := do
  let scale ← Exact.Certificate.CompactStream.readNat
  requireCS (decide (0 < scale))
  readRowScaledCoreCS scale

def decodeScaledCS (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readScaledRowCS)

def acceptsScaledCS (p : Exact.Certificate.CompactStream.Payload) (headers : List Header) : Bool :=
  match decodeScaledCS p with
  | none => false
  | some rs => decide (rs.map Row.header = headers) && rs.all checkRow

def checkedScaledCS (p : Exact.Certificate.CompactStream.Payload) (headers : List Header)
    (h : acceptsScaledCS p headers = true) : Checked := by
  refine ⟨(decodeScaledCS p).getD [],?_⟩
  cases hr : decodeScaledCS p with
  | none => simp [acceptsScaledCS,hr] at h
  | some rs => rw [acceptsScaledCS,hr] at h; exact (Bool.and_eq_true_iff.mp h).2

theorem checkedScaledCS_headers (p : Exact.Certificate.CompactStream.Payload) (headers : List Header)
    (h : acceptsScaledCS p headers = true) :
    (checkedScaledCS p headers h).val.map Row.header = headers := by
  cases hr : decodeScaledCS p with
  | none => simp [acceptsScaledCS,hr] at h
  | some rs =>
    have ha := h
    rw [acceptsScaledCS,hr] at ha
    simpa [checkedScaledCS,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1 : rs.map Row.header=headers)

theorem checkedScaledCS_length (p : Exact.Certificate.CompactStream.Payload) (headers : List Header)
    (h : acceptsScaledCS p headers = true) :
    (checkedScaledCS p headers h).val.length = headers.length := by
  simpa using congrArg List.length (checkedScaledCS_headers p headers h)

noncomputable section

def lengthEnergy (l : List (Incidence 56)) (z : Site → Point) : ℝ :=
  (l.map fun e => (e.weight : ℝ)*e.cost z).sum

def atomEnergy (l : List (Atom 56)) (z : Site → Point) : ℝ :=
  (l.map fun e => e.energy z).sum

def shapeEnergy (r : Row) (z : Site → Point) : ℝ :=
  lengthEnergy r.rods z + atomEnergy (cycleAtoms 16 owner r.ownerPrice) z +
    atomEnergy (cycleAtoms r.k (shell r.k) r.corePrice) z

def anchorBill (r : Row) (z : Site → Point) : ℝ := atomEnergy r.anchorAtoms z

def jointEnergy (z : Site → Point) : ℝ :=
  -(atomEnergy (cycleAtoms 16 site (-den)) z + lengthEnergy chordLengths z) / (8*(den : ℝ))

structure Valid (r : Row) : Prop where
  debit_bound : radiusCap^2 * max 0 r.budget + r.diagBudget < (den : ℚ)*jointFloor
  physical : ∀ z : Site → Point, 8*(den : ℝ)*jointEnergy z ≤ shapeEnergy r z + anchorBill r z

theorem row_sound (r : Row) (h : checkRow r = true) : Valid r := by
  obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,_,_,_,_,_,_,_,hb⟩ := of_decide_eq_true ha
  refine ⟨hb,?_⟩
  intro z
  have hp := schur_physical_nonneg r.system hg z
  simp only [Row.system,List.map_append,List.sum_append] at hp
  unfold shapeEnergy anchorBill jointEnergy lengthEnergy atomEnergy
  norm_num [den] at hp ⊢
  linarith

/-- A positional price consumes the actual core debit and the same anchor floor.
All three measured values refer to one physical realization. -/
theorem Valid.excludes {r : Row} (h : Valid r) (z : Site → Point)
    (hshape : shapeEnergy r z ≤ 8*((radiusCap : ℝ)^2 * max 0 (r.budget : ℝ)))
    (hanchor : anchorBill r z ≤ 8*(r.diagBudget : ℝ))
    (hjoint : (jointFloor : ℝ) ≤ jointEnergy z) : False := by
  have hp := h.physical z
  have hb : (radiusCap : ℝ)^2 * max 0 (r.budget : ℝ) + (r.diagBudget : ℝ) <
      (den : ℝ)*(jointFloor : ℝ) := by exact_mod_cast h.debit_bound
  norm_num [den] at hp hb
  linarith

end
end DiskCovering.N30.Lower.B16.Individual
