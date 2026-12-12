module

public import DiskCovering.Energy.Graph.PhysicalGramSound
public import DiskCovering.N30.Lower.Energy.IntegerGramSchur
public import DiskCovering.N30.Lower.B17.HighDegree.Receiver
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.Energy.Graph.PhysicalGramSound
meta import DiskCovering.N30.Lower.Energy.IntegerGramSchur
meta import DiskCovering.N30.Lower.B17.HighDegree.Receiver
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N30.Lower.B17.HighDegree
open Geometry.Basic (sqNorm)


open scoped BigOperators

abbrev Parser (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

structure Row where
  key : Nat
  system : Energy.Graph.Physical.System 88
  scaleSq : Int
  cols : List (Energy.Graph.IntegerGram.Vector 176)

def option {α : Type} (a : Option α) : Parser α := fun c => do
  return (← a, c)

def require (p : Bool) : Parser Unit := option (if p then some () else none)

def site : Parser (Fin 88) := do
  let i ← Exact.Certificate.CompactStream.readNat
  option (if h : i < 88 then some ⟨i,h⟩ else none)

def rod : Parser (Energy.Graph.Physical.Rod 88) := do
  let i ← site
  let j ← site
  require (decide (i ≠ j))
  return ((i,j), ← Exact.Certificate.CompactStream.readNat)

def anchor (i : Fin 17) : Fin 88 := ⟨i.val, by omega⟩
def next (i : Fin 17) : Fin 17 := i + 1

def anchorCycle : List (Energy.Graph.Physical.Edge 88) :=
  (List.finRange 17).map fun i => (anchor i, anchor (next i))

def row : Parser Row := do
  let key ← Exact.Certificate.CompactStream.readNat
  let rods ← Exact.Certificate.CompactStream.readMany rod 157
  let prices ← (List.finRange 17).mapM fun i => do
    return (anchor i, ← Exact.Certificate.CompactStream.readInt)
  return ⟨key, ⟨rods, prices, anchorCycle, [], 100000000, 0⟩, 1, []⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList row)

def radiusCap : ℚ := 218039432 / 10^9
def areaFloor : ℚ := 30431 / 10000

def budgetOK (s : Energy.Graph.Physical.System 88) : Bool :=
  decide (s.shellPrice = 0 ∧ s.anchorPrice = 100000000 ∧ s.anchors = anchorCycle ∧
    (s.prices.all fun e => decide (e.1.val<17))=true ∧
    (((s.rods.map Prod.snd).sum : Nat) : ℚ) * radiusCap^2 +
      (((s.prices.map Prod.snd).sum : Int) : ℚ) < 100000000 * areaFloor)

def wireEdges (s : Energy.Graph.Physical.System 88) : List (Nat × Nat) :=
  s.rods.map fun r => (r.1.1.val, r.1.2.val)

def checkRow (r : Row) : Bool :=
  decide (sourceEdges r.key = some (wireEdges r.system)) &&
    (budgetOK r.system && DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm 1024 r.system.form)

theorem checkRow_facts (r : Row) (h : checkRow r = true) :
    sourceEdges r.key = some (wireEdges r.system) ∧
    budgetOK r.system = true ∧ DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm 1024 r.system.form = true := by
  obtain ⟨hs, hf⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hs, Bool.and_eq_true_iff.mp hf⟩

def accepts (p : Exact.Certificate.CompactStream.Payload) (keys : List Nat) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.map Row.key = keys) && rs.all checkRow

def Excludes (s : Energy.Graph.Physical.System 88) : Prop :=
  ∀ z : Fin 88 → Point,
    (∀ e ∈ s.rods, sqDist (z e.1.1) (z e.1.2) ≤ (radiusCap : ℝ)^2) →
    (∀ e ∈ s.prices, sqNorm (z e.1) = 1) →
    (areaFloor : ℝ) ≤ Energy.Graph.Physical.twiceArea anchorCycle z / 2 → False

theorem checkRow_sound (r : Row) (h : checkRow r = true) : Excludes r.system := by
  obtain ⟨_, hb, hg⟩ := checkRow_facts r h
  obtain ⟨hs, ha, hc, _, hm⟩ := of_decide_eq_true hb
  intro z hrod hunit hl
  have he := DiskCovering.N30.Lower.Energy.IntegerGramSchur.physical_budget 1024 r.system hg z (radiusCap : ℝ) hrod hunit
  rw [hs, ha, hc] at he
  push_cast at he
  have hm' := (Rat.cast_lt (K := ℝ)).2 hm
  push_cast at hm'
  simp only [List.map_map, Function.comp_def, Rat.cast_natCast, Rat.cast_intCast] at hm'
  simp only [List.map_map, Function.comp_def] at he
  linarith

abbrev RowsChecked := {rs : List Row // rs.all checkRow = true}

def checkedRows (p : Exact.Certificate.CompactStream.Payload) (keys : List Nat) (h : accepts p keys = true) :
    RowsChecked := by
  refine ⟨(decode p).getD [], ?_⟩
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    rw [accepts,hr] at h
    exact (Bool.and_eq_true_iff.mp h).2

theorem checkedKeyList (p : Exact.Certificate.CompactStream.Payload) (keys : List Nat) (h : accepts p keys = true) :
    ((checkedRows p keys h).val.map Row.key) = keys := by
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    have h' := h
    rw [accepts,hr] at h'
    have hk : rs.map Row.key = keys := of_decide_eq_true (Bool.and_eq_true_iff.mp h').1
    simpa [checkedRows,hr] using hk

theorem sine_bounds :
    Exact.Interval.RationalTrig50.checkSinPi (139932284/10^9) ⟨4255867/10^7,4255869/10^7⟩ = true ∧
    Exact.Interval.RationalTrig50.checkSinPi (40948024/10^9) ⟨1282874/10^7,1282876/10^7⟩ = true := by
  native_decide

/-- The 17 physical anchor gaps wind once and obey the same turn cap as the
original terminal-area verifier. Fourteen saturated gaps and a remainder
are the minimizing gap profile even when some of the other gaps vanish. -/
theorem sine_area_floor (g : Fin 17 → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ Real.pi * (139932284/10^9))
    (hs : ∑ i, g i = 2*Real.pi) :
    (areaFloor : ℝ) ≤ (1/2) * ∑ i, Real.sin (g i) := by
  let cap : ℝ := Real.pi * (139932284/10^9)
  have hp := Real.pi_pos
  have h := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave (cap := cap) g 14
    (by dsimp [cap]; positivity) (by dsimp [cap]; linarith)
    hg hs (by norm_num [cap]; linarith) (by norm_num [cap]; linarith)
  have hc := (Exact.Interval.RationalTrig50.checkSinPi_sound sine_bounds.1).1
  have hr := (Exact.Interval.RationalTrig50.checkSinPi_sound sine_bounds.2).1
  norm_num at hc hr
  have he : 2*Real.pi - (14:ℝ)*cap = Real.pi * (40948024/10^9) := by dsimp [cap]; ring
  norm_num only [Nat.cast_ofNat] at h
  rw [he] at h
  dsimp [cap] at h
  norm_num [areaFloor] at h hc hr ⊢
  linarith

theorem anchor_area_eq (z : Fin 88 → Point) :
    Energy.Graph.Physical.twiceArea anchorCycle z / 2 = Energy.Analytic.CircleAnchorArea.area next (z ∘ anchor) := by
  simp only [Energy.Graph.Physical.twiceArea, anchorCycle, List.map_map, Function.comp_def,
    Energy.Analytic.CircleAnchorArea.area, Fin.sum_univ_def]
  ring

theorem exclude_angles (s : Energy.Graph.Physical.System 88) (valid : Excludes s)
    (z : Fin 88 → Point) (θ g : Fin 17 → ℝ)
    (hrod : ∀ e ∈ s.rods, sqDist (z e.1.1) (z e.1.2) ≤ (radiusCap : ℝ)^2)
    (hunit : ∀ e ∈ s.prices, sqNorm (z e.1) = 1)
    (hq : ∀ i, z (anchor i) = (Real.cos (θ i), Real.sin (θ i)))
    (hgap : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (g i))
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ Real.pi * (139932284/10^9))
    (hs : ∑ i, g i = 2*Real.pi) : False := by
  apply valid z hrod hunit
  rw [anchor_area_eq, Energy.Analytic.CircleAnchorArea.area_eq_sin next θ g (z ∘ anchor) hq hgap]
  exact sine_area_floor g hg hs

end DiskCovering.N30.Lower.B17.HighDegree
