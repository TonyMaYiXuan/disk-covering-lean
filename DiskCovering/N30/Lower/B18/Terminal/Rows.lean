module

public import DiskCovering.N30.Lower.B18.Terminal.Sparse
public import DiskCovering.N30.Lower.B18.Terminal.Receiver
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.N30.Lower.B18.Terminal.Sparse
meta import DiskCovering.N30.Lower.B18.Terminal.Receiver
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Terminal
open Geometry.Basic (length sqNorm)

open scoped BigOperators

structure Row where
  key : Nat
  system : Energy.Graph.Physical.System 88
  scaleSq : Int
  cols : List (Energy.Graph.IntegerGram.Vector 176)

abbrev ReaderCS (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def optionCS {α : Type} (a : Option α) : ReaderCS α := fun c => do
  return (← a, c)

def requireCS (p : Bool) : ReaderCS Unit := optionCS (if p then some () else none)

def physicalSiteCS (v : Nat) : ReaderCS (Fin 88) :=
  optionCS (if h : v < 88 then some ⟨v,h⟩ else none)

def anchor (i : Fin 18) : Fin 88 := ⟨i.val, by omega⟩
def next (i : Fin 18) : Fin 18 := i + 1

def anchorCycle : List (Energy.Graph.Physical.Edge 88) :=
  (List.finRange 18).map fun i => (anchor i, anchor (next i))

def readSparseCS : ReaderCS Row := do
  let key ← Exact.Certificate.CompactStream.readNat
  let wd ← Exact.Certificate.CompactStream.readNat
  let dd ← Exact.Certificate.CompactStream.readNat
  requireCS (decide (0 < wd ∧ 0 < dd))
  let den := Nat.lcm wd dd
  let edges ← optionCS (sourceEdges key)
  requireCS (decide (edges.length = 156))
  let rods ← edges.mapM fun edge => do
    let i ← physicalSiteCS edge.1
    let j ← physicalSiteCS edge.2
    let w ← Exact.Certificate.CompactStream.readNat
    return ((i,j), w * (den / wd))
  let prices ← (List.finRange 18).mapM fun i => do
    let d ← Exact.Certificate.CompactStream.readInt
    return (anchor i, d * ((den / dd : Nat) : Int))
  return ⟨key, ⟨rods, prices, anchorCycle, [], den, 0⟩, 0, []⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readSparseCS)

def radiusCap : ℚ := 218039432 / 10^9
def areaFloor : ℚ := 304325 / 100000

def budgetOK (s : Energy.Graph.Physical.System 88) : Bool :=
  decide (s.shellPrice = 0 ∧ 0 < s.anchorPrice ∧ s.anchors = anchorCycle ∧ (∀ t ∈ s.prices, t.1.val < 18) ∧
    (((s.rods.map Prod.snd).sum : Nat) : ℚ) * radiusCap^2 +
      (((s.prices.map Prod.snd).sum : Int) : ℚ) < (s.anchorPrice : ℚ) * areaFloor)

def wireEdges (s : Energy.Graph.Physical.System 88) : List (Nat × Nat) :=
  s.rods.map fun r => (r.1.1.val, r.1.2.val)

def matrixOK (r : Row) : Bool :=
  if r.scaleSq = 0 then Sparse.valid r.system
  else Energy.Graph.IntegerGram.check r.scaleSq r.system.form r.cols

def checkRow (r : Row) : Bool :=
  decide (sourceEdges r.key = some (wireEdges r.system)) &&
    (budgetOK r.system && matrixOK r)

theorem checkRow_facts (r : Row) (h : checkRow r = true) :
    sourceEdges r.key = some (wireEdges r.system) ∧
    budgetOK r.system = true ∧ matrixOK r = true := by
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
  have he : (r.system.anchorPrice : ℝ) * (Energy.Graph.Physical.twiceArea r.system.anchors z / 2) ≤
      ((r.system.rods.map Prod.snd).sum : Nat)*(radiusCap : ℝ)^2 +
      ((r.system.prices.map Prod.snd).sum : Int) +
      (r.system.shellPrice : ℝ)*(Energy.Graph.Physical.twiceArea r.system.shell z / 2) := by
    by_cases hsparse : r.scaleSq = 0
    · exact Sparse.budget _ (by simpa [matrixOK, hsparse] using hg) z _ hrod hunit
    · exact Energy.Graph.Physical.budget _ _ _ (by simpa [matrixOK, hsparse] using hg) z _ hrod hunit
  rw [hs, hc] at he
  push_cast at he
  have hm' := (Rat.cast_lt (K := ℝ)).mpr hm
  push_cast at hm'
  simp only [List.map_map, Function.comp_def, Rat.cast_natCast, Rat.cast_intCast] at he hm'
  have hpaid := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r.system.anchorPrice)
  linarith only [he,hm',hpaid]

theorem price_anchor (r : Row) (h : checkRow r = true) (t : Energy.Graph.Physical.Price 88)
    (ht : t ∈ r.system.prices) : t.1.val < 18 := by
  have hb := (checkRow_facts r h).2.1
  exact (of_decide_eq_true hb).2.2.2.1 t ht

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

/-- The 18 physical anchor gaps wind once and obey the same turn cap as the
original terminal-area verifier. Fourteen saturated gaps and a remainder
are the minimizing gap profile even when some of the other gaps vanish. -/
theorem sine_area_floor (g : Fin 18 → ℝ)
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
    (z : Fin 88 → Point) (θ g : Fin 18 → ℝ)
    (hrod : ∀ e ∈ s.rods, sqDist (z e.1.1) (z e.1.2) ≤ (radiusCap : ℝ)^2)
    (hunit : ∀ e ∈ s.prices, sqNorm (z e.1) = 1)
    (hq : ∀ i, z (anchor i) = (Real.cos (θ i), Real.sin (θ i)))
    (hgap : ∀ i, Real.sin (θ (next i) - θ i) = Real.sin (g i))
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ Real.pi * (139932284/10^9))
    (hs : ∑ i, g i = 2*Real.pi) : False := by
  apply valid z hrod hunit
  rw [anchor_area_eq, Energy.Analytic.CircleAnchorArea.area_eq_sin next θ g (z ∘ anchor) hq hgap]
  exact sine_area_floor g hg hs

end DiskCovering.N30.Lower.B18.Terminal
