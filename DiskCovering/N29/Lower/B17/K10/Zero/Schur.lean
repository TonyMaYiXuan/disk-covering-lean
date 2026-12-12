module

public import DiskCovering.N29.Lower.B17.K10.Zero.BoxPrice
public import DiskCovering.N29.Lower.B17.K10.BoxSchur
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open scoped BigOperators

def checked (c : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record) : Bool :=
  let f := DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.form c.key c.data
  decide (c.data.weights.length = (rods c.key c.data.box).length ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape f) &&
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.budget f && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.terms f)

def decodeCol (xs : Array Int) (m i wOff : Nat) : Option (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record × Nat) :=
  let k := (xs.getD (1 + i) 0).toNat
  if hk : k < 471 then
    let lo : Vector Int 11 := Vector.ofFn fun j : Fin 11 =>
      let col := if j.val = 10 then 0 else j.val
      let v := xs.getD (1 + m + col * m + i) 0
      if j.val = 10 then v + 17 else v
    let hi : Vector Int 11 := Vector.ofFn fun j : Fin 11 =>
      let col := if j.val = 10 then 0 else j.val
      let v := xs.getD (1 + m + col * m + i) 0 + xs.getD (1 + 11 * m + col * m + i) 0
      if j.val = 10 then v + 17 else v
    let den := (xs.getD (1 + 21 * m + i) 0).toNat
    let ow := (xs.getD (1 + 22 * m + i) 0).toNat
    let ds : List Int := List.ofFn fun j : Fin 17 => xs.getD (1 + 23 * m + j.val * m + i) 0
    let wlen := (xs.getD (1 + 40 * m + i) 0).toNat
    let ws : List Nat := List.ofFn fun t : Fin wlen => (xs.getD (wOff + t.val) 0).toNat
    some (⟨⟨k, hk⟩, ⟨0, by decide⟩, ⟨⟨lo, hi⟩, ws, den, ow, ds, true⟩⟩, wOff + wlen)
  else
    none

def rowsAux (xs : Array Int) (m : Nat) : Nat → Nat → Nat → List DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record → Option (List DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record)
  | 0, _, wOff, acc => if wOff = xs.size then some acc.reverse else none
  | rem + 1, i, wOff, acc => do
    let (r, nextOff) ← decodeCol xs m i wOff
    rowsAux xs m rem (i + 1) nextOff (r :: acc)

def rows (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : Option (List DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record) := do
  let xs ← p.decode
  let m := (xs.getD 0 0).toNat
  if xs.size < 1 + 41 * m then none
  else rowsAux xs m m 0 (1 + 41 * m) []

def completeBlock (p : DiskCovering.Exact.Certificate.CompactStream.Payload) (expected : Nat) :=
  match rows p with
  | none => false
  | some cs => decide (cs.length=expected) && cs.all checked

theorem member_checked {p : DiskCovering.Exact.Certificate.CompactStream.Payload} {n : Nat} (h : completeBlock p n=true)
    {cs : List DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record} (read : rows p=some cs)
    {c : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record} (mem : c∈cs) : checked c=true := by
  rw [completeBlock,read] at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 c mem

noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}

theorem exclude (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (L : CappedMinimum 29 m r v)
    (cap : r≤(Root.cap:ℝ)) (c : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record) (h : checked c=true) (key : C.key=c.key)
    (hit : inside c.data.box (cuts C.cumulative C.pose)) : False := by
  obtain ⟨both,mat⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨shape,budget⟩ := Bool.and_eq_true_iff.mp both
  let f := DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.form c.key c.data
  have energyFloor := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.lower f (of_decide_eq_true shape).2 mat P.points P.winds.unit_length
  apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.exclude_from_lower P L cap f energyFloor budget
  apply priced_energy_bound L.covering.1
  intro p mem
  obtain ⟨⟨q,w⟩,member,rfl⟩ := List.mem_map.mp mem
  have insideRods := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.mem_left member
  rw [←key] at insideRods
  exact paid P empty L.covering.1 c.data.box hit q insideRods
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur
