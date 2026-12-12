module

public import DiskCovering.N29.Lower.B16.K10.HighData
public import DiskCovering.N29.Lower.B16.K10.ChoiceKernel
public import DiskCovering.N29.Lower.B16.OuterTenCatalog
meta import DiskCovering.N29.Lower.B16.K10.HighData
meta import DiskCovering.N29.Lower.B16.K10.ChoiceKernel
meta import DiskCovering.N29.Lower.B16.OuterTenCatalog

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing
open Geometry.Basic (length)
open Fin.NatCast
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book
open Exact.Certificate.CompactData

def addresses : Array Int := packet.decode.getD #[]
structure Route where
  block : Block
  slot : Nat
  flip : Bool
  start : Fin 10

def entry (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Option Route := do
  let k := 4*i.val
  let b ← addresses[k]?
  let j ← addresses[k+1]?
  let rev ← addresses[k+2]?
  let at0 ← addresses[k+3]?
  if h : 0 ≤ b ∧ b.toNat < blockCount ∧ 0 ≤ j ∧ (rev = 0 ∨ rev = 1) ∧ 0 ≤ at0 ∧ at0.toNat < 10 then
    return ⟨⟨b.toNat,h.2.1⟩,j.toNat,rev == 1,⟨at0.toNat,h.2.2.2.2.2⟩⟩
  else none

def source (x : Route) : Option Row := (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.directory.get x.block)[x.slot]?
def position (x : Route) (s : Nat) : Fin 10 := if x.flip then x.start - (s : Fin 10) else x.start + (s : Fin 10)
def prefixFits (g : Fin 10 → Nat) (x : Route) (row : Row) : Prop :=
  ∀ s : Fin row.word.length, row.word[s.val] = g (position x s.val)
instance (g : Fin 10 → Nat) (x : Route) (row : Row) : Decidable (prefixFits g x row) := by
  unfold prefixFits; infer_instance

def test (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  if DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.tariff DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.input i.val = -1 then
    match entry i with
    | none => false
    | some x => match source x with
      | none => false
      | some row => decide (row.kind < 4 ∧ prefixFits (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x row)
  else (entry i).isNone

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem complete : ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, test i = true := by native_decide

/-- Every retained exterior from the original no-ear census has a paid row on
its actual ordered shell. The argument works for both orientations and every origin. -/
theorem from_active (g : Fin 10 → Nat) (active : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Active g rfl) :
    ∃ (x : Route) (row : Row) (f : Bool) (a : Fin 10),
      source x = some row ∧ row.kind < 4 ∧ ∀ s : Fin row.word.length,
      row.word[s.val] = g (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a (position x s.val)) := by
  obtain ⟨⟨i,f,a⟩,live,measured⟩ := active
  have ok := complete i
  rw [test,ite_eq_left live] at ok
  cases he : entry i with
  | none => simp [he] at ok
  | some x =>
    cases hs : source x with
    | none => simp [he,hs] at ok
    | some row =>
      have read : row.kind < 4 ∧ prefixFits (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x row := by simpa [he,hs] using ok
      refine ⟨x,row,f,a,hs,read.1,?_⟩
      intro s
      rw [read.2 s]
      have fit (j : Fin 10) : g j=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a j := measured j
      rw [fit]
      cases f <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell]

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing
