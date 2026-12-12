module

public import DiskCovering.N29.Lower.B16.K11.JointGate
public import DiskCovering.N29.Lower.B16.K11.EarCollar

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint
open Geometry.Basic (length)

open Fin.NatCast

def isPrefix (word : S → Nat) (p : List Nat) : Bool :=
  (List.finRange 11).any fun a =>
    [false,true].any fun rev =>
      (p.zipIdx).all fun t => word (if rev then a-(t.2 : Nat) else a+(t.2 : Nat)) == t.1

/-- The full source for the mobile two-deep seam advances at the fourth
(zero-based) shell cut, simultaneously changing its two adjacent digits. -/
def identifies (i : Id) (s : K10.Classification.SixteenRingCore.TenJoint.Row) : Bool :=
  if s.kind ≤ 1 then isPrefix (g i) s.word
  else if s.kind < 7 then decide (s.word = List.ofFn (g i))
  else
    let t := (s.word.zipIdx).map fun p => if p.2=4 then p.1+1 else if p.2=5 then p.1-1 else p.1
    decide (s.word.length=11) && (isPrefix (g i) s.word || isPrefix (g i) t)

def live (i : Id) : Bool := decide (classAt i = 3) && (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.entry i).isNone

structure Pick where
  page : Block
  address : Nat
  row : K10.Classification.SixteenRingCore.TenJoint.Row
  actual : atRow page address = some row

def fetch (t : Int) : Option Pick :=
  let code := t.toNat
  let b := code % matrixBlockCount
  if 0 ≤ t then
    if ok : b < matrixBlockCount then
      let page : Block := ⟨b,ok⟩
      let j := code/matrixBlockCount
      match eq : atRow page j with
      | some row => some ⟨page,j,row,eq⟩
      | none => none
    else none
  else none

def rangeCheck (slots : Array Int) (lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    if h : lo+d < 9312 then
      let i : Id := ⟨lo+d,h⟩
      if live i then
        match fetch (slots.getD d (-1)) with
        | some pick => identifies i pick.row
        | none => false
      else true
    else false

def Located (i : Id) : Prop := ∃ (page : Block) (j : Nat) (row : K10.Classification.SixteenRingCore.TenJoint.Row),
  atRow page j = some row ∧ identifies i row = true ∧
    ∀ (z : K10.Classification.SixteenRingCore.TenJoint.Node → Point) (r : ℝ), 0 ≤ r → r ≤ (Root.cap:ℝ) → ¬ K10.Classification.SixteenRingCore.TenJoint.Placement row z r

theorem locate_range {slots : Array Int} {lo len : Nat} (ok : rangeCheck slots lo len = true)
    (i : Id) (h : live i = true) (lower : lo ≤ i.val) (upper : i.val < lo+len) : Located i := by
  have d : i.val-lo ∈ List.range len := List.mem_range.mpr (by omega)
  have one := List.all_eq_true.mp ok _ d
  have addr : lo+(i.val-lo) = i.val := by omega
  cases hf : fetch (slots[i.val-lo]?.getD (-1)) with
  | none => simp [addr,i.isLt,h,hf] at one
  | some x =>
    have match_ok : identifies i x.row = true := by simpa [addr,i.isLt,h,hf] using one
    exact ⟨x.page,x.address,x.row,x.actual,match_ok,fun _ _ hr cap geom =>
      K10.Classification.SixteenRingCore.TenJoint.exclude x.row hr cap geom (atRow_checked x.page x.address x.row x.actual)⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint
