module

public import DiskCovering.N27.Lower.B15.Classification.B15TenLeftMaskSound
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-! Shared completion rows for the labeled decagon, independent of words or physical prices. -/
namespace DiskCovering.N27.Classification.B15TenSharedCore
open Exact.TwoDeepGraph

structure CoreRow where
  key : Nat
  count : Nat
  packed : Nat
  edgeWords : List Nat
  deriving DecidableEq, Repr

def indexOf (a b : Fin 10) : Fin 100 := ⟨10*a.val+b.val, by omega⟩
def coords (z : Fin 100) : Fin 10 × Fin 10 :=
  (⟨z.val/10,by omega⟩, ⟨z.val%10,by omega⟩)
def shellKey (s : Fin 10 → Fin 10 → Bool) : Nat :=
  maskValue (fun z : Fin 100 => s (coords z).1 (coords z).2)
def CoreRow.shell (r : CoreRow) (a b : Fin 10) : Bool := r.key.testBit (indexOf a b).val

def CoreRow.item (r : CoreRow) (i : Fin r.count) : Fin 1024 × Fin 1024 × Bool :=
  let v := r.packed >>> (21*i.val)
  (⟨v % 1024, Nat.mod_lt _ (by decide)⟩,
   ⟨(v >>> 10) % 1024, Nat.mod_lt _ (by decide)⟩, v.testBit 20)

def CoreRow.graph (r : CoreRow) (i : Fin r.count) : Data 10 :=
  let z := r.item i
  ⟨r.shell, mask z.1, mask z.2.1, z.2.2⟩

def shapeMask (shell : Fin 10 → Fin 10 → Bool) : Nat :=
  B15TenLeftMasks.edgeIntersection shell &&&
    B15TenLeftMasks.intersect (B15TenLeftMasks.shellPairs.map (fun p =>
      if shell p.1 p.2 then (B15TenLeftMasks.rows p.1 p.2).2.2 else B15TenLeftMasks.All))

def CoreRow.has (r : CoreRow) (x y : Fin 1024) (joined : Bool) : Bool :=
  (List.finRange r.count).any (fun i => decide (r.item i = (x,y,joined)))

@[noinline] def CoreRow.centralCheck (r : CoreRow) : Bool :=
  let shell := FiniteTable.materialize r.shell
  let possible := shapeMask shell.get
  (List.finRange 1024).all fun x =>
    if possible.testBit x.val then
      let left := Vector.ofFn (mask x)
      let right := Vector.ofFn (recoverRight shell.get left.get)
      let y := encodeMask (by decide : 10 ≤ 12) right.get
      if possible.testBit y.val then
        decide (∀ joined : Bool,
          let d : Data 10 := ⟨shell.get,left.get,right.get,joined⟩
          IncidenceValid d → 4 ≤ leftDegree d → 4 ≤ rightDegree d → r.has x y joined = true)
      else true
    else true

def CoreRow.full (r : CoreRow) : Nat := 2^r.count - 1

def CoreRow.edge (r : CoreRow) (a b : Fin 12) : Nat :=
  (r.edgeWords.getD a.val 0 >>> (b.val*r.count)) % (2^r.count)

def CoreRow.maskCheck (r : CoreRow) : Bool :=
  (List.finRange r.count).all fun i => decide (
    r.full.testBit i.val = true ∧
    ∀ a b, (r.edge a b).testBit i.val = (r.graph i).adj a b)

def CoreRow.check (r : CoreRow) : Bool := r.centralCheck && r.maskCheck

end DiskCovering.N27.Classification.B15TenSharedCore
