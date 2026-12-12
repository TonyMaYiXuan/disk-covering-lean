module

public import DiskCovering.N25.Lower.B16.Wheel.Circuit
public import DiskCovering.N25.Lower.B16.Wheel.Decode

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit

open Exact.Certificate.CompactData

def chart (v : Array Nat) : DiskCovering.N25.Lower.B16.Wheel.Frame.Word := fun i => v.getD i.val 0

def header (v : Array Nat) : DiskCovering.N25.Lower.B16.Wheel.Energy.Header :=
  let w := chart v
  let faces := (List.finRange 8).flatMap fun i =>
    (if w i=1 then [DiskCovering.N25.Lower.B16.Wheel.Frame.unitFace w i] else [])++[DiskCovering.N25.Lower.B16.Wheel.Frame.outsideFace w i,DiskCovering.N25.Lower.B16.Wheel.Frame.hubFace i]
  ⟨v,#[],#[],faces.toArray⟩

structure Entry where
  digits : Array Nat
  proof : Proof

def Entry.check (r : Entry) : Bool :=
  DiskCovering.N25.Lower.B16.Wheel.Frame.sparse (header r.digits) && r.proof.check (header r.digits)

private def readVertex (n : Nat) : Reader (Fin n) := fun c => do
  let (a,c) ← readNat c
  if h : a<n then return (⟨a,h⟩,c) else none

private def readBit : Reader Bool := fun c => do
  let (a,c) ← readNat c
  if a≤1 then return (a==1,c) else none

private def readCut : Reader Cut := fun c => do
  let (a,c) ← readVertex 16 c
  let (b,c) ← readVertex 16 c
  let (reverse,c) ← readBit c
  let (l,c) ← readBit c
  let (r,c) ← readBit c
  let (path,c) ← readList (readVertex 25) c
  let (guard,c) ← readList readNat c
  return (⟨a,b,reverse,l,r,path,guard⟩,c)

@[no_expose] def readProof : Reader Proof := fun c => do
  let (cuts,c) ← readList readCut c
  let (cycle,c) ← readList readNat c
  return (⟨cuts,cycle⟩,c)

abbrev Code := Exact.Certificate.CompactData.Payload × Exact.Certificate.CompactData.Payload

def light (c : Code) : Option (List (Array Nat)) := Exact.Certificate.PackedData.parse c.1 (readList (readArray readNat))

def parse (c : Code) : Option (List Entry) := do
  let heads ← light c
  let bodies ← Exact.Certificate.PackedData.parse c.2 (readList readProof)
  let rows := heads.zipWith Entry.mk bodies
  if rows.map Entry.digits=heads then return rows else none

theorem compatible (c : Code) (valid : (parse c).isSome=true) :
    ((parse c).getD []).map Entry.digits=(light c).getD [] := by
  cases hc : light c with
  | none => simp [parse,hc] at valid
  | some heads =>
    cases hb : Exact.Certificate.PackedData.parse c.2 (readList readProof) with
    | none => simp [parse,hc,hb] at valid
    | some bodies =>
      by_cases eqn : (heads.zipWith Entry.mk bodies).map Entry.digits=heads
      · dsimp only [parse, Option.bind]
        rw [hc, hb]
        change List.map Entry.digits
          ((if (heads.zipWith Entry.mk bodies).map Entry.digits = heads
            then some (heads.zipWith Entry.mk bodies) else none).getD []) = (some heads).getD []
        rw [ite_eq_left eqn]
        exact eqn
      · change Option.isSome
          (Option.bind (light c) fun heads =>
            Option.bind (Exact.Certificate.PackedData.parse c.2 (readList readProof)) fun bodies =>
              if (heads.zipWith Entry.mk bodies).map Entry.digits = heads
              then some (heads.zipWith Entry.mk bodies) else none) = true at valid
        rw [hc, hb] at valid
        change Option.isSome
          (if (heads.zipWith Entry.mk bodies).map Entry.digits = heads
            then some (heads.zipWith Entry.mk bodies) else none) = true at valid
        rw [ite_eq_right eqn] at valid
        simp at valid

end DiskCovering.N25.Lower.B16.Wheel.Circuit
