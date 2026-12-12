module

public import Lean.Data.Json
public import Lean.Elab.Tactic.Decide

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book
open Lean

inductive Kind where
  | quadratic | cubic | quartic | area | tight | patch
  deriving BEq, DecidableEq, Repr

def kind (x : Json) : Option Kind :=
  match x.getNat?.toOption, x.getStr?.toOption with
  | some 2, _ => some .quadratic
  | some 3, _ => some .cubic
  | some 4, _ => some .quartic
  | _, some "A" => some .area
  | _, some "X" => some .tight
  | _, some "P" => some .patch
  | _, _ => none

structure Source where
  ears : Nat
  index : Array Nat
  templates : Array Json

def read (ears : Nat) (raw : String) : Option Source := do
  let obj ← (Json.parse raw).toOption
  let schema ← (obj.getObjVal? "schema" >>= Json.getStr?).toOption
  guard (schema=="n29.b17.original_ear_annulus.v1")
  let e ← (obj.getObjVal? "ears" >>= Json.getNat?).toOption
  guard (e==ears)
  let index ← (obj.getObjVal? "index" >>= Json.getArr?).toOption
  let templates ← (obj.getObjVal? "templates" >>= Json.getArr?).toOption
  let keys ← index.mapM (fun x => x.getNat?.toOption)
  guard (keys.all (fun n => decide (n < templates.size)))
  return ⟨e,keys,templates⟩

def lookup (b : Source) (address : Nat) : Option (Kind × Array Json) := do
  let key ← b.index[address]?
  let template ← b.templates[key]?
  let pair ← template.getArr?.toOption
  guard (pair.size==2)
  let k ← pair[0]?.bind kind
  let v ← pair[1]?.bind (fun x => x.getArr?.toOption)
  return (k,v)

def integerRow (b : Source) (address : Nat) : Option (Kind × Array Int) := do
  let (k,v) ← lookup b address
  let numbers ← v.mapM (fun t => t.getInt?.toOption)
  return (k,numbers)

structure Patch where
  kind : String
  marks : Array Nat
  prices : Array Int

def piece (j : Json) : Option Patch := do
  let f ← j.getArr?.toOption
  guard (f.size==3)
  let k ← f[0]?.bind (fun x => x.getStr?.toOption)
  let a ← f[1]?.bind (fun x => x.getArr?.toOption)
  let b ← f[2]?.bind (fun x => x.getArr?.toOption)
  let marks ← a.mapM (fun x => x.getNat?.toOption)
  let prices ← b.mapM (fun x => x.getInt?.toOption)
  return ⟨k,marks,prices⟩

def patches (b : Source) (address : Nat) : Option (Array Patch) := do
  let (k,entries) ← lookup b address
  guard (k == .patch)
  entries.mapM piece

def shape (b : Source) (address : Nat) : Bool := Id.run do
  let some (k,v) := lookup b address | return false
  match k with
  | .quadratic | .cubic | .quartic => return v.size==112 && v.all (fun x => x.getNat?.toOption.any (fun n => decide (0<n)))
  | .area | .tight => return v.size==271 && v.all (fun x => x.getInt?.toOption.isSome)
  | .patch => return (patches b address).any (fun a => a.size==84)

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book
