module

public import DiskCovering.N17.Lower.Classification.WeakBareCertificate
meta import DiskCovering.N17.Lower.Classification.WeakBareCertificate
public import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

/-!
# Lossless representation of the complete weak bare table

The original path references share a finite pool.  Parameters are read in
the exact order of `BareRoles.weakDomain`, including all zero fans and the
four labelled B11 core templates.  Only redundant fields of the negative
rows are reconstructed: zero target, unit atom weights, path endpoints,
and the four/six-rod tag determined by the actual path length.

Unknown tags, negative natural numbers, bad pool indices, malformed paths,
truncation and trailing data are rejected.  Successful decoding is a format
statement only.  `WeakBareCertificate.check` still validates every original
parameter, every actual rod path and the complete rational contradiction.
-/

namespace DiskCovering.N17.Lower.Classification.WeakBareCertificate.Packed
open Geometry.Basic (length)

open Exact.Certificate.CompactData Residual.Roles

def readPath : Reader (List Nat) := fun c => do
  let (path, c) ← readList readNat c
  if 2 ≤ path.length ∧ path.length ≤ 7 then return (path, c) else none

def readAtom (paths : Array (List Nat)) : Reader Atom := fun c => do
  let (tag, c) ← readNat c
  let (index, c) ← readNat c
  match tag with
  | 0 => return (.gapUpper index, c)
  | 1 => return (.gapLower index, c)
  | 2 =>
    let path ← paths[index]?
    let source ← path.head?
    let target ← path.getLast?
    return (.rodArc ⟨source, target, decide (path.length - 1 ≤ 4), path⟩, c)
  | _ => none

def readRoute (paths : Array (List Nat)) (p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter) : Reader Route :=
    fun c => do
  let (tag, c) ← readNat c
  match tag with
  | 0 =>
    let (atoms, c) ← readArray (readAtom paths) c
    let (whole, c) ← readInt c
    let (rhsNumerator, c) ← readInt c
    return (.negative ⟨atoms,
      ⟨Array.replicate p.b 0, (rhsNumerator : ℚ) / 100000,
        Array.replicate atoms.size 1, (whole : ℚ)⟩⟩, c)
  | 1 => return (.role, c)
  | 2 =>
    let (seed, c) ← readNat c
    let (shift, c) ← readNat c
    let (reflected, c) ← readNat c
    if reflected = 0 ∨ reflected = 1 then
      return (.scalar seed shift (reflected == 1), c)
    else none
  | _ => none

def readRows : Reader (List Row) := fun c => do
  let (paths, c) ← readArray readPath c
  let (count, c) ← readNat c
  if count ≠ DiskCovering.N17.Lower.Classification.BareRoles.weakDomain.length then none else do
    let (rev, c) ← DiskCovering.N17.Lower.Classification.BareRoles.weakDomain.foldlM
      (fun (state : List Row × Cursor) p => do
        let (route, c) ← readRoute paths p state.2
        return (⟨p, route⟩ :: state.1, c)) ([], c)
    return (rev.reverse, c)

def decode (payload : Payload) : Option (List Row) :=
  Exact.Certificate.CompactData.parse payload readRows

/-- A failed parse has no rows and cannot pass the complete-domain gate. -/
theorem empty_rejected : check [] = false := by native_decide

theorem unknown_atom_rejected :
    readAtom #[] ⟨#[3, 0], 0⟩ = none := by rfl

theorem missing_path_rejected :
    readAtom #[] ⟨#[2, 0], 0⟩ = none := by rfl

theorem negative_index_rejected :
    readAtom #[] ⟨#[0, -1], 0⟩ = none := by rfl

theorem empty_path_rejected : readPath ⟨#[0], 0⟩ = none := by rfl

theorem long_path_rejected :
    readPath ⟨#[8, 0, 1, 2, 3, 4, 5, 6, 7], 0⟩ = none := by rfl

theorem unknown_route_rejected :
    readRoute #[] ⟨11, 0, [0, 0, 0, 0, 0, 11]⟩ ⟨#[3], 0⟩ = none := by
  rfl

theorem invalid_reflection_rejected :
    readRoute #[] ⟨11, 0, [0, 0, 0, 0, 0, 11]⟩ ⟨#[2, 0, 0, 2], 0⟩ = none := by
  rfl

end DiskCovering.N17.Lower.Classification.WeakBareCertificate.Packed
