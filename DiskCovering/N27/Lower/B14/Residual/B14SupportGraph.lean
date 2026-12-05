module

public import DiskCovering.N27.Lower.B14.Residual.B14SupportCensus
public import DiskCovering.N27.Lower.Residual.FullTransport

@[expose] public section

/-!
The nine-shell graph and its uniform relabeling. The maps act on the same
center, anchor and face labels for every rod. Reversing shell edges shifts
the shell-vertex map by one; reversing owner edges likewise shifts anchors.
-/
namespace DiskCovering.N27.Residual.B14SupportGraph
open B14SupportCensus

def ownerLabel (i : Fin 14) : Fin 23 := i.castAdd 9
def shellLabel (j : Fin 9) : Fin 23 := Fin.natAdd 14 j

def corner (u : Support) (j : Fin 9) : Fin 3 → Fin 23 :=
  ![shellLabel (shellNext j), shellLabel j, ownerLabel (u j)]

def geometry (u : Support) : Geometry where
  B := 14
  N := 23
  faces := (List.finRange 9).map fun j =>
    [(corner u j 0).val, (corner u j 1).val, (corner u j 2).val]

theorem rods_length (u : Support) : (geometry u).rods.length = 55 := by rfl

def rod (u : Support) (e : Fin 55) : (geometry u).Rod :=
  ⟨e.val, by rw [rods_length]; exact e.isLt⟩

def faceRod (j : Fin 9) (k : Fin 3) : Fin 55 := ⟨3*j.val+k.val, by omega⟩
def anchorRod (i : Fin 14) (k : Fin 2) : Fin 55 := ⟨27+2*i.val+k.val, by omega⟩

theorem faceRod_get (u : Support) (j : Fin 9) (k : Fin 3) :
    (geometry u).rods.get (rod u (faceRod j k)) = (.face j.val, (corner u j k).val) := by
  fin_cases j <;> fin_cases k <;> rfl

theorem anchorRod_zero_get (u : Support) (i : Fin 14) :
    (geometry u).rods.get (rod u (anchorRod i 0)) = (.anchor i.val, (ownerLabel i).val) := by
  fin_cases i <;> rfl

theorem anchorRod_one_get (u : Support) (i : Fin 14) :
    (geometry u).rods.get (rod u (anchorRod i 1)) = (.anchor i.val, (ownerLabel (i+1)).val) := by
  fin_cases i <;> rfl

theorem rod_exhaustive : ∀ e : Fin 55,
    (∃ j k, e = faceRod j k) ∨ (∃ i k, e = anchorRod i k) := by
  decide +kernel

def targetSupport (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) : Support :=
  fun j => base + normalized source shift reverseShell reverseOwner j

def targetEdge (shift : Fin 9) (reverse : Bool) (k : Fin 9) : Fin 9 :=
  if reverse then shift - k else k - shift

def targetShell (shift : Fin 9) (reverse : Bool) (k : Fin 9) : Fin 9 :=
  if reverse then targetEdge shift reverse k + 1 else targetEdge shift reverse k

def targetOwner (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverse : Bool) (i : Fin 14) : Fin 14 :=
  let v := i - representatives source shift
  base + if reverse then -v else v

def targetAnchor (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverse : Bool) (i : Fin 14) : Fin 14 :=
  targetOwner source base shift reverse (if reverse then i + 1 else i)

def swapFace (reverse : Bool) (k : Fin 3) : Fin 3 :=
  if reverse then (![1, 0, 2] : Fin 3 → Fin 3) k else k

def swapAnchor (reverse : Bool) (k : Fin 2) : Fin 2 :=
  if reverse then (![1, 0] : Fin 2 → Fin 2) k else k

def targetRod (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) (e : Fin 55) : Fin 55 :=
  if h : e.val < 27 then
    let j : Fin 9 := ⟨e.val / 3, by omega⟩
    let k : Fin 3 := ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩
    faceRod (targetEdge shift reverseShell j) (swapFace reverseShell k)
  else
    let i : Fin 14 := ⟨(e.val - 27) / 2, by have he := e.isLt; omega⟩
    let k : Fin 2 := ⟨(e.val - 27) % 2, Nat.mod_lt _ (by decide)⟩
    anchorRod (targetAnchor source base shift reverseOwner i) (swapAnchor reverseOwner k)

def transport (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) :
    FullTransport (geometry (representatives source))
      (geometry (targetSupport source base shift reverseShell reverseOwner)) where
  center := fun n =>
    if n < 14 then
      (targetOwner source base shift reverseOwner ⟨n % 14, Nat.mod_lt _ (by decide)⟩).val
    else
      14 + (targetShell shift reverseShell ⟨(n - 14) % 9, Nat.mod_lt _ (by decide)⟩).val
  anchor := fun n =>
    (targetAnchor source base shift reverseOwner ⟨n % 14, Nat.mod_lt _ (by decide)⟩).val
  face := fun n => (targetEdge shift reverseShell ⟨n % 9, Nat.mod_lt _ (by decide)⟩).val
  rod := fun e =>
    rod (targetSupport source base shift reverseShell reverseOwner)
      (targetRod source base shift reverseShell reverseOwner
        ⟨e.val, by simpa only [rods_length] using e.isLt⟩)

end DiskCovering.N27.Residual.B14SupportGraph
