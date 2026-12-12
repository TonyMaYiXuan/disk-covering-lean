module

public import DiskCovering.N11.Lower.Classification.CensusExitBitRuntime
meta import DiskCovering.N11.Lower.Classification.CensusExitBitRuntime

@[expose] public section

/-! Each edge belongs to only nine of the 165 possible faces. Count its
available faces by testing that fixed incidence list, and carry the best count
through the heuristic. This avoids recounting a 165-bit best mask at every edge.
All incidence lists are derived from the existing masks, never a second table.
-/
namespace DiskCovering.N11.Lower.Classification.Frontier11
open Frontier.Frontier11 (MaskState bitIndices edgeFaceMasks popCount)
open Geometry.Basic (length)

set_option maxHeartbeats 0

theorem popCountFast_land (m mask width : Nat) :
    popCountFast (m &&& mask) width =
      ((bitIndices mask width).filter (Nat.testBit m)).length := by
  have hbits : (m &&& mask).testBit =
      fun i => m.testBit i && mask.testBit i := by
    funext i
    exact Nat.testBit_and m mask i
  simp [popCountFast_eq, popCount, bitIndices, List.filter_filter, hbits]

def edgeFaceIndices : Array (List Nat) :=
  edgeFaceMasks.map fun mask => bitIndices mask 165

theorem edgeFaceIndices_get (e : Nat) :
    (edgeFaceIndices[e]?).getD [] =
      bitIndices ((edgeFaceMasks[e]?).getD 0) 165 := by
  cases h : edgeFaceMasks[e]? <;>
    simp [edgeFaceIndices, Array.getElem?_map, h, bitIndices]

def edgeFaceCount (available e : Nat) : Nat :=
  ((edgeFaceIndices[e]?).getD []).countP (Nat.testBit available)

theorem edgeFaceCount_eq (available e : Nat) :
    edgeFaceCount available e =
      popCountFast (available &&& (edgeFaceMasks[e]?).getD 0) 165 := by
  rw [edgeFaceCount, List.countP_eq_length_filter, edgeFaceIndices_get, popCountFast_land]

def chooseAuxSparse (available : Nat) : List Nat → Option (Nat × Nat) → Nat
  | [], none => 0
  | [], some best => best.1
  | e :: es, best =>
      let current := (available &&& (edgeFaceMasks[e]?).getD 0,
        edgeFaceCount available e)
      let chosen := match best with
        | none => current
        | some old => if current.2 < old.2 then current else old
      if chosen.2 ≤ 1 then chosen.1
      else chooseAuxSparse available es (some chosen)

theorem chooseAuxSparse_eq (available : Nat) (es : List Nat)
    (best : Option (Nat × Nat))
    (hbest : ∀ m c, best = some (m, c) → c = popCountFast m 165) :
    chooseAuxSparse available es best =
      chooseAuxFast available es (best.map Prod.fst) := by
  induction es generalizing best with
  | nil => cases best <;> rfl
  | cons e es ih =>
      cases best with
      | none =>
          simp only [chooseAuxSparse, chooseAuxFast, Option.map_none, edgeFaceCount_eq,
            Nat.land_eq]
          split_ifs with h
          · rfl
          · exact ih (some (available &&& (edgeFaceMasks[e]?).getD 0,
              popCountFast (available &&& (edgeFaceMasks[e]?).getD 0) 165))
              (by intro m c heq; cases heq; rfl)
      | some old =>
          rcases old with ⟨m, c⟩
          have hc := hbest m c rfl
          subst c
          simp only [chooseAuxSparse, chooseAuxFast, Option.map_some, edgeFaceCount_eq,
            Nat.land_eq]
          by_cases hcmp :
              popCountFast (available &&& (edgeFaceMasks[e]?).getD 0) 165 <
                popCountFast m 165
          · simp only [hcmp, ↓reduceIte]
            split_ifs with h
            · rfl
            · exact ih (some (available &&& (edgeFaceMasks[e]?).getD 0,
                popCountFast (available &&& (edgeFaceMasks[e]?).getD 0) 165))
                (by intro m c heq; cases heq; rfl)
          · simp only [hcmp, ↓reduceIte]
            split_ifs with h
            · rfl
            · exact ih (some (m, popCountFast m 165))
                (by intro m c heq; cases heq; rfl)

def candidatesSparse (s : MaskState) : Nat :=
  chooseAuxSparse s.available (bitIndicesBytes s.frontier 55) none

theorem candidatesSparse_eq (s : MaskState) :
    candidatesSparse s = candidatesScan s := by
  rw [candidatesSparse, chooseAuxSparse_eq _ _ _ (by simp), bitIndicesBytes_eq,
    candidatesScan_eq]
  rfl

def searchFuelSparse (accept : Nat → Bool) : Nat → MaskState → Bool
  | 0, s => if s.frontier == 0 && s.vertices == 2 ^ 11 - 1
      then accept s.selected else true
  | fuel + 1, s =>
      if popCountBytes s.frontier 55 > 3 * (fuel + 1) ||
          11 - popCountBytes s.vertices 11 > 3 * (fuel + 1) then true
      else if s.frontier == 0 then
        if s.vertices == 2 ^ 11 - 1 then accept s.selected else true
      else (bitIndicesBytes (candidatesSparse s) 165).all fun f =>
        searchFuelSparse accept fuel (advanceBytes s f)

theorem searchFuelSparse_eq (accept : Nat → Bool) (fuel : Nat) (s : MaskState) :
    searchFuelSparse accept fuel s = searchFuelBytes accept fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
      simp only [searchFuelSparse, searchFuelBytes, candidatesSparse_eq,
        candidatesBytes_eq, ih]

@[csimp] theorem searchFuelBytes_eq_sparse : searchFuelBytes = searchFuelSparse := by
  funext accept fuel s
  exact (searchFuelSparse_eq accept fuel s).symm

end DiskCovering.N11.Lower.Classification.Frontier11
