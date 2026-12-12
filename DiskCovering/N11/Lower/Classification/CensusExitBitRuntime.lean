module

public import DiskCovering.N11.Lower.Classification.CensusExitFrontierRuntime
meta import DiskCovering.N11.Lower.Classification.CensusExitFrontierRuntime

@[expose] public section

/-! The search visits millions of states. Counting or enumerating every bit of
each 165-bit mask in the IR interpreter dominates the actual gate. These small
byte tables are computed from the original definitions; the kernel proofs below
cover every natural mask and width, including truncation and bit order.
Only the compiled search is replaced. Its logical Bool and all leaves remain
the original checker, with no external code or new acceptance assumption. -/
namespace DiskCovering.N11.Lower.Classification.Frontier11
open Frontier.Frontier11 (MaskState bitIndices edgeFaceMasks faceEdgeMasks faceVertexMasks oneBit)

set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem popCountFast_add (m a b : Nat) :
    popCountFast m (a + b) =
      popCountFast m a + popCountFast (m >>> a) b := by
  induction b with
  | zero => simp [popCountFast]
  | succ b ih =>
      change (if m.testBit (a + b) then 1 else 0) + popCountFast m (a + b) =
        popCountFast m a +
          ((if (m >>> a).testBit b then 1 else 0) + popCountFast (m >>> a) b)
      rw [ih, Nat.testBit_shiftRight]
      omega

theorem popCountFast_mod (m w k : Nat) (hw : w ≤ k) :
    popCountFast (m % 2 ^ k) w = popCountFast m w := by
  induction w with
  | zero => rfl
  | succ w ih =>
      have h : w < k := by omega
      simp [popCountFast, Nat.testBit_mod_two_pow, h, ih (by omega)]

def byteCounts : Array Nat :=
  Array.ofFn fun i : Fin 256 => popCountFast i.val 8

def countByte (m : Nat) : Nat := byteCounts[m % 256]'(by
  simpa [byteCounts] using Nat.mod_lt m (by decide : 0 < 256))

theorem countByte_eq (m : Nat) : countByte m = popCountFast m 8 := by
  simp only [countByte, byteCounts, Array.getElem_ofFn]
  exact popCountFast_mod m 8 8 (by decide)

def countBytes : Nat → Nat → Nat
  | _, 0 => 0
  | m, n + 1 => countByte m + countBytes (m >>> 8) n

theorem countBytes_eq (m n : Nat) : countBytes m n = popCountFast m (8 * n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      rw [countBytes, countByte_eq, ih, Nat.mul_succ, Nat.add_comm (8 * n) 8,
        popCountFast_add]

def popCountBytes (m width : Nat) : Nat :=
  countBytes m (width / 8) + popCountFast (m >>> (8 * (width / 8))) (width % 8)

theorem popCountBytes_eq (m width : Nat) :
    popCountBytes m width = popCountFast m width := by
  rw [popCountBytes, countBytes_eq, ← popCountFast_add]
  congr 1
  omega

theorem bitIndices_add (m a b : Nat) :
    bitIndices m (a + b) =
      bitIndices m a ++ (bitIndices (m >>> a) b).map (a + ·) := by
  have hbits : (fun x => m.testBit (a + x)) = (m >>> a).testBit := by
    funext x
    simp only [Nat.testBit_shiftRight]
  simp only [bitIndices, List.range_add, List.filter_append, List.filter_map,
    Function.comp_def, hbits]

theorem bitIndices_mod (m w k : Nat) (hw : w ≤ k) :
    bitIndices (m % 2 ^ k) w = bitIndices m w := by
  unfold bitIndices
  apply List.filter_congr
  intro i hi
  have hi' : i < k := lt_of_lt_of_le (List.mem_range.mp hi) hw
  simp [Nat.testBit_mod_two_pow, hi']

def byteIndices : Array (List Nat) :=
  Array.ofFn fun i : Fin 256 => bitIndices i.val 8

def indicesByte (m : Nat) : List Nat := byteIndices[m % 256]'(by
  simpa [byteIndices] using Nat.mod_lt m (by decide : 0 < 256))

theorem indicesByte_eq (m : Nat) : indicesByte m = bitIndices m 8 := by
  simp only [indicesByte, byteIndices, Array.getElem_ofFn]
  exact bitIndices_mod m 8 8 (by decide)

def indicesBytes : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 => indicesByte m ++ (indicesBytes (m >>> 8) n).map (8 + ·)

theorem indicesBytes_eq (m n : Nat) : indicesBytes m n = bitIndices m (8 * n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      rw [indicesBytes, indicesByte_eq, ih, Nat.mul_succ, Nat.add_comm (8 * n) 8,
        bitIndices_add]

def bitIndicesBytes (m width : Nat) : List Nat :=
  indicesBytes m (width / 8) ++
    (bitIndicesFast (m >>> (8 * (width / 8))) (width % 8)).map (8 * (width / 8) + ·)

theorem bitIndicesBytes_eq (m width : Nat) :
    bitIndicesBytes m width = bitIndicesFast m width := by
  rw [bitIndicesBytes, indicesBytes_eq, bitIndicesFast_eq, bitIndicesFast_eq,
    ← bitIndices_add]
  congr 1
  omega

def chooseAuxBytes (available : Nat) : List Nat → Option Nat → Nat
  | [], none => 0
  | [], some best => best
  | e :: es, best =>
      let current := Nat.land available ((edgeFaceMasks[e]?).getD 0)
      let chosen := match best with
        | none => current
        | some old =>
            if popCountBytes current 165 < popCountBytes old 165 then current else old
      if popCountBytes chosen 165 ≤ 1 then chosen
      else chooseAuxBytes available es (some chosen)

theorem chooseAuxBytes_eq (available : Nat) (es : List Nat) (best : Option Nat) :
    chooseAuxBytes available es best = chooseAuxFast available es best := by
  induction es generalizing best with
  | nil => cases best <;> rfl
  | cons e es ih =>
      simp only [chooseAuxBytes, chooseAuxFast, popCountBytes_eq, ih]
      rfl

def candidatesBytes (s : MaskState) : Nat :=
  chooseAuxBytes s.available (bitIndicesBytes s.frontier 55) none

theorem candidatesBytes_eq (s : MaskState) : candidatesBytes s = candidatesScan s := by
  rw [candidatesBytes, bitIndicesBytes_eq, chooseAuxBytes_eq, candidatesScan_eq]
  rfl

def advanceBytes (s : MaskState) (f : Nat) : MaskState :=
  let fe := (faceEdgeMasks[f]?).getD 0
  let closed := Nat.land s.frontier fe
  let forbidden := (bitIndicesBytes closed 55).foldl (fun m e =>
    Nat.lor m ((edgeFaceMasks[e]?).getD 0)) 0
  ⟨Nat.xor s.frontier fe,
    Nat.land s.available (Nat.xor (2 ^ 165 - 1) forbidden),
    Nat.lor s.vertices ((faceVertexMasks[f]?).getD 0),
    Nat.lor s.selected (oneBit f)⟩

theorem advanceBytes_eq (s : MaskState) (f : Nat) :
    advanceBytes s f = advanceFast s f := by
  simp only [advanceBytes, advanceFast, bitIndicesBytes_eq]

def searchFuelBytes (accept : Nat → Bool) : Nat → MaskState → Bool
  | 0, s => if s.frontier == 0 && s.vertices == 2 ^ 11 - 1
      then accept s.selected else true
  | fuel + 1, s =>
      if popCountBytes s.frontier 55 > 3 * (fuel + 1) ||
          11 - popCountBytes s.vertices 11 > 3 * (fuel + 1) then true
      else if s.frontier == 0 then
        if s.vertices == 2 ^ 11 - 1 then accept s.selected else true
      else (bitIndicesBytes (candidatesBytes s) 165).all fun f =>
        searchFuelBytes accept fuel (advanceBytes s f)

theorem searchFuelBytes_eq (accept : Nat → Bool) (fuel : Nat) (s : MaskState) :
    searchFuelBytes accept fuel s = searchFuelFast accept fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
      simp only [searchFuelBytes, searchFuelFast, popCountBytes_eq,
        bitIndicesBytes_eq, candidatesBytes_eq, advanceBytes_eq, ih]

@[csimp] theorem searchFuelFast_eq_bytes : searchFuelFast = searchFuelBytes := by
  funext accept fuel s
  exact (searchFuelBytes_eq accept fuel s).symm

end DiskCovering.N11.Lower.Classification.Frontier11
