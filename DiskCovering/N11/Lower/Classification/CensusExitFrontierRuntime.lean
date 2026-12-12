module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N11.Lower.Classification.Frontier.FiniteChecks
meta import DiskCovering.N11.Lower.Classification.Frontier.FiniteChecks

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.Frontier11
open Frontier.Frontier11 (MaskState advance bitIndices candidates chooseAux edgeFaceMasks faceEdgeMasks faceVertexMasks oneBit popCount searchFuel)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Runtime-only bodies for the fixed finite search.  The definitions below keep
the same logical functions and are connected by kernel `rfl`/inductive proofs;
the compiler therefore evaluates the existing checker without allocating a
filtered range at every search node. -/

def bitIndicesFastRev : Nat → Nat → List Nat
  | 0, _ => []
  | width + 1, m =>
      if m.testBit width then width :: bitIndicesFastRev width m
      else bitIndicesFastRev width m

def bitIndicesFast (m width : Nat) : List Nat :=
  (bitIndicesFastRev width m).reverse

theorem bitIndicesFastRev_eq (width m : Nat) :
    (bitIndicesFastRev width m).reverse =
      (List.range width).filter (Nat.testBit m) := by
  induction width with
  | zero => simp [bitIndicesFastRev]
  | succ width ih =>
      by_cases h : m.testBit width = true
      · simp [bitIndicesFastRev, h, ih, List.range_succ,
          List.filter_append]
      · simp [bitIndicesFastRev, h, ih, List.range_succ,
          List.filter_append]

theorem bitIndicesFast_eq (m width : Nat) :
    bitIndicesFast m width = bitIndices m width := by
  rw [bitIndicesFast, bitIndicesFastRev_eq]
  rfl

def indicesFrom : Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | e, n + 1, m =>
      if m.testBit e then e :: indicesFrom (e + 1) n m
      else indicesFrom (e + 1) n m

theorem indicesFrom_eq (e n m : Nat) :
    indicesFrom e n m = (List.range' e n 1).filter (Nat.testBit m) := by
  induction n generalizing e with
  | zero => simp [indicesFrom]
  | succ n ih =>
      by_cases h : m.testBit e = true
      · simp [indicesFrom, List.range'_succ, ih, h]
      · simp [indicesFrom, List.range'_succ, ih, h]

theorem rangeFrom_shift_eq (e n : Nat) :
    List.range' e n 1 = (List.range n).map (fun i => e + i) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
      simp [List.range'_succ, List.range_succ_eq_map, ih, Nat.add_comm, Function.comp_def]
      omega

theorem indicesFrom_zero_eq (m width : Nat) :
    indicesFrom 0 width m = bitIndices m width := by
  rw [indicesFrom_eq, rangeFrom_shift_eq]
  simp [bitIndices]

def popCountFast : Nat → Nat → Nat
  | _, 0 => 0
  | m, width + 1 =>
      (if m.testBit width then 1 else 0) + popCountFast m width

theorem popCountFast_eq (m width : Nat) :
    popCountFast m width = popCount m width := by
  induction width with
  | zero => simp [popCountFast, popCount, bitIndices]
  | succ width ih =>
      by_cases h : m.testBit width = true
      · simp [popCountFast, popCount, bitIndices, List.range_succ,
          List.filter_append, ih, h, Nat.add_comm]
      · simp [popCountFast, popCount, bitIndices, List.range_succ,
          List.filter_append, ih, h]

def bitIndicesRuntime : Nat → Nat → List Nat := bitIndicesFast

@[csimp] theorem bitIndices_eq_runtime :
    bitIndices = bitIndicesRuntime := by
  funext m width
  exact (bitIndicesFast_eq m width).symm

def popCountRuntime : Nat → Nat → Nat := popCountFast

@[csimp] theorem popCount_eq_runtime :
    popCount = popCountRuntime := by
  funext m width
  exact (popCountFast_eq m width).symm

def chooseAuxFast : Nat → List Nat → Option Nat → Nat
  | _, [], none => 0
  | _, [], some best => best
  | available, e :: es, best =>
      let current := Nat.land available ((edgeFaceMasks[e]?).getD 0)
      let chosen := match best with
        | none => current
        | some old =>
            if popCountFast current 165 < popCountFast old 165 then current else old
      if popCountFast chosen 165 ≤ 1 then chosen
      else chooseAuxFast available es (some chosen)

def chooseAuxScanFrom : Nat → Nat → Nat → Nat → Option Nat → Nat
  | _, 0, _, _, none => 0
  | _, 0, _, _, some best => best
  | e, n + 1, available, frontier, best =>
      if frontier.testBit e then
        let current := Nat.land available ((edgeFaceMasks[e]?).getD 0)
        let chosen := match best with
          | none => current
          | some old =>
              if popCountFast current 165 < popCountFast old 165 then current else old
        if popCountFast chosen 165 ≤ 1 then chosen
        else chooseAuxScanFrom (e + 1) n available frontier (some chosen)
      else chooseAuxScanFrom (e + 1) n available frontier best

theorem chooseAuxScanFrom_eq (e n available frontier : Nat) (best : Option Nat) :
    chooseAuxScanFrom e n available frontier best =
      chooseAuxFast available (indicesFrom e n frontier) best := by
  induction n generalizing e best with
  | zero => cases best <;> rfl
  | succ n ih =>
      by_cases h : frontier.testBit e = true
      · simp [chooseAuxScanFrom, chooseAuxFast, indicesFrom, h, ih]
      · simp [chooseAuxScanFrom, indicesFrom, h, ih]

theorem chooseAuxFast_eq (available : Nat) (es : List Nat) (best : Option Nat) :
    chooseAuxFast available es best = chooseAux available es best := by
  induction es generalizing best with
  | nil => cases best <;> rfl
  | cons e es ih =>
      cases best with
      | none =>
          simp [chooseAuxFast, chooseAux, popCountFast_eq, ih]
      | some old =>
          by_cases hcmp :
              popCountFast (available &&& (edgeFaceMasks[e]?).getD 0) 165 <
                popCountFast old 165
          · by_cases hle :
                popCountFast (available &&& (edgeFaceMasks[e]?).getD 0) 165 ≤ 1
            · have hcmp' :
                  popCount (available &&& (edgeFaceMasks[e]?).getD 0) 165 <
                    popCount old 165 := by
                simpa [popCountFast_eq] using hcmp
              have hle' :
                  popCount (available &&& (edgeFaceMasks[e]?).getD 0) 165 ≤ 1 := by
                simpa [popCountFast_eq] using hle
              simp [chooseAuxFast, chooseAux, hcmp', hle',
                popCountFast_eq]
            · have hcmp' :
                  popCount (available &&& (edgeFaceMasks[e]?).getD 0) 165 <
                    popCount old 165 := by
                simpa [popCountFast_eq] using hcmp
              have hle' :
                  ¬ popCount (available &&& (edgeFaceMasks[e]?).getD 0) 165 ≤ 1 := by
                intro h
                apply hle
                simpa [popCountFast_eq] using h
              simp [chooseAuxFast, chooseAux, hcmp', hle',
                popCountFast_eq, ih]
          · by_cases hle : popCountFast old 165 ≤ 1
            · have hcmp' : ¬
                  popCount (available &&& (edgeFaceMasks[e]?).getD 0) 165 <
                    popCount old 165 := by
                intro h
                apply hcmp
                simpa [popCountFast_eq] using h
              have hle' : popCount old 165 ≤ 1 := by
                simpa [popCountFast_eq] using hle
              simp [chooseAuxFast, chooseAux, hcmp', hle',
                popCountFast_eq]
            · have hcmp' : ¬
                  popCount (available &&& (edgeFaceMasks[e]?).getD 0) 165 <
                    popCount old 165 := by
                intro h
                apply hcmp
                simpa [popCountFast_eq] using h
              have hle' : ¬ popCount old 165 ≤ 1 := by
                intro h
                apply hle
                simpa [popCountFast_eq] using h
              simp [chooseAuxFast, chooseAux, hcmp', hle',
                popCountFast_eq, ih]

def candidatesFast (s : MaskState) : Nat :=
  chooseAuxFast s.available (bitIndicesFast s.frontier 55) none

theorem candidatesFast_eq (s : MaskState) :
    candidatesFast s = candidates s := by
  unfold candidatesFast candidates
  calc
    chooseAuxFast s.available (bitIndicesFast s.frontier 55) none =
        chooseAuxFast s.available (bitIndices s.frontier 55) none :=
      congrArg (fun xs => chooseAuxFast s.available xs none)
        (bitIndicesFast_eq s.frontier 55)
    _ = chooseAux s.available (bitIndices s.frontier 55) none :=
      chooseAuxFast_eq _ _ _

def candidatesScan (s : MaskState) : Nat :=
  chooseAuxScanFrom 0 55 s.available s.frontier none

theorem candidatesScan_eq (s : MaskState) :
    candidatesScan s = candidatesFast s := by
  unfold candidatesScan candidatesFast
  rw [chooseAuxScanFrom_eq, indicesFrom_zero_eq]
  exact congrArg (fun xs => chooseAuxFast s.available xs none)
    (bitIndicesFast_eq s.frontier 55).symm

def advanceFast (s : MaskState) (f : Nat) : MaskState :=
  let fe := (faceEdgeMasks[f]?).getD 0
  let closed := Nat.land s.frontier fe
  let forbidden := (bitIndicesFast closed 55).foldl (fun m e =>
    Nat.lor m ((edgeFaceMasks[e]?).getD 0)) 0
  ⟨Nat.xor s.frontier fe,
    Nat.land s.available (Nat.xor (2^165-1) forbidden),
    Nat.lor s.vertices ((faceVertexMasks[f]?).getD 0),
    Nat.lor s.selected (oneBit f)⟩

theorem advanceFast_eq (s : MaskState) (f : Nat) :
    advanceFast s f = advance s f := by
  simp [advanceFast, advance, bitIndicesFast_eq]

def searchFuelFast (accept : Nat → Bool) : Nat → MaskState → Bool
  | 0, s => if s.frontier == 0 && s.vertices == 2^11-1
      then accept s.selected else true
  | fuel+1, s =>
      if popCountFast s.frontier 55 > 3*(fuel+1) ||
          11-popCountFast s.vertices 11 > 3*(fuel+1) then true
      else if s.frontier == 0 then
        if s.vertices == 2^11-1 then accept s.selected else true
      else (bitIndicesFast (candidatesScan s) 165).all fun f =>
        searchFuelFast accept fuel (advanceFast s f)

theorem searchFuelFast_eq (accept : Nat → Bool) (fuel : Nat) (s : MaskState) :
    searchFuelFast accept fuel s = searchFuel accept fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
      by_cases hcut :
          popCountFast s.frontier 55 > 3 * (fuel + 1) ∨
            11 - popCountFast s.vertices 11 > 3 * (fuel + 1)
      · have hcut' :
            popCount s.frontier 55 > 3 * (fuel + 1) ∨
              11 - popCount s.vertices 11 > 3 * (fuel + 1) := by
          simpa [popCountFast_eq] using hcut
        simp [searchFuelFast, searchFuel, hcut', popCountFast_eq]
      · by_cases hfrontier : s.frontier = 0
        · by_cases hvertices : s.vertices = 2 ^ 11 - 1
          · have hcut' :
                ¬ (popCount s.frontier 55 > 3 * (fuel + 1) ∨
                  11 - popCount s.vertices 11 > 3 * (fuel + 1)) := by
              simpa [popCountFast_eq] using hcut
            simp [searchFuelFast, searchFuel, hfrontier, hvertices,
              popCountFast_eq]
          · have hcut' :
                ¬ (popCount s.frontier 55 > 3 * (fuel + 1) ∨
                  11 - popCount s.vertices 11 > 3 * (fuel + 1)) := by
              simpa [popCountFast_eq] using hcut
            simp [searchFuelFast, searchFuel, hfrontier, popCountFast_eq]
        · simp [searchFuelFast, searchFuel, hfrontier,
            popCountFast_eq, candidatesScan_eq, candidatesFast_eq,
            bitIndicesFast_eq,
            advanceFast_eq, ih]

end DiskCovering.N11.Lower.Classification.Frontier11
