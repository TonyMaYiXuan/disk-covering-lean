module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch
public import DiskCovering.N30.Lower.B17.FullStars.FullStarFast

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFastBase
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas
open DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
open Rings.RingMesh

def localDegreesAt (pos : List (Fin 11) × List (Fin 11 × Bool)) (inner : Array Nat)
    (edges : List (Fin 13 × Fin 13)) (m : Fin 664) (w : Code 11) : Bool :=
  !(pos.1.any fun i => decide (advance w i = 0)) &&
    !(pos.2.any fun (s, b) => decide (6 ≤ Model.ZeroCutWords.total (advance w) s b)) &&
    if w.ear.isNone then
      admissibleFast inner edges (Array.ofFn (fun j : Fin 11 => advance w j + 1))
    else decide (admissible m w)

theorem localDegreesAt_eq (m : Fin 664) (w : Code 11) :
    localDegreesAt (positions m) (innerArr m) (adjEdges m) m w = localDegrees m w := by
  rw [localDegrees_eq_fast]
  unfold localDegreesAt localDegreesFast emptyCorner long
  rw [position_at]
  have hi : innerTable.getD m.val #[] = innerArr m := by
    unfold innerTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  have he : edgesTable.getD m.val [] = adjEdges m := by
    unfold edgesTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  rw [hi, he]

def pathsRots (m : Fin 664) : List (Motion 11) :=
  let fs := DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod.cellsOf m
  let el := eleven m
  (rotations 11).filter fun s => [false, true].any fun flip =>
    fs.all fun t => decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod.pulled s flip t ∈ el)

def pathsAt (m : Fin 664) (c : List Leaves.K9.LeafNineTariff.Triangle)
    (rots : List (Motion 11)) (w : Code 11) : Bool :=
  rots.any (ZeroElevenPaths.useCore m c w)

theorem pathsAt_eq (m : Fin 664) (w : Code 11) :
    pathsAt m (core m) (pathsRots m) w = ZeroElevenPaths.attempted m w := by
  rw [ZeroElevenPaths.attempted_eq_fast]
  unfold pathsAt pathsRots ZeroElevenPaths.attemptedFast
  have hc : ZeroElevenPaths.coreTable.getD m.val [] = core m := by
    unfold ZeroElevenPaths.coreTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  have hs : ZeroElevenPaths.symsTable.getD m.val [] = ZeroElevenPaths.symsOf m := by
    unfold ZeroElevenPaths.symsTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  rw [hc, hs]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, ZeroElevenPaths.symsOf,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s, ⟨hs', b, hb, hsym⟩, hhit⟩
    exact ⟨(s, b), ⟨⟨s, hs', by rcases hb with rfl | rfl <;> simp⟩, hsym⟩, hhit⟩
  · rintro ⟨⟨s, b⟩, ⟨⟨s', hs', hsb⟩, hsym⟩, hhit⟩
    rcases hsb with h | h <;> cases h
    · exact ⟨s, ⟨hs', false, by simp, hsym⟩, hhit⟩
    · exact ⟨s, ⟨hs', true, by simp, hsym⟩, hhit⟩

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFastBase
