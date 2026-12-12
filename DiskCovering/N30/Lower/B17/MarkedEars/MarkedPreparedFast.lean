module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPrepared
public import DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenFront
public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRates
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPrepared
meta import DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenFront
meta import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRates

/-!
Fast kernel-verified verifier for single-ear marked boundary cases (`MarkedOneExit`).

This module defines `closedModelFast` and proves `closedModelFast_sound`: whenever
`closedModelFast m buckets11 = true`, we obtain
`MarkedFinite.closedAt m Eleven.MarkedElevenFront.remainder = true`.
-/

@[expose] public section

namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast

open DiskCovering.N30.Lower.B17.FullStars
open DiskCovering.N30.Lower.B17.Curvature
open DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.B17.Unmarked
open DiskCovering.N30.Lower.B17.Unmarked.Eleven
open DiskCovering.N30.Lower.B17.Whole.Eleven
open Caps.MarkedCapMarket

/-- Signed 64-bit integer bit-cast for fast canonical tuple hashing. -/
@[inline] def i64 (x : Int) : UInt64 :=
  if 0 ≤ x then x.natAbs.toUInt64 else (0 : UInt64) - x.natAbs.toUInt64

/-- Mix 7 integers (tile weight and 3 `(angle, side)` pairs) into a `UInt64` hash. -/
@[inline] def hash7 (w a0 b0 a1 b1 a2 b2 : Int) : UInt64 :=
  let h : UInt64 := i64 w * 0x9e3779b97f4a7c15
  let h := (h ^^^ i64 a0) * 0xbf58476d1ce4e5b9
  let h := (h ^^^ i64 b0) * 0x94d049bb133111eb
  let h := (h ^^^ i64 a1) * 0x9e3779b97f4a7c15
  let h := (h ^^^ i64 b1) * 0xbf58476d1ce4e5b9
  let h := (h ^^^ i64 a2) * 0x94d049bb133111eb
  h ^^^ i64 b2

/-- Lexicographically sort three `(Int, Int)` pairs. -/
@[inline] def sortPairs (a0 b0 a1 b1 a2 b2 : Int) : Int × Int × Int × Int × Int × Int :=
  let (a0, b0, a1, b1) :=
    if a0 < a1 || (a0 == a1 && b0 ≤ b1) then (a0, b0, a1, b1) else (a1, b1, a0, b0)
  let (a1, b1, a2, b2) :=
    if a1 < a2 || (a1 == a2 && b1 ≤ b2) then (a1, b1, a2, b2) else (a2, b2, a1, b1)
  let (a0, b0, a1, b1) :=
    if a0 < a1 || (a0 == a1 && b0 ≤ b1) then (a0, b0, a1, b1) else (a1, b1, a0, b0)
  (a0, b0, a1, b1, a2, b2)

/-- Canonical sorted entry backed by an index in `FullStarLookup.numbers`. -/
structure CanonEntry where
  w : Int
  a0 : Int
  b0 : Int
  a1 : Int
  b1 : Int
  a2 : Int
  b2 : Int
  fare : Int
  origIdx : Nat
  deriving BEq, Repr

/-- Convert a grid price entry and its canonical catalog index into a `CanonEntry`. -/
def mkCanonEntry (q : Faces.FullFaceGrid.Price) (origIdx : Nat) : CanonEntry :=
  let (a0, b0, a1, b1, a2, b2) := sortPairs (q.a 0) (q.b 0) (q.a 1) (q.b 1) (q.a 2) (q.b 2)
  ⟨q.w, a0, b0, a1, b1, a2, b2, q.fare, origIdx⟩

/-- Canonicalized array aligned with `FullStarLookup.numbers`. -/
def canonArr : Array CanonEntry :=
  FullStarLookup.numbers.mapIdx fun i q =>
    let idx := (FullStarLookup.index[FullStarLookup.key q]?).getD i
    mkCanonEntry (FullStarLookup.numbers.getD idx q) idx

/-- Hash index into `canonArr`. -/
def fastCanonIdxMap : Std.HashMap UInt64 Nat :=
  (List.range canonArr.size).foldl (fun m i =>
    match canonArr[i]? with
    | none => m
    | some e => m.insert (hash7 e.w e.a0 e.b0 e.a1 e.b1 e.a2 e.b2) i) {}

/-- Exact map from canonical 7-tuple to fare (used to rule out fare conflicts). -/
def exactCanonFareMap : Std.HashMap (Int × Int × Int × Int × Int × Int × Int) Int :=
  FullStarLookup.numbers.foldl (fun m q =>
    let (a0, b0, a1, b1, a2, b2) := sortPairs (q.a 0) (q.b 0) (q.a 1) (q.b 1) (q.a 2) (q.b 2)
    m.insert (q.w, a0, b0, a1, b1, a2, b2) q.fare) {}

/-- Global catalog check confirming each `canonArr` entry matches `FullStarLookup.numbers` and `index`. -/
def canonCheckAll : Bool :=
  (List.range canonArr.size).all (fun k =>
    match canonArr[k]? with
    | none => false
    | some e =>
      match FullStarLookup.numbers[e.origIdx]? with
      | none => false
      | some q =>
        FullStarLookup.index[FullStarLookup.key q]? == some e.origIdx &&
        q.w == e.w && q.fare == e.fare &&
        sortPairs (q.a 0) (q.b 0) (q.a 1) (q.b 1) (q.a 2) (q.b 2) ==
          (e.a0, e.b0, e.a1, e.b1, e.a2, e.b2)) &&
  FullStarLookup.numbers.toList.all fun q =>
    let (a0, b0, a1, b1, a2, b2) := sortPairs (q.a 0) (q.b 0) (q.a 1) (q.b 1) (q.a 2) (q.b 2)
    exactCanonFareMap[(q.w, a0, b0, a1, b1, a2, b2)]? == some q.fare

theorem canonCheckAll_true : canonCheckAll = true := by native_decide

/-- Exact integer representation of `FullStarZero.lowerQ i * 10^25`. -/
@[inline] def lowerScaled (i : Int) : Int :=
  i * 2 * (if 0 ≤ i then 314159265358979323846 else 314159265358979323847)

theorem lowerQ_eq_lowerScaled (i : Int) :
    FullStarZero.lowerQ i = (lowerScaled i : ℚ) / (10 ^ 25 : ℚ) := by
  have hpos : (3.14159265358979323846 : ℚ) = 314159265358979323846 / 10 ^ 20 := by norm_num
  have hneg : (3.14159265358979323847 : ℚ) = 314159265358979323847 / 10 ^ 20 := by norm_num
  simp only [FullStarZero.lowerQ, lowerScaled]
  split_ifs
  · rw [hpos]; push_cast; ring
  · rw [hneg]; push_cast; ring

/-- Pre-extracted tile with integer unit coefficients for `oneEar`. -/
structure FastTile where
  x : Nat
  y : Nat
  z : Nat
  ux : Int
  uy : Int
  uz : Int
  deriving BEq, Repr

/-- Tile kind classification matching `FullStarSides.kind`. -/
def tileKindFast (x y z : Nat) : Nat :=
  if x ≥ 13 || y ≥ 13 || z ≥ 13 then 4
  else (if x ≥ 11 then 1 else 0) + (if y ≥ 11 then 1 else 0) + (if z ≥ 11 then 1 else 0)

/-- Half-transfer cost lookup matching `FullStarSides.halfTransfer`. -/
def halfTransferFast (trans : Array Int) (ks kt : Nat) : Int :=
  let idx? :=
    if ks == 0 && kt == 1 then some 0
    else if ks == 0 && kt == 4 then some 1
    else if ks == 1 && kt == 4 then some 2
    else if ks == 1 && kt == 2 then some 3
    else if ks == 2 && kt == 3 then some 4
    else none
  match idx? with
  | some idx => trans.getD idx 0
  | none => 0

/-- Sort three `Nat` values ascending. -/
def sort3Nat (a b c : Nat) : Nat × Nat × Nat :=
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

/-- Construct the 24 `FastTile` records for model `m` and rate `r`. -/
def buildFastTiles (r : FullStarRates.Rate) (m : Fin 664) : Array FastTile :=
  let mn := ZeroElevenBase.native m
  let ts := tiles mn
  let g := ElevenCatalog.base mn
  let innerTriples := Id.run do
    let mut res : Array (Nat × Nat × Nat × Nat) := Array.mkEmpty 24
    let vtx (i : Fin 13) : ElevenGraph.Vertex :=
      if h : i.val < 11 then .inl ⟨i.val, h⟩ else .inr ⟨i.val - 11, by omega⟩
    for a in List.finRange 13 do
      for b in List.finRange 13 do
        if a < b && g.adj (vtx a) (vtx b) then
          for c in List.finRange 13 do
            if b < c && g.adj (vtx a) (vtx c) && g.adj (vtx b) (vtx c) then
              if ({⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩} : Tile) ∈ ts then
                res := res.push (a.val, b.val, c.val, tileKindFast a.val b.val c.val)
    for i in List.finRange 11 do
      let (sa, sb, sc) := sort3Nat (shellIndex i).val (shellIndex (i + 1)).val (outerIndex i).val
      res := res.push (sa, sb, sc, 4)
    return res
  let trans := r.transfer.toArray
  let n := innerTriples.size
  Id.run do
    let mut out : Array FastTile := Array.mkEmpty n
    for i in [:n] do
      let (x, y, z, kt) := innerTriples[i]!
      let mut ux : Int := 0
      let mut uy : Int := 0
      let mut uz : Int := 0
      for j in [:n] do
        if i != j then
          let (a, b, c, ks) := innerTriples[j]!
          let hx := x == a || x == b || x == c
          let hy := y == a || y == b || y == c
          let hz := z == a || z == b || z == c
          if hx.toNat + hy.toNat + hz.toNat == 2 then
            let coeff := halfTransferFast trans kt ks - halfTransferFast trans ks kt
            if !hx then ux := ux + coeff
            else if !hy then uy := uy + coeff
            else uz := uz + coeff
      out := out.push ⟨x, y, z, ux, uy, uz⟩
    return out

/-- Check once per model that `ft` is in exact bijection with `tiles (native m)` and matches `unitCoefficient`. -/
def modelTilesOk (m : Fin 664) (ft : Array FastTile) : Bool :=
  let mn := ZeroElevenBase.native m
  let ts := tiles mn
  ft.size == ts.card &&
  (ft.toList.map fun t => (t.x, t.y, t.z)).Nodup &&
  ft.all fun t =>
    if h : t.x < t.y ∧ t.y < t.z ∧ t.z < 24 then
      let sx : Site := ⟨t.x, by omega⟩
      let sy : Site := ⟨t.y, by omega⟩
      let sz : Site := ⟨t.z, by omega⟩
      let tile : Tile := {sx, sy, sz}
      tile ∈ ts &&
      t.ux == FullStarSides.unitCoefficient FullStarRates.oneEar mn tile sx &&
      t.uy == FullStarSides.unitCoefficient FullStarRates.oneEar mn tile sy &&
      t.uz == FullStarSides.unitCoefficient FullStarRates.oneEar mn tile sz
    else false

/-- Precomputed rate arrays for `FullStarRates.oneEar`. -/
def earCapsArr : Array Int := FullStarSwitch.earCaps.toArray
def nbrUnitsArr : Array Int := FullStarNeighbor.units.toArray
def cutUnitsArr : Array Int := FullStarCut.units.toArray
def oneEarAngArr : Array Int := FullStarRates.oneEar.angle.toArray
def oneEarPolArr : Array Int := (FullStarRates.oneEar.polygon.map Int.ofNat).toArray
def oneEarSidArr : Array Int := (FullStarRates.oneEar.side.map Int.ofNat).toArray
def oneEarBaseReq : Int := lowerScaled (FullStarRates.oneEar.turn + FullStarRates.oneEar.flux)
def oneEarReqArr : Array Int := Array.ofFn fun k : Fin 10 => lowerScaled (FullStarRates.Fee FullStarRates.oneEar k)

theorem oneEar_interface_zero : FullStarRates.oneEar.interface = 0 := by decide

/-- Bit-pack width steps (`wd_0 = s_0 - 1`, `wd_u = s_u` for `u > 0`) and zero bitmask (`u ∈ 1..10`). -/
@[inline] def packWord (letters : List Nat) : UInt32 × Nat :=
  let w := digits letters
  Id.run do
    let mut packed : UInt32 := 0
    let mut zmask : Nat := 0
    for i in List.finRange 11 do
      let s := (w.step i).val
      let wd := if i.val == 0 then s - 1 else s
      packed := packed ||| (wd.toUInt32 <<< (2 * i.val).toUInt32)
      if i.val > 0 && s == 0 then
        zmask := zmask ||| (1 <<< (i.val - 1))
    return (packed, zmask)

/-- Bucket all 11-words by their 10-bit zero mask. -/
def buckets11 : Array (Array (List Nat × UInt32)) :=
  (Three.MarkedThreeWindow.words 11).foldl (fun b letters =>
    let (p, zm) := packWord letters
    b.modify zm (fun arr => arr.push (letters, p))) (Array.replicate 1024 #[])

/-- Verify globally that every word in `MarkedThreeWindow.words 11` obeys step bounds and packing. -/
def words11Valid : Bool :=
  (Three.MarkedThreeWindow.words 11).all fun letters =>
    let w := digits letters
    let s0 := (w.step 0).val
    let sumAll := (List.finRange 11).foldl (fun acc i => acc + (w.step i).val) 0
    let (p, zm) := packWord letters
    w.ear == some (0, 0) &&
    sumAll == 17 &&
    2 ≤ s0 && s0 ≤ 4 &&
    zm < 1024 &&
    (List.finRange 11).all (fun i =>
      let s := (w.step i).val
      let wd := if i.val == 0 then s - 1 else s
      (i.val == 0 || s ≤ 3) &&
      ((p >>> (2 * i.val).toUInt32) &&& (3 : UInt32)).toNat == wd &&
      (i.val == 0 || ((zm >>> (i.val - 1)) &&& 1 == 1) == (s == 0)))

theorem words11Valid_true : words11Valid = true := by native_decide

/-- Unpack 2-bit width `wd` at rotation index `u : Fin 11`. -/
@[inline] def unpackAt (p : UInt32) (u : Nat) : Nat :=
  ((p >>> (2 * u).toUInt32) &&& (3 : UInt32)).toNat

/-- Precomputed squared curvature deviations `(d - 6)^2` for `d ∈ 0..14`. -/
def devSqArr : Array Int := Array.ofFn fun d : Fin 15 =>
  let x : Int := (d.val : Int) - 6
  x * x

/-- Decode bijection on `Fin 13` vs `Fin 11 ⊕ Fin 2`. -/
theorem slot_decode_bij :
    (∀ i : Fin 13, ZeroElevenBase.slot (ZeroTaxOriginal.decode i) = i) ∧
    (∀ v : ElevenGraph.Vertex, ZeroTaxOriginal.decode (ZeroElevenBase.slot v) = v) := by
  decide

/-- Check outer port incidence classification on `Fin 16` via a 256-case finite proof. -/
@[inline] def fin17Start (ePos p : Fin 16) : Fin 17 :=
  ⟨p.val + if p.val ≤ ePos.val then 0 else 1,
    by have := p.isLt; have := ePos.isLt; split_ifs <;> omega⟩

@[inline] def fin17Stop (ePos p : Fin 16) : Fin 17 :=
  ⟨(p.val + if p.val < ePos.val then 1 else 2) % 17, Nat.mod_lt _ (by decide)⟩

@[inline] def fin17Ear (ePos : Fin 16) : Fin 17 :=
  ⟨ePos.val, by have := ePos.isLt; omega⟩

theorem port_kind_fin16 (ePos p : Fin 16) :
    (decide (fin17Stop ePos p = fin17Start ePos p + 2) = decide (p = ePos)) ∧
    (p ≠ ePos → (decide (fin17Start ePos p = fin17Ear ePos ∨ fin17Start ePos p = fin17Ear ePos + 2) ||
      decide (fin17Stop ePos p = fin17Ear ePos ∨ fin17Stop ePos p = fin17Ear ePos + 2)) =
      decide (p.val = (ePos.val + 15) % 16 ∨ p.val = (ePos.val + 1) % 16)) := by
  decide +revert

theorem marked_port_kind_fin16 (ePos p : Fin 16) :
    ((!decide (fin17Stop ePos p = fin17Start ePos p + 2) &&
      !decide (fin17Start ePos p = fin17Ear ePos ∨ fin17Start ePos p = fin17Ear ePos + 2) &&
      decide (fin17Stop ePos p = fin17Ear ePos ∨ fin17Stop ePos p = fin17Ear ePos + 2)) =
      decide (p ≠ ePos ∧ p.val = (ePos.val + 15) % 16)) := by
  decide +revert

private theorem vector_get_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (j : Fin n) :
    (Vector.ofFn f).get j = f j := by
  simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  rfl

private theorem array_getD_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (a₀ : α) (i : Fin n) :
    (Array.ofFn f).getD i.val a₀ = f i := by
  simp only [Array.getD, Array.size_ofFn, i.isLt, ↓reduceDIte]
  change (Array.ofFn f)[i.val]'(by simp [Array.size_ofFn]) = f i
  rw [Array.getElem_ofFn]

/-- Look up tile fare sum across `ft` recursively without loop mutation. -/
def sumTilesRec (ft : Array FastTile) (keys13 : Array Nat) (idx : Nat) (acc : Int) : Option Int :=
  if h : idx < ft.size then
    let t := ft[idx]
    let pol (s : Nat) : Int := if s < 13 then oneEarPolArr.getD (keys13.getD s 0) 0 else 0
    let ang (s : Nat) : Int := if s < 13 then oneEarAngArr.getD (keys13.getD s 0) 0 else -FullStarRates.oneEar.flux
    let sid (s : Nat) : Int := if s < 13 then oneEarSidArr.getD (keys13.getD s 0) 0 else 0
    let wt := 100000 - (pol t.x + pol t.y + pol t.z)
    let (a0, b0, a1, b1, a2, b2) :=
      sortPairs (ang t.x) (sid t.x + t.ux) (ang t.y) (sid t.y + t.uy) (ang t.z) (sid t.z + t.uz)
    match fastCanonIdxMap[hash7 wt a0 b0 a1 b1 a2 b2]? with
    | none => none
    | some ci =>
      match canonArr[ci]? with
      | none => none
      | some e =>
        if e.w == wt && e.a0 == a0 && e.b0 == b0 && e.a1 == a1 && e.b1 == b1 && e.a2 == a2 && e.b2 == b2 then
          sumTilesRec ft keys13 (idx + 1) (acc + e.fare)
        else none
  else some acc
termination_by ft.size - idx

/-- Look up fare for a single `FastTile` given clamped degree keys `(kx, ky, kz)`. -/
def tileFare (t : FastTile) (kx ky kz : Nat) : Option Int :=
  let pol (s k : Nat) : Int := if s < 13 then oneEarPolArr.getD k 0 else 0
  let ang (s k : Nat) : Int := if s < 13 then oneEarAngArr.getD k 0 else -FullStarRates.oneEar.flux
  let sid (s k : Nat) : Int := if s < 13 then oneEarSidArr.getD k 0 else 0
  let wt := 100000 - (pol t.x kx + pol t.y ky + pol t.z kz)
  let (a0, b0, a1, b1, a2, b2) :=
    sortPairs (ang t.x kx) (sid t.x kx + t.ux) (ang t.y ky) (sid t.y ky + t.uy) (ang t.z kz) (sid t.z kz + t.uz)
  match fastCanonIdxMap[hash7 wt a0 b0 a1 b1 a2 b2]? with
  | none => none
  | some ci =>
    match canonArr[ci]? with
    | none => none
    | some e =>
      if e.w == wt && e.a0 == a0 && e.b0 == b0 && e.a1 == a1 && e.b1 == b1 && e.a2 == a2 && e.b2 == b2 then
        some e.fare
      else none

/-- Precompute all `(kx, ky, kz) ∈ [0, 7)^3` tile fares for one model into a flat array. -/
def buildTileTable (ft : Array FastTile) : Array (Option Int) :=
  Array.ofFn fun idx : Fin (ft.size * 343) =>
    let ti := idx.val / 343
    let rem := idx.val % 343
    let kx := rem / 49
    let rem2 := rem % 49
    let ky := rem2 / 7
    let kz := rem2 % 7
    have hti : ti < ft.size := by
      have hlt := idx.isLt
      exact Nat.div_lt_of_lt_mul (by omega)
    tileFare ft[ti] kx ky kz

/-- Look up tile fare sum across `ft` using precomputed flat table `tbl`. -/
def sumTilesTblRec (ft : Array FastTile) (tbl : Array (Option Int)) (keys13 : Array Nat)
    (idx : Nat) (acc : Int) : Option Int :=
  if h : idx < ft.size then
    let t := ft[idx]
    let kx := if t.x < 13 then keys13.getD t.x 0 else 0
    let ky := if t.y < 13 then keys13.getD t.y 0 else 0
    let kz := if t.z < 13 then keys13.getD t.z 0 else 0
    match tbl.getD (idx * 343 + kx * 49 + ky * 7 + kz) none with
    | none => none
    | some f => sumTilesTblRec ft tbl keys13 (idx + 1) (acc + f)
  else some acc
termination_by ft.size - idx

/-- Sum required scaled budget recursively across `i < 13`. -/
def sumReqRec (keys13 : Array Nat) (i : Nat) (acc : Int) : Int :=
  if i < 13 then
    sumReqRec keys13 (i + 1) (acc + oneEarReqArr.getD (keys13.getD i 0) 0)
  else acc
termination_by 13 - i

/-- Sum outer port charges across rim slots `j < 11` recursively without loop mutation. -/
def sumOuterRec (widths11 keys13 : Array Nat) (ePos ePrev eNext j pos : Nat) (acc : Int) : Int :=
  if j < 11 then
    let wd := widths11.getD j 0
    if wd > 0 then
      let k := keys13.getD j 0
      let endPos := pos + wd
      let nCut := if pos ≤ ePos && ePos < endPos then 1 else 0
      let nPrev := if pos ≤ ePrev && ePrev < endPos && ePrev ≠ ePos then 1 else 0
      let nNext := if pos ≤ eNext && eNext < endPos && eNext ≠ ePos && eNext ≠ ePrev then 1 else 0
      let nNbr := nPrev + nNext
      let nOrd := wd - nCut - nNbr
      let add :=
        (nCut : Int) * cutUnitsArr.getD k 0 +
        (nNbr : Int) * nbrUnitsArr.getD k 0 +
        (nOrd : Int) * earCapsArr.getD k 0
      sumOuterRec widths11 keys13 ePos ePrev eNext (j + 1) endPos (acc + add)
    else
      sumOuterRec widths11 keys13 ePos ePrev eNext (j + 1) pos acc
  else acc
termination_by 11 - j

/-- Fast `FullStarOneRates.fails` test given decoded arrays, `ft`, `tbl`, and `ePos`. -/
def oneEarRejectsFast (ft : Array FastTile) (tbl : Array (Option Int)) (degs13 widths11 : Array Nat)
    (ePos : Nat) : Bool :=
  let keys13 := Array.ofFn fun i : Fin 13 => min 9 (degs13.getD i.val 0 - 4)
  match sumTilesTblRec ft tbl keys13 0 0 with
  | none => false
  | some sumTiles =>
    let rq := sumReqRec keys13 0 oneEarBaseReq
    let so := sumOuterRec widths11 keys13 ePos ((ePos + 15) % 16) ((ePos + 1) % 16) 0 0 0
    (sumTiles + so) * 10000000000000000000000000 < rq * 4294967296

/-- Precomputed rate arrays for `FullStarRates.marked`. -/
def markedAngArr : Array Int := Array.ofFn fun k : Fin 10 => FullStarRates.Fee FullStarRates.marked k
def markedPolArr : Array Int := Array.ofFn fun k : Fin 10 => (FullStarRates.U FullStarRates.marked k : Int)
def markedSidArr : Array Int := Array.ofFn fun k : Fin 10 => (FullStarRates.B FullStarRates.marked k : Int)
def markedBaseReq : Int := lowerScaled (FullStarRates.marked.turn + FullStarRates.marked.flux)
def markedReqArr : Array Int := Array.ofFn fun k : Fin 10 => lowerScaled (FullStarRates.Fee FullStarRates.marked k)
def markedUnitsArr : Array Int :=
  Array.ofFn fun idx : Fin 120 =>
    (Marked.FullStarMarkedPrices.units.getD (idx.val / 10) []).getD (idx.val % 10) 0

/-- Check once per model that `ftM` matches `tiles (native m)` and `marked` `unitCoefficient` and outer structure. -/
def modelMarkedTilesOk (m : Fin 664) (ft : Array FastTile) : Bool :=
  let mn := ZeroElevenBase.native m
  let ts := tiles mn
  ft.size == ts.card &&
  (ft.toList.map fun t => (t.x, t.y, t.z)).Nodup &&
  ft.all fun t =>
    if h : t.x < t.y ∧ t.y < t.z ∧ t.z < 24 then
      let sx : Site := ⟨t.x, by omega⟩
      let sy : Site := ⟨t.y, by omega⟩
      let sz : Site := ⟨t.z, by omega⟩
      let tile : Tile := {sx, sy, sz}
      tile ∈ ts &&
      (decide (FullStarSides.kind tile = 4) == decide (t.z ≥ 13)) &&
      (!decide (t.z ≥ 13) || (t.x < 11 && t.y < 11)) &&
      t.ux == FullStarSides.unitCoefficient FullStarRates.marked mn tile sx &&
      t.uy == FullStarSides.unitCoefficient FullStarRates.marked mn tile sy &&
      t.uz == FullStarSides.unitCoefficient FullStarRates.marked mn tile sz
    else false

/-- Look up `marked` fare for a single `FastTile` given `(kx, ky, kz)` and shell width flags `(bx, byy)`. -/
def tileFareM (t : FastTile) (kx ky kz : Nat) (bx byy : Bool) : Option Int :=
  let pol (s k : Nat) : Int := if s < 13 then markedPolArr.getD k 0 else 0
  let ang (s k : Nat) : Int := if s < 13 then markedAngArr.getD k 0 else -FullStarRates.marked.flux
  let sid (s k : Nat) : Int := if s < 13 then markedSidArr.getD k 0 else 0
  let iface := FullStarRates.marked.interface
  let ex := if t.z ≥ 13 && t.x < 11 && bx then iface else 0
  let ey := if t.z ≥ 13 && t.y < 11 && byy then iface else 0
  let wt := 100000 - (pol t.x kx + pol t.y ky + pol t.z kz)
  let (a0, b0, a1, b1, a2, b2) :=
    sortPairs (ang t.x kx) (sid t.x kx + t.ux - ex) (ang t.y ky) (sid t.y ky + t.uy - ey) (ang t.z kz) (sid t.z kz + t.uz)
  match fastCanonIdxMap[hash7 wt a0 b0 a1 b1 a2 b2]? with
  | none => none
  | some ci =>
    match canonArr[ci]? with
    | none => none
    | some e =>
      if e.w == wt && e.a0 == a0 && e.b0 == b0 && e.a1 == a1 && e.b1 == b1 && e.a2 == a2 && e.b2 == b2 then
        some e.fare
      else none

/-- Precompute all `(kx, ky, kz, b) ∈ [0,7)^3 × [0,4)` `marked` tile fares for one model into a flat array. -/
def buildTileTableM (ft : Array FastTile) : Array (Option Int) :=
  Array.ofFn fun idx : Fin (ft.size * 1372) =>
    let ti := idx.val / 1372
    let rem := idx.val % 1372
    let kx := rem / 196
    let rem2 := rem % 196
    let ky := rem2 / 28
    let rem3 := rem2 % 28
    let kz := rem3 / 4
    let b := rem3 % 4
    let bx := (b / 2) == 1
    let byy := (b % 2) == 1
    have hti : ti < ft.size := by
      have hlt := idx.isLt
      exact Nat.div_lt_of_lt_mul (by omega)
    tileFareM ft[ti] kx ky kz bx byy

/-- Direct recursive tile fare sum for `FullStarRates.marked`. -/
def sumTilesMRec (ft : Array FastTile) (keys13 widths11 : Array Nat) (idx : Nat) (acc : Int) : Option Int :=
  if h : idx < ft.size then
    let t := ft[idx]
    let kx := if t.x < 13 then keys13.getD t.x 0 else 0
    let ky := if t.y < 13 then keys13.getD t.y 0 else 0
    let kz := if t.z < 13 then keys13.getD t.z 0 else 0
    let bx := decide (t.z ≥ 13) && decide (t.x < 11) && decide (widths11.getD t.y 0 > 0)
    let byy := decide (t.z ≥ 13) && decide (t.y < 11) && decide (widths11.getD t.x 0 > 0)
    match tileFareM t kx ky kz bx byy with
    | none => none
    | some f => sumTilesMRec ft keys13 widths11 (idx + 1) (acc + f)
  else some acc
termination_by ft.size - idx

/-- Table-backed recursive tile fare sum for `FullStarRates.marked`. -/
def sumTilesMTblRec (ft : Array FastTile) (tblM : Array (Option Int)) (keys13 widths11 : Array Nat)
    (idx : Nat) (acc : Int) : Option Int :=
  if h : idx < ft.size then
    let t := ft[idx]
    let kx := if t.x < 13 then keys13.getD t.x 0 else 0
    let ky := if t.y < 13 then keys13.getD t.y 0 else 0
    let kz := if t.z < 13 then keys13.getD t.z 0 else 0
    let b :=
      if t.z ≥ 13 then
        (if t.x < 11 && widths11.getD t.y 0 > 0 then 2 else 0) +
        (if t.y < 11 && widths11.getD t.x 0 > 0 then 1 else 0)
      else 0
    match tblM.getD (idx * 1372 + kx * 196 + ky * 28 + kz * 4 + b) none with
    | none => none
    | some f => sumTilesMTblRec ft tblM keys13 widths11 (idx + 1) (acc + f)
  else some acc
termination_by ft.size - idx

/-- Sum required scaled `marked` budget recursively across `i < 13`. -/
def sumReqMRec (keys13 : Array Nat) (i : Nat) (acc : Int) : Int :=
  if i < 13 then
    sumReqMRec keys13 (i + 1) (acc + markedReqArr.getD (keys13.getD i 0) 0)
  else acc
termination_by 13 - i

/-- Sum outer `marked` port charges across one rim slice `s < wd`. -/
def sumOuterMSlice (k pos ePos ePrev eNext wd s : Nat) (acc : Int) : Int :=
  if s < wd then
    let p := pos + s
    let lf : Bool := decide (0 < s)
    let rf : Bool := decide (s + 1 < wd)
    let knd := if p == ePos then 2 else if p == ePrev || p == eNext then 1 else 0
    let sw := p != ePos && p == ePrev
    let l' := if sw then rf else lf
    let r' := if sw then lf else rf
    let row := knd * 4 + l'.toNat + 2 * r'.toNat
    sumOuterMSlice k pos ePos ePrev eNext wd (s + 1) (acc + markedUnitsArr.getD (row * 10 + k) 0)
  else acc
termination_by wd - s

/-- Sum outer `marked` port charges across rim slots `j < 11`. -/
def sumOuterMRec (widths11 keys13 : Array Nat) (ePos ePrev eNext j pos : Nat) (acc : Int) : Int :=
  if j < 11 then
    let wd := widths11.getD j 0
    if wd > 0 then
      let k := keys13.getD j 0
      sumOuterMRec widths11 keys13 ePos ePrev eNext (j + 1) (pos + wd)
        (sumOuterMSlice k pos ePos ePrev eNext wd 0 acc)
    else
      sumOuterMRec widths11 keys13 ePos ePrev eNext (j + 1) pos acc
  else acc
termination_by 11 - j

/-- Fast `FullStarMarkedRates.fails` test given decoded arrays, `ftM`, `tblM`, and `ePos`. -/
def markedRejectsFast (ftM : Array FastTile) (tblM : Array (Option Int)) (degs13 widths11 : Array Nat)
    (ePos : Nat) : Bool :=
  let keys13 := Array.ofFn fun i : Fin 13 => min 9 (degs13.getD i.val 0 - 4)
  match sumTilesMTblRec ftM tblM keys13 widths11 0 0 with
  | none => false
  | some sumTiles =>
    let rq := sumReqMRec keys13 0 markedBaseReq
    let so := sumOuterMRec widths11 keys13 ePos ((ePos + 15) % 16) ((ePos + 1) % 16) 0 0 0
    (sumTiles + so) * 10000000000000000000000000 < rq * 4294967296

def fxScale : Int := 4194304

def ratToFx (q : ℚ) : Int := (q.num * fxScale) / q.den

def fxCholeskyN (n : Nat) (ar0 ai0 : Array Int) : Bool := Id.run do
  let mut ar := ar0
  let mut ai := ai0
  for k in [0:n] do
    let p := ar.getD (k * n + k) 0
    if p <= 0 then return false
    for i in [k + 1:n] do
      let aki := ar.getD (k * n + i) 0
      let bki := ai.getD (k * n + i) 0
      if aki != 0 || bki != 0 then
        let ii := i * n + i
        ar := ar.set! ii (ar.getD ii 0 - (aki * aki + bki * bki) / p)
        for j in [i + 1:n] do
          let akj := ar.getD (k * n + j) 0
          let bkj := ai.getD (k * n + j) 0
          if akj != 0 || bkj != 0 then
            let ij := i * n + j
            ar := ar.set! ij (ar.getD ij 0 - (aki * akj + bki * bkj) / p)
            ai := ai.set! ij (ai.getD ij 0 - (aki * bkj - bki * akj) / p)
  return true

def fxBase47P (moved : Rings.RingMesh.Code 11) (fs : List MarkedLayout.Triangle)
    (ws : Array Nat) : Array Int × Array Int × Array Int × Int := Id.run do
  let p := MarkedLayout.state moved fs 1024 ws MarkedGram.grid #[]
  let mut A : Array Int := Array.replicate (47 * 47) 0
  let sh : Int := 4096
  let scale := p.pinGrid / p.rodGrid
  let mut wc : Nat := 0
  for i in [0:17] do
    let n0 := p.rod.getD (2 * i) 0
    let n1 := p.rod.getD (2 * i + 1) 0
    wc := wc + (n0 + n1) * scale
    let j0 := 17 + i
    let idx0 := j0 * 47 + i
    A := A.set! idx0 (A.getD idx0 0 + Int.ofNat n0 * sh)
    let j1 := 17 + ((i + 1) % 17)
    let idx1 := (max i j1) * 47 + (min i j1)
    A := A.set! idx1 (A.getD idx1 0 + Int.ofNat n1 * sh)
  for fi in List.finRange 41 do
    let i := fi.val
    let v0 := 17 + (p.cells fi ⟨0, by decide⟩).val
    let v1 := 17 + (p.cells fi ⟨1, by decide⟩).val
    let v2 := 17 + (p.cells fi ⟨2, by decide⟩).val
    let n0 := p.rod.getD (34 + 3 * i) 0
    let n1 := p.rod.getD (34 + 3 * i + 1) 0
    let n2 := p.rod.getD (34 + 3 * i + 2) 0
    wc := wc + (n0 + n1 + n2) * scale
    let w0 : Int := Int.ofNat n0 * sh
    let w1 : Int := Int.ofNat n1 * sh
    let w2 : Int := Int.ofNat n2 * sh
    let tot := w0 + w1 + w2
    if tot > 0 then
      if v0 != v1 && v0 < 47 && v1 < 47 then
        let idx := (max v0 v1) * 47 + (min v0 v1)
        A := A.set! idx (A.getD idx 0 + (w0 * w1) / tot)
      if v0 != v2 && v0 < 47 && v2 < 47 then
        let idx := (max v0 v2) * 47 + (min v0 v2)
        A := A.set! idx (A.getD idx 0 + (w0 * w2) / tot)
      if v1 != v2 && v1 < 47 && v2 < 47 then
        let idx := (max v1 v2) * 47 + (min v1 v2)
        A := A.set! idx (A.getD idx 0 + (w1 * w2) / tot)
  for index in [0:30] do
    let pv := 46 - index
    let mut ns : Array Nat := #[]
    let mut total : Int := 0
    for i in [0:pv] do
      let v := A.getD (pv * 47 + i) 0
      if v > 0 then
        ns := ns.push i
        total := total + v
    if total > 0 then
      for idx1 in [0:ns.size] do
        let i := ns.getD idx1 0
        let vi := A.getD (pv * 47 + i) 0
        for idx2 in [0:idx1] do
          let j := ns.getD idx2 0
          let ij := i * 47 + j
          A := A.set! ij (A.getD ij 0 + (vi * A.getD (pv * 47 + j) 0) / total)
  let mut ar : Array Int := Array.replicate (17 * 17) 0
  let mut ai : Array Int := Array.replicate (17 * 17) 0
  for i in [0:17] do
    for j in [0:i] do
      let cf := A.getD (i * 47 + j) 0
      if cf != 0 then
        let u := 16 - i
        let v := 16 - j
        ar := ar.set! (u * 17 + u) (ar.getD (u * 17 + u) 0 + 2 * cf)
        ar := ar.set! (v * 17 + v) (ar.getD (v * 17 + v) 0 + 2 * cf)
        ar := ar.set! (u * 17 + v) (ar.getD (u * 17 + v) 0 - 2 * cf)
        ar := ar.set! (v * 17 + u) (ar.getD (v * 17 + u) 0 - 2 * cf)
  for (c, a) in MarkedResponse.objective do
    let cf := -(ratToFx c)
    match a with
    | .norm i =>
      let idx := i.val * 17 + i.val
      ar := ar.set! idx (ar.getD idx 0 + 2 * cf)
    | .rod i j =>
      let ii := i.val * 17 + i.val
      let jj := j.val * 17 + j.val
      let ij := i.val * 17 + j.val
      let ji := j.val * 17 + i.val
      ar := ar.set! ii (ar.getD ii 0 + 2 * cf)
      ar := ar.set! jj (ar.getD jj 0 + 2 * cf)
      ar := ar.set! ij (ar.getD ij 0 - 2 * cf)
      ar := ar.set! ji (ar.getD ji 0 - 2 * cf)
    | .cross i j =>
      let ij := i.val * 17 + j.val
      let ji := j.val * 17 + i.val
      ai := ai.set! ij (ai.getD ij 0 + cf)
      ai := ai.set! ji (ai.getD ji 0 - cf)
  let mut P : Array Int := Array.replicate (17 * 17) 0
  let qtr : Int := fxScale / 4
  let eighth : Int := fxScale / 8
  for i in [0:17] do
    let mut total : Int := 0
    for j in [0:17] do
      total := total + A.getD ((max i j) * 47 + (min i j)) 0
    for j in [0:17] do
      let val :=
        if i == j then qtr - total
        else
          let ring : Int := if (i + 1) % 17 == j || (j + 1) % 17 == i then eighth else 0
          A.getD ((max i j) * 47 + (min i j)) 0 - ring
      P := P.set! (i * 17 + j) val
  let budgetQ : ℚ := (MarkedGram.grid : ℚ) * Ears.EarPartition.target -
    (wc : ℚ) * (DiskCovering.N30.Root.upperRadiusQ ^ 2)
  return (ar, ai, P, budgetQ.ceil + 10)

def fxPin17Ok (maxDiagSum : Int) (br bi d : Array Int) : Bool := Id.run do
  if d.size != 17 then return false
  let mut sumD : Int := 0
  for x in d do sumD := sumD + x
  if sumD >= maxDiagSum then return false
  let gridI : Int := Int.ofNat MarkedGram.grid
  let mut ar := br
  for j in [0:17] do
    let u := 16 - j
    let idx := u * 17 + u
    ar := ar.set! idx (ar.getD idx 0 + (2 * d.getD j 0 * fxScale) / gridI)
  return fxCholeskyN 17 ar bi

def fxNormDim (dim : Nat) (v : Array Int) : Array Int := Id.run do
  let mut d2 : Int := 0
  for x in v do d2 := d2 + x * x
  if d2 <= 0 then return (Array.replicate dim 0).set! 0 fxScale
  let len := Int.ofNat (Nat.sqrt d2.toNat)
  if len <= 0 then return (Array.replicate dim 0).set! 0 fxScale
  return v.map (fun x => (x * fxScale) / len)

def fxSweepDim (dim : Nat) (P : Array Int) (V0 : Array (Array Int)) : Array (Array Int) := Id.run do
  let mut V := V0
  let quarter := fxScale / 4
  for i in [0:17] do
    let left := V.getD ((i + 16) % 17) #[]
    let right := V.getD ((i + 1) % 17) #[]
    let mut out : Array Int := Array.replicate dim 0
    for k in [0:dim] do
      let mut s : Int := 0
      for j in [0:17] do
        if j != i then
          s := s + P.getD (i * 17 + j) 0 * (V.getD j #[]).getD k 0
      let rk :=
        if k % 2 == 0 then right.getD (k + 1) 0 - left.getD (k + 1) 0
        else left.getD (k - 1) 0 - right.getD (k - 1) 0
      out := out.set! k ((s + quarter * rk) / fxScale)
    let step := fxNormDim dim out
    let old := V.getD i #[]
    let mut comb : Array Int := Array.replicate dim 0
    for k in [0:dim] do
      comb := comb.set! k (33 * step.getD k 0 - 13 * old.getD k 0)
    V := V.set! i (fxNormDim dim comb)
  return V

def fxPhasesDim (dim : Nat) (P : Array Int) (V : Array (Array Int)) (ws : Array Nat) : Array Int := Id.run do
  let gridI : Int := Int.ofNat MarkedGram.grid
  let mut raw : Array Int := Array.replicate 17 0
  for i in [0:17] do
    let v := V.getD i #[]
    let left := V.getD ((i + 16) % 17) #[]
    let right := V.getD ((i + 1) % 17) #[]
    let mut num : Int := 0
    let mut den : Int := 0
    for k in [0:dim] do
      let mut s : Int := 0
      for j in [0:17] do
        s := s + P.getD (i * 17 + j) 0 * (V.getD j #[]).getD k 0
      let rk :=
        if k % 2 == 0 then right.getD (k + 1) 0 - left.getD (k + 1) 0
        else left.getD (k - 1) 0 - right.getD (k - 1) 0
      let pu := (s + (fxScale / 4) * rk) / fxScale
      let vk := v.getD k 0
      num := num + pu * vk
      den := den + vk * vk
    let q := if den > 0 then (num * gridI) / den else 0
    raw := raw.set! i q
  return MarkedGram.center ws raw

def fxSeed2 : Array (Array Int) :=
  MarkedBook.seed.map fun r => fxNormDim 2 ((r.extract 0 2).map (· * fxScale))

def fxSeed8 : Array (Array Int) :=
  MarkedBook.seed.map fun r => fxNormDim 8 (r.map (· * fxScale))

def fxSweepLoop (dim : Nat) (w : Rings.RingMesh.Code 11) (narrowed : List MarkedLayout.Triangle)
    (wt : Array Nat) (maxSum : Int) (br bi P : Array Int) :
    Nat → Array (Array Int) → Option MarkedGram.ZRow
  | 0, _ => none
  | n + 1, V =>
    let V' := fxSweepDim dim P V
    let step := 64 - n
    if step == 2 || step == 4 || step == 8 || step == 16 || step == 32 || step == 64 then
      let d := fxPhasesDim dim P V' wt
      if fxPin17Ok maxSum br bi d &&
          MarkedGram.pinCheck (MarkedGram.responseFee w narrowed wt) wt.size d then
        some d
      else fxSweepLoop dim w narrowed wt maxSum br bi P n V'
    else fxSweepLoop dim w narrowed wt maxSum br bi P n V'

private theorem fxSweepLoop_sound {dim : Nat} {w : Rings.RingMesh.Code 11}
    {narrowed : List MarkedLayout.Triangle} {wt : Array Nat} {maxSum : Int}
    {br bi P : Array Int} {n : Nat} {V : Array (Array Int)} {d : MarkedGram.ZRow}
    (h : fxSweepLoop dim w narrowed wt maxSum br bi P n V = some d) :
    MarkedGram.pinCheck (MarkedGram.responseFee w narrowed wt) wt.size d = true := by
  induction n generalizing V with
  | zero => cases h
  | succ k ih =>
    unfold fxSweepLoop at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hok
        obtain rfl := Option.some.inj h
        exact (Bool.and_eq_true_iff.mp hok).2
      · exact ih h
    · exact ih h

def fxTryWeights (w : Rings.RingMesh.Code 11) (narrowed : List MarkedLayout.Triangle)
    (wt : Array Nat) (pin : Array Int) (pinDen : Nat) : Bool :=
  let (br, bi, P, maxSum) := fxBase47P w narrowed wt
  let pinOk :=
    if pin.size == 17 then
      let dPin := MarkedGram.center wt (pin.map fun x => x * (MarkedGram.grid : Int) / (pinDen : Int))
      fxPin17Ok maxSum br bi dPin && MarkedGram.pinCheck (MarkedGram.responseFee w narrowed wt) wt.size dPin
    else false
  if pinOk then true
  else
    match fxSweepLoop 2 w narrowed wt maxSum br bi P 64 fxSeed2 with
    | some _ => true
    | none => (fxSweepLoop 8 w narrowed wt maxSum br bi P 64 fxSeed8).isSome

private theorem fxTryWeights_sound {w : Rings.RingMesh.Code 11}
    {narrowed : List MarkedLayout.Triangle} {wt : Array Nat} {pin : Array Int} {pinDen : Nat}
    (h : fxTryWeights w narrowed wt pin pinDen = true) :
    MarkedFinite.rodClosed w narrowed := by
  unfold fxTryWeights at h
  dsimp only at h
  set res := fxBase47P w narrowed wt
  cases h2 : fxSweepLoop 2 w narrowed wt res.2.2.2 res.1 res.2.1 res.2.2.1 64 fxSeed2 with
  | some d => exact ⟨wt, d, fxSweepLoop_sound h2⟩
  | none =>
    cases hp : (pin.size == 17) with
    | true =>
      have hpin := h
      simp only [hp, ↓reduceIte] at hpin
      split at hpin
      · rename_i hok
        exact ⟨wt, _, (Bool.and_eq_true_iff.mp hok).2⟩
      · simp only [h2] at hpin
        cases h8 : fxSweepLoop 8 w narrowed wt res.2.2.2 res.1 res.2.1 res.2.2.1 64 fxSeed8 with
        | none => simp [h8] at hpin
        | some d => exact ⟨wt, d, fxSweepLoop_sound h8⟩
    | false =>
      have hpin := h
      simp only [hp, Bool.false_eq_true, ↓reduceIte, h2] at hpin
      cases h8 : fxSweepLoop 8 w narrowed wt res.2.2.2 res.1 res.2.1 res.2.2.1 64 fxSeed8 with
      | none => simp [h8] at hpin
      | some d => exact ⟨wt, d, fxSweepLoop_sound h8⟩

def quoteWeights (baseT groups : Array Nat) (q : MarkedQuotes.Quote) : Array Nat :=
  if q.individual.size == 157 then q.individual
  else (baseT.zip groups).map fun (p, grp) =>
    let n := p * q.multipliers.getD grp q.groupDen
    (2 * n * 1024 + 2048 * q.groupDen) / (2 * 2048 * q.groupDen)

def fxTryCands (w : Rings.RingMesh.Code 11) (narrowed : List MarkedLayout.Triangle)
    (baseT groups : Array Nat) : List MarkedQuotes.Quote → Bool
  | [] => false
  | q :: qs =>
    if q.individual.size != 157 && q.multipliers.isEmpty && q.pin.isEmpty then
      fxTryCands w narrowed baseT groups qs
    else
      let wt := quoteWeights baseT groups q
      if fxTryWeights w narrowed wt q.pin q.pinDen then true
      else fxTryCands w narrowed baseT groups qs

private theorem fxTryCands_sound {w : Rings.RingMesh.Code 11}
    {narrowed : List MarkedLayout.Triangle} {baseT groups : Array Nat}
    {qs : List MarkedQuotes.Quote} (h : fxTryCands w narrowed baseT groups qs = true) :
    MarkedFinite.rodClosed w narrowed := by
  induction qs with
  | nil => cases h
  | cons q qs ih =>
    unfold fxTryCands at h
    dsimp only at h
    split at h
    · exact ih h
    · split at h
      · rename_i hok
        exact fxTryWeights_sound hok
      · exact ih h

def fxTryPinOnly (w : Rings.RingMesh.Code 11) (narrowed : List MarkedLayout.Triangle)
    (baseT groups : Array Nat) : List MarkedQuotes.Quote → Bool
  | [] => false
  | q :: qs =>
    if q.pin.size != 17 then
      fxTryPinOnly w narrowed baseT groups qs
    else
      let wt := quoteWeights baseT groups q
      let (br, bi, _, maxSum) := fxBase47P w narrowed wt
      let dPin := MarkedGram.center wt (q.pin.map fun x => x * (MarkedGram.grid : Int) / (q.pinDen : Int))
      if fxPin17Ok maxSum br bi dPin && MarkedGram.pinCheck (MarkedGram.responseFee w narrowed wt) wt.size dPin then true
      else fxTryPinOnly w narrowed baseT groups qs

private theorem fxTryPinOnly_sound {w : Rings.RingMesh.Code 11}
    {narrowed : List MarkedLayout.Triangle} {baseT groups : Array Nat}
    {qs : List MarkedQuotes.Quote} (h : fxTryPinOnly w narrowed baseT groups qs = true) :
    MarkedFinite.rodClosed w narrowed := by
  induction qs with
  | nil => cases h
  | cons q qs ih =>
    unfold fxTryPinOnly at h
    dsimp only at h
    split at h
    · exact ih h
    · split at h
      · rename_i hok
        exact ⟨_, _, (Bool.and_eq_true_iff.mp hok).2⟩
      · exact ih h

def paidFast (w : Rings.RingMesh.Code 11) (narrowed : List MarkedLayout.Triangle) : Bool :=
  let edges := MarkedLayout.rods w narrowed
  let baseT := MarkedRoles.tariffs MarkedBook.book edges
  let wt0 := baseT.map fun p => (p + 1) / 2
  let (br0, bi0, P0, maxSum0) := fxBase47P w narrowed wt0
  match fxSweepLoop 2 w narrowed wt0 maxSum0 br0 bi0 P0 64 fxSeed2 with
  | some _ => true
  | none =>
    let adj := MarkedRoles.adjacency edges
    let groups := edges.toArray.map (MarkedRoles.group adj w)
    let cands := MarkedSharedQuotes.candidates w
    if fxTryPinOnly w narrowed baseT groups cands then true
    else if (fxSweepLoop 8 w narrowed wt0 maxSum0 br0 bi0 P0 64 fxSeed8).isSome then true
    else fxTryCands w narrowed baseT groups cands

private theorem paidFast_sound {w : Rings.RingMesh.Code 11}
    {narrowed : List MarkedLayout.Triangle} (h : paidFast w narrowed = true) :
    MarkedFinite.rodClosed w narrowed := by
  unfold paidFast at h
  dsimp only at h
  set edges := MarkedLayout.rods w narrowed
  set baseT := MarkedRoles.tariffs MarkedBook.book edges
  set wt0 := baseT.map fun p => (p + 1) / 2
  set res := fxBase47P w narrowed wt0
  cases h2 : fxSweepLoop 2 w narrowed wt0 res.2.2.2 res.1 res.2.1 res.2.2.1 64 fxSeed2 with
  | some _ => exact ⟨wt0, _, fxSweepLoop_sound h2⟩
  | none =>
    simp only [h2] at h
    split at h
    · rename_i hpin
      exact fxTryPinOnly_sound hpin
    · split at h
      · rename_i h8
        cases h8' : fxSweepLoop 8 w narrowed wt0 res.2.2.2 res.1 res.2.1 res.2.2.1 64 fxSeed8 with
        | none => simp [h8'] at h8
        | some d => exact ⟨wt0, d, fxSweepLoop_sound h8'⟩
      · exact fxTryCands_sound h

/-- Recursive degree/energy screen across rotation indices `u < 11`. -/
def goDeg (innerArr siteOfU : Array Nat) (packed : UInt32) (u : Nat) (has5 : Bool) (en : Int) : Bool :=
  if u < 11 then
    let j := siteOfU.getD u 0
    let dg := innerArr.getD j 0 + 1 + unpackAt packed u
    if dg < 4 || dg > 10 then false
    else
      let en' := en + devSqArr.getD dg 0
      if en' > 21 then false
      else goDeg innerArr siteOfU packed (u + 1) (has5 || dg ≤ 5) en'
  else has5
termination_by 11 - u

/-- Prefix sum of widths before shell site `eVal`. -/
def prefBefore (widths11 : Array Nat) (eVal j acc : Nat) : Nat :=
  if j < 11 then
    if j == eVal then acc
    else prefBefore widths11 eVal (j + 1) (acc + widths11.getD j 0)
  else acc
termination_by 11 - j

/-- Extract packed 11 widths from `undoU`. -/
@[inline] def fastWidths11 (undoU : Array Nat) (packed : UInt32) : Array Nat :=
  Array.ofFn fun j : Fin 11 => unpackAt packed (undoU.getD j.val 0)

/-- Build 13 site degrees from `innerArr`, `widths11`, and deep vertex degrees. -/
@[inline] def fastDegs13 (innerArr widths11 : Array Nat) (deep0 deep1 : Nat) : Array Nat :=
  Array.ofFn fun i : Fin 13 =>
    if _ : i.val < 11 then innerArr.getD i.val 0 + 1 + widths11.getD i.val 0
    else if i.val == 11 then deep0 else deep1

def tipFitsFast (fs : ZeroTaxAtlas.Cells) (deb jnt : ℚ) (s : Rings.RingMesh.Motion 11)
    (w : Rings.RingMesh.Code 11) (r : MarkedEarRows.Price) : Bool :=
  MarkedEarWords.fits w r &&
    decide ((r.tip = 0 ∨ MarkedTipMarket.shellCell s (r.tip - 1) ∈ fs) ∧
      (r.baseTax : ℚ) / r.taxUnit ≤ deb ∧ (r.collarTax : ℚ) / r.taxUnit ≤ jnt)

def availableFast (fs : ZeroTaxAtlas.Cells) (deb jnt : ℚ) (s : Rings.RingMesh.Motion 11)
    (w : Rings.RingMesh.Code 11) (r : MarkedEarRows.Price) : Bool :=
  tipFitsFast fs deb jnt s w r ||
    (Three.MarkedThreeLayer.reversible w && tipFitsFast fs deb jnt (MarkedReverse.flip s) w r)

def areaPaidFast (fs : ZeroTaxAtlas.Cells) (deb jnt : ℚ) (d : Rings.RingMesh.Motion 11)
    (w : Rings.RingMesh.Code 11) : Bool :=
  (MarkedFinite.index.getD (spelling w) []).any
    (fun j => MarkedFinite.rates[j]?.any (availableFast fs deb jnt d w))

theorem areaPaidFast_eq (fs : ZeroTaxAtlas.Cells) (d : Rings.RingMesh.Motion 11) (w : Rings.RingMesh.Code 11) :
    areaPaidFast fs
      (DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (ZeroTaxAtlas.find 11 fs)).val)
      (DiskCovering.N30.Lower.B17.BareCollar.joint (ZeroTaxAtlas.find 11 fs)) d w =
      MarkedFinite.areaPaid fs d w := rfl

def boxHit (cumul : List Nat) (p : Three.MarkedThreeQuote.Rate) : Bool :=
  cumul.zipIdx.all (fun (x, j) => decide (p.box.lo.getD j 100 ≤ x && x ≤ p.box.hi.getD j 0))

private theorem list_filterMap_any_rate (arr : Array Three.MarkedThreeQuote.Rate)
    (xs : List Nat) (f g : Three.MarkedThreeQuote.Rate → Bool) :
    (xs.filterMap fun i =>
      match arr[i]? with
      | some p => if f p then some p else none
      | none => none).any g =
      xs.any (fun i => arr[i]?.any fun p => f p && g p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.any_cons]
    cases h_arr : arr[x]? with
    | none => simp only [Option.any_none, Bool.false_or]; exact ih
    | some p =>
      cases hf : f p <;> simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
        Bool.false_and, List.any_cons, Option.any_some, Bool.false_or, ih]

def acceptedFast (v : List Nat) : Bool :=
  let idx := Eleven.MarkedElevenFront.indices v
  if idx.isEmpty then false
  else
    let r := Bare.MarkedBareBox.blank v
    let cumul := (List.ofFn (Rings.RingMesh.advance (r.word (k := 11)))).scanl (· + ·) 0
    let boxHits := idx.filterMap fun i =>
      match Eleven.MarkedElevenFront.rates[i]? with
      | some p => if boxHit cumul p then some p else none
      | none => none
    if boxHits.isEmpty then false
    else if !decide (MarkedEarChart.genuine (k := 11) r ∧ MarkedEarSwitch.labeled r 11) then false
    else
      let edges := (r.mesh 11).edges
      boxHits.any fun p => (Three.MarkedThreeQuote.pathsFor 11 p).all (ZeroPaths.fits edges)

theorem acceptedFast_eq (v : List Nat) :
    acceptedFast v = Eleven.MarkedElevenFront.accepted v := by
  unfold acceptedFast Eleven.MarkedElevenFront.accepted
  dsimp only
  set idx := Eleven.MarkedElevenFront.indices v
  set r := Bare.MarkedBareBox.blank v
  set cumul := (List.ofFn (Rings.RingMesh.advance (r.word (k := 11)))).scanl (· + ·) 0
  have h_acc : ∀ p : Three.MarkedThreeQuote.Rate,
      Three.MarkedThreeQuote.acceptsFor 11 v p =
        (boxHit cumul p && decide (MarkedEarChart.genuine (k := 11) r ∧ MarkedEarSwitch.labeled r 11) &&
          (Three.MarkedThreeQuote.pathsFor 11 p).all (ZeroPaths.fits (r.mesh 11).edges)) :=
    fun _ => rfl
  split_ifs with hidx hbh hgl
  · rw [List.isEmpty_iff.mp hidx]; rfl
  · have hfm := list_filterMap_any_rate Eleven.MarkedElevenFront.rates idx (boxHit cumul)
      (fun p => (Three.MarkedThreeQuote.pathsFor 11 p).all (ZeroPaths.fits (r.mesh 11).edges))
    have hbh_nil : (idx.filterMap fun i =>
        match Eleven.MarkedElevenFront.rates[i]? with
        | some p => if boxHit cumul p then some p else none
        | none => none) = [] := List.isEmpty_iff.mp hbh
    rw [hbh_nil, List.any_nil] at hfm
    symm
    rw [List.any_eq_false]
    intro i hi
    have hfm_i := (List.any_eq_false.mp hfm.symm) i hi
    cases hr : Eleven.MarkedElevenFront.rates[i]? with
    | none => simp
    | some p =>
      simp only [hr, Option.any_some] at hfm_i ⊢
      rw [h_acc p]
      cases hbc : boxHit cumul p <;> simp_all
  · simp only [Bool.not_eq_true'] at hgl
    symm
    rw [List.any_eq_false]
    intro i _
    cases hr : Eleven.MarkedElevenFront.rates[i]? with
    | none => simp
    | some p =>
      simp only [Option.any_some]
      rw [h_acc p, hgl]
      simp
  · have hgl' : decide (MarkedEarChart.genuine (k := 11) r ∧ MarkedEarSwitch.labeled r 11) = true := by
      revert hgl
      cases decide (MarkedEarChart.genuine (k := 11) r ∧ MarkedEarSwitch.labeled r 11) <;> simp
    have hfm := list_filterMap_any_rate Eleven.MarkedElevenFront.rates idx (boxHit cumul)
      (fun p => (Three.MarkedThreeQuote.pathsFor 11 p).all (ZeroPaths.fits (r.mesh 11).edges))
    refine hfm.trans ?_
    congr 1; funext i
    cases Eleven.MarkedElevenFront.rates[i]? with
    | none => simp
    | some p =>
      simp only [Option.any_some]
      rw [h_acc p, hgl']
      simp [Bool.and_true]

/-- Check one packed `(letters, packed)` entry in direction `d` on model `m`. -/
def checkEntryFast (m : Fin 664) (fs : ZeroTaxAtlas.Cells) (deb jnt : ℚ) (d : Rings.RingMesh.Motion 11)
    (F : MarkedPrepared.Frame) (narrowed : List MarkedLayout.Triangle)
    (ft : Array FastTile) (tbl : Array (Option Int))
    (ftM : Array FastTile) (tblM : Array (Option Int))
    (innerArr siteOfU undoU : Array Nat) (deep0 deep1 : Nat)
    (adjPairs : List (Nat × Nat))
    (cutsU : List (Bool × Bool × Nat × Nat × Nat × Nat))
    (eVal : Nat) (eDeep : Int)
    (letters : List Nat) (packed : UInt32) : Bool :=
  if !(goDeg innerArr siteOfU packed 0 (deep0 ≤ 5 || deep1 ≤ 5) eDeep) then true
  else if !(cutsU.all fun (q, inSpan, u0, u1, u2, u3) =>
    let s0 := unpackAt packed u0
    let s1 := unpackAt packed u1
    let s2 := unpackAt packed u2
    if q then
      let s3 := unpackAt packed u3
      2 ≤ s0 + s1 + s2 + s3 && s0 + s1 + s2 + s3 ≤ 4 && 2 ≤ s1 + s2
    else
      s0 + s1 + s2 ≤ 6 && (!inSpan || s0 + s1 + s2 ≤ 4)) then true
  else
    let widths11 := fastWidths11 undoU packed
    let degs13 := fastDegs13 innerArr widths11 deep0 deep1
    if !(adjPairs.all fun (a, b2) => !(degs13.getD a 0 == 4 && degs13.getD b2 0 == 4)) then true
    else
      let wd0 := unpackAt packed 0
      let earTip := if d.back then wd0 - 1 else 0
      let ePos := prefBefore widths11 eVal 0 0 + earTip
      if oneEarRejectsFast ft tbl degs13 widths11 ePos then true
      else if markedRejectsFast ftM tblM degs13 widths11 ePos then true
      else
        let w := digits letters
        if areaPaidFast fs deb jnt d w then true
        else if !Three.MarkedThreeWindow.possible 11 letters then true
        else if !MarkedPrepared.angles F.faces w then true
        else if acceptedFast letters then true
        else if paidFast w narrowed then true
        else
          let mn := ZeroElevenBase.native m
          let v := Center.MarkedCenterWord.read d w
          !Center.MarkedCenterStars.admits mn d w ||
          !MarkedIncidence.feasible m v ||
          !MarkedPrepared.cheap (MarkedPrepared.center m) v

/-- Fast boolean verifier for model `m` over `buckets11`. -/
def closedModelFast (m : Fin 664) (buckets : Array (Array (List Nat × UInt32))) : Bool :=
  let mn := ZeroElevenBase.native m
  if coverage profiles mn true then true
  else
    let g := ElevenCatalog.base mn
    let deep0 := g.inner (.inr 0)
    let deep1 := g.inner (.inr 1)
    let eDeep := devSqArr.getD deep0 0 + devSqArr.getD deep1 0
    if !(4 ≤ deep0 && deep0 ≤ 10 && 4 ≤ deep1 && deep1 ≤ 10 && eDeep ≤ 21) then true
    else
      let zeros := (MarkedIncidence.zeroIndex.get m).get
      let fs := ZeroTaxAtlas.eleven m
      let taxIdx := ZeroTaxAtlas.find 11 fs
      let deb := DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare taxIdx).val
      let jnt := DiskCovering.N30.Lower.B17.BareCollar.joint taxIdx
      let cuts := Model.ZeroCutWords.chords fs
      let innerArr := Array.ofFn fun j : Fin 11 => g.inner (.inl j)
      let adjPairs := (ZeroElevenBase.adjEdges m).map fun p => (p.1.val, p.2.val)
      let ft := buildFastTiles FullStarRates.oneEar m
      let ftM := buildFastTiles FullStarRates.marked m
      if !modelTilesOk m ft || !modelMarkedTilesOk m ftM then false
      else
        let tbl := buildTileTable ft
        let tblM := buildTileTableM ftM
        MarkedFinite.directions.all fun d =>
          let e := d.site 0
          if !(cuts.all fun (s, q) => !q || decide (e ∈ Model.ZeroCutWords.sites s true)) then true
          else
            let badMask := zeros.foldl (fun bm j =>
              let u := Center.MarkedCenterWord.undo d j
              if u.val > 0 then bm ||| (1 <<< (u.val - 1)) else bm) 0
            let badMask := (List.finRange 11).foldl (fun bm u =>
              let j := d.site u
              if u.val > 0 && innerArr.getD j.val 0 == 2 then bm ||| (1 <<< (u.val - 1)) else bm) badMask
            let siteOfU := Array.ofFn fun u : Fin 11 => (d.site u).val
            let undoU := Array.ofFn fun j : Fin 11 => (Center.MarkedCenterWord.undo d j).val
            let cutsU := cuts.map fun (s, q) =>
              (q, decide (e ∈ Model.ZeroCutWords.sites s q),
                (Center.MarkedCenterWord.undo d s).val,
                (Center.MarkedCenterWord.undo d (s + 1)).val,
                (Center.MarkedCenterWord.undo d (s + 2)).val,
                (Center.MarkedCenterWord.undo d (s + 3)).val)
            let F := MarkedPrepared.frame fs d
            let narrowed := F.faces.map Eleven.MarkedElevenTail.narrow
            (List.finRange 1024).all fun zm =>
              if (zm.val &&& badMask) != 0 then true
              else
                (buckets.getD zm.val #[]).all fun (letters, packed) =>
                  checkEntryFast m fs deb jnt d F narrowed ft tbl ftM tblM innerArr siteOfU undoU deep0 deep1 adjPairs cutsU
                    e.val eDeep letters packed

/-! ### Kernel Soundness Proofs -/

private theorem mem_foldl_modify {xs : List (List Nat)} (b0 : Array (Array (List Nat × UInt32)))
    (hb0 : b0.size = 1024) (hzm : ∀ l ∈ xs, (packWord l).2 < 1024)
    {l : List Nat} (hl : l ∈ xs) :
    (l, (packWord l).1) ∈
      (xs.foldl (fun b l' =>
        b.modify (packWord l').2 (fun arr => arr.push (l', (packWord l').1))) b0).getD (packWord l).2 #[] := by
  have hx := hzm l hl
  suffices hgen : ∀ (xs : List (List Nat)) (b : Array (Array (List Nat × UInt32))),
      b.size = 1024 → (∀ l' ∈ xs, (packWord l').2 < 1024) →
      (l ∈ xs ∨ ∃ h : (packWord l).2 < b.size, (l, (packWord l).1) ∈ b[(packWord l).2]'h) →
      ∃ h : (packWord l).2 <
          (xs.foldl (fun b l' => b.modify (packWord l').2 (fun arr => arr.push (l', (packWord l').1))) b).size,
        (l, (packWord l).1) ∈
          (xs.foldl (fun b l' => b.modify (packWord l').2 (fun arr => arr.push (l', (packWord l').1))) b)[(packWord l).2]'h by
    obtain ⟨hsz, hm⟩ := hgen xs b0 hb0 hzm (Or.inl hl)
    change (l, (packWord l).1) ∈
      if h : (packWord l).2 < _ then _ else #[]
    split_ifs
    exact hm
  intro ys
  induction ys with
  | nil =>
    intro b hb _ hor
    rcases hor with hnil | ⟨h, hm⟩
    · cases hnil
    · exact ⟨h, hm⟩
  | cons y ys ih =>
    intro b hb hyzm hor
    simp only [List.foldl_cons]
    apply ih _ (by simp [hb]) (fun l' hm => hyzm l' (by simp [hm]))
    have hy : (packWord y).2 < 1024 := hyzm y (by simp)
    rcases hor with hmem | ⟨hsz, hm⟩
    · rcases List.mem_cons.mp hmem with hhead | htail
      · right
        have hlt : (packWord l).2 < (b.modify (packWord y).2 (fun arr => arr.push (y, (packWord y).1))).size := by
          simp [hb, hx]
        refine ⟨hlt, ?_⟩
        rw [Array.getElem_modify hlt]
        simp only [hhead, ↓reduceIte, Array.mem_push, or_true]
      · left; exact htail
    · right
      have hlt : (packWord l).2 < (b.modify (packWord y).2 (fun arr => arr.push (y, (packWord y).1))).size := by
        simp [hb, hx]
      refine ⟨hlt, ?_⟩
      rw [Array.getElem_modify hlt]
      split_ifs
      · simp [Array.mem_push]; exact Or.inl hm
      · exact hm

private theorem undo_site (d : Rings.RingMesh.Motion 11) (u : ElevenGraph.Rim) :
    Center.MarkedCenterWord.undo d (d.site u) = u := by
  simp only [Center.MarkedCenterWord.undo, Rings.RingMesh.Motion.site]
  cases d.back <;> simp

private theorem site_undo (d : Rings.RingMesh.Motion 11) (j : ElevenGraph.Rim) :
    d.site (Center.MarkedCenterWord.undo d j) = j := by
  simp only [Center.MarkedCenterWord.undo, Rings.RingMesh.Motion.site]
  cases d.back <;> simp

private theorem site_inj (d : Rings.RingMesh.Motion 11) {u v : ElevenGraph.Rim} (h : d.site u = d.site v) : u = v := by
  have := congrArg (Center.MarkedCenterWord.undo d) h
  simpa only [undo_site] using this

private theorem widthAt_read_site (d : Rings.RingMesh.Motion 11) (w : Rings.RingMesh.Code 11)
    (_h0 : w.ear = some (0, 0)) (u : ElevenGraph.Rim) :
    ElevenWord.widthAt (Center.MarkedCenterWord.read d w) (d.site u) =
      if u.val = 0 then (w.step u).val - 1 else (w.step u).val := by
  simp only [ElevenWord.widthAt, ElevenWord.advance, ElevenWord.fee, Center.MarkedCenterWord.read]
  rw [undo_site]
  by_cases hu : u = 0
  · subst hu; simp
  · have hne : d.site u ≠ d.site 0 := fun h => hu (site_inj d h)
    have hval : u.val ≠ 0 := fun h => hu (Fin.ext h)
    simp [hne, hval]

private theorem devSqArr_eq (x : Fin 15) :
    devSqArr.getD x.val 0 = ((x.val : Int) - 6) * ((x.val : Int) - 6) := by
  decide +revert

private theorem devSq_nonneg (x : Nat) : 0 ≤ devSqArr.getD x 0 := by
  by_cases hx : x < 15
  · rw [devSqArr_eq ⟨x, hx⟩]
    exact mul_self_nonneg ((x : Int) - 6)
  · have hsz : ¬ x < devSqArr.size := by simpa [devSqArr] using hx
    simp [Array.getD, hsz]

private theorem energy_eq_sum_devSq (c : MarkedPrepared.Center) (v : ElevenWord.Code)
    (hbound : ∀ i : Fin 13, 4 ≤ MarkedPrepared.degree c v (ZeroTaxOriginal.decode i) ∧
      MarkedPrepared.degree c v (ZeroTaxOriginal.decode i) ≤ 10) :
    (CurvatureMass.energy fun i =>
      ⟨min 9 (MarkedPrepared.degree c v (ZeroTaxOriginal.decode i) - 4), by omega⟩) =
    (∑ j : ElevenGraph.Rim, devSqArr.getD (MarkedPrepared.degree c v (.inl j)) 0) +
      devSqArr.getD (c.deep.get 0) 0 + devSqArr.getD (c.deep.get 1) 0 := by
  have term_eq (i : Fin 13) :
      CurvatureMass.deviation ⟨min 9 (MarkedPrepared.degree c v (ZeroTaxOriginal.decode i) - 4), by omega⟩ ^ 2 =
      devSqArr.getD (MarkedPrepared.degree c v (ZeroTaxOriginal.decode i)) 0 := by
    obtain ⟨hlo, hhi⟩ := hbound i
    set dg := MarkedPrepared.degree c v (ZeroTaxOriginal.decode i)
    have hlt15 : dg < 15 := by omega
    rw [devSqArr_eq ⟨dg, hlt15⟩]
    simp only [CurvatureMass.deviation, FullStarPolygon.degree, sq]
    have hex : (↑(4 + min 9 (dg - 4)) : Int) - 6 = (dg : Int) - 6 := by omega
    rw [hex]
  simp only [CurvatureMass.energy, term_eq]
  let e : ElevenGraph.Vertex ≃ Fin 13 :=
    ⟨ZeroElevenBase.slot, ZeroTaxOriginal.decode, slot_decode_bij.2, slot_decode_bij.1⟩
  have hsum_e : (∑ i : Fin 13, devSqArr.getD (MarkedPrepared.degree c v (ZeroTaxOriginal.decode i)) 0) =
      ∑ x : ElevenGraph.Vertex, devSqArr.getD (MarkedPrepared.degree c v x) 0 :=
    (Equiv.sum_comp e.symm (fun x => devSqArr.getD (MarkedPrepared.degree c v x) 0)).symm
  rw [hsum_e, Fintype.sum_sum_type]
  have h0 : MarkedPrepared.degree c v (.inr 0) = c.deep.get 0 := rfl
  have h1 : MarkedPrepared.degree c v (.inr 1) = c.deep.get 1 := rfl
  rw [Fin.sum_univ_two, h0, h1, add_assoc]

private theorem bit_and_or_ne_zero (a b k : Nat) (h : a &&& (b ||| (1 <<< k)) ≠ 0) :
    a &&& b ≠ 0 ∨ (a >>> k) &&& 1 = 1 := by
  rw [Nat.and_or_distrib_left] at h
  by_cases hb : a &&& b = 0
  · right
    rw [hb, Nat.zero_or] at h
    by_contra hc
    have hne0 : (a &&& (1 <<< k)) ≠ 0 := h
    apply hne0
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hm : k ≤ m
    · by_cases heq : m = k
      · subst heq
        have ha : a.testBit m = false := by
          by_contra ha'
          have hba : a.testBit m = true := Bool.eq_true_of_not_eq_false ha'
          have h1 : (a >>> m) &&& 1 = 1 := by
            rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
            simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hba
          exact hc h1
        simp [ha]
      · have hlt1 : 1 < 2 ^ (m - k) := Nat.one_lt_two_pow (by omega)
        have htb1 : (1 : Nat).testBit (m - k) = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt1]
        simp [hm, htb1]
    · simp [hm]
  · left; exact hb

private def lePair (p q : Int × Int) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

private theorem sort2_perm (a0 b0 a1 b1 : Int) :
    let p := if a0 < a1 || (a0 == a1 && b0 ≤ b1) then (a0, b0, a1, b1) else (a1, b1, a0, b0)
    [(p.1, p.2.1), (p.2.2.1, p.2.2.2)].Perm [(a0, b0), (a1, b1)] := by
  split_ifs
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _

private theorem sort2_le (a0 b0 a1 b1 : Int) :
    let p := if a0 < a1 || (a0 == a1 && b0 ≤ b1) then (a0, b0, a1, b1) else (a1, b1, a0, b0)
    lePair (p.1, p.2.1) (p.2.2.1, p.2.2.2) := by
  split_ifs with h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_and] at h
    simp only [lePair]; omega

private theorem sortPairs_perm (a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 : Int)
    (h : sortPairs a0 b0 a1 b1 a2 b2 = (c0, d0, c1, d1, c2, d2)) :
    [(c0, d0), (c1, d1), (c2, d2)].Perm [(a0, b0), (a1, b1), (a2, b2)] := by
  dsimp only [sortPairs] at h
  have p1 := sort2_perm a0 b0 a1 b1
  set s1 := if a0 < a1 || (a0 == a1 && b0 ≤ b1) then (a0, b0, a1, b1) else (a1, b1, a0, b0)
  have p2 := sort2_perm s1.2.2.1 s1.2.2.2 a2 b2
  set s2 := if s1.2.2.1 < a2 || (s1.2.2.1 == a2 && s1.2.2.2 ≤ b2) then (s1.2.2.1, s1.2.2.2, a2, b2) else (a2, b2, s1.2.2.1, s1.2.2.2)
  have p3 := sort2_perm s1.1 s1.2.1 s2.1 s2.2.1
  set s3 := if s1.1 < s2.1 || (s1.1 == s2.1 && s1.2.1 ≤ s2.2.1) then (s1.1, s1.2.1, s2.1, s2.2.1) else (s2.1, s2.2.1, s1.1, s1.2.1)
  cases h
  have q1 : [(s1.1, s1.2.1), (s1.2.2.1, s1.2.2.2), (a2, b2)].Perm [(a0, b0), (a1, b1), (a2, b2)] :=
    List.Perm.append_right [(a2, b2)] p1
  have q2 : [(s1.1, s1.2.1), (s2.1, s2.2.1), (s2.2.2.1, s2.2.2.2)].Perm [(s1.1, s1.2.1), (s1.2.2.1, s1.2.2.2), (a2, b2)] :=
    List.Perm.cons _ p2
  have q3 : [(s3.1, s3.2.1), (s3.2.2.1, s3.2.2.2), (s2.2.2.1, s2.2.2.2)].Perm [(s1.1, s1.2.1), (s2.1, s2.2.1), (s2.2.2.1, s2.2.2.2)] :=
    List.Perm.append_right [(s2.2.2.1, s2.2.2.2)] p3
  exact q3.trans (q2.trans q1)

private theorem sortPairs_sorted (a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 : Int)
    (h : sortPairs a0 b0 a1 b1 a2 b2 = (c0, d0, c1, d1, c2, d2)) :
    lePair (c0, d0) (c1, d1) ∧ lePair (c1, d1) (c2, d2) := by
  dsimp only [sortPairs] at h
  set s1 := if a0 < a1 || (a0 == a1 && b0 ≤ b1) then (a0, b0, a1, b1) else (a1, b1, a0, b0)
  have h12 := sort2_le s1.2.2.1 s1.2.2.2 a2 b2
  set s2 := if s1.2.2.1 < a2 || (s1.2.2.1 == a2 && s1.2.2.2 ≤ b2) then (s1.2.2.1, s1.2.2.2, a2, b2) else (a2, b2, s1.2.2.1, s1.2.2.2)
  have h23 := sort2_le s1.1 s1.2.1 s2.1 s2.2.1
  set s3 := if s1.1 < s2.1 || (s1.1 == s2.1 && s1.2.1 ≤ s2.2.1) then (s1.1, s1.2.1, s2.1, s2.2.1) else (s2.1, s2.2.1, s1.1, s1.2.1)
  cases h
  refine ⟨h23, ?_⟩
  have htr {x y z : Int × Int} (ha : lePair x y) (hb : lePair y z) : lePair x z := by
    simp only [lePair] at *; omega
  have hp2 := sort2_perm s1.2.2.1 s1.2.2.2 a2 b2
  dsimp only [s3]
  split_ifs with hc
  · exact h12
  · have h1_le : lePair (s1.1, s1.2.1) (s2.2.2.1, s2.2.2.2) := by
      have hs1 := sort2_le a0 b0 a1 b1
      have hsub : lePair (s1.1, s1.2.1) (s1.2.2.1, s1.2.2.2) := hs1
      have hge : lePair (s1.2.2.1, s1.2.2.2) (s2.2.2.1, s2.2.2.2) := by
        by_cases hc2 : s1.2.2.1 < a2 || (s1.2.2.1 == a2 && s1.2.2.2 ≤ b2)
        · simp only [s2, hc2, ↓reduceIte]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
          exact hc2
        · simp only [s2, hc2, Bool.false_eq_true, ↓reduceIte, lePair]
          exact Or.inr ⟨trivial, le_rfl⟩
      exact htr hsub hge
    exact h1_le

private theorem perm3_cases {α : Type*} {r0 r1 r2 e0 e1 e2 : α}
    (hp : [r0, r1, r2].Perm [e0, e1, e2]) :
    (r0 = e0 ∧ r1 = e1 ∧ r2 = e2) ∨
    (r0 = e0 ∧ r1 = e2 ∧ r2 = e1) ∨
    (r0 = e1 ∧ r1 = e0 ∧ r2 = e2) ∨
    (r0 = e1 ∧ r1 = e2 ∧ r2 = e0) ∨
    (r0 = e2 ∧ r1 = e0 ∧ r2 = e1) ∨
    (r0 = e2 ∧ r1 = e1 ∧ r2 = e0) := by
  have hm0 : r0 ∈ [e0, e1, e2] := hp.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl
  · have hp2 : [r1, r2].Perm [e1, e2] := (List.perm_cons r0).mp hp
    have hmem2 : r1 = e1 ∨ r1 = e2 := by
      simpa [List.mem_cons, List.mem_singleton] using hp2.mem_iff.mp (by simp)
    rcases hmem2 with heq1 | heq2
    · rw [heq1] at hp2
      have : r2 = e2 := by simpa using (List.perm_cons e1).mp hp2
      exact Or.inl ⟨rfl, heq1, this⟩
    · rw [heq2] at hp2
      have : r2 = e1 := by
        have hp3 := (List.Perm.swap e1 e2 []).trans hp2.symm
        exact ((List.cons.inj (List.singleton_perm.mp ((List.perm_cons e2).mp hp3))).1).symm
      exact Or.inr (Or.inl ⟨rfl, heq2, this⟩)
  · have hp2 : [r1, r2].Perm [e0, e2] := (List.perm_cons r0).mp (hp.trans (List.Perm.swap _ _ _))
    have hmem2 : r1 = e0 ∨ r1 = e2 := by
      simpa [List.mem_cons, List.mem_singleton] using hp2.mem_iff.mp (by simp)
    rcases hmem2 with heq1 | heq2
    · rw [heq1] at hp2
      have : r2 = e2 := by simpa using (List.perm_cons e0).mp hp2
      exact Or.inr (Or.inr (Or.inl ⟨rfl, heq1, this⟩))
    · rw [heq2] at hp2
      have : r2 = e0 := by
        have hp3 := (List.Perm.swap e0 e2 []).trans hp2.symm
        exact ((List.cons.inj (List.singleton_perm.mp ((List.perm_cons e2).mp hp3))).1).symm
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, heq2, this⟩)))
  · have hp2 : [r1, r2].Perm [e0, e1] := by
      have hsw : [e0, e1, r0].Perm [r0, e0, e1] :=
        (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      exact (List.perm_cons r0).mp (hp.trans hsw)
    have hmem2 : r1 = e0 ∨ r1 = e1 := by
      simpa [List.mem_cons, List.mem_singleton] using hp2.mem_iff.mp (by simp)
    rcases hmem2 with heq1 | heq2
    · rw [heq1] at hp2
      have : r2 = e1 := by simpa using (List.perm_cons e0).mp hp2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, heq1, this⟩))))
    · rw [heq2] at hp2
      have : r2 = e0 := by
        have hp3 := (List.Perm.swap e0 e1 []).trans hp2.symm
        exact ((List.cons.inj (List.singleton_perm.mp ((List.perm_cons e1).mp hp3))).1).symm
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, heq2, this⟩))))

private theorem sorted3_perm_eq {x0 x1 x2 y0 y1 y2 : Int × Int}
    (hx : lePair x0 x1 ∧ lePair x1 x2)
    (hy : lePair y0 y1 ∧ lePair y1 y2)
    (hp : [x0, x1, x2].Perm [y0, y1, y2]) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 := by
  simp only [lePair] at hx hy
  rcases perm3_cases hp with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> subst h0 h1 h2
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
  · exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega), rfl⟩
  · exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
  · exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
  · exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

private theorem perm3_corners (t : Tile) (sx sy sz : Site)
    (hsx : sx ≠ sy) (hsy : sy ≠ sz) (hxz : sx ≠ sz) (ht : t = {sx, sy, sz})
    {p0 p1 p2 : Site} (hperm : [p0, p1, p2].Perm [sx, sy, sz]) :
    (p0, p1, p2) ∈ FullStarLookup.corners t := by
  let xs := Finset.sort t (· ≤ ·)
  have hnodup_xs : xs.Nodup := Finset.sort_nodup t (· ≤ ·)
  have hnodup_l : [sx, sy, sz].Nodup := by simp [hsx, hsy, hxz]
  have hmem_iff (u : Site) : u ∈ xs ↔ u ∈ [sx, sy, sz] := by
    simp [xs, Finset.mem_sort, ht]
  have hxs_perm : xs.Perm [sx, sy, sz] :=
    (List.perm_ext_iff_of_nodup hnodup_xs hnodup_l).mpr hmem_iff
  have hcard : t.card = 3 := by
    rw [ht, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hsy]
    · simp [hsx, hxz]
  have hlen : xs.length = 3 := by simpa [xs, Finset.length_sort] using hcard
  match hxs_def : Finset.sort t (· ≤ ·) with
  | [x, y, z] =>
    have hc : FullStarLookup.corners t =
        [(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)] := by
      simp [FullStarLookup.corners, hxs_def]
    rw [hc]
    have hxs_eq : xs = [x, y, z] := hxs_def
    have hp' : [p0, p1, p2].Perm [x, y, z] := hperm.trans (hxs_perm.symm.trans (by rw [hxs_eq]))
    rcases perm3_cases hp' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  | [] => simp [xs, hxs_def] at hlen
  | [_] => simp [xs, hxs_def] at hlen
  | [_, _] => simp [xs, hxs_def] at hlen
  | _ :: _ :: _ :: _ :: _ => simp [xs, hxs_def] at hlen

private theorem first_eq_of_const (f : FullStarLookup.Corners → Option ℤ) (l : List FullStarLookup.Corners)
    (b : ℤ) (hex : ∃ a ∈ l, f a = some b)
    (hconst : ∀ a ∈ l, ∀ b', f a = some b' → b' = b) :
    FullStarLookup.first f l = some b := by
  induction l with
  | nil =>
    obtain ⟨_, h, _⟩ := hex
    cases h
  | cons x xs ih =>
    simp only [FullStarLookup.first]
    cases hx : f x with
    | some b' =>
      have := hconst x (by simp) b' hx
      simp [this]
    | none =>
      have hex' : ∃ a ∈ xs, f a = some b := by
        obtain ⟨a, ha, hfa⟩ := hex
        rcases List.mem_cons.mp ha with rfl | ha'
        · rw [hx] at hfa; cases hfa
        · exact ⟨a, ha', hfa⟩
      have hconst' : ∀ a ∈ xs, ∀ b', f a = some b' → b' = b :=
        fun a ha => hconst a (by simp [ha])
      have := ih hex' hconst'
      simpa [FullStarLookup.first._f, hx] using this

private theorem outer_slice_sum (c n o : Int) (ePos : Fin 16) (pos wd : Nat)
    (hle : pos + wd ≤ 16) :
    (∑ s : Fin wd,
      let p : Nat := pos + s.val
      if p = ePos.val then c
      else if p = (ePos.val + 15) % 16 ∨ p = (ePos.val + 1) % 16 then n
      else o) =
    (let endPos := pos + wd
     let ePrev := (ePos.val + 15) % 16
     let eNext := (ePos.val + 1) % 16
     let nCut := if pos ≤ ePos.val && ePos.val < endPos then 1 else 0
     let nPrev := if pos ≤ ePrev && ePrev < endPos && ePrev ≠ ePos.val then 1 else 0
     let nNext := if pos ≤ eNext && eNext < endPos && eNext ≠ ePos.val && eNext ≠ ePrev then 1 else 0
     let nNbr := nPrev + nNext
     let nOrd := wd - nCut - nNbr
     (nCut : Int) * c + (nNbr : Int) * n + (nOrd : Int) * o) := by
  induction wd with
  | zero =>
    dsimp only [Nat.add_zero]
    have h1 : ¬ (pos ≤ ePos.val ∧ ePos.val < pos) := by omega
    have h2 : ¬ (pos ≤ (ePos.val + 15) % 16 ∧ (ePos.val + 15) % 16 < pos) := by omega
    have h3 : ¬ (pos ≤ (ePos.val + 1) % 16 ∧ (ePos.val + 1) % 16 < pos) := by omega
    simp [h1, h2, h3]
  | succ wd ih =>
    have hle' : pos + wd ≤ 16 := by omega
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    rw [ih hle']
    dsimp only [Fin.val_last]
    set e := ePos.val
    set ePrev := (e + 15) % 16
    set eNext := (e + 1) % 16
    have he16 : e < 16 := ePos.isLt
    have hp_ne : ePrev ≠ e := by omega
    have hn_ne : eNext ≠ e := by omega
    have hnp_ne : eNext ≠ ePrev := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, hp_ne, hn_ne, hnp_ne, not_false_eq_true, and_true]
    by_cases h1 : pos + wd = e
    · have hite : (if pos + wd = e then c else if pos + wd = ePrev ∨ pos + wd = eNext then n else o) = c :=
        ite_eq_left_of_eq_true _ _ (eq_true h1)
      have he1 : (pos ≤ e ∧ e < pos + wd) = False := eq_false (by omega)
      have he2 : (pos ≤ e ∧ e < pos + (wd + 1)) = True := eq_true (by omega)
      have hp_eq : (pos ≤ ePrev ∧ ePrev < pos + wd) = (pos ≤ ePrev ∧ ePrev < pos + (wd + 1)) :=
        propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
      have hn_eq : (pos ≤ eNext ∧ eNext < pos + wd) = (pos ≤ eNext ∧ eNext < pos + (wd + 1)) :=
        propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
      simp only [hite, he1, he2, hp_eq, hn_eq, ite_true, ite_false]
      split_ifs <;> try omega
      all_goals (repeat rw [Nat.cast_sub (by omega)]; push_cast; ring)
    · by_cases h2 : pos + wd = ePrev
      · have hite : (if pos + wd = e then c else if pos + wd = ePrev ∨ pos + wd = eNext then n else o) = n := by
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true (Or.inl h2))]
        have hp1 : (pos ≤ ePrev ∧ ePrev < pos + wd) = False := eq_false (by omega)
        have hp2 : (pos ≤ ePrev ∧ ePrev < pos + (wd + 1)) = True := eq_true (by omega)
        have he_eq : (pos ≤ e ∧ e < pos + wd) = (pos ≤ e ∧ e < pos + (wd + 1)) :=
          propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
        have hn_eq : (pos ≤ eNext ∧ eNext < pos + wd) = (pos ≤ eNext ∧ eNext < pos + (wd + 1)) :=
          propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
        simp only [hite, hp1, hp2, he_eq, hn_eq, ite_true, ite_false]
        split_ifs <;> try omega
        all_goals (repeat rw [Nat.cast_sub (by omega)]; push_cast; ring)
      · by_cases h3 : pos + wd = eNext
        · have hite : (if pos + wd = e then c else if pos + wd = ePrev ∨ pos + wd = eNext then n else o) = n := by
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true (Or.inr h3))]
          have hn1 : (pos ≤ eNext ∧ eNext < pos + wd) = False := eq_false (by omega)
          have hn2 : (pos ≤ eNext ∧ eNext < pos + (wd + 1)) = True := eq_true (by omega)
          have he_eq : (pos ≤ e ∧ e < pos + wd) = (pos ≤ e ∧ e < pos + (wd + 1)) :=
            propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
          have hp_eq : (pos ≤ ePrev ∧ ePrev < pos + wd) = (pos ≤ ePrev ∧ ePrev < pos + (wd + 1)) :=
            propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
          simp only [hite, hn1, hn2, he_eq, hp_eq, ite_true, ite_false]
          split_ifs <;> try omega
          all_goals (repeat rw [Nat.cast_sub (by omega)]; push_cast; ring)
        · have hite : (if pos + wd = e then c else if pos + wd = ePrev ∨ pos + wd = eNext then n else o) = o := by
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          have he_eq : (pos ≤ e ∧ e < pos + wd) = (pos ≤ e ∧ e < pos + (wd + 1)) :=
            propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
          have hp_eq : (pos ≤ ePrev ∧ ePrev < pos + wd) = (pos ≤ ePrev ∧ ePrev < pos + (wd + 1)) :=
            propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
          have hn_eq : (pos ≤ eNext ∧ eNext < pos + wd) = (pos ≤ eNext ∧ eNext < pos + (wd + 1)) :=
            propext ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩
          simp only [hite, he_eq, hp_eq, hn_eq]
          split_ifs <;> try omega
          all_goals (repeat rw [Nat.cast_sub (by omega)]; push_cast; ring)

private theorem prefix_succ (f : ElevenGraph.Rim → Nat) (k : Nat) (hk : k < 11) :
    CurvatureRing.prefix f (k + 1) = CurvatureRing.prefix f k + f ⟨k, hk⟩ := by
  simp only [CurvatureRing.prefix, Finset.sum_range_succ]
  congr 1
  exact congrArg f (Fin.ext (Nat.mod_eq_of_lt hk))

private theorem prefix_add_rem (f : ElevenGraph.Rim → Nat) (k : Nat) (hk : k ≤ 11) :
    CurvatureRing.prefix f k + (∑ i : ElevenGraph.Rim, if k ≤ i.val then f i else 0) =
    ∑ i : ElevenGraph.Rim, f i := by
  induction k with
  | zero => simp [CurvatureRing.prefix]
  | succ k ih =>
    have hk' : k < 11 := by omega
    rw [prefix_succ f k hk']
    have ih' := ih (by omega)
    have hstep : (∑ i : ElevenGraph.Rim, if k ≤ i.val then f i else 0) =
        f ⟨k, hk'⟩ + (∑ i : ElevenGraph.Rim, if k + 1 ≤ i.val then f i else 0) := by
      have hsplit : ∀ i : ElevenGraph.Rim,
          (if k ≤ i.val then f i else 0) =
          (if i.val = k then f i else 0) + (if k + 1 ≤ i.val then f i else 0) := by
        intro i; split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨k, hk'⟩]
      · simp
      · intro b _ hne
        have : b.val ≠ k := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    omega

private theorem prefix_le_total (f : ElevenGraph.Rim → Nat) (k : Nat) (hk : k ≤ 11) :
    CurvatureRing.prefix f k ≤ ∑ i : ElevenGraph.Rim, f i := by
  have := prefix_add_rem f k hk
  omega

private theorem fee_eq_one_of_ear (v : ElevenWord.Code) {a : ElevenGraph.Rim} {b : Fin 3}
    (mark : v.ear = some (a, b)) : ElevenWord.fee v a = 1 := by
  simp [ElevenWord.fee, mark]

private theorem cutUnits_eq (k : FullStarPolygon.Key) :
    FullStarCut.units.getD k.val 0 = cutUnitsArr.getD k.val 0 := by
  decide +revert

private theorem nbrUnits_eq (k : FullStarPolygon.Key) :
    FullStarNeighbor.units.getD k.val 0 = nbrUnitsArr.getD k.val 0 := by
  decide +revert

private theorem earCaps_eq (k : FullStarPolygon.Key) :
    FullStarSwitch.earCaps.getD k.val 0 = earCapsArr.getD k.val 0 := by
  decide +revert

private theorem sum_outer_eq_sumOuterRec (v : ElevenWord.Code)
    (count : ∑ i : ElevenGraph.Rim, ElevenWord.widthAt v i = 16)
    {a : ElevenGraph.Rim} {b : Fin 3} (mark : v.ear = some (a, b))
    (fit : b.val + 2 ≤ ElevenWord.advance v a)
    (mn : Fin 1038)
    (widths11 keys13 : Array Nat)
    (hw11 : ∀ j : ElevenGraph.Rim, widths11.getD j.val 0 = ElevenWord.widthAt v j)
    (hk13 : ∀ j : ElevenGraph.Rim, keys13.getD j.val 0 = (FullStarModel.key mn v (FullStarOwners.shellId j)).val)
    (ePos : Nat)
    (hePos : ePos = CurvatureRing.prefix (ElevenWord.widthAt v) a.val + b.val) :
    (∑ z : ElevenNumbering.Outer v,
      FullStarPort.paid (FullStarSwitch.cost true) FullStarNeighbor.cost FullStarCut.cost mn v z) =
    ((sumOuterRec widths11 keys13 ePos ((ePos + 15) % 16) ((ePos + 1) % 16) 0 0 0 : Int) : ℚ) / (2 ^ 32 : ℚ) := by
  have hfee := fee_eq_one_of_ear v mark
  have hw_a : ElevenWord.widthAt v a = ElevenWord.advance v a - 1 := by
    simp [ElevenWord.widthAt, hfee]
  have ha_le16 : CurvatureRing.prefix (ElevenWord.widthAt v) a.val + ElevenWord.widthAt v a ≤ 16 := by
    have hpt := prefix_le_total (ElevenWord.widthAt v) (a.val + 1) a.isLt
    rw [prefix_succ _ _ a.isLt, count] at hpt
    omega
  have hePos_lt : ePos < 16 := by omega
  let eFin : Fin 16 := ⟨ePos, hePos_lt⟩
  have hpos_a : CurvatureRing.position v count ⟨a, ⟨b.val, by omega⟩⟩ = eFin := by
    apply Fin.ext; exact hePos.symm
  have hear : FullStarPort.ear v = fin17Ear eFin := by
    simp only [FullStarPort.ear, mark]
    have hport := CurvatureRing.original_port v count mark fit a b.val (by omega)
    rw [hport]
    have hval : (CurvatureRing.position v count ⟨a, ⟨b.val, by omega⟩⟩).val = ePos := by
      simpa using congrArg Fin.val hpos_a
    simp only [CurvatureRing.serial, hval, ← hePos, Nat.lt_irrefl, ↓reduceIte, add_zero, fin17Ear]
    apply Fin.ext
    change ePos % 17 = ePos
    exact Nat.mod_eq_of_lt (by omega)
  have hj_le : ∀ j : ElevenGraph.Rim,
      CurvatureRing.prefix (ElevenWord.widthAt v) j.val + ElevenWord.widthAt v j ≤ 16 := by
    intro j
    have hpt := prefix_le_total (ElevenWord.widthAt v) (j.val + 1) j.isLt
    rw [prefix_succ _ _ j.isLt, count] at hpt
    omega
  have hterm (z : ElevenNumbering.Outer v) :
      FullStarPort.paid (FullStarSwitch.cost true) FullStarNeighbor.cost FullStarCut.cost mn v z =
      let k := FullStarModel.key mn v (FullStarOwners.shellId z.fst)
      let p := CurvatureRing.prefix (ElevenWord.widthAt v) z.fst.val + z.snd.val
      ((if p = ePos then FullStarCut.units.getD k.val 0
        else if p = (ePos + 15) % 16 ∨ p = (ePos + 1) % 16 then FullStarNeighbor.units.getD k.val 0
        else FullStarSwitch.earCaps.getD k.val 0 : Int) : ℚ) / (2 ^ 32 : ℚ) := by
    set j := z.fst
    set s := z.snd
    set p : Nat := CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s.val
    have hp16 : p < 16 := by
      have hjl := hj_le z.fst; have hsl := z.snd.isLt
      dsimp only [p, j, s]
      omega
    let pFin : Fin 16 := ⟨p, hp16⟩
    have hstart : FullStarPort.start v z = fin17Start eFin pFin := by
      simp only [FullStarPort.start]
      rw [CurvatureRing.original_port v count mark fit j s.val s.isLt.le]
      simp only [hpos_a, CurvatureRing.serial, fin17Start, eFin, pFin]
      apply Fin.ext
      have hs : p + (if ePos < p then 1 else 0) = p + (if p ≤ ePos then 0 else 1) := by
        split_ifs <;> omega
      have hplt : p + (if p ≤ ePos then 0 else 1) < 17 := by split_ifs <;> omega
      change (p + (if ePos < p then 1 else 0)) % 17 = p + (if p ≤ ePos then 0 else 1)
      rw [hs, Nat.mod_eq_of_lt hplt]
    have hstop : FullStarPort.stop v z = fin17Stop eFin pFin := by
      simp only [FullStarPort.stop]
      rw [CurvatureRing.original_port v count mark fit j (s.val + 1) s.isLt]
      simp only [hpos_a, CurvatureRing.serial, fin17Stop, eFin, pFin]
      apply Fin.ext
      have hs : p + 1 + (if ePos < p + 1 then 1 else 0) = p + (if p < ePos then 1 else 2) := by
        split_ifs <;> omega
      have hp1 : CurvatureRing.prefix (ElevenWord.widthAt v) j.val + (s.val + 1) = p + 1 := by omega
      change (CurvatureRing.prefix (ElevenWord.widthAt v) j.val + (s.val + 1) +
        if ePos < CurvatureRing.prefix (ElevenWord.widthAt v) j.val + (s.val + 1) then 1 else 0) % 17 =
        (p + if p < ePos then 1 else 2) % 17
      rw [hp1, hs]
    have hkind := port_kind_fin16 eFin pFin
    have hcut_eq : FullStarPort.cut v z = decide (p = ePos) := by
      simp only [FullStarPort.cut, hstart, hstop]
      rw [hkind.1]
      simp [Fin.ext_iff, pFin, eFin]
    simp only [FullStarPort.paid, hcut_eq]
    by_cases hpe : p = ePos
    · simp only [hpe, ↓reduceIte, decide_true, FullStarPort.keyOf, FullStarCut.cost]
    · have hpfin_ne : pFin ≠ eFin := fun he => hpe (congrArg Fin.val he)
      have htouch_eq : (FullStarPort.touches v (FullStarPort.start v z) ||
          FullStarPort.touches v (FullStarPort.stop v z)) =
          decide (p = (ePos + 15) % 16 ∨ p = (ePos + 1) % 16) := by
        simp only [FullStarPort.touches, hear, hstart, hstop]
        exact hkind.2 hpfin_ne
      simp only [decide_eq_true_eq, hpe, ↓reduceIte, htouch_eq, FullStarPort.keyOf,
        FullStarSwitch.cost, FullStarNeighbor.cost]
      split_ifs <;> rfl
  simp_rw [hterm]
  rw [Fintype.sum_sigma]
  let sliceCost (j : ElevenGraph.Rim) : Int :=
    let k := (FullStarModel.key mn v (FullStarOwners.shellId j)).val
    let pos := CurvatureRing.prefix (ElevenWord.widthAt v) j.val
    let wd := ElevenWord.widthAt v j
    let endPos := pos + wd
    let ePrev := (ePos + 15) % 16
    let eNext := (ePos + 1) % 16
    let nCut := if pos ≤ ePos && ePos < endPos then 1 else 0
    let nPrev := if pos ≤ ePrev && ePrev < endPos && ePrev ≠ ePos then 1 else 0
    let nNext := if pos ≤ eNext && eNext < endPos && eNext ≠ ePos && eNext ≠ ePrev then 1 else 0
    let nNbr := nPrev + nNext
    let nOrd := wd - nCut - nNbr
    (nCut : Int) * cutUnitsArr.getD k 0 + (nNbr : Int) * nbrUnitsArr.getD k 0 + (nOrd : Int) * earCapsArr.getD k 0
  have hinner (j : ElevenGraph.Rim) :
      (∑ s : Fin (ElevenWord.widthAt v j),
        ((if CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s.val = ePos
          then FullStarCut.units.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0
          else if CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s.val = (ePos + 15) % 16 ∨
              CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s.val = (ePos + 1) % 16
            then FullStarNeighbor.units.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0
          else FullStarSwitch.earCaps.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0 : Int) : ℚ) /
          (2 ^ 32 : ℚ)) =
      ((sliceCost j : Int) : ℚ) / (2 ^ 32 : ℚ) := by
    rw [← Finset.sum_div]
    congr 1
    have ho := outer_slice_sum
      (cutUnitsArr.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0)
      (nbrUnitsArr.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0)
      (earCapsArr.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0)
      eFin (CurvatureRing.prefix (ElevenWord.widthAt v) j.val) (ElevenWord.widthAt v j) (hj_le j)
    have hoq : ((∑ s : Fin (ElevenWord.widthAt v j),
        if CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s.val = eFin.val
        then cutUnitsArr.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0
        else if CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s.val = (eFin.val + 15) % 16 ∨
            CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s.val = (eFin.val + 1) % 16
          then nbrUnitsArr.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0
        else earCapsArr.getD (FullStarModel.key mn v (FullStarOwners.shellId j)).val 0 : Int) : ℚ) =
        ((sliceCost j : Int) : ℚ) := by
      exact_mod_cast ho
    simp only [cutUnits_eq, nbrUnits_eq, earCaps_eq]
    simpa [eFin] using hoq
  simp_rw [hinner]
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  suffices hinv : ∀ (rem j : Nat) (hj : j + rem = 11) (acc : Int),
      sumOuterRec widths11 keys13 ePos ((ePos + 15) % 16) ((ePos + 1) % 16) j
        (CurvatureRing.prefix (ElevenWord.widthAt v) j) acc =
      acc + ∑ i : ElevenGraph.Rim, if j ≤ i.val then sliceCost i else 0 by
    have h0 := hinv 11 0 rfl 0
    have h0le : ∀ i : ElevenGraph.Rim, 0 ≤ i.val := fun i => Nat.zero_le _
    simpa [CurvatureRing.prefix, zero_add, h0le] using h0.symm
  intro rem
  induction rem with
  | zero =>
    intro j hj acc
    have hj11 : j = 11 := by omega
    subst hj11
    unfold sumOuterRec
    have hnone : ∀ i : ElevenGraph.Rim, ¬ (11 ≤ i.val) := fun i => by have := i.isLt; omega
    simp [hnone]
  | succ rem ih =>
    intro j hj acc
    have hjlt : j < 11 := by omega
    let jf : ElevenGraph.Rim := ⟨j, hjlt⟩
    have hw_j : widths11.getD j 0 = ElevenWord.widthAt v jf := hw11 jf
    have hk_j : keys13.getD j 0 = (FullStarModel.key mn v (FullStarOwners.shellId jf)).val := hk13 jf
    have hstep_sum : (∑ i : ElevenGraph.Rim, if j ≤ i.val then sliceCost i else 0) =
        sliceCost jf + (∑ i : ElevenGraph.Rim, if j + 1 ≤ i.val then sliceCost i else 0) := by
      have hsp (i : ElevenGraph.Rim) :
          (if j ≤ i.val then sliceCost i else 0) =
          (if i.val = j then sliceCost i else 0) + (if j + 1 ≤ i.val then sliceCost i else 0) := by
        split_ifs <;> omega
      simp_rw [hsp, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single jf]
      · simp [jf]
      · intro b _ hne
        have : b.val ≠ j := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep_sum]
    unfold sumOuterRec
    simp only [hjlt, ↓reduceIte, hw_j]
    by_cases hwd0 : 0 < ElevenWord.widthAt v jf
    · simp only [hwd0, ↓reduceIte]
      have hadd_eq :
          (let k := keys13.getD j 0
           let endPos := CurvatureRing.prefix (ElevenWord.widthAt v) j + ElevenWord.widthAt v jf
           let ePrev := (ePos + 15) % 16
           let eNext := (ePos + 1) % 16
           let nCut := if CurvatureRing.prefix (ElevenWord.widthAt v) j ≤ ePos && ePos < endPos then 1 else 0
           let nPrev := if CurvatureRing.prefix (ElevenWord.widthAt v) j ≤ ePrev && ePrev < endPos && ePrev ≠ ePos then 1 else 0
           let nNext := if CurvatureRing.prefix (ElevenWord.widthAt v) j ≤ eNext && eNext < endPos && eNext ≠ ePos && eNext ≠ ePrev then 1 else 0
           let nNbr := nPrev + nNext
           let nOrd := ElevenWord.widthAt v jf - nCut - nNbr
           (nCut : Int) * cutUnitsArr.getD k 0 + (nNbr : Int) * nbrUnitsArr.getD k 0 + (nOrd : Int) * earCapsArr.getD k 0) =
          sliceCost jf := by
        simp only [sliceCost, jf, hk_j]
      have hpref : CurvatureRing.prefix (ElevenWord.widthAt v) j + ElevenWord.widthAt v jf =
          CurvatureRing.prefix (ElevenWord.widthAt v) (j + 1) := (prefix_succ _ j hjlt).symm
      rw [hadd_eq, hpref, ih (j + 1) (by omega)]
      omega
    · have hwd_eq0 : ElevenWord.widthAt v jf = 0 := by omega
      have hslice0 : sliceCost jf = 0 := by
        have hnc : (CurvatureRing.prefix (ElevenWord.widthAt v) j ≤ ePos && ePos < CurvatureRing.prefix (ElevenWord.widthAt v) j) = false := by simp
        have hnp : (CurvatureRing.prefix (ElevenWord.widthAt v) j ≤ (ePos + 15) % 16 && (ePos + 15) % 16 < CurvatureRing.prefix (ElevenWord.widthAt v) j) = false := by simp
        have hnn : (CurvatureRing.prefix (ElevenWord.widthAt v) j ≤ (ePos + 1) % 16 && (ePos + 1) % 16 < CurvatureRing.prefix (ElevenWord.widthAt v) j) = false := by simp
        simp only [sliceCost, hwd_eq0, add_zero]
        rw [hnc, hnp, hnn]
        simp
      simp only [Nat.lt_irrefl, ↓reduceIte, hwd_eq0, hslice0, zero_add]
      have hpref : CurvatureRing.prefix (ElevenWord.widthAt v) j =
          CurvatureRing.prefix (ElevenWord.widthAt v) (j + 1) := by
        rw [prefix_succ _ j hjlt, hwd_eq0, add_zero]
      rw [hpref]
      exact ih (j + 1) (by omega) acc

private theorem rates_B_eq (j : FullStarPolygon.Key) :
    (FullStarRates.B FullStarRates.oneEar j : Int) = oneEarSidArr.getD j.val 0 := by
  simp only [FullStarRates.B, oneEarSidArr, FullStarRates.oneEar]
  fin_cases j <;> decide

private theorem rates_U_eq (j : FullStarPolygon.Key) :
    (FullStarRates.U FullStarRates.oneEar j : Int) = oneEarPolArr.getD j.val 0 := by
  simp only [FullStarRates.U, oneEarPolArr, FullStarRates.oneEar]
  fin_cases j <;> decide

private theorem rates_Fee_eq (j : FullStarPolygon.Key) :
    FullStarRates.Fee FullStarRates.oneEar j = oneEarAngArr.getD j.val 0 := by
  simp only [FullStarRates.Fee, oneEarAngArr, FullStarRates.oneEar]
  fin_cases j <;> decide

private theorem oneEarReq_eq (j : FullStarPolygon.Key) :
    lowerScaled (FullStarRates.Fee FullStarRates.oneEar j) = oneEarReqArr.getD j.val 0 := by
  decide +revert

private theorem canon_price_match (rate : FullStarRates.Rate) (mn : Fin 1038) (v : ElevenWord.Code)
    (t : Tile) (sx sy sz : Site) (hsx : sx ≠ sy) (hsy : sy ≠ sz) (hxz : sx ≠ sz)
    (ht : t = {sx, sy, sz})
    (wt a0 b0 a1 b1 a2 b2 : Int)
    (hwt : wt = FullStarTriangle.weight rate mn v t)
    (hsort : sortPairs
      (FullStarTriangle.angle rate mn v sx) (FullStarTriangle.edgeFee rate mn v t sx)
      (FullStarTriangle.angle rate mn v sy) (FullStarTriangle.edgeFee rate mn v t sy)
      (FullStarTriangle.angle rate mn v sz) (FullStarTriangle.edgeFee rate mn v t sz) =
      (a0, b0, a1, b1, a2, b2))
    {ci : Nat} (hci : ci < canonArr.size)
    (hmatch : let e := canonArr[ci]
      e.w = wt ∧ e.a0 = a0 ∧ e.b0 = b0 ∧ e.a1 = a1 ∧ e.b1 = b1 ∧ e.a2 = a2 ∧ e.b2 = b2) :
    FullStarLookup.price rate mn v t = some canonArr[ci].fare := by
  have hcheck := canonCheckAll_true
  simp only [canonCheckAll, Bool.and_eq_true, List.all_eq_true] at hcheck
  have h1 := hcheck.1 ci (List.mem_range.mpr hci)
  simp only [Array.getElem?_eq_getElem hci] at h1
  cases hnum : FullStarLookup.numbers[canonArr[ci].origIdx]? with
  | none => rw [hnum] at h1; contradiction
  | some q =>
    rw [hnum] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨hidx, hqw⟩, hqfare⟩, hqsort⟩
    obtain ⟨hw_e, ha0_e, hb0_e, ha1_e, hb1_e, ha2_e, hb2_e⟩ := hmatch
    have hp_tile := sortPairs_perm _ _ _ _ _ _ _ _ _ _ _ _ hsort
    have hs_tile := sortPairs_sorted _ _ _ _ _ _ _ _ _ _ _ _ hsort
    have hp_q := sortPairs_perm (q.a 0) (q.b 0) (q.a 1) (q.b 1) (q.a 2) (q.b 2) _ _ _ _ _ _ hqsort
    rw [ha0_e, hb0_e, ha1_e, hb1_e, ha2_e, hb2_e] at hp_q
    have hperm_pair :
        [(q.a 0, q.b 0), (q.a 1, q.b 1), (q.a 2, q.b 2)].Perm
          [(FullStarTriangle.angle rate mn v sx,
            FullStarTriangle.edgeFee rate mn v t sx),
           (FullStarTriangle.angle rate mn v sy,
            FullStarTriangle.edgeFee rate mn v t sy),
           (FullStarTriangle.angle rate mn v sz,
            FullStarTriangle.edgeFee rate mn v t sz)] :=
      hp_q.symm.trans hp_tile
    let P (u : Site) : Int × Int :=
      (FullStarTriangle.angle rate mn v u, FullStarTriangle.edgeFee rate mn v t u)
    have hex_perm : ∃ p0 p1 p2 : Site, [p0, p1, p2].Perm [sx, sy, sz] ∧
        P p0 = (q.a 0, q.b 0) ∧ P p1 = (q.a 1, q.b 1) ∧ P p2 = (q.a 2, q.b 2) := by
      rcases perm3_cases hperm_pair.symm with ⟨h0, h1', h2⟩ | ⟨h0, h1', h2⟩ | ⟨h0, h1', h2⟩ |
          ⟨h0, h1', h2⟩ | ⟨h0, h1', h2⟩ | ⟨h0, h1', h2⟩
      · exact ⟨sx, sy, sz, List.Perm.refl _, h0, h1', h2⟩
      · exact ⟨sx, sz, sy, List.Perm.cons sx (List.Perm.swap sy sz []), h0, h2, h1'⟩
      · exact ⟨sy, sx, sz, List.Perm.swap sx sy [sz], h1', h0, h2⟩
      · exact ⟨sz, sx, sy, (List.Perm.swap sx sz [sy]).trans (List.Perm.cons sx (List.Perm.swap sy sz [])), h2, h0, h1'⟩
      · exact ⟨sy, sz, sx, (List.Perm.cons sy (List.Perm.swap sx sz [])).trans (List.Perm.swap sx sy [sz]), h1', h2, h0⟩
      · exact ⟨sz, sy, sx, ((List.Perm.swap sy sz [sx]).trans (List.Perm.cons sy (List.Perm.swap sx sz []))).trans (List.Perm.swap sx sy [sz]), h2, h1', h0⟩
    rcases hex_perm with ⟨p0, p1, p2, hp_sites, hp0, hp1, hp2⟩
    have hcorn : (p0, p1, p2) ∈ FullStarLookup.corners t := perm3_corners t sx sy sz hsx hsy hxz ht hp_sites
    have hdistinct : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 := by
      have hnd : [sx, sy, sz].Nodup := by simp [hsx, hsy, hxz]
      have hnd' := hp_sites.symm.nodup hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or] at hnd'
      exact ⟨hnd'.1.1, hnd'.1.2, hnd'.2.1⟩
    have ht_eq : t = {p0, p1, p2} := by
      rw [ht]; ext u
      have := hp_sites.mem_iff (a := u)
      simpa [Finset.mem_insert, Finset.mem_singleton] using this.symm
    have hquery : FullStarLookup.query rate mn v t p0 p1 p2 = FullStarLookup.key q := by
      simp only [FullStarLookup.query, FullStarLookup.key]
      have ha0 := congrArg Prod.fst hp0; have hb0 := congrArg Prod.snd hp0
      have ha1 := congrArg Prod.fst hp1; have hb1 := congrArg Prod.snd hp1
      have ha2 := congrArg Prod.fst hp2; have hb2 := congrArg Prod.snd hp2
      have hwtq : FullStarTriangle.weight rate mn v t = q.w := by omega
      simp only [P] at ha0 hb0 ha1 hb1 ha2 hb2
      rw [hwtq, ha0, hb0, ha1, hb1, ha2, hb2]
    have hbinds : FullStarTriangle.binds rate mn v p0 p1 p2 q := by
      have ha0 := congrArg Prod.fst hp0; have hb0 := congrArg Prod.snd hp0
      have ha1 := congrArg Prod.fst hp1; have hb1 := congrArg Prod.snd hp1
      have ha2 := congrArg Prod.fst hp2; have hb2 := congrArg Prod.snd hp2
      have hwtq : FullStarTriangle.weight rate mn v t = q.w := by omega
      simp only [P] at ha0 hb0 ha1 hb1 ha2 hb2
      exact ⟨ht_eq ▸ hwtq.symm, ha0.symm, ha1.symm, ha2.symm,
        (ht_eq ▸ hb0).symm, (ht_eq ▸ hb1).symm, (ht_eq ▸ hb2).symm⟩
    have hoffer_ex : FullStarLookup.offer rate mn v t (p0, p1, p2) = some canonArr[ci].fare := by
      simp only [FullStarLookup.offer, hquery, hidx]
      change (Option.bind FullStarLookup.numbers[canonArr[ci].origIdx]? fun q =>
        if p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ t = {p0, p1, p2} ∧ FullStarTriangle.binds rate mn v p0 p1 p2 q
        then some q.fare else none) = some canonArr[ci].fare
      rw [hnum]
      simp [hdistinct.1, hdistinct.2.1, hdistinct.2.2, ht_eq, hbinds, hqfare]
    have hq_mem : q ∈ FullStarLookup.numbers.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hnum
    have hmap_q := hcheck.2 q hq_mem
    simp only [beq_iff_eq] at hmap_q
    rw [hqsort] at hmap_q
    apply first_eq_of_const
    · exact ⟨(p0, p1, p2), hcorn, hoffer_ex⟩
    · intro ⟨c0, c1, c2⟩ hcc b' hcb'
      simp only [FullStarLookup.offer] at hcb'
      cases hq_i : FullStarLookup.index[FullStarLookup.query rate mn v t c0 c1 c2]? with
      | none => rw [hq_i] at hcb'; simp at hcb'
      | some idx' =>
        rw [hq_i] at hcb'
        simp at hcb'
        cases hq_n : FullStarLookup.numbers[idx']? with
        | none => rw [hq_n] at hcb'; simp at hcb'
        | some q' =>
          rw [hq_n] at hcb'
          simp at hcb'
          · rcases hcb' with ⟨⟨hc01, hc02, hc12, ht', hbinds'⟩, rfl⟩
            have hq'_mem : q' ∈ FullStarLookup.numbers.toList := by
              rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hq_n
            have hmem_t (u : Site) : u ∈ [c0, c1, c2] ↔ u ∈ [sx, sy, sz] := by
              have : u ∈ ({c0, c1, c2} : Tile) ↔ u ∈ ({sx, sy, sz} : Tile) := by rw [← ht', ← ht]
              simpa [Finset.mem_insert, Finset.mem_singleton] using this
            have hnd_c : [c0, c1, c2].Nodup := by simp [hc01, hc02, hc12]
            have hnd_s : [sx, sy, sz].Nodup := by simp [hsx, hsy, hxz]
            have hperm_c := (List.perm_ext_iff_of_nodup hnd_c hnd_s).mpr hmem_t
            have hq'_eq : [(q'.a 0, q'.b 0), (q'.a 1, q'.b 1), (q'.a 2, q'.b 2)] = [P c0, P c1, P c2] := by
              rcases hbinds' with ⟨_, ha0', ha1', ha2', hb0', hb1', hb2'⟩
              rw [← ht'] at hb0' hb1' hb2'
              simp only [P, ha0', ha1', ha2', hb0', hb1', hb2']
            have hp_pair_c : [(q'.a 0, q'.b 0), (q'.a 1, q'.b 1), (q'.a 2, q'.b 2)].Perm [P sx, P sy, P sz] := by
              rw [hq'_eq]; exact hperm_c.map P
            cases hs' : sortPairs (q'.a 0) (q'.b 0) (q'.a 1) (q'.b 1) (q'.a 2) (q'.b 2) with
            | mk s0 rest1 =>
            cases rest1 with
            | mk t0 rest2 =>
            cases rest2 with
            | mk s1 rest3 =>
            cases rest3 with
            | mk t1 rest4 =>
            cases rest4 with
            | mk s2 t2 =>
            have hs'_p := sortPairs_perm _ _ _ _ _ _ _ _ _ _ _ _ hs'
            have hs'_s := sortPairs_sorted _ _ _ _ _ _ _ _ _ _ _ _ hs'
            have hp_final : [(s0, t0), (s1, t1), (s2, t2)].Perm [(a0, b0), (a1, b1), (a2, b2)] :=
              hs'_p.trans (hp_pair_c.trans hp_tile.symm)
            have heq_sp := sorted3_perm_eq hs'_s hs_tile hp_final
            have hsa : s0 = a0 ∧ t0 = b0 ∧ s1 = a1 ∧ t1 = b1 ∧ s2 = a2 ∧ t2 = b2 := by
              rcases heq_sp with ⟨h0', h1', h2'⟩
              have e0 := congrArg Prod.fst h0'; have e1 := congrArg Prod.snd h0'
              have e2 := congrArg Prod.fst h1'; have e3 := congrArg Prod.snd h1'
              have e4 := congrArg Prod.fst h2'; have e5 := congrArg Prod.snd h2'
              exact ⟨e0, e1, e2, e3, e4, e5⟩
            have hmap_q' := hcheck.2 q' hq'_mem
            simp only [beq_iff_eq] at hmap_q'
            rw [hs'] at hmap_q'
            have hqw' : q'.w = q.w := by
              rcases hbinds' with ⟨hw', _⟩
              rw [← ht', ← hwt] at hw'
              omega
            rw [hsa.1, hsa.2.1, hsa.2.2.1, hsa.2.2.2.1, hsa.2.2.2.2.1, hsa.2.2.2.2.2,
              ← ha0_e, ← hb0_e, ← ha1_e, ← hb1_e, ← ha2_e, ← hb2_e, hqw'] at hmap_q'
            exact (Option.some.inj (hmap_q'.symm.trans hmap_q)).trans hqfare

private theorem if_none_eq_some {α : Type*} {b : Bool} {t : Option α} {v : α}
    (h : (if b = true then t else none) = some v) : b = true ∧ t = some v := by
  cases b <;> simp_all

private theorem ite_none_eq_some {α : Type*} {P : Prop} [Decidable P] {t : Option α} {v : α}
    (h : (if P then t else none) = some v) : P ∧ t = some v := by
  by_cases hp : P <;> simp_all

private theorem sumTilesRec_sound (m : Fin 664) (v : ElevenWord.Code)
    (ft : Array FastTile) (hmt : modelTilesOk m ft = true)
    (keys13 : Array Nat)
    (hkeys13 : ∀ i : Fin 13, keys13.getD i.val 0 = (FullStarModel.key (ZeroElevenBase.native m) v i).val)
    (total : Int) (hsum : sumTilesRec ft keys13 0 0 = some total) :
    (tiles (ZeroElevenBase.native m)).checkAll
      (fun t => (FullStarLookup.price FullStarRates.oneEar (ZeroElevenBase.native m) v t).isSome) = true ∧
    ∑ t ∈ tiles (ZeroElevenBase.native m),
      (FullStarLookup.price FullStarRates.oneEar (ZeroElevenBase.native m) v t).getD 0 = total := by
  set mn := ZeroElevenBase.native m
  set ts := tiles mn
  simp only [modelTilesOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hmt
  rcases hmt with ⟨⟨hcard, hnodup_triples⟩, hft_all⟩
  let tileAt (idx : Nat) (h : idx < ft.size) : Tile :=
    have ht := hft_all idx h
    by
      split_ifs at ht with hlt
      exact {⟨ft[idx].x, by omega⟩, ⟨ft[idx].y, by omega⟩, ⟨ft[idx].z, by omega⟩}
  have htile_props (idx : Nat) (h : idx < ft.size) :
      let t := ft[idx]
      ∃ hlt : t.x < t.y ∧ t.y < t.z ∧ t.z < 24,
        let sx : Site := ⟨t.x, by omega⟩
        let sy : Site := ⟨t.y, by omega⟩
        let sz : Site := ⟨t.z, by omega⟩
        let tile : Tile := {sx, sy, sz}
        tileAt idx h = tile ∧ tile ∈ ts ∧
        t.ux = FullStarSides.unitCoefficient FullStarRates.oneEar mn tile sx ∧
        t.uy = FullStarSides.unitCoefficient FullStarRates.oneEar mn tile sy ∧
        t.uz = FullStarSides.unitCoefficient FullStarRates.oneEar mn tile sz := by
    have ht := hft_all idx h
    split_ifs at ht with hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    refine ⟨hlt, ?_, ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
    simp [tileAt, hlt]
  -- Prove inductive invariant across ft[idx .. ft.size)
  have hrec : ∀ (rem idx : Nat) (hidx : idx + rem = ft.size) (acc : Int),
      sumTilesRec ft keys13 idx acc = some total →
      (∀ k (hk : k < ft.size), idx ≤ k →
        ∃ f, FullStarLookup.price FullStarRates.oneEar mn v (tileAt k hk) = some f) ∧
      acc + ∑ k : Fin (ft.size - idx),
        (FullStarLookup.price FullStarRates.oneEar mn v (tileAt (idx + k.val) (by omega))).getD 0 = total := by
    intro rem
    induction rem with
    | zero =>
      intro idx hidx acc hs
      have hid : idx = ft.size := by omega
      subst hid
      unfold sumTilesRec at hs
      simp only [Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at hs
      refine ⟨fun k hk hik => by omega, ?_⟩
      simp [hs]
    | succ rem ih =>
      intro idx hidx acc hs
      have hlt : idx < ft.size := by omega
      unfold sumTilesRec at hs
      simp only [hlt, ↓reduceDIte] at hs
      obtain ⟨hlt_t, hta, hmem, hux, huy, huz⟩ := htile_props idx hlt
      let sx : Site := ⟨ft[idx].x, by have := hlt_t.1; have := hlt_t.2.1; have := hlt_t.2.2; omega⟩
      let sy : Site := ⟨ft[idx].y, by have := hlt_t.2.1; have := hlt_t.2.2; omega⟩
      let sz : Site := ⟨ft[idx].z, hlt_t.2.2⟩
      let tile : Tile := {sx, sy, sz}
      have hsx : sx ≠ sy := fun h => by have := congrArg Fin.val h; dsimp [sx, sy] at this; exact absurd this (Nat.ne_of_lt hlt_t.1)
      have hsy : sy ≠ sz := fun h => by have := congrArg Fin.val h; dsimp [sy, sz] at this; exact absurd this (Nat.ne_of_lt hlt_t.2.1)
      have hxz : sx ≠ sz := fun h => by have hval := congrArg Fin.val h; dsimp [sx, sz] at hval; have hlt13 := Nat.lt_trans hlt_t.1 hlt_t.2.1; exact absurd hval (Nat.ne_of_lt hlt13)
      have hpol_eq (u : Site) :
          (if u.val < 13 then oneEarPolArr.getD (keys13.getD u.val 0) 0 else 0) =
          FullStarTriangle.polygon FullStarRates.oneEar mn v u := by
        simp only [FullStarTriangle.polygon, FullStarTriangle.atVertex, FullStarTriangle.deepOrShell]
        split_ifs with hu
        · simp only [hkeys13 ⟨u.val, hu⟩, ← rates_U_eq]
        · rfl
      have hang_eq (u : Site) :
          (if u.val < 13 then oneEarAngArr.getD (keys13.getD u.val 0) 0 else -FullStarRates.oneEar.flux) =
          FullStarTriangle.angle FullStarRates.oneEar mn v u := by
        simp only [FullStarTriangle.angle, FullStarTriangle.atVertex, FullStarTriangle.deepOrShell]
        split_ifs with hu
        · simp only [hkeys13 ⟨u.val, hu⟩, ← rates_Fee_eq]
        · rfl
      have hsid_eq (u : Site) :
          (if u.val < 13 then oneEarSidArr.getD (keys13.getD u.val 0) 0 else 0) =
          FullStarTriangle.side FullStarRates.oneEar mn v u := by
        simp only [FullStarTriangle.side, FullStarTriangle.atVertex, FullStarTriangle.deepOrShell]
        split_ifs with hu
        · simp only [hkeys13 ⟨u.val, hu⟩, ← rates_B_eq]
        · rfl
      have hef_eq (u : Site) (cu : Int) (hcu : cu = FullStarSides.unitCoefficient FullStarRates.oneEar mn tile u) :
          (if u.val < 13 then oneEarSidArr.getD (keys13.getD u.val 0) 0 else 0) + cu =
          FullStarTriangle.edgeFee FullStarRates.oneEar mn v tile u := by
        simp only [FullStarTriangle.edgeFee, oneEar_interface_zero, ite_self, sub_zero]
        rw [hsid_eq u, hcu]
      have hwt_eq :
          (100000 - ((if ft[idx].x < 13 then oneEarPolArr.getD (keys13.getD ft[idx].x 0) 0 else 0) +
                     (if ft[idx].y < 13 then oneEarPolArr.getD (keys13.getD ft[idx].y 0) 0 else 0) +
                     (if ft[idx].z < 13 then oneEarPolArr.getD (keys13.getD ft[idx].z 0) 0 else 0))) =
          FullStarTriangle.weight FullStarRates.oneEar mn v tile := by
        rw [hpol_eq sx, hpol_eq sy, hpol_eq sz]
        simp only [FullStarTriangle.weight, tile]
        rw [Finset.sum_insert (by simp [hsx, hxz]), Finset.sum_insert (by simp [hsy]), Finset.sum_singleton]
        ring
      have hp_tile_sort :
          sortPairs (FullStarTriangle.angle FullStarRates.oneEar mn v sx)
            (FullStarTriangle.edgeFee FullStarRates.oneEar mn v tile sx)
            (FullStarTriangle.angle FullStarRates.oneEar mn v sy)
            (FullStarTriangle.edgeFee FullStarRates.oneEar mn v tile sy)
            (FullStarTriangle.angle FullStarRates.oneEar mn v sz)
            (FullStarTriangle.edgeFee FullStarRates.oneEar mn v tile sz) =
          sortPairs (if ft[idx].x < 13 then oneEarAngArr.getD (keys13.getD ft[idx].x 0) 0 else -FullStarRates.oneEar.flux)
            ((if ft[idx].x < 13 then oneEarSidArr.getD (keys13.getD ft[idx].x 0) 0 else 0) + ft[idx].ux)
            (if ft[idx].y < 13 then oneEarAngArr.getD (keys13.getD ft[idx].y 0) 0 else -FullStarRates.oneEar.flux)
            ((if ft[idx].y < 13 then oneEarSidArr.getD (keys13.getD ft[idx].y 0) 0 else 0) + ft[idx].uy)
            (if ft[idx].z < 13 then oneEarAngArr.getD (keys13.getD ft[idx].z 0) 0 else -FullStarRates.oneEar.flux)
            ((if ft[idx].z < 13 then oneEarSidArr.getD (keys13.getD ft[idx].z 0) 0 else 0) + ft[idx].uz) := by
        rw [← hang_eq sx, ← hang_eq sy, ← hang_eq sz,
          ← hef_eq sx ft[idx].ux hux, ← hef_eq sy ft[idx].uy huy, ← hef_eq sz ft[idx].uz huz]
      split at hs
      · cases hs
      · rename_i ci hfm
        split at hs
        · cases hs
        · rename_i e hca
          obtain ⟨hmatch, hs⟩ := if_none_eq_some hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          have hci : ci < canonArr.size := by
            by_contra hle
            simp [Array.getElem?_eq_none (Nat.le_of_not_lt hle)] at hca
          have he_eq : canonArr[ci] = e := Option.some.inj ((Array.getElem?_eq_getElem hci).symm.trans hca)
          obtain ⟨wt0, hwt0_eq⟩ : ∃ x : Int, x =
              100000 - ((if ft[idx].x < 13 then oneEarPolArr.getD (keys13.getD ft[idx].x 0) 0 else 0) +
                        (if ft[idx].y < 13 then oneEarPolArr.getD (keys13.getD ft[idx].y 0) 0 else 0) +
                        (if ft[idx].z < 13 then oneEarPolArr.getD (keys13.getD ft[idx].z 0) 0 else 0)) := ⟨_, rfl⟩
          obtain ⟨a0, b0, a1, b1, a2, b2, hsp_eq⟩ : ∃ a0 b0 a1 b1 a2 b2 : Int,
              sortPairs (if ft[idx].x < 13 then oneEarAngArr.getD (keys13.getD ft[idx].x 0) 0 else -FullStarRates.oneEar.flux)
                ((if ft[idx].x < 13 then oneEarSidArr.getD (keys13.getD ft[idx].x 0) 0 else 0) + ft[idx].ux)
                (if ft[idx].y < 13 then oneEarAngArr.getD (keys13.getD ft[idx].y 0) 0 else -FullStarRates.oneEar.flux)
                ((if ft[idx].y < 13 then oneEarSidArr.getD (keys13.getD ft[idx].y 0) 0 else 0) + ft[idx].uy)
                (if ft[idx].z < 13 then oneEarAngArr.getD (keys13.getD ft[idx].z 0) 0 else -FullStarRates.oneEar.flux)
                ((if ft[idx].z < 13 then oneEarSidArr.getD (keys13.getD ft[idx].z 0) 0 else 0) + ft[idx].uz) =
              (a0, b0, a1, b1, a2, b2) := ⟨_, _, _, _, _, _, rfl⟩
          rw [← hwt0_eq] at hwt_eq hmatch
          rw [hsp_eq] at hp_tile_sort hmatch
          dsimp only at hmatch
          have hprice_idx := canon_price_match FullStarRates.oneEar mn v tile sx sy sz hsx hsy hxz rfl wt0 a0 b0 a1 b1 a2 b2
            hwt_eq hp_tile_sort hci (by
              rw [he_eq]
              exact ⟨hmatch.1.1.1.1.1.1, hmatch.1.1.1.1.1.2, hmatch.1.1.1.1.2,
                hmatch.1.1.1.2, hmatch.1.1.2, hmatch.1.2, hmatch.2⟩)
          have htile_at : tileAt idx hlt = tile := hta
          rw [he_eq, ← htile_at] at hprice_idx
          obtain ⟨hall, hsum_tail⟩ := ih (idx + 1) (by omega) (acc + e.fare) hs
          refine ⟨?_, ?_⟩
          · intro k hk hik
            by_cases hkeq : k = idx
            · subst hkeq; exact ⟨e.fare, hprice_idx⟩
            · exact hall k hk (by omega)
          · have hsplit : (∑ k : Fin (ft.size - idx),
                (FullStarLookup.price FullStarRates.oneEar mn v (tileAt (idx + k.val) (by omega))).getD 0) =
                (FullStarLookup.price FullStarRates.oneEar mn v (tileAt idx hlt)).getD 0 +
                ∑ k : Fin (ft.size - (idx + 1)),
                  (FullStarLookup.price FullStarRates.oneEar mn v (tileAt ((idx + 1) + k.val) (by omega))).getD 0 := by
              have hsum_cast : ∀ {a b : Nat} (h : a = b + 1) (f : ∀ k < a, Int),
                  (∑ k : Fin a, f k.val k.isLt) = f 0 (by omega) + ∑ k : Fin b, f (k.val + 1) (by omega) := by
                intro a b h f; subst h; exact Fin.sum_univ_succ (fun k : Fin (b + 1) => f k.val k.isLt)
              have hnz : ft.size - idx = (ft.size - (idx + 1)) + 1 := by omega
              rw [hsum_cast hnz (fun k hk => (FullStarLookup.price FullStarRates.oneEar mn v (tileAt (idx + k) (by omega))).getD 0)]
              simp only [add_zero]
              congr 1
              apply Finset.sum_congr rfl
              intro k _
              have : idx + (k.val + 1) = (idx + 1) + k.val := by omega
              simp [this]
            rw [hsplit, hprice_idx]
            simp only [Option.getD_some]
            omega
  obtain ⟨hall_idx, hsum_idx⟩ := hrec ft.size 0 (by omega) 0 hsum
  simp only [Nat.sub_zero, zero_add] at hall_idx hsum_idx
  -- Bijection between Fin ft.size and ts
  let tileList : List Tile := (List.finRange ft.size).map fun i => tileAt i.val i.isLt
  have hnodup_tiles : tileList.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange ft.size)]
    intro i _ j _ heq
    obtain ⟨hlt_i, hti, _⟩ := htile_props i.val i.isLt
    obtain ⟨hlt_j, htj, _⟩ := htile_props j.val j.isLt
    rw [hti, htj] at heq
    have htri : (ft[i.val].x, ft[i.val].y, ft[i.val].z) = (ft[j.val].x, ft[j.val].y, ft[j.val].z) := by
      have mem_extract : ∀ {a b c d e f : Fin 24},
          ({a, b, c} : Finset (Fin 24)) = {d, e, f} →
          (a.val = d.val ∨ a.val = e.val ∨ a.val = f.val) ∧
          (b.val = d.val ∨ b.val = e.val ∨ b.val = f.val) ∧
          (c.val = d.val ∨ c.val = e.val ∨ c.val = f.val) := by
        intro a b c d e f he
        have ofMem : ∀ {x : Fin 24}, x ∈ ({d, e, f} : Finset (Fin 24)) →
            x.val = d.val ∨ x.val = e.val ∨ x.val = f.val := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hx | hx
          · exact Or.inl (congrArg Fin.val hx)
          · rcases Finset.mem_insert.mp hx with hx | hx
            · exact Or.inr (Or.inl (congrArg Fin.val hx))
            · exact Or.inr (Or.inr (congrArg Fin.val (Finset.mem_singleton.mp hx)))
        refine ⟨ofMem ?_, ofMem ?_, ofMem ?_⟩
        · rw [← he]; exact Finset.mem_insert_self _ _
        · rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h12 := mem_extract heq
      have h21 := mem_extract heq.symm
      rcases h12 with ⟨mx, my, mz⟩
      rcases h21 with ⟨mx', my', mz'⟩
      dsimp at mx my mz mx' my' mz'
      have hi1 := hlt_i.1; have hi2 := hlt_i.2.1; have hj1 := hlt_j.1; have hj2 := hlt_j.2.1
      simp only [Prod.mk.injEq]
      omega
    have hnd_list : (ft.toList.map fun t => (t.x, t.y, t.z)).Nodup :=
      of_decide_eq_true hnodup_triples
    have hget_eq : (ft.toList.map fun t => (t.x, t.y, t.z))[i.val]'(by simp) =
        (ft.toList.map fun t => (t.x, t.y, t.z))[j.val]'(by simp) := by
      simp [htri]
    have hij := List.Nodup.getElem_inj_iff hnd_list |>.mp hget_eq
    exact Fin.ext hij
  have hsub_ts : tileList.toFinset ⊆ ts := by
    intro t ht
    simp only [tileList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and] at ht
    obtain ⟨i, rfl⟩ := ht
    obtain ⟨_, hti, hmem, _⟩ := htile_props i.val i.isLt
    exact hti ▸ hmem
  have hcard_eq : tileList.toFinset.card = ts.card := by
    rw [List.toFinset_card_of_nodup hnodup_tiles]
    simpa [tileList] using hcard
  have hts_eq : tileList.toFinset = ts :=
    Finset.eq_of_subset_of_card_le hsub_ts (by omega)
  refine ⟨?_, ?_⟩
  · rw [Finset.checkAll_eq_true]
    intro t ht
    rw [← hts_eq] at ht
    simp only [tileList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and] at ht
    obtain ⟨i, rfl⟩ := ht
    obtain ⟨f, hf⟩ := hall_idx i.val i.isLt (Nat.zero_le _)
    simp [hf]
  · rw [← hts_eq, List.sum_toFinset _ hnodup_tiles]
    change (List.map (fun t => (FullStarLookup.price FullStarRates.oneEar mn v t).getD 0) tileList).sum = total
    rw [List.map_map]
    change ((List.finRange ft.size).map (fun i : Fin ft.size =>
      (FullStarLookup.price FullStarRates.oneEar mn v (tileAt i.val i.isLt)).getD 0)).sum = total
    rw [← Fin.sum_univ_def (fun i : Fin ft.size =>
      (FullStarLookup.price FullStarRates.oneEar mn v (tileAt i.val i.isLt)).getD 0)]
    exact hsum_idx

private theorem buildTileTable_get (ft : Array FastTile) {idx : Nat} (hi : idx < ft.size)
    {kx ky kz : Nat} (hx : kx < 7) (hy : ky < 7) (hz : kz < 7) :
    (buildTileTable ft).getD (idx * 343 + kx * 49 + ky * 7 + kz) none = tileFare ft[idx] kx ky kz := by
  have hpos : idx * 343 + kx * 49 + ky * 7 + kz < ft.size * 343 := by omega
  rw [Array.getD_eq_getD_getElem?]
  dsimp only [buildTileTable]
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega), Option.getD_some, Array.getElem_ofFn]
  have hd : (idx * 343 + kx * 49 + ky * 7 + kz) / 343 = idx := by omega
  have hr : (idx * 343 + kx * 49 + ky * 7 + kz) % 343 = kx * 49 + ky * 7 + kz := by omega
  have hkx : (kx * 49 + ky * 7 + kz) / 49 = kx := by omega
  have hky : (kx * 49 + ky * 7 + kz) % 49 / 7 = ky := by omega
  have hkz : (kx * 49 + ky * 7 + kz) % 49 % 7 = kz := by omega
  simp only [hd, hr, hkx, hky, hkz]

private theorem sumTilesTblRec_eq (ft : Array FastTile) (keys13 : Array Nat)
    (hkeys7 : ∀ i : Fin 13, keys13.getD i.val 0 < 7) :
    ∀ (rem idx : Nat) (_hidx : idx + rem = ft.size) (acc : Int),
      sumTilesTblRec ft (buildTileTable ft) keys13 idx acc = sumTilesRec ft keys13 idx acc := by
  intro rem
  induction rem with
  | zero =>
    intro idx _hidx acc
    have hid : idx = ft.size := by omega
    subst hid
    unfold sumTilesTblRec sumTilesRec
    simp
  | succ rem ih =>
    intro idx _hidx acc
    have hlt : idx < ft.size := by omega
    unfold sumTilesTblRec sumTilesRec
    simp only [hlt, ↓reduceDIte]
    set t := ft[idx]
    have hx : (if t.x < 13 then keys13.getD t.x 0 else 0) < 7 := by
      split_ifs with htx
      · exact hkeys7 ⟨t.x, htx⟩
      · omega
    have hy : (if t.y < 13 then keys13.getD t.y 0 else 0) < 7 := by
      split_ifs with hty
      · exact hkeys7 ⟨t.y, hty⟩
      · omega
    have hz : (if t.z < 13 then keys13.getD t.z 0 else 0) < 7 := by
      split_ifs with htz
      · exact hkeys7 ⟨t.z, htz⟩
      · omega
    rw [buildTileTable_get ft hlt hx hy hz]
    unfold tileFare
    dsimp only [t]
    have hpol (s : Nat) :
        (if s < 13 then oneEarPolArr.getD (if s < 13 then keys13.getD s 0 else 0) 0 else 0) =
        (if s < 13 then oneEarPolArr.getD (keys13.getD s 0) 0 else 0) := by
      split_ifs <;> rfl
    have hang (s : Nat) :
        (if s < 13 then oneEarAngArr.getD (if s < 13 then keys13.getD s 0 else 0) 0 else -FullStarRates.oneEar.flux) =
        (if s < 13 then oneEarAngArr.getD (keys13.getD s 0) 0 else -FullStarRates.oneEar.flux) := by
      split_ifs <;> rfl
    have hsid (s : Nat) :
        (if s < 13 then oneEarSidArr.getD (if s < 13 then keys13.getD s 0 else 0) 0 else 0) =
        (if s < 13 then oneEarSidArr.getD (keys13.getD s 0) 0 else 0) := by
      split_ifs <;> rfl
    simp only [hpol, hang, hsid]
    set wt := 100000 - ((if ft[idx].x < 13 then oneEarPolArr.getD (keys13.getD ft[idx].x 0) 0 else 0) +
      (if ft[idx].y < 13 then oneEarPolArr.getD (keys13.getD ft[idx].y 0) 0 else 0) +
      (if ft[idx].z < 13 then oneEarPolArr.getD (keys13.getD ft[idx].z 0) 0 else 0))
    set tup := sortPairs
      (if ft[idx].x < 13 then oneEarAngArr.getD (keys13.getD ft[idx].x 0) 0 else -FullStarRates.oneEar.flux)
      ((if ft[idx].x < 13 then oneEarSidArr.getD (keys13.getD ft[idx].x 0) 0 else 0) + ft[idx].ux)
      (if ft[idx].y < 13 then oneEarAngArr.getD (keys13.getD ft[idx].y 0) 0 else -FullStarRates.oneEar.flux)
      ((if ft[idx].y < 13 then oneEarSidArr.getD (keys13.getD ft[idx].y 0) 0 else 0) + ft[idx].uy)
      (if ft[idx].z < 13 then oneEarAngArr.getD (keys13.getD ft[idx].z 0) 0 else -FullStarRates.oneEar.flux)
      ((if ft[idx].z < 13 then oneEarSidArr.getD (keys13.getD ft[idx].z 0) 0 else 0) + ft[idx].uz)
    cases fastCanonIdxMap[hash7 wt tup.1 tup.2.1 tup.2.2.1 tup.2.2.2.1 tup.2.2.2.2.1 tup.2.2.2.2.2]? with
    | none => rfl
    | some ci =>
      dsimp only
      cases canonArr[ci]? with
      | none => rfl
      | some e =>
        dsimp only
        by_cases he : (e.w == wt && e.a0 == tup.1 && e.b0 == tup.2.1 && e.a1 == tup.2.2.1 &&
            e.b1 == tup.2.2.2.1 && e.a2 == tup.2.2.2.2.1 && e.b2 == tup.2.2.2.2.2) = true
        · simp only [he, ↓reduceIte]
          exact ih (idx + 1) (by omega) _
        · simp only [he, Bool.false_eq_true, ↓reduceIte]

private theorem sumTilesRec_of_tbl (ft : Array FastTile) (keys13 : Array Nat)
    (hkeys7 : ∀ i : Fin 13, keys13.getD i.val 0 < 7) (total : Int)
    (h : sumTilesTblRec ft (buildTileTable ft) keys13 0 0 = some total) :
    sumTilesRec ft keys13 0 0 = some total := by
  rwa [← sumTilesTblRec_eq ft keys13 hkeys7 ft.size 0 (Nat.zero_add _) 0]

private theorem oneEarRejectsFast_sound (m : Fin 664) (v : ElevenWord.Code)
    (count : ∑ i : ElevenGraph.Rim, ElevenWord.widthAt v i = 16)
    {a : ElevenGraph.Rim} {b : Fin 3} (mark : v.ear = some (a, b))
    (fit : b.val + 2 ≤ ElevenWord.advance v a)
    (ft : Array FastTile) (hmt : modelTilesOk m ft = true)
    (degs13 widths11 : Array Nat)
    (hdegs : ∀ i : Fin 13, degs13.getD i.val 0 =
      ElevenWord.degree (ZeroElevenBase.native m) v (ZeroTaxOriginal.decode i))
    (hdeg10 : ∀ i : Fin 13, degs13.getD i.val 0 ≤ 10)
    (hw11 : ∀ j : ElevenGraph.Rim, widths11.getD j.val 0 = ElevenWord.widthAt v j)
    (ePos : Nat)
    (hePos : ePos = CurvatureRing.prefix (ElevenWord.widthAt v) a.val + b.val)
    (hrej : oneEarRejectsFast ft (buildTileTable ft) degs13 widths11 ePos = true) :
    FullStarOneRates.fails (ZeroElevenBase.native m) v = true := by
  set mn := ZeroElevenBase.native m
  have hreg : FullStarPort.regular v := (CurvatureRing.registered v count mark fit).1
  unfold oneEarRejectsFast at hrej
  set keys13 := Array.ofFn fun i : Fin 13 => min 9 (degs13.getD i.val 0 - 4)
  have hkeys13 : ∀ i : Fin 13, keys13.getD i.val 0 = (FullStarModel.key mn v i).val := by
    intro i
    dsimp only [keys13]
    rw [array_getD_ofFn]
    simp [FullStarModel.key, hdegs i]
  have hkeys7 : ∀ i : Fin 13, keys13.getD i.val 0 < 7 := by
    intro i
    dsimp only [keys13]
    rw [array_getD_ofFn]
    have hi := hdeg10 i
    omega
  cases htiles : sumTilesTblRec ft (buildTileTable ft) keys13 0 0 with
  | none => simp [htiles] at hrej
  | some sumTiles =>
    simp only [htiles, decide_eq_true_eq] at hrej
    obtain ⟨hpres, hsum_t⟩ := sumTilesRec_sound m v ft hmt keys13 hkeys13 sumTiles
      (sumTilesRec_of_tbl ft keys13 hkeys7 sumTiles htiles)
    have hk13_shell : ∀ j : ElevenGraph.Rim,
        keys13.getD j.val 0 = (FullStarModel.key mn v (FullStarOwners.shellId j)).val := fun j =>
      hkeys13 (FullStarOwners.shellId j)
    have houter := sum_outer_eq_sumOuterRec v count mark fit mn widths11 keys13 hw11 hk13_shell ePos hePos
    set so := sumOuterRec widths11 keys13 ePos ((ePos + 15) % 16) ((ePos + 1) % 16) 0 0 0
    have hrq : FullStarZero.required FullStarRates.oneEar mn v =
        ((sumReqRec keys13 0 oneEarBaseReq : Int) : ℚ) / (10 ^ 25 : ℚ) := by
      simp only [FullStarZero.required, lowerQ_eq_lowerScaled]
      rw [← Finset.sum_div, ← add_div]
      congr 1
      norm_cast
      suffices hinv : ∀ (rem i : Nat) (hi : i + rem = 13) (acc : Int),
          sumReqRec keys13 i acc =
          acc + ∑ k : Fin 13, if i ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.oneEar (FullStarModel.key mn v k)) else 0 by
        have h0 := hinv 13 0 rfl oneEarBaseReq
        have hzero : ∀ k : Fin 13, 0 ≤ k.val := fun k => Nat.zero_le _
        simpa [oneEarBaseReq, hzero] using h0.symm
      intro rem
      induction rem with
      | zero =>
        intro i hi acc
        have hi13 : i = 13 := by omega
        subst hi13
        unfold sumReqRec
        have hnone : ∀ k : Fin 13, ¬ (13 ≤ k.val) := fun k => by have := k.isLt; omega
        simp [hnone]
      | succ rem ih =>
        intro i hi acc
        have hilt : i < 13 := by omega
        let kf : Fin 13 := ⟨i, hilt⟩
        have hstep_sum : (∑ k : Fin 13, if i ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.oneEar (FullStarModel.key mn v k)) else 0) =
            lowerScaled (FullStarRates.Fee FullStarRates.oneEar (FullStarModel.key mn v kf)) +
            ∑ k : Fin 13, if i + 1 ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.oneEar (FullStarModel.key mn v k)) else 0 := by
          have hsp (k : Fin 13) :
              (if i ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.oneEar (FullStarModel.key mn v k)) else 0) =
              (if k.val = i then lowerScaled (FullStarRates.Fee FullStarRates.oneEar (FullStarModel.key mn v k)) else 0) +
              (if i + 1 ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.oneEar (FullStarModel.key mn v k)) else 0) := by
            split_ifs <;> omega
          simp_rw [hsp, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single kf]
          · simp [kf]
          · intro b _ hne
            have : b.val ≠ i := fun h => hne (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep_sum]
        unfold sumReqRec
        simp only [hilt, ↓reduceIte]
        have hthis := hkeys13 kf
        change keys13.getD i 0 = (FullStarModel.key mn v kf).val at hthis
        have hreq_eq : oneEarReqArr.getD (keys13.getD i 0) 0 =
            lowerScaled (FullStarRates.Fee FullStarRates.oneEar (FullStarModel.key mn v kf)) := by
          rw [hthis, ← oneEarReq_eq]
        rw [hreq_eq, ih (i + 1) (by omega) (acc + _)]
        omega
    have hlt_q : ∑ t ∈ tiles mn, ((FullStarLookup.price FullStarRates.oneEar mn v t).getD 0 : ℚ) / (Faces.FullFaceGrid.den : ℚ) +
        ∑ z : ElevenNumbering.Outer v, FullStarPort.paid (FullStarSwitch.cost true) FullStarNeighbor.cost FullStarCut.cost mn v z <
        FullStarZero.required FullStarRates.oneEar mn v := by
      rw [← Finset.sum_div, houter, hrq]
      have hsum_cast : (∑ t ∈ tiles mn, ((FullStarLookup.price FullStarRates.oneEar mn v t).getD 0 : ℚ)) = (sumTiles : ℚ) := by
        exact_mod_cast hsum_t
      rw [hsum_cast]
      have hden : (Faces.FullFaceGrid.den : ℚ) = (2 ^ 32 : ℚ) := by norm_num [Faces.FullFaceGrid.den]
      rw [hden, ← add_div]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hrej
    simp only [FullStarOneRates.fails, FullStarOne.fails, FullStarOne.rejects, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hreg, hpres⟩, hlt_q⟩

private theorem marked_B_eq (j : FullStarPolygon.Key) :
    (FullStarRates.B FullStarRates.marked j : Int) = markedSidArr.getD j.val 0 := by
  simp only [FullStarRates.B, markedSidArr]
  rw [array_getD_ofFn]

private theorem marked_U_eq (j : FullStarPolygon.Key) :
    (FullStarRates.U FullStarRates.marked j : Int) = markedPolArr.getD j.val 0 := by
  simp only [FullStarRates.U, markedPolArr]
  rw [array_getD_ofFn]

private theorem marked_Fee_eq (j : FullStarPolygon.Key) :
    FullStarRates.Fee FullStarRates.marked j = markedAngArr.getD j.val 0 := by
  simp only [FullStarRates.Fee, markedAngArr]
  rw [array_getD_ofFn]

private theorem markedReq_eq (j : FullStarPolygon.Key) :
    lowerScaled (FullStarRates.Fee FullStarRates.marked j) = markedReqArr.getD j.val 0 := by
  simp only [markedReqArr]
  rw [array_getD_ofFn]

private theorem markedUnit_eq (knd : Fin 3) (k : FullStarPolygon.Key) (l r : Bool) :
    ((Marked.FullStarMarkedPrices.units.getD (knd.val * 4 + l.toNat + 2 * r.toNat) []).getD k.val 0) =
      markedUnitsArr.getD ((knd.val * 4 + l.toNat + 2 * r.toNat) * 10 + k.val) 0 := by
  let row := knd.val * 4 + l.toNat + 2 * r.toNat
  have hrow : row < 12 := by
    have hk := knd.isLt; cases l <;> cases r <;> dsimp [row] <;> omega
  have hidx : row * 10 + k.val < 120 := by
    have hk := k.isLt; omega
  have hdiv : (row * 10 + k.val) / 10 = row := by
    have hk := k.isLt; omega
  have hmod : (row * 10 + k.val) % 10 = k.val := by
    have hk := k.isLt; omega
  change (Marked.FullStarMarkedPrices.units.getD row []).getD k.val 0 =
    markedUnitsArr.getD (row * 10 + k.val) 0
  rw [markedUnitsArr, array_getD_ofFn _ _ ⟨row * 10 + k.val, hidx⟩, hdiv, hmod]

private def markedPortInt (mn : Fin 1038) (v : ElevenWord.Code) (ePos : Nat)
    (j : ElevenGraph.Rim) (s : Nat) : Int :=
  let k := (FullStarModel.key mn v (FullStarOwners.shellId j)).val
  let pos := CurvatureRing.prefix (ElevenWord.widthAt v) j.val
  let wd := ElevenWord.widthAt v j
  let p := pos + s
  let lf : Bool := decide (0 < s)
  let rf : Bool := decide (s + 1 < wd)
  let knd := if p == ePos then 2 else if p == (ePos + 15) % 16 || p == (ePos + 1) % 16 then 1 else 0
  let sw := p != ePos && p == (ePos + 15) % 16
  let l' := if sw then rf else lf
  let r' := if sw then lf else rf
  let row := knd * 4 + l'.toNat + 2 * r'.toNat
  markedUnitsArr.getD (row * 10 + k) 0

private theorem sum_outerM_eq_sumOuterMRec (v : ElevenWord.Code)
    (count : ∑ i : ElevenGraph.Rim, ElevenWord.widthAt v i = 16)
    {a : ElevenGraph.Rim} {b : Fin 3} (mark : v.ear = some (a, b))
    (fit : b.val + 2 ≤ ElevenWord.advance v a)
    (mn : Fin 1038)
    (widths11 keys13 : Array Nat)
    (hw11 : ∀ j : ElevenGraph.Rim, widths11.getD j.val 0 = ElevenWord.widthAt v j)
    (hk13 : ∀ j : ElevenGraph.Rim, keys13.getD j.val 0 = (FullStarModel.key mn v (FullStarOwners.shellId j)).val)
    (ePos : Nat)
    (hePos : ePos = CurvatureRing.prefix (ElevenWord.widthAt v) a.val + b.val) :
    (∑ z : ElevenNumbering.Outer v,
      Marked.FullStarMarkedRole.price Marked.FullStarMarkedPrices.price mn v z) =
    ((sumOuterMRec widths11 keys13 ePos ((ePos + 15) % 16) ((ePos + 1) % 16) 0 0 0 : Int) : ℚ) / (2 ^ 32 : ℚ) := by
  have hfee := fee_eq_one_of_ear v mark
  have hw_a : ElevenWord.widthAt v a = ElevenWord.advance v a - 1 := by
    simp [ElevenWord.widthAt, hfee]
  have ha_le16 : CurvatureRing.prefix (ElevenWord.widthAt v) a.val + ElevenWord.widthAt v a ≤ 16 := by
    have hpt := prefix_le_total (ElevenWord.widthAt v) (a.val + 1) a.isLt
    rw [prefix_succ _ _ a.isLt, count] at hpt
    omega
  have hePos_lt : ePos < 16 := by omega
  let eFin : Fin 16 := ⟨ePos, hePos_lt⟩
  have hpos_a : CurvatureRing.position v count ⟨a, ⟨b.val, by omega⟩⟩ = eFin := by
    apply Fin.ext; exact hePos.symm
  have hear : FullStarPort.ear v = fin17Ear eFin := by
    simp only [FullStarPort.ear, mark]
    have hport := CurvatureRing.original_port v count mark fit a b.val (by omega)
    rw [hport]
    have hval : (CurvatureRing.position v count ⟨a, ⟨b.val, by omega⟩⟩).val = ePos := by
      simpa using congrArg Fin.val hpos_a
    simp only [CurvatureRing.serial, hval, ← hePos, Nat.lt_irrefl, ↓reduceIte, add_zero, fin17Ear]
    apply Fin.ext
    change ePos % 17 = ePos
    exact Nat.mod_eq_of_lt (by omega)
  have hj_le : ∀ j : ElevenGraph.Rim,
      CurvatureRing.prefix (ElevenWord.widthAt v) j.val + ElevenWord.widthAt v j ≤ 16 := by
    intro j
    have hpt := prefix_le_total (ElevenWord.widthAt v) (j.val + 1) j.isLt
    rw [prefix_succ _ _ j.isLt, count] at hpt
    omega
  let portInt := markedPortInt mn v ePos
  have hterm (z : ElevenNumbering.Outer v) :
      Marked.FullStarMarkedRole.price Marked.FullStarMarkedPrices.price mn v z =
      ((portInt z.fst z.snd.val : Int) : ℚ) / (2 ^ 32 : ℚ) := by
    set j := z.fst
    set s := z.snd
    set p : Nat := CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s.val
    have hp16 : p < 16 := by
      have hjl := hj_le z.fst; have hsl := z.snd.isLt
      dsimp only [p, j, s]
      omega
    let pFin : Fin 16 := ⟨p, hp16⟩
    have hstart : FullStarPort.start v z = fin17Start eFin pFin := by
      simp only [FullStarPort.start]
      rw [CurvatureRing.original_port v count mark fit j s.val s.isLt.le]
      simp only [hpos_a, CurvatureRing.serial, fin17Start, eFin, pFin]
      apply Fin.ext
      have hs : p + (if ePos < p then 1 else 0) = p + (if p ≤ ePos then 0 else 1) := by
        split_ifs <;> omega
      have hplt : p + (if p ≤ ePos then 0 else 1) < 17 := by split_ifs <;> omega
      change (p + (if ePos < p then 1 else 0)) % 17 = p + (if p ≤ ePos then 0 else 1)
      rw [hs, Nat.mod_eq_of_lt hplt]
    have hstop : FullStarPort.stop v z = fin17Stop eFin pFin := by
      simp only [FullStarPort.stop]
      rw [CurvatureRing.original_port v count mark fit j (s.val + 1) s.isLt]
      simp only [hpos_a, CurvatureRing.serial, fin17Stop, eFin, pFin]
      apply Fin.ext
      have hs : p + 1 + (if ePos < p + 1 then 1 else 0) = p + (if p < ePos then 1 else 2) := by
        split_ifs <;> omega
      have hp1 : CurvatureRing.prefix (ElevenWord.widthAt v) j.val + (s.val + 1) = p + 1 := by omega
      change (CurvatureRing.prefix (ElevenWord.widthAt v) j.val + (s.val + 1) +
        if ePos < CurvatureRing.prefix (ElevenWord.widthAt v) j.val + (s.val + 1) then 1 else 0) % 17 =
        (p + if p < ePos then 1 else 2) % 17
      rw [hp1, hs]
    have hkind := port_kind_fin16 eFin pFin
    have hm_kind := marked_port_kind_fin16 eFin pFin
    have hcut_eq : FullStarPort.cut v z = decide (p = ePos) := by
      simp only [FullStarPort.cut, hstart, hstop]
      rw [hkind.1]
      simp [Fin.ext_iff, pFin, eFin]
    have hkind_val :
        (Marked.FullStarMarkedRole.kind v z).val =
          if p == ePos then 2 else if p == (ePos + 15) % 16 || p == (ePos + 1) % 16 then 1 else 0 := by
      simp only [Marked.FullStarMarkedRole.kind, hcut_eq]
      by_cases hpe : p = ePos
      · simp [hpe]
      · have hpfin_ne : pFin ≠ eFin := fun he => hpe (congrArg Fin.val he)
        have htouch_eq : (FullStarPort.touches v (FullStarPort.start v z) ||
            FullStarPort.touches v (FullStarPort.stop v z)) =
            decide (p = (ePos + 15) % 16 ∨ p = (ePos + 1) % 16) := by
          simp only [FullStarPort.touches, hear, hstart, hstop]
          exact hkind.2 hpfin_ne
        have hpe_b : (p == ePos) = false := beq_false_of_ne hpe
        simp only [hpe, ↓reduceIte, decide_false, Bool.false_eq_true, hpe_b, htouch_eq]
        by_cases hnbr : p = (ePos + 15) % 16 ∨ p = (ePos + 1) % 16
        · rcases hnbr with hn | hn <;> simp [hn]
        · have hnbr_f : (p == (ePos + 15) % 16 || p == (ePos + 1) % 16) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
          simp [hnbr, hnbr_f]
    have hsw_eq : Marked.FullStarMarkedRole.reverseFee v z =
        (p != ePos && p == (ePos + 15) % 16) := by
      simp only [Marked.FullStarMarkedRole.reverseFee, FullStarPort.cut, FullStarPort.touches,
        hear, hstart, hstop]
      rw [hm_kind]
      cases h1 : (p == ePos)
      · have hne : pFin ≠ eFin := fun h => beq_eq_false_iff_ne.mp h1 (congrArg Fin.val h)
        cases h2 : (p == (ePos + 15) % 16)
        · have hnr : pFin.val ≠ (eFin.val + 15) % 16 := beq_eq_false_iff_ne.mp h2
          rw [decide_eq_false (fun h => hnr h.2)]
          simp [bne, h1]
        · have hr : pFin.val = (eFin.val + 15) % 16 := beq_iff_eq.mp h2
          rw [decide_eq_true ⟨hne, hr⟩]
          simp [bne, h1]
      · have hfe : pFin = eFin := Fin.ext (beq_iff_eq.mp h1)
        rw [decide_eq_false (fun h => h.1 hfe)]
        simp [bne, h1]
    simp only [Marked.FullStarMarkedRole.price, Marked.FullStarMarkedPrices.price, Marked.FullStarMarkedRole.orient,
      Marked.FullStarMarkedRole.leftFlag, Marked.FullStarMarkedRole.rightFlag]
    rw [markedUnit_eq, hkind_val, hsw_eq]
    rfl
  simp_rw [hterm]
  rw [Fintype.sum_sigma]
  let sliceCostM (j : ElevenGraph.Rim) : Int :=
    ∑ s : Fin (ElevenWord.widthAt v j), portInt j s.val
  have hinner (j : ElevenGraph.Rim) :
      (∑ s : Fin (ElevenWord.widthAt v j), ((portInt j s.val : Int) : ℚ) / (2 ^ 32 : ℚ)) =
      ((sliceCostM j : Int) : ℚ) / (2 ^ 32 : ℚ) := by
    rw [← Finset.sum_div]
    norm_cast
  simp_rw [hinner]
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  have hslice_eq (j : ElevenGraph.Rim) (acc : Int) :
      sumOuterMSlice (keys13.getD j.val 0) (CurvatureRing.prefix (ElevenWord.widthAt v) j.val)
        ePos ((ePos + 15) % 16) ((ePos + 1) % 16) (ElevenWord.widthAt v j) 0 acc =
      acc + sliceCostM j := by
    set wd := ElevenWord.widthAt v j
    have hk_j : keys13.getD j.val 0 = (FullStarModel.key mn v (FullStarOwners.shellId j)).val := hk13 j
    suffices hs_inv : ∀ (rem s : Nat) (hs : s + rem = wd) (a0 : Int),
        sumOuterMSlice (keys13.getD j.val 0) (CurvatureRing.prefix (ElevenWord.widthAt v) j.val)
          ePos ((ePos + 15) % 16) ((ePos + 1) % 16) wd s a0 =
        a0 + ∑ i : Fin wd, if s ≤ i.val then portInt j i.val else 0 by
      have h0 := hs_inv wd 0 (Nat.zero_add _) acc
      have h0le : ∀ i : Fin wd, 0 ≤ i.val := fun i => Nat.zero_le _
      simpa [sliceCostM, h0le] using h0
    intro rem
    induction rem with
    | zero =>
      intro s hs a0
      have hsw : s = wd := by omega
      subst hsw
      unfold sumOuterMSlice
      have hnone : ∀ i : Fin wd, ¬ (wd ≤ i.val) := fun i => by have := i.isLt; omega
      simp [hnone]
    | succ rem ih =>
      intro s hs a0
      have hslt : s < wd := by omega
      let sf : Fin wd := ⟨s, hslt⟩
      have hstep_sum : (∑ i : Fin wd, if s ≤ i.val then portInt j i.val else 0) =
          portInt j s + (∑ i : Fin wd, if s + 1 ≤ i.val then portInt j i.val else 0) := by
        generalize (portInt j : Nat → Int) = pf
        have hsp (i : Fin wd) :
            (if s ≤ i.val then pf i.val else 0) =
            (if i.val = s then pf i.val else 0) + (if s + 1 ≤ i.val then pf i.val else 0) := by
          split_ifs <;> omega
        simp_rw [hsp, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single sf]
        · simp only [sf, ↓reduceIte]
        · intro b _ hne
          have hbn : b.val ≠ s := fun h => hne (Fin.ext h)
          simp only [hbn, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold sumOuterMSlice
      simp only [hslt, ↓reduceIte]
      have hunit_eq :
          markedUnitsArr.getD
            (((if CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s == ePos then 2
              else if CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s == (ePos + 15) % 16 ||
                  CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s == (ePos + 1) % 16 then 1 else 0) * 4 +
              (if (CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s != ePos &&
                  CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s == (ePos + 15) % 16) = true then
                decide (s + 1 < wd) else decide (0 < s)).toNat +
              2 * (if (CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s != ePos &&
                  CurvatureRing.prefix (ElevenWord.widthAt v) j.val + s == (ePos + 15) % 16) = true then
                decide (0 < s) else decide (s + 1 < wd)).toNat) * 10 + keys13.getD j.val 0) 0 =
          portInt j s := by
        dsimp only [portInt, markedPortInt, wd]; rw [hk_j]
      rw [hunit_eq, hstep_sum, ih (s + 1) (by omega) (a0 + portInt j s)]
      omega
  suffices hinv : ∀ (rem j : Nat) (hj : j + rem = 11) (acc : Int),
      sumOuterMRec widths11 keys13 ePos ((ePos + 15) % 16) ((ePos + 1) % 16) j
        (CurvatureRing.prefix (ElevenWord.widthAt v) j) acc =
      acc + ∑ i : ElevenGraph.Rim, if j ≤ i.val then sliceCostM i else 0 by
    have h0 := hinv 11 0 rfl 0
    have h0le : ∀ i : ElevenGraph.Rim, 0 ≤ i.val := fun i => Nat.zero_le _
    simpa [CurvatureRing.prefix, zero_add, h0le] using h0.symm
  intro rem
  induction rem with
  | zero =>
    intro j hj acc
    have hj11 : j = 11 := by omega
    subst hj11
    unfold sumOuterMRec
    have hnone : ∀ i : ElevenGraph.Rim, ¬ (11 ≤ i.val) := fun i => by have := i.isLt; omega
    simp [hnone]
  | succ rem ih =>
    intro j hj acc
    have hjlt : j < 11 := by omega
    let jf : ElevenGraph.Rim := ⟨j, hjlt⟩
    have hw_j : widths11.getD j 0 = ElevenWord.widthAt v jf := hw11 jf
    have hstep_sum : (∑ i : ElevenGraph.Rim, if j ≤ i.val then sliceCostM i else 0) =
        sliceCostM jf + (∑ i : ElevenGraph.Rim, if j + 1 ≤ i.val then sliceCostM i else 0) := by
      have hsp (i : ElevenGraph.Rim) :
          (if j ≤ i.val then sliceCostM i else 0) =
          (if i.val = j then sliceCostM i else 0) + (if j + 1 ≤ i.val then sliceCostM i else 0) := by
        split_ifs <;> omega
      simp_rw [hsp, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single jf]
      · simp [jf]
      · intro b _ hne
        have : b.val ≠ j := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep_sum]
    unfold sumOuterMRec
    simp only [hjlt, ↓reduceIte, hw_j]
    by_cases hwd0 : 0 < ElevenWord.widthAt v jf
    · simp only [hwd0, ↓reduceIte]
      have hpref : CurvatureRing.prefix (ElevenWord.widthAt v) j + ElevenWord.widthAt v jf =
          CurvatureRing.prefix (ElevenWord.widthAt v) (j + 1) := (prefix_succ _ j hjlt).symm
      rw [hslice_eq jf acc, hpref, ih (j + 1) (by omega) (acc + sliceCostM jf)]
      omega
    · have hwd_eq0 : ElevenWord.widthAt v jf = 0 := by omega
      have hslice0 : sliceCostM jf = 0 := by
        simp [sliceCostM, hwd_eq0]
      simp only [Nat.lt_irrefl, ↓reduceIte, hwd_eq0, hslice0, zero_add]
      have hpref : CurvatureRing.prefix (ElevenWord.widthAt v) j =
          CurvatureRing.prefix (ElevenWord.widthAt v) (j + 1) := by
        rw [prefix_succ _ j hjlt, hwd_eq0, add_zero]
      rw [hpref]
      exact ih (j + 1) (by omega) acc

section
open scoped Fin.NatCast

private theorem tileFareM_eq_some {t : FastTile} {kx ky kz : Nat} {bx byy : Bool}
    {wt a0 b0 a1 b1 a2 b2 f : Int}
    (hwt : wt = 100000 - ((if t.x < 13 then markedPolArr.getD kx 0 else 0) +
        (if t.y < 13 then markedPolArr.getD ky 0 else 0) +
        (if t.z < 13 then markedPolArr.getD kz 0 else 0)))
    (hsp : (a0, b0, a1, b1, a2, b2) = sortPairs
        (if t.x < 13 then markedAngArr.getD kx 0 else -FullStarRates.marked.flux)
        ((if t.x < 13 then markedSidArr.getD kx 0 else 0) + t.ux -
          if t.z ≥ 13 && t.x < 11 && bx then FullStarRates.marked.interface else 0)
        (if t.y < 13 then markedAngArr.getD ky 0 else -FullStarRates.marked.flux)
        ((if t.y < 13 then markedSidArr.getD ky 0 else 0) + t.uy -
          if t.z ≥ 13 && t.y < 11 && byy then FullStarRates.marked.interface else 0)
        (if t.z < 13 then markedAngArr.getD kz 0 else -FullStarRates.marked.flux)
        ((if t.z < 13 then markedSidArr.getD kz 0 else 0) + t.uz))
    (h : tileFareM t kx ky kz bx byy = some f) :
    ∃ ci : Nat, ∃ _hci : ci < canonArr.size,
      canonArr[ci].w = wt ∧ canonArr[ci].a0 = a0 ∧ canonArr[ci].b0 = b0 ∧
      canonArr[ci].a1 = a1 ∧ canonArr[ci].b1 = b1 ∧ canonArr[ci].a2 = a2 ∧ canonArr[ci].b2 = b2 ∧
      canonArr[ci].fare = f := by
  dsimp only [tileFareM] at h
  rw [← hwt, ← hsp] at h
  dsimp only at h
  generalize hm : fastCanonIdxMap[hash7 wt a0 b0 a1 b1 a2 b2]? = mo at h
  cases mo with
  | none => cases h
  | some ci =>
    dsimp only at h
    generalize hc : canonArr[ci]? = co at h
    cases co with
    | none => cases h
    | some e =>
      dsimp only at h
      cases hm2 : (e.w == wt && e.a0 == a0 && e.b0 == b0 && e.a1 == a1 && e.b1 == b1 && e.a2 == a2 && e.b2 == b2)
      · simp only [hm2, Bool.false_eq_true, ↓reduceIte] at h
        cases h
      · simp only [hm2, ↓reduceIte, Option.some.injEq] at h
        have hci : ci < canonArr.size := by
          by_contra hle
          simp [Array.getElem?_eq_none (Nat.le_of_not_lt hle)] at hc
        have he_eq : canonArr[ci] = e := Option.some.inj ((Array.getElem?_eq_getElem hci).symm.trans hc)
        simp only [Bool.and_eq_true, beq_iff_eq] at hm2
        refine ⟨ci, hci, ?_⟩
        rw [he_eq]
        exact ⟨hm2.1.1.1.1.1.1, hm2.1.1.1.1.1.2, hm2.1.1.1.1.2,
          hm2.1.1.1.2, hm2.1.1.2, hm2.1.2, hm2.2, h⟩

private theorem sumTilesMRec_sound (m : Fin 664) (v : ElevenWord.Code)
    (ft : Array FastTile) (hmt : modelMarkedTilesOk m ft = true)
    (keys13 widths11 : Array Nat)
    (hkeys13 : ∀ i : Fin 13, keys13.getD i.val 0 = (FullStarModel.key (ZeroElevenBase.native m) v i).val)
    (hw11 : ∀ j : ElevenGraph.Rim, widths11.getD j.val 0 = ElevenWord.widthAt v j)
    (total : Int) (hsum : sumTilesMRec ft keys13 widths11 0 0 = some total) :
    (tiles (ZeroElevenBase.native m)).checkAll
      (fun t => (FullStarLookup.price FullStarRates.marked (ZeroElevenBase.native m) v t).isSome) = true ∧
    ∑ t ∈ tiles (ZeroElevenBase.native m),
      (FullStarLookup.price FullStarRates.marked (ZeroElevenBase.native m) v t).getD 0 = total := by
  set mn := ZeroElevenBase.native m
  set ts := tiles mn
  simp only [modelMarkedTilesOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hmt
  rcases hmt with ⟨⟨hcard, hnodup_triples⟩, hft_all⟩
  let tileAt (idx : Nat) (h : idx < ft.size) : Tile :=
    have ht := hft_all idx h
    by
      split_ifs at ht with hlt
      exact {⟨ft[idx].x, by omega⟩, ⟨ft[idx].y, by omega⟩, ⟨ft[idx].z, by omega⟩}
  have htile_props (idx : Nat) (h : idx < ft.size) :
      let t := ft[idx]
      ∃ hlt : t.x < t.y ∧ t.y < t.z ∧ t.z < 24,
        let sx : Site := ⟨t.x, by omega⟩
        let sy : Site := ⟨t.y, by omega⟩
        let sz : Site := ⟨t.z, by omega⟩
        let tile : Tile := {sx, sy, sz}
        tileAt idx h = tile ∧ tile ∈ ts ∧
        (decide (FullStarSides.kind tile = 4) = decide (t.z ≥ 13)) ∧
        (t.z ≥ 13 → t.x < 11 ∧ t.y < 11) ∧
        t.ux = FullStarSides.unitCoefficient FullStarRates.marked mn tile sx ∧
        t.uy = FullStarSides.unitCoefficient FullStarRates.marked mn tile sy ∧
        t.uz = FullStarSides.unitCoefficient FullStarRates.marked mn tile sz := by
    have ht := hft_all idx h
    split_ifs at ht with hlt
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, beq_iff_eq] at ht
    refine ⟨hlt, by simp [tileAt, hlt], ht.1.1.1.1.1, ht.1.1.1.1.2, ?_, ht.1.1.2, ht.1.2, ht.2⟩
    intro hz
    rcases ht.1.1.1.2 with hnz | hxy
    · exact absurd hz hnz
    · exact hxy
  have hrec : ∀ (rem idx : Nat) (hidx : idx + rem = ft.size) (acc : Int),
      sumTilesMRec ft keys13 widths11 idx acc = some total →
      (∀ k (hk : k < ft.size), idx ≤ k →
        ∃ f, FullStarLookup.price FullStarRates.marked mn v (tileAt k hk) = some f) ∧
      acc + ∑ k : Fin (ft.size - idx),
        (FullStarLookup.price FullStarRates.marked mn v (tileAt (idx + k.val) (by omega))).getD 0 = total := by
    intro rem
    induction rem with
    | zero =>
      intro idx hidx acc hs
      have hid : idx = ft.size := by omega
      subst hid
      unfold sumTilesMRec at hs
      simp only [Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at hs
      refine ⟨fun k hk hik => by omega, ?_⟩
      simp [hs]
    | succ rem ih =>
      intro idx hidx acc hs
      have hlt : idx < ft.size := by omega
      unfold sumTilesMRec at hs
      simp only [hlt, ↓reduceDIte] at hs
      obtain ⟨hlt_t, hta, hmem, hkind4, hshell, hux, huy, huz⟩ := htile_props idx hlt
      let sx : Site := ⟨ft[idx].x, by have := hlt_t.1; have := hlt_t.2.1; have := hlt_t.2.2; omega⟩
      let sy : Site := ⟨ft[idx].y, by have := hlt_t.2.1; have := hlt_t.2.2; omega⟩
      let sz : Site := ⟨ft[idx].z, hlt_t.2.2⟩
      let tile : Tile := {sx, sy, sz}
      have hsx : sx ≠ sy := fun h => by have := congrArg Fin.val h; dsimp [sx, sy] at this; exact absurd this (Nat.ne_of_lt hlt_t.1)
      have hsy : sy ≠ sz := fun h => by have := congrArg Fin.val h; dsimp [sy, sz] at this; exact absurd this (Nat.ne_of_lt hlt_t.2.1)
      have hxz : sx ≠ sz := fun h => by have hval := congrArg Fin.val h; dsimp [sx, sz] at hval; have hlt13 := Nat.lt_trans hlt_t.1 hlt_t.2.1; exact absurd hval (Nat.ne_of_lt hlt13)
      have hpol_eq (u : Site) :
          (if u.val < 13 then markedPolArr.getD (if u.val < 13 then keys13.getD u.val 0 else 0) 0 else 0) =
          FullStarTriangle.polygon FullStarRates.marked mn v u := by
        simp only [FullStarTriangle.polygon, FullStarTriangle.atVertex, FullStarTriangle.deepOrShell]
        split_ifs with hu
        · simp only [hkeys13 ⟨u.val, hu⟩, ← marked_U_eq]
        · rfl
      have hang_eq (u : Site) :
          (if u.val < 13 then markedAngArr.getD (if u.val < 13 then keys13.getD u.val 0 else 0) 0 else -FullStarRates.marked.flux) =
          FullStarTriangle.angle FullStarRates.marked mn v u := by
        simp only [FullStarTriangle.angle, FullStarTriangle.atVertex, FullStarTriangle.deepOrShell]
        split_ifs with hu
        · simp only [hkeys13 ⟨u.val, hu⟩, ← marked_Fee_eq]
        · rfl
      have hsid_eq (u : Site) :
          (if u.val < 13 then markedSidArr.getD (if u.val < 13 then keys13.getD u.val 0 else 0) 0 else 0) =
          FullStarTriangle.side FullStarRates.marked mn v u := by
        simp only [FullStarTriangle.side, FullStarTriangle.atVertex, FullStarTriangle.deepOrShell]
        split_ifs with hu
        · simp only [hkeys13 ⟨u.val, hu⟩, ← marked_B_eq]
        · rfl
      have hef_x :
          (if ft[idx].x < 13 then markedSidArr.getD (if ft[idx].x < 13 then keys13.getD ft[idx].x 0 else 0) 0 else 0) + ft[idx].ux -
            (if ft[idx].z ≥ 13 && ft[idx].x < 11 && (decide (ft[idx].z ≥ 13) && decide (ft[idx].x < 11) && decide (widths11.getD ft[idx].y 0 > 0))
              then FullStarRates.marked.interface else 0) =
          FullStarTriangle.edgeFee FullStarRates.marked mn v tile sx := by
        simp only [FullStarTriangle.edgeFee]
        rw [hsid_eq sx, hux]
        congr 1
        by_cases hz : ft[idx].z ≥ 13
        · have hk4 : FullStarSides.kind tile = 4 := by
            have hd := hkind4
            rw [decide_eq_true hz] at hd
            exact of_decide_eq_true hd
          obtain ⟨hx11, hy11⟩ := hshell hz
          have hy_cast : (sy.val : ElevenGraph.Rim) = ⟨ft[idx].y, hy11⟩ := by
            apply Fin.ext; simp [sy, Nat.mod_eq_of_lt hy11]
          have hex_iff : (∃ j ∈ tile, j ≠ sx ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)) ↔
              0 < widths11.getD ft[idx].y 0 := by
            rw [hw11 ⟨ft[idx].y, hy11⟩]
            constructor
            · rintro ⟨j, hjt, hjne, hj11, hpos⟩
              rcases Finset.mem_insert.mp hjt with rfl | hjt'
              · exact absurd rfl hjne
              · rcases Finset.mem_insert.mp hjt' with rfl | hjt''
                · rwa [hy_cast] at hpos
                · have : j = sz := Finset.mem_singleton.mp hjt''
                  subst this; change ft[idx].z < 11 at hj11; omega
            · intro hpos
              refine ⟨sy, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hsx.symm, hy11, ?_⟩
              rwa [hy_cast]
          have hc_eq : (ft[idx].z ≥ 13 && ft[idx].x < 11 &&
              (decide (ft[idx].z ≥ 13) && decide (ft[idx].x < 11) && decide (widths11.getD ft[idx].y 0 > 0))) =
              decide (widths11.getD ft[idx].y 0 > 0) := by
            simp [hz, hx11]
          rw [hc_eq]
          by_cases hwpos : 0 < widths11.getD ft[idx].y 0
          · have hex : ∃ j ∈ tile, j ≠ sx ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim) := hex_iff.mpr hwpos
            have hl : (if decide (widths11.getD ft[idx].y 0 > 0) = true then FullStarRates.marked.interface else 0) =
                FullStarRates.marked.interface := by
              split_ifs with h
              · rfl
              · exact absurd (decide_eq_true hwpos) h
            have hr : (if FullStarSides.kind tile = 4 ∧ sx.val < 11 ∧
                ∃ j ∈ tile, j ≠ sx ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)
                then FullStarRates.marked.interface else 0) =
                FullStarRates.marked.interface := by
              split_ifs with h
              · rfl
              · exact absurd ⟨hk4, hx11, hex⟩ h
            rw [hl, hr]
          · have hnex : ¬ (∃ j ∈ tile, j ≠ sx ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)) := fun h => hwpos (hex_iff.mp h)
            have hl : (if decide (widths11.getD ft[idx].y 0 > 0) = true then FullStarRates.marked.interface else 0) = 0 := by
              split_ifs with h
              · exact absurd (of_decide_eq_true h) hwpos
              · rfl
            have hr : (if FullStarSides.kind tile = 4 ∧ sx.val < 11 ∧
                ∃ j ∈ tile, j ≠ sx ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)
                then FullStarRates.marked.interface else 0) = 0 := by
              split_ifs with h
              · exact absurd h.2.2 hnex
              · rfl
            rw [hl, hr]
        · have hk4 : FullStarSides.kind tile ≠ 4 := by
            have hd := hkind4
            rw [decide_eq_false hz] at hd
            exact of_decide_eq_false hd
          simp [hz, hk4]
      have hef_y :
          (if ft[idx].y < 13 then markedSidArr.getD (if ft[idx].y < 13 then keys13.getD ft[idx].y 0 else 0) 0 else 0) + ft[idx].uy -
            (if ft[idx].z ≥ 13 && ft[idx].y < 11 && (decide (ft[idx].z ≥ 13) && decide (ft[idx].y < 11) && decide (widths11.getD ft[idx].x 0 > 0))
              then FullStarRates.marked.interface else 0) =
          FullStarTriangle.edgeFee FullStarRates.marked mn v tile sy := by
        simp only [FullStarTriangle.edgeFee]
        rw [hsid_eq sy, huy]
        congr 1
        by_cases hz : ft[idx].z ≥ 13
        · have hk4 : FullStarSides.kind tile = 4 := by
            have hd := hkind4
            rw [decide_eq_true hz] at hd
            exact of_decide_eq_true hd
          obtain ⟨hx11, hy11⟩ := hshell hz
          have hx_cast : (sx.val : ElevenGraph.Rim) = ⟨ft[idx].x, hx11⟩ := by
            apply Fin.ext; simp [sx, Nat.mod_eq_of_lt hx11]
          have hex_iff : (∃ j ∈ tile, j ≠ sy ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)) ↔
              0 < widths11.getD ft[idx].x 0 := by
            rw [hw11 ⟨ft[idx].x, hx11⟩]
            constructor
            · rintro ⟨j, hjt, hjne, hj11, hpos⟩
              rcases Finset.mem_insert.mp hjt with rfl | hjt'
              · rwa [hx_cast] at hpos
              · rcases Finset.mem_insert.mp hjt' with rfl | hjt''
                · exact absurd rfl hjne
                · have : j = sz := Finset.mem_singleton.mp hjt''
                  subst this; change ft[idx].z < 11 at hj11; omega
            · intro hpos
              refine ⟨sx, Finset.mem_insert_self _ _, hsx, hx11, ?_⟩
              rwa [hx_cast]
          have hc_eq : (ft[idx].z ≥ 13 && ft[idx].y < 11 &&
              (decide (ft[idx].z ≥ 13) && decide (ft[idx].y < 11) && decide (widths11.getD ft[idx].x 0 > 0))) =
              decide (widths11.getD ft[idx].x 0 > 0) := by
            simp [hz, hy11]
          rw [hc_eq]
          by_cases hwpos : 0 < widths11.getD ft[idx].x 0
          · have hex : ∃ j ∈ tile, j ≠ sy ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim) := hex_iff.mpr hwpos
            have hl : (if decide (widths11.getD ft[idx].x 0 > 0) = true then FullStarRates.marked.interface else 0) =
                FullStarRates.marked.interface := by
              split_ifs with h
              · rfl
              · exact absurd (decide_eq_true hwpos) h
            have hr : (if FullStarSides.kind tile = 4 ∧ sy.val < 11 ∧
                ∃ j ∈ tile, j ≠ sy ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)
                then FullStarRates.marked.interface else 0) =
                FullStarRates.marked.interface := by
              split_ifs with h
              · rfl
              · exact absurd ⟨hk4, hy11, hex⟩ h
            rw [hl, hr]
          · have hnex : ¬ (∃ j ∈ tile, j ≠ sy ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)) := fun h => hwpos (hex_iff.mp h)
            have hl : (if decide (widths11.getD ft[idx].x 0 > 0) = true then FullStarRates.marked.interface else 0) = 0 := by
              split_ifs with h
              · exact absurd (of_decide_eq_true h) hwpos
              · rfl
            have hr : (if FullStarSides.kind tile = 4 ∧ sy.val < 11 ∧
                ∃ j ∈ tile, j ≠ sy ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)
                then FullStarRates.marked.interface else 0) = 0 := by
              split_ifs with h
              · exact absurd h.2.2 hnex
              · rfl
            rw [hl, hr]
        · have hk4 : FullStarSides.kind tile ≠ 4 := by
            have hd := hkind4
            rw [decide_eq_false hz] at hd
            exact of_decide_eq_false hd
          simp [hz, hk4]
      have hef_z :
          (if ft[idx].z < 13 then markedSidArr.getD (if ft[idx].z < 13 then keys13.getD ft[idx].z 0 else 0) 0 else 0) + ft[idx].uz =
          FullStarTriangle.edgeFee FullStarRates.marked mn v tile sz := by
        simp only [FullStarTriangle.edgeFee]
        rw [hsid_eq sz, huz]
        have hnone : ¬ (FullStarSides.kind tile = 4 ∧ sz.val < 11 ∧
            ∃ j ∈ tile, j ≠ sz ∧ j.val < 11 ∧ 0 < ElevenWord.widthAt v (j.val : ElevenGraph.Rim)) := by
          intro ⟨hk4, hsz11, _⟩
          have hz : ft[idx].z ≥ 13 := of_decide_eq_true (hkind4.symm.trans (decide_eq_true hk4))
          change ft[idx].z < 11 at hsz11
          omega
        split_ifs with hbad
        · exact absurd hbad hnone
        · exact (sub_zero _).symm
      have hwt_eq :
          (100000 - ((if ft[idx].x < 13 then markedPolArr.getD (if ft[idx].x < 13 then keys13.getD ft[idx].x 0 else 0) 0 else 0) +
                     (if ft[idx].y < 13 then markedPolArr.getD (if ft[idx].y < 13 then keys13.getD ft[idx].y 0 else 0) 0 else 0) +
                     (if ft[idx].z < 13 then markedPolArr.getD (if ft[idx].z < 13 then keys13.getD ft[idx].z 0 else 0) 0 else 0))) =
          FullStarTriangle.weight FullStarRates.marked mn v tile := by
        rw [hpol_eq sx, hpol_eq sy, hpol_eq sz]
        simp only [FullStarTriangle.weight, tile]
        rw [Finset.sum_insert (by simp [hsx, hxz]), Finset.sum_insert (by simp [hsy]), Finset.sum_singleton]
        ring
      have hp_tile_sort :
          sortPairs (FullStarTriangle.angle FullStarRates.marked mn v sx)
            (FullStarTriangle.edgeFee FullStarRates.marked mn v tile sx)
            (FullStarTriangle.angle FullStarRates.marked mn v sy)
            (FullStarTriangle.edgeFee FullStarRates.marked mn v tile sy)
            (FullStarTriangle.angle FullStarRates.marked mn v sz)
            (FullStarTriangle.edgeFee FullStarRates.marked mn v tile sz) =
          sortPairs
            (if ft[idx].x < 13 then markedAngArr.getD (if ft[idx].x < 13 then keys13.getD ft[idx].x 0 else 0) 0 else -FullStarRates.marked.flux)
            ((if ft[idx].x < 13 then markedSidArr.getD (if ft[idx].x < 13 then keys13.getD ft[idx].x 0 else 0) 0 else 0) + ft[idx].ux -
              if ft[idx].z ≥ 13 && ft[idx].x < 11 && (decide (ft[idx].z ≥ 13) && decide (ft[idx].x < 11) && decide (widths11.getD ft[idx].y 0 > 0))
                then FullStarRates.marked.interface else 0)
            (if ft[idx].y < 13 then markedAngArr.getD (if ft[idx].y < 13 then keys13.getD ft[idx].y 0 else 0) 0 else -FullStarRates.marked.flux)
            ((if ft[idx].y < 13 then markedSidArr.getD (if ft[idx].y < 13 then keys13.getD ft[idx].y 0 else 0) 0 else 0) + ft[idx].uy -
              if ft[idx].z ≥ 13 && ft[idx].y < 11 && (decide (ft[idx].z ≥ 13) && decide (ft[idx].y < 11) && decide (widths11.getD ft[idx].x 0 > 0))
                then FullStarRates.marked.interface else 0)
            (if ft[idx].z < 13 then markedAngArr.getD (if ft[idx].z < 13 then keys13.getD ft[idx].z 0 else 0) 0 else -FullStarRates.marked.flux)
            ((if ft[idx].z < 13 then markedSidArr.getD (if ft[idx].z < 13 then keys13.getD ft[idx].z 0 else 0) 0 else 0) + ft[idx].uz) := by
        rw [← hang_eq sx, ← hang_eq sy, ← hang_eq sz, ← hef_x, ← hef_y, ← hef_z]
      split at hs
      · cases hs
      · rename_i fare htf
        obtain ⟨wt0, hwt0_eq⟩ : ∃ x : Int, x =
            100000 - ((if ft[idx].x < 13 then markedPolArr.getD (if ft[idx].x < 13 then keys13.getD ft[idx].x 0 else 0) 0 else 0) +
                      (if ft[idx].y < 13 then markedPolArr.getD (if ft[idx].y < 13 then keys13.getD ft[idx].y 0 else 0) 0 else 0) +
                      (if ft[idx].z < 13 then markedPolArr.getD (if ft[idx].z < 13 then keys13.getD ft[idx].z 0 else 0) 0 else 0)) := ⟨_, rfl⟩
        obtain ⟨a0, b0, a1, b1, a2, b2, hsp_eq⟩ : ∃ a0 b0 a1 b1 a2 b2 : Int,
            sortPairs
              (if ft[idx].x < 13 then markedAngArr.getD (if ft[idx].x < 13 then keys13.getD ft[idx].x 0 else 0) 0 else -FullStarRates.marked.flux)
              ((if ft[idx].x < 13 then markedSidArr.getD (if ft[idx].x < 13 then keys13.getD ft[idx].x 0 else 0) 0 else 0) + ft[idx].ux -
                if ft[idx].z ≥ 13 && ft[idx].x < 11 && (decide (ft[idx].z ≥ 13) && decide (ft[idx].x < 11) && decide (widths11.getD ft[idx].y 0 > 0))
                  then FullStarRates.marked.interface else 0)
              (if ft[idx].y < 13 then markedAngArr.getD (if ft[idx].y < 13 then keys13.getD ft[idx].y 0 else 0) 0 else -FullStarRates.marked.flux)
              ((if ft[idx].y < 13 then markedSidArr.getD (if ft[idx].y < 13 then keys13.getD ft[idx].y 0 else 0) 0 else 0) + ft[idx].uy -
                if ft[idx].z ≥ 13 && ft[idx].y < 11 && (decide (ft[idx].z ≥ 13) && decide (ft[idx].y < 11) && decide (widths11.getD ft[idx].x 0 > 0))
                  then FullStarRates.marked.interface else 0)
              (if ft[idx].z < 13 then markedAngArr.getD (if ft[idx].z < 13 then keys13.getD ft[idx].z 0 else 0) 0 else -FullStarRates.marked.flux)
              ((if ft[idx].z < 13 then markedSidArr.getD (if ft[idx].z < 13 then keys13.getD ft[idx].z 0 else 0) 0 else 0) + ft[idx].uz) =
            (a0, b0, a1, b1, a2, b2) := ⟨_, _, _, _, _, _, rfl⟩
        obtain ⟨ci, hci, hw_c, ha0_c, hb0_c, ha1_c, hb1_c, ha2_c, hb2_c, hfare_c⟩ :=
          tileFareM_eq_some hwt0_eq hsp_eq.symm htf
        rw [← hwt0_eq] at hwt_eq
        rw [hsp_eq] at hp_tile_sort
        have hprice_idx := canon_price_match FullStarRates.marked mn v tile sx sy sz hsx hsy hxz rfl wt0 a0 b0 a1 b1 a2 b2
          hwt_eq hp_tile_sort hci ⟨hw_c, ha0_c, hb0_c, ha1_c, hb1_c, ha2_c, hb2_c⟩
        have htile_at : tileAt idx hlt = tile := hta
        rw [hfare_c, ← htile_at] at hprice_idx
        obtain ⟨hall, hsum_tail⟩ := ih (idx + 1) (by omega) (acc + fare) hs
        refine ⟨?_, ?_⟩
        · intro k hk hik
          by_cases hkeq : k = idx
          · subst hkeq; exact ⟨fare, hprice_idx⟩
          · exact hall k hk (by omega)
        · have hsplit : (∑ k : Fin (ft.size - idx),
              (FullStarLookup.price FullStarRates.marked mn v (tileAt (idx + k.val) (by omega))).getD 0) =
              (FullStarLookup.price FullStarRates.marked mn v (tileAt idx hlt)).getD 0 +
              ∑ k : Fin (ft.size - (idx + 1)),
                (FullStarLookup.price FullStarRates.marked mn v (tileAt ((idx + 1) + k.val) (by omega))).getD 0 := by
            have hsum_cast : ∀ {a b : Nat} (h : a = b + 1) (f : ∀ k < a, Int),
                (∑ k : Fin a, f k.val k.isLt) = f 0 (by omega) + ∑ k : Fin b, f (k.val + 1) (by omega) := by
              intro a b h f; subst h; exact Fin.sum_univ_succ (fun k : Fin (b + 1) => f k.val k.isLt)
            have hnz : ft.size - idx = (ft.size - (idx + 1)) + 1 := by omega
            rw [hsum_cast hnz (fun k hk => (FullStarLookup.price FullStarRates.marked mn v (tileAt (idx + k) (by omega))).getD 0)]
            simp only [add_zero]
            congr 1
            apply Finset.sum_congr rfl
            intro k _
            have : idx + (k.val + 1) = (idx + 1) + k.val := by omega
            simp [this]
          rw [hsplit, hprice_idx]
          simp only [Option.getD_some]
          omega
  obtain ⟨hall_idx, hsum_idx⟩ := hrec ft.size 0 (by omega) 0 hsum
  simp only [Nat.sub_zero, zero_add] at hall_idx hsum_idx
  let tileList : List Tile := (List.finRange ft.size).map fun i => tileAt i.val i.isLt
  have hnodup_tiles : tileList.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange ft.size)]
    intro i _ j _ heq
    obtain ⟨hlt_i, hti, _⟩ := htile_props i.val i.isLt
    obtain ⟨hlt_j, htj, _⟩ := htile_props j.val j.isLt
    rw [hti, htj] at heq
    have htri : (ft[i.val].x, ft[i.val].y, ft[i.val].z) = (ft[j.val].x, ft[j.val].y, ft[j.val].z) := by
      have mem_extract : ∀ {a b c d e f : Fin 24},
          ({a, b, c} : Finset (Fin 24)) = {d, e, f} →
          (a.val = d.val ∨ a.val = e.val ∨ a.val = f.val) ∧
          (b.val = d.val ∨ b.val = e.val ∨ b.val = f.val) ∧
          (c.val = d.val ∨ c.val = e.val ∨ c.val = f.val) := by
        intro a b c d e f he
        have ofMem : ∀ {x : Fin 24}, x ∈ ({d, e, f} : Finset (Fin 24)) →
            x.val = d.val ∨ x.val = e.val ∨ x.val = f.val := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hx | hx
          · exact Or.inl (congrArg Fin.val hx)
          · rcases Finset.mem_insert.mp hx with hx | hx
            · exact Or.inr (Or.inl (congrArg Fin.val hx))
            · exact Or.inr (Or.inr (congrArg Fin.val (Finset.mem_singleton.mp hx)))
        refine ⟨ofMem ?_, ofMem ?_, ofMem ?_⟩
        · rw [← he]; exact Finset.mem_insert_self _ _
        · rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h12 := mem_extract heq
      have h21 := mem_extract heq.symm
      rcases h12 with ⟨mx, my, mz⟩
      rcases h21 with ⟨mx', my', mz'⟩
      dsimp at mx my mz mx' my' mz'
      have hi1 := hlt_i.1; have hi2 := hlt_i.2.1; have hj1 := hlt_j.1; have hj2 := hlt_j.2.1
      simp only [Prod.mk.injEq]
      omega
    have hnd_list : (ft.toList.map fun t => (t.x, t.y, t.z)).Nodup :=
      of_decide_eq_true hnodup_triples
    have hget_eq : (ft.toList.map fun t => (t.x, t.y, t.z))[i.val]'(by simp) =
        (ft.toList.map fun t => (t.x, t.y, t.z))[j.val]'(by simp) := by
      simp [htri]
    have hij := List.Nodup.getElem_inj_iff hnd_list |>.mp hget_eq
    exact Fin.ext hij
  have hsub_ts : tileList.toFinset ⊆ ts := by
    intro t ht
    simp only [tileList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and] at ht
    obtain ⟨i, rfl⟩ := ht
    obtain ⟨_, hti, hmem, _⟩ := htile_props i.val i.isLt
    exact hti ▸ hmem
  have hcard_eq : tileList.toFinset.card = ts.card := by
    rw [List.toFinset_card_of_nodup hnodup_tiles]
    simpa [tileList] using hcard
  have hts_eq : tileList.toFinset = ts :=
    Finset.eq_of_subset_of_card_le hsub_ts (by omega)
  refine ⟨?_, ?_⟩
  · rw [Finset.checkAll_eq_true]
    intro t ht
    rw [← hts_eq] at ht
    simp only [tileList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and] at ht
    obtain ⟨i, rfl⟩ := ht
    obtain ⟨f, hf⟩ := hall_idx i.val i.isLt (Nat.zero_le _)
    simp [hf]
  · rw [← hts_eq, List.sum_toFinset _ hnodup_tiles]
    change (List.map (fun t => (FullStarLookup.price FullStarRates.marked mn v t).getD 0) tileList).sum = total
    rw [List.map_map]
    change ((List.finRange ft.size).map (fun i : Fin ft.size =>
      (FullStarLookup.price FullStarRates.marked mn v (tileAt i.val i.isLt)).getD 0)).sum = total
    rw [← Fin.sum_univ_def (fun i : Fin ft.size =>
      (FullStarLookup.price FullStarRates.marked mn v (tileAt i.val i.isLt)).getD 0)]
    exact hsum_idx

end

private theorem buildTileTableM_get (ft : Array FastTile) {idx : Nat} (hi : idx < ft.size)
    {kx ky kz b : Nat} (hx : kx < 7) (hy : ky < 7) (hz : kz < 7) (hb : b < 4) :
    (buildTileTableM ft).getD (idx * 1372 + kx * 196 + ky * 28 + kz * 4 + b) none =
      tileFareM ft[idx] kx ky kz ((b / 2) == 1) ((b % 2) == 1) := by
  have hpos : idx * 1372 + kx * 196 + ky * 28 + kz * 4 + b < ft.size * 1372 := by omega
  rw [Array.getD_eq_getD_getElem?]
  dsimp only [buildTileTableM]
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega), Option.getD_some, Array.getElem_ofFn]
  have hd : (idx * 1372 + kx * 196 + ky * 28 + kz * 4 + b) / 1372 = idx := by omega
  have hr : (idx * 1372 + kx * 196 + ky * 28 + kz * 4 + b) % 1372 = kx * 196 + ky * 28 + kz * 4 + b := by omega
  have hkx : (kx * 196 + ky * 28 + kz * 4 + b) / 196 = kx := by omega
  have hky : (kx * 196 + ky * 28 + kz * 4 + b) % 196 / 28 = ky := by omega
  have hkz : (kx * 196 + ky * 28 + kz * 4 + b) % 196 % 28 / 4 = kz := by omega
  have hbb : (kx * 196 + ky * 28 + kz * 4 + b) % 196 % 28 % 4 = b := by omega
  simp only [hd, hr, hkx, hky, hkz, hbb]

private theorem sumTilesMTblRec_eq (ft : Array FastTile) (keys13 widths11 : Array Nat)
    (hkeys7 : ∀ i : Fin 13, keys13.getD i.val 0 < 7) :
    ∀ (rem idx : Nat) (_hidx : idx + rem = ft.size) (acc : Int),
      sumTilesMTblRec ft (buildTileTableM ft) keys13 widths11 idx acc =
      sumTilesMRec ft keys13 widths11 idx acc := by
  intro rem
  induction rem with
  | zero =>
    intro idx _hidx acc
    have hid : idx = ft.size := by omega
    subst hid
    unfold sumTilesMTblRec sumTilesMRec
    simp
  | succ rem ih =>
    intro idx _hidx acc
    have hlt : idx < ft.size := by omega
    unfold sumTilesMTblRec sumTilesMRec
    simp only [hlt, ↓reduceDIte]
    set t := ft[idx]
    have hx : (if t.x < 13 then keys13.getD t.x 0 else 0) < 7 := by
      split_ifs with htx
      · exact hkeys7 ⟨t.x, htx⟩
      · omega
    have hy : (if t.y < 13 then keys13.getD t.y 0 else 0) < 7 := by
      split_ifs with hty
      · exact hkeys7 ⟨t.y, hty⟩
      · omega
    have hz : (if t.z < 13 then keys13.getD t.z 0 else 0) < 7 := by
      split_ifs with htz
      · exact hkeys7 ⟨t.z, htz⟩
      · omega
    set b :=
      if t.z ≥ 13 then
        (if t.x < 11 && widths11.getD t.y 0 > 0 then 2 else 0) +
        (if t.y < 11 && widths11.getD t.x 0 > 0 then 1 else 0)
      else 0
    have hb_lt : b < 4 := by dsimp [b]; split_ifs <;> omega
    have hbx : ((b / 2 == 1) : Bool) =
        (decide (t.z ≥ 13) && decide (t.x < 11) && decide (widths11.getD t.y 0 > 0)) := by
      dsimp [b]; split_ifs <;> simp_all
    have hby : ((b % 2 == 1) : Bool) =
        (decide (t.z ≥ 13) && decide (t.y < 11) && decide (widths11.getD t.x 0 > 0)) := by
      dsimp [b]; split_ifs <;> simp_all
    rw [buildTileTableM_get ft hlt hx hy hz hb_lt, hbx, hby]
    dsimp only [t]
    cases tileFareM ft[idx] (if ft[idx].x < 13 then keys13.getD ft[idx].x 0 else 0)
        (if ft[idx].y < 13 then keys13.getD ft[idx].y 0 else 0)
        (if ft[idx].z < 13 then keys13.getD ft[idx].z 0 else 0)
        (decide (ft[idx].z ≥ 13) && decide (ft[idx].x < 11) && decide (widths11.getD ft[idx].y 0 > 0))
        (decide (ft[idx].z ≥ 13) && decide (ft[idx].y < 11) && decide (widths11.getD ft[idx].x 0 > 0)) with
    | none => rfl
    | some f => exact ih (idx + 1) (by omega) _

private theorem sumTilesMRec_of_tbl (ft : Array FastTile) (keys13 widths11 : Array Nat)
    (hkeys7 : ∀ i : Fin 13, keys13.getD i.val 0 < 7) (total : Int)
    (h : sumTilesMTblRec ft (buildTileTableM ft) keys13 widths11 0 0 = some total) :
    sumTilesMRec ft keys13 widths11 0 0 = some total := by
  rwa [← sumTilesMTblRec_eq ft keys13 widths11 hkeys7 ft.size 0 (Nat.zero_add _) 0]

private theorem markedRejectsFast_sound (m : Fin 664) (v : ElevenWord.Code)
    (count : ∑ i : ElevenGraph.Rim, ElevenWord.widthAt v i = 16)
    {a : ElevenGraph.Rim} {b : Fin 3} (mark : v.ear = some (a, b))
    (fit : b.val + 2 ≤ ElevenWord.advance v a)
    (ftM : Array FastTile) (hmt : modelMarkedTilesOk m ftM = true)
    (degs13 widths11 : Array Nat)
    (hdegs : ∀ i : Fin 13, degs13.getD i.val 0 =
      ElevenWord.degree (ZeroElevenBase.native m) v (ZeroTaxOriginal.decode i))
    (hdeg10 : ∀ i : Fin 13, degs13.getD i.val 0 ≤ 10)
    (hw11 : ∀ j : ElevenGraph.Rim, widths11.getD j.val 0 = ElevenWord.widthAt v j)
    (ePos : Nat)
    (hePos : ePos = CurvatureRing.prefix (ElevenWord.widthAt v) a.val + b.val)
    (hrej : markedRejectsFast ftM (buildTileTableM ftM) degs13 widths11 ePos = true) :
    Marked.FullStarMarkedRates.fails (ZeroElevenBase.native m) v = true := by
  set mn := ZeroElevenBase.native m
  have hreg : FullStarPort.regular v := (CurvatureRing.registered v count mark fit).1
  unfold markedRejectsFast at hrej
  set keys13 := Array.ofFn fun i : Fin 13 => min 9 (degs13.getD i.val 0 - 4)
  have hkeys13 : ∀ i : Fin 13, keys13.getD i.val 0 = (FullStarModel.key mn v i).val := by
    intro i
    dsimp only [keys13]
    rw [array_getD_ofFn]
    simp [FullStarModel.key, hdegs i]
  have hkeys7 : ∀ i : Fin 13, keys13.getD i.val 0 < 7 := by
    intro i
    dsimp only [keys13]
    rw [array_getD_ofFn]
    have hi := hdeg10 i
    omega
  cases htiles : sumTilesMTblRec ftM (buildTileTableM ftM) keys13 widths11 0 0 with
  | none => simp [htiles] at hrej
  | some sumTiles =>
    simp only [htiles, decide_eq_true_eq] at hrej
    obtain ⟨hpres, hsum_t⟩ := sumTilesMRec_sound m v ftM hmt keys13 widths11 hkeys13 hw11 sumTiles
      (sumTilesMRec_of_tbl ftM keys13 widths11 hkeys7 sumTiles htiles)
    have hk13_shell : ∀ j : ElevenGraph.Rim,
        keys13.getD j.val 0 = (FullStarModel.key mn v (FullStarOwners.shellId j)).val := fun j =>
      hkeys13 (FullStarOwners.shellId j)
    have houter := sum_outerM_eq_sumOuterMRec v count mark fit mn widths11 keys13 hw11 hk13_shell ePos hePos
    set so := sumOuterMRec widths11 keys13 ePos ((ePos + 15) % 16) ((ePos + 1) % 16) 0 0 0
    have hrq : FullStarZero.required FullStarRates.marked mn v =
        ((sumReqMRec keys13 0 markedBaseReq : Int) : ℚ) / (10 ^ 25 : ℚ) := by
      simp only [FullStarZero.required, lowerQ_eq_lowerScaled]
      rw [← Finset.sum_div, ← add_div]
      congr 1
      norm_cast
      suffices hinv : ∀ (rem i : Nat) (hi : i + rem = 13) (acc : Int),
          sumReqMRec keys13 i acc =
          acc + ∑ k : Fin 13, if i ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.marked (FullStarModel.key mn v k)) else 0 by
        have h0 := hinv 13 0 rfl markedBaseReq
        have hzero : ∀ k : Fin 13, 0 ≤ k.val := fun k => Nat.zero_le _
        simpa [markedBaseReq, hzero] using h0.symm
      intro rem
      induction rem with
      | zero =>
        intro i hi acc
        have hi13 : i = 13 := by omega
        subst hi13
        unfold sumReqMRec
        have hnone : ∀ k : Fin 13, ¬ (13 ≤ k.val) := fun k => by have := k.isLt; omega
        simp [hnone]
      | succ rem ih =>
        intro i hi acc
        have hilt : i < 13 := by omega
        let kf : Fin 13 := ⟨i, hilt⟩
        have hstep_sum : (∑ k : Fin 13, if i ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.marked (FullStarModel.key mn v k)) else 0) =
            lowerScaled (FullStarRates.Fee FullStarRates.marked (FullStarModel.key mn v kf)) +
            ∑ k : Fin 13, if i + 1 ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.marked (FullStarModel.key mn v k)) else 0 := by
          have hsp (k : Fin 13) :
              (if i ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.marked (FullStarModel.key mn v k)) else 0) =
              (if k.val = i then lowerScaled (FullStarRates.Fee FullStarRates.marked (FullStarModel.key mn v k)) else 0) +
              (if i + 1 ≤ k.val then lowerScaled (FullStarRates.Fee FullStarRates.marked (FullStarModel.key mn v k)) else 0) := by
            split_ifs <;> omega
          simp_rw [hsp, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single kf]
          · simp [kf]
          · intro b _ hne
            have : b.val ≠ i := fun h => hne (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep_sum]
        unfold sumReqMRec
        simp only [hilt, ↓reduceIte]
        have hthis := hkeys13 kf
        change keys13.getD i 0 = (FullStarModel.key mn v kf).val at hthis
        have hreq_eq : markedReqArr.getD (keys13.getD i 0) 0 =
            lowerScaled (FullStarRates.Fee FullStarRates.marked (FullStarModel.key mn v kf)) := by
          rw [hthis, ← markedReq_eq]
        rw [hreq_eq, ih (i + 1) (by omega) (acc + _)]
        omega
    have hlt_q : ∑ t ∈ tiles mn, ((FullStarLookup.price FullStarRates.marked mn v t).getD 0 : ℚ) / (Faces.FullFaceGrid.den : ℚ) +
        ∑ z : ElevenNumbering.Outer v, Marked.FullStarMarkedRole.price Marked.FullStarMarkedPrices.price mn v z <
        FullStarZero.required FullStarRates.marked mn v := by
      rw [← Finset.sum_div, houter, hrq]
      have hsum_cast : (∑ t ∈ tiles mn, ((FullStarLookup.price FullStarRates.marked mn v t).getD 0 : ℚ)) = (sumTiles : ℚ) := by
        exact_mod_cast hsum_t
      rw [hsum_cast]
      have hden : (Faces.FullFaceGrid.den : ℚ) = (2 ^ 32 : ℚ) := by norm_num [Faces.FullFaceGrid.den]
      rw [hden, ← add_div]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hrej
    simp only [Marked.FullStarMarkedRates.fails, Marked.FullStarMarked.fails, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hreg, hpres⟩, hlt_q⟩

private theorem goDeg_complete (m : Fin 664) (innerArr siteOfU : Array Nat) (packed : UInt32)
    (hinner : ∀ j : ElevenGraph.Rim, innerArr.getD j.val 0 =
      (ElevenCatalog.base (ZeroElevenBase.native m)).inner (.inl j))
    (d : Rings.RingMesh.Motion 11) (hsite : ∀ u : ElevenGraph.Rim, siteOfU.getD u.val 0 = (d.site u).val)
    (w : Rings.RingMesh.Code 11) (h0 : w.ear = some (0, 0))
    (hpack : ∀ u : ElevenGraph.Rim, unpackAt packed u.val = if u.val = 0 then (w.step u).val - 1 else (w.step u).val)
    (deep0 deep1 : Nat)
    (hdeep0 : deep0 = (ElevenCatalog.base (ZeroElevenBase.native m)).inner (.inr 0))
    (hdeep1 : deep1 = (ElevenCatalog.base (ZeroElevenBase.native m)).inner (.inr 1))
    (c : MarkedPrepared.Center) (hc : c = MarkedPrepared.center m)
    (v : ElevenWord.Code) (hv : v = Center.MarkedCenterWord.read d w)
    (hcheap : MarkedPrepared.cheap c v = true)
    (hfeas : MarkedIncidence.feasible m v = true) :
    goDeg innerArr siteOfU packed 0 (deep0 ≤ 5 || deep1 ≤ 5) (devSqArr.getD deep0 0 + devSqArr.getD deep1 0) = true := by
  have hdeg_site (u : ElevenGraph.Rim) :
      innerArr.getD (siteOfU.getD u.val 0) 0 + 1 + unpackAt packed u.val =
      MarkedPrepared.degree c v (.inl (d.site u)) := by
    rw [hsite u, hinner (d.site u), hpack u, ← widthAt_read_site d w h0 u]
    simp only [MarkedPrepared.degree, hc, MarkedPrepared.center, vector_get_ofFn, ← hv]
    omega
  simp only [MarkedPrepared.cheap, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
    decide_eq_true_eq] at hcheap
  rcases hcheap with ⟨⟨_, hbounds⟩, hen⟩
  have hbounds' : ∀ x : ElevenGraph.Vertex, 4 ≤ MarkedPrepared.degree c v x ∧ MarkedPrepared.degree c v x ≤ 10 := by
    intro x
    have := hbounds (ZeroElevenBase.slot x)
    rwa [slot_decode_bij.2] at this
  have hsum_en := energy_eq_sum_devSq c v hbounds
  change (CurvatureMass.energy fun i => ⟨min 9 (MarkedPrepared.degree c v (ZeroTaxOriginal.decode i) - 4), _⟩) ≤ 21 at hen
  rw [hsum_en] at hen
  have hdeep0_c : c.deep.get 0 = deep0 := by simp [hc, MarkedPrepared.center, hdeep0, vector_get_ofFn]
  have hdeep1_c : c.deep.get 1 = deep1 := by simp [hc, MarkedPrepared.center, hdeep1, vector_get_ofFn]
  rw [hdeep0_c, hdeep1_c] at hen
  simp only [MarkedIncidence.feasible, Bool.and_eq_true, decide_eq_true_eq] at hfeas
  have hadm := hfeas.1.1.1.1
  obtain ⟨_, ⟨x5, hx5⟩, _⟩ := hadm
  have hx5_deg : MarkedPrepared.degree c v x5 ≤ 5 := by
    cases x5 with
    | inl j =>
      change (ElevenCatalog.base (ZeroElevenBase.native m)).inner (.inl j) + ElevenWord.widthAt v j + 1 ≤ 5 at hx5
      simpa [MarkedPrepared.degree, hc, MarkedPrepared.center, vector_get_ofFn, ← hv] using hx5
    | inr k =>
      change (ElevenCatalog.base (ZeroElevenBase.native m)).inner (.inr k) ≤ 5 at hx5
      simpa [MarkedPrepared.degree, hc, MarkedPrepared.center, vector_get_ofFn] using hx5
  have hex5 : (deep0 ≤ 5 ∨ deep1 ≤ 5) ∨ ∃ u : ElevenGraph.Rim, MarkedPrepared.degree c v (.inl (d.site u)) ≤ 5 := by
    cases x5 with
    | inl j =>
      right; refine ⟨Center.MarkedCenterWord.undo d j, ?_⟩
      simpa only [site_undo] using hx5_deg
    | inr k =>
      fin_cases k
      · left; left; simpa [MarkedPrepared.degree, hdeep0_c] using hx5_deg
      · left; right; simpa [MarkedPrepared.degree, hdeep1_c] using hx5_deg
  suffices hinv : ∀ (rem u : Nat) (hu : u + rem = 11) (has5 : Bool) (en : Int),
      (has5 = true ↔ deep0 ≤ 5 ∨ deep1 ≤ 5 ∨ ∃ k : ElevenGraph.Rim, k.val < u ∧ MarkedPrepared.degree c v (.inl (d.site k)) ≤ 5) →
      en + (∑ k : ElevenGraph.Rim, if u ≤ k.val then devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site k))) 0 else 0) ≤ 21 →
      goDeg innerArr siteOfU packed u has5 en = true by
    apply hinv 11 0 rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · intro h'; cases h' with | inl a => exact Or.inl a | inr b => exact Or.inr (Or.inl b)
      · intro h'; rcases h' with a | b | ⟨k, hk, _⟩
        · exact Or.inl a
        · exact Or.inr b
        · omega
    · have hsite_sum : (∑ k : ElevenGraph.Rim, devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site k))) 0) =
          ∑ j : ElevenGraph.Rim, devSqArr.getD (MarkedPrepared.degree c v (.inl j)) 0 := by
        let eqv : ElevenGraph.Rim ≃ ElevenGraph.Rim :=
          ⟨d.site, Center.MarkedCenterWord.undo d, undo_site d, site_undo d⟩
        exact Equiv.sum_comp eqv (fun j => devSqArr.getD (MarkedPrepared.degree c v (.inl j)) 0)
      have h0le : ∀ k : ElevenGraph.Rim, 0 ≤ k.val := fun k => Nat.zero_le _
      simp only [h0le, ↓reduceIte, hsite_sum]
      omega
  intro rem
  induction rem with
  | zero =>
    intro u hu has5 en h5 hle
    have hu11 : u = 11 := by omega
    subst hu11
    unfold goDeg
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [h5]
    rcases hex5 with h | ⟨k, hk⟩
    · cases h with | inl a => exact Or.inl a | inr b => exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr ⟨k, k.isLt, hk⟩)
  | succ rem ih =>
    intro u hu has5 en h5 hle
    have hult : u < 11 := by omega
    let uf : ElevenGraph.Rim := ⟨u, hult⟩
    unfold goDeg
    simp only [hult, ↓reduceIte]
    rw [hdeg_site uf]
    obtain ⟨hlo, hhi⟩ := hbounds' (.inl (d.site uf))
    have hno_bad : (MarkedPrepared.degree c v (.inl (d.site uf)) < 4 ||
        MarkedPrepared.degree c v (.inl (d.site uf)) > 10) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hno_bad, Bool.false_eq_true, ↓reduceIte]
    have hstep_sum : (∑ k : ElevenGraph.Rim, if u ≤ k.val then devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site k))) 0 else 0) =
        devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site uf))) 0 +
        (∑ k : ElevenGraph.Rim, if u + 1 ≤ k.val then devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site k))) 0 else 0) := by
      have hsp (k : ElevenGraph.Rim) :
          (if u ≤ k.val then devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site k))) 0 else 0) =
          (if k.val = u then devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site k))) 0 else 0) +
          (if u + 1 ≤ k.val then devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site k))) 0 else 0) := by
        split_ifs <;> omega
      simp_rw [hsp, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single uf]
      · simp [uf]
      · intro b _ hne
        have : b.val ≠ u := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep_sum] at hle
    have hrem_nn : 0 ≤ ∑ k : ElevenGraph.Rim, if u + 1 ≤ k.val then devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site k))) 0 else 0 :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> [exact devSq_nonneg _; exact le_refl 0]
    have hno_en : ¬ (en + devSqArr.getD (MarkedPrepared.degree c v (.inl (d.site uf))) 0 > 21) := by omega
    simp only [hno_en, ↓reduceIte]
    apply ih (u + 1) (by omega)
    · simp only [Bool.or_eq_true, decide_eq_true_eq, h5]
      constructor
      · intro h'; rcases h' with (a | b | ⟨k, hk, hdk⟩) | hu5
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr ⟨k, by omega, hdk⟩)
        · exact Or.inr (Or.inr ⟨uf, by simp [uf], hu5⟩)
      · intro h'; rcases h' with a | b | ⟨k, hk, hdk⟩
        · exact Or.inl (Or.inl a)
        · exact Or.inl (Or.inr (Or.inl b))
        · by_cases heqk : k.val = u
          · right; have : k = uf := Fin.ext heqk; rwa [← this]
          · exact Or.inl (Or.inr (Or.inr ⟨k, by omega, hdk⟩))
    · omega

def modelOk (m : Fin 664) : Prop :=
  coverage profiles (ZeroElevenBase.native m) true = true ∨
    ∀ d : Rings.RingMesh.Motion 11, ∀ letters ∈ Eleven.MarkedElevenFront.remainder,
      MarkedFinite.feasible m d (digits letters) = false ∨
        MarkedFinite.rodClosed (digits letters) (Eleven.MarkedElevenTail.oriented (Unmarked.ZeroTaxAtlas.eleven m) d)

theorem closedModelFast_sound (m : Fin 664) (h : closedModelFast m buckets11 = true) :
    modelOk m := by
  unfold modelOk
  unfold closedModelFast at h
  simp only [MarkedIncidence.zeroIndex_get] at h
  by_cases hcov : coverage profiles (ZeroElevenBase.native m) true = true
  · exact Or.inl hcov
  · right
    have hcov_f : coverage profiles (ZeroElevenBase.native m) true = false := Bool.eq_false_iff.mpr hcov
    simp only [hcov_f, Bool.false_eq_true, ↓reduceIte] at h
    set mn := ZeroElevenBase.native m
    set g := ElevenCatalog.base mn
    set deep0 := g.inner (.inr 0)
    set deep1 := g.inner (.inr 1)
    set eDeep := devSqArr.getD deep0 0 + devSqArr.getD deep1 0
    by_cases hdeepOk : 4 ≤ deep0 ∧ deep0 ≤ 10 ∧ 4 ≤ deep1 ∧ deep1 ≤ 10 ∧ eDeep ≤ 21
    · have hdeep_bool : (4 ≤ deep0 && deep0 ≤ 10 && 4 ≤ deep1 && deep1 ≤ 10 && eDeep ≤ 21) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hdeep_bool, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      set ft := buildFastTiles FullStarRates.oneEar m
      set ftM := buildFastTiles FullStarRates.marked m
      by_cases hmt : modelTilesOk m ft = true ∧ modelMarkedTilesOk m ftM = true
      · have hmt_cond : (!modelTilesOk m ft || !modelMarkedTilesOk m ftM) = false := by
          simp [hmt.1, hmt.2]
        simp only [hmt_cond, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h
        intro d letters hrem
        have hd : d ∈ MarkedFinite.directions := MarkedFinite.mem_directions d
        have hdir := h d hd
        change (if (!(Model.ZeroCutWords.chords (ZeroTaxAtlas.eleven m)).all fun (s, q) => !q || decide (d.site 0 ∈ Model.ZeroCutWords.sites s true)) then true else _) = true at hdir
        set c := MarkedPrepared.center m
        set fs := ZeroTaxAtlas.eleven m
        set cuts := Model.ZeroCutWords.chords fs
        set F := MarkedPrepared.frame fs d
        set e := d.site 0
        by_cases hcuts_e : (cuts.all fun (s, q) => !q || decide (e ∈ Model.ZeroCutWords.sites s true)) = true
        · simp only [hcuts_e, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdir
          have hrem' := hrem
          simp only [Eleven.MarkedElevenFront.remainder, List.mem_filter, Bool.not_eq_true'] at hrem'
          obtain ⟨hrem3, hacc⟩ := hrem'
          simp only [Three.MarkedThreeWindow.remaining, List.mem_filter] at hrem3
          obtain ⟨hwords, hposs⟩ := hrem3
          have hwv := words11Valid_true
          simp only [words11Valid, List.all_eq_true] at hwv
          have hw_l := hwv letters hwords
          simp only [Bool.and_eq_true] at hw_l
          have hw_ear : (digits letters).ear = some ((0 : ElevenGraph.Rim), (0 : Fin 3)) := by
            simpa only [beq_iff_eq] using hw_l.1.1.1.1.1
          have hsum17 : (List.finRange 11).foldl (fun acc i => acc + ((digits letters).step i).val) 0 = 17 := by
            simpa only [beq_iff_eq] using hw_l.1.1.1.1.2
          have hs0_lo : 2 ≤ ((digits letters).step (0 : ElevenGraph.Rim)).val := by
            simpa only [decide_eq_true_eq] using hw_l.1.1.1.2
          have hs0_hi : ((digits letters).step (0 : ElevenGraph.Rim)).val ≤ 4 := by
            simpa only [decide_eq_true_eq] using hw_l.1.1.2
          have hzm1024 : (packWord letters).2 < 1024 := by
            simpa only [decide_eq_true_eq] using hw_l.1.2
          have hsteps_ok := List.all_eq_true.mp hw_l.2
          set w := (digits letters : Rings.RingMesh.Code 11)
          set packed := (packWord letters).1
          set zm := (packWord letters).2
          have hzm_all : ∀ l ∈ Three.MarkedThreeWindow.words 11, (packWord l).2 < 1024 := by
            intro l hl
            have hwl := hwv l hl
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwl
            exact hwl.1.2
          have hmem_bucket : (letters, packed) ∈ buckets11.getD zm #[] :=
            mem_foldl_modify (Array.replicate 1024 #[]) Array.size_replicate hzm_all hwords
          have hpack_wd (u : ElevenGraph.Rim) :
              unpackAt packed u.val = if u.val = 0 then (w.step u).val - 1 else (w.step u).val := by
            have hu := hsteps_ok u (List.mem_finRange u)
            simp only [Bool.and_eq_true, beq_iff_eq] at hu
            simpa [unpackAt] using hu.1.2
          have hzm_bit (u : ElevenGraph.Rim) (hu0 : u.val ≠ 0) :
              (((zm >>> (u.val - 1)) &&& 1 = 1) ↔ (w.step u).val = 0) := by
            have hu := hsteps_ok u (List.mem_finRange u)
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
            have h2 : (((zm >>> (u.val - 1)) &&& 1 == 1) = ((w.step u).val == 0)) := by
              rcases hu.2 with h0 | hok
              · exact absurd h0 hu0
              · exact hok
            constructor
            · intro h1; rw [h1, beq_self_eq_true] at h2; exact beq_iff_eq.mp h2.symm
            · intro h0'; rw [h0', beq_self_eq_true] at h2; exact beq_iff_eq.mp h2
          set zeros := MarkedIncidence.zeroSlots m
          set innerArr := Array.ofFn fun j : Fin 11 => g.inner (.inl j)
          set badMask0 := zeros.foldl (fun bm j =>
            let u := Center.MarkedCenterWord.undo d j
            if u.val > 0 then bm ||| (1 <<< (u.val - 1)) else bm) 0
          set badMask := (List.finRange 11).foldl (fun bm u =>
            let j := d.site u
            if u.val > 0 && innerArr.getD j.val 0 == 2 then bm ||| (1 <<< (u.val - 1)) else bm) badMask0
          by_cases hfeas_m : MarkedFinite.feasible m d w = true
          · have hcheap := MarkedPrepared.cheap_of_feasible m d w hfeas_m
            have hfeas_u := hfeas_m
            simp only [MarkedFinite.feasible, Bool.and_eq_true, Bool.not_eq_true'] at hfeas_u
            rcases hfeas_u with ⟨⟨⟨⟨hfeas, hcap⟩, hadmits⟩, hareaf⟩, hangf⟩
            have hangf' : MarkedPrepared.angles F.faces w = true := by
              unfold MarkedPrepared.angles
              dsimp only [F, MarkedPrepared.frame]
              exact hangf
            by_cases hbad : (zm &&& badMask) = 0
            · have hzm_mem : (⟨zm, hzm1024⟩ : Fin 1024) ∈ List.finRange 1024 := List.mem_finRange _
              have hzb := List.all_eq_true.mp hdir ⟨zm, hzm1024⟩ hzm_mem
              have hbad_ne : ((zm &&& badMask) != 0) = false := by simp [hbad]
              simp only [hbad_ne, Bool.false_eq_true, ↓reduceIte, Array.all_eq_true] at hzb
              obtain ⟨i_b, hi_b, hget_b⟩ := Array.mem_iff_getElem.mp hmem_bucket
              have hce := hzb i_b hi_b
              rw [hget_b] at hce
              dsimp only at hce
              set v := Center.MarkedCenterWord.read d w
              have hinner (j : ElevenGraph.Rim) : innerArr.getD j.val 0 = g.inner (.inl j) := by
                simp [innerArr]
              have hsite (u : ElevenGraph.Rim) : (Array.ofFn fun u : Fin 11 => (d.site u).val).getD u.val 0 = (d.site u).val := by
                simp
              have hundo (j : ElevenGraph.Rim) : (Array.ofFn fun j : Fin 11 => (Center.MarkedCenterWord.undo d j).val).getD j.val 0 = (Center.MarkedCenterWord.undo d j).val := by
                simp
              have hgoDeg : goDeg innerArr (Array.ofFn fun u : Fin 11 => (d.site u).val) packed 0 (deep0 ≤ 5 || deep1 ≤ 5) eDeep = true :=
                goDeg_complete m innerArr _ packed hinner d hsite w hw_ear hpack_wd deep0 deep1 rfl rfl c rfl v rfl hcheap hfeas
              have hcutsOk : (cuts.map fun (s, q) =>
                  (q, decide (e ∈ Model.ZeroCutWords.sites s q),
                    (Center.MarkedCenterWord.undo d s).val,
                    (Center.MarkedCenterWord.undo d (s + 1)).val,
                    (Center.MarkedCenterWord.undo d (s + 2)).val,
                    (Center.MarkedCenterWord.undo d (s + 3)).val)).all
                  (fun (q, inSpan, u0, u1, u2, u3) =>
                    let s0 := unpackAt packed u0
                    let s1 := unpackAt packed u1
                    let s2 := unpackAt packed u2
                    if q then
                      let s3 := unpackAt packed u3
                      2 ≤ s0 + s1 + s2 + s3 && s0 + s1 + s2 + s3 ≤ 4 && 2 ≤ s1 + s2
                    else
                      s0 + s1 + s2 ≤ 6 && (!inSpan || s0 + s1 + s2 ≤ 4)) = true := by
                rw [List.all_eq_true]
                rintro ⟨q, inSpan, u0, u1, u2, u3⟩ hmem_cu
                simp only [List.mem_map] at hmem_cu
                obtain ⟨⟨s, q'⟩, hmem_c, hpair⟩ := hmem_cu
                cases hpair
                have hcheap_c := hcheap
                simp only [MarkedPrepared.cheap, Bool.and_eq_true, List.all_eq_true] at hcheap_c
                have hcuts_c := hcheap_c.1.1.2
                have hv_ear : v.ear = some (e, Center.MarkedCenterWord.tip d w) := rfl
                change (match v.ear with | none => false | some (e, _) => c.cuts.all fun x => MarkedLocalRules.agrees v e x.1 x.2) = true at hcuts_c
                simp only [hv_ear, List.all_eq_true] at hcuts_c
                have hag := hcuts_c (s, q') hmem_c
                have hw_s (r : ElevenGraph.Rim) :
                    unpackAt packed (Center.MarkedCenterWord.undo d r).val = ElevenWord.widthAt v r := by
                  have h := widthAt_read_site d w hw_ear (Center.MarkedCenterWord.undo d r)
                  rw [site_undo] at h
                  rw [hpack_wd, ← h]
                simp only [MarkedLocalRules.agrees, Model.ZeroCutWords.total, hw_s] at hag ⊢
                cases q'
                · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hag ⊢
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                    decide_eq_false_iff_not]
                  exact ⟨hag.1, by by_cases hin : e ∈ Model.ZeroCutWords.sites s false <;> [exact Or.inr (hag.2 hin); exact Or.inl hin]⟩
                · simp only [↓reduceIte, decide_eq_true_eq, Bool.and_eq_true] at hag ⊢
                  exact ⟨⟨hag.1, hag.2.1⟩, hag.2.2.2⟩
              set widths11 := fastWidths11 (Array.ofFn fun j : Fin 11 => (Center.MarkedCenterWord.undo d j).val) packed
              set degs13 := fastDegs13 innerArr widths11 deep0 deep1
              have hw11_eq (j : ElevenGraph.Rim) : widths11.getD j.val 0 = ElevenWord.widthAt v j := by
                dsimp only [widths11, fastWidths11]
                rw [array_getD_ofFn, hundo j, hpack_wd]
                have h := widthAt_read_site d w hw_ear (Center.MarkedCenterWord.undo d j)
                rw [site_undo] at h
                exact h.symm
              have hdegs13_eq (i : Fin 13) :
                  degs13.getD i.val 0 = ElevenWord.degree mn v (ZeroTaxOriginal.decode i) := by
                dsimp only [degs13, fastDegs13]
                rw [array_getD_ofFn]
                simp only [ZeroTaxOriginal.decode]
                split_ifs with h11 h11'
                · rw [hinner ⟨i.val, h11⟩, hw11_eq ⟨i.val, h11⟩]
                  simp [ElevenWord.degree, mn, g]
                  omega
                · have hi11 : i.val = 11 := beq_iff_eq.mp h11'
                  have hsub0 : i.val - 11 = 0 := by omega
                  simp [ElevenWord.degree, mn, g, deep0, hsub0]
                · have hne11 : i.val ≠ 11 := fun he => by simp [he] at h11'
                  have hsub1 : i.val - 11 = 1 := by omega
                  simp [ElevenWord.degree, mn, g, deep1, hsub1]
              have hdeg10 (i : Fin 13) : degs13.getD i.val 0 ≤ 10 := by
                rw [hdegs13_eq i]
                have hc := hcheap
                simp only [MarkedPrepared.cheap, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
                have hi := hc.1.2 i (List.mem_finRange i)
                have hdeq := MarkedPrepared.degree_eq m v (ZeroTaxOriginal.decode i)
                change 4 ≤ MarkedPrepared.degree (MarkedPrepared.center m) v (ZeroTaxOriginal.decode i) ∧
                  MarkedPrepared.degree (MarkedPrepared.center m) v (ZeroTaxOriginal.decode i) ≤ 10 at hi
                rw [hdeq] at hi
                exact hi.2
              have hadjOk : ((ZeroElevenBase.adjEdges m).map fun p => (p.1.val, p.2.val)).all
                  (fun (a, b2) => !(degs13.getD a 0 == 4 && degs13.getD b2 0 == 4)) = true := by
                rw [List.all_eq_true]
                rintro ⟨a, b2⟩ hmem_a
                simp only [List.mem_map] at hmem_a
                obtain ⟨⟨pa, pb⟩, hmem_e, hp⟩ := hmem_a
                cases hp
                simp only [ZeroElevenBase.adjEdges, List.mem_flatMap, List.mem_filterMap,
                  List.mem_finRange, true_and] at hmem_e
                obtain ⟨i, j, hij⟩ := hmem_e
                obtain ⟨hadj_ij, hpair_ij⟩ := ite_none_eq_some hij
                cases hpair_ij
                have hfeas_adm := hfeas
                simp only [MarkedIncidence.feasible, Bool.and_eq_true, decide_eq_true_eq] at hfeas_adm
                have hadm_no44 := hfeas_adm.1.1.1.1.2.2 (ZeroElevenBase.vtx13 pa) (ZeroElevenBase.vtx13 pb)
                have horig : ZeroElevenBase.originalWord (ZeroElevenBase.word v) = v := by
                  simp [ZeroElevenBase.originalWord, ZeroElevenBase.word]
                change ElevenWord.degree mn (ZeroElevenBase.originalWord (ZeroElevenBase.word v)) (ZeroTaxOriginal.decode pa) = 4 →
                  ElevenWord.degree mn (ZeroElevenBase.originalWord (ZeroElevenBase.word v)) (ZeroTaxOriginal.decode pb) = 4 → _ at hadm_no44
                have hvtx_eq (k : Fin 13) : ZeroElevenBase.vtx13 k = ZeroTaxOriginal.decode k := rfl
                rw [horig, hvtx_eq pa, hvtx_eq pb, ← hdegs13_eq pa, ← hdegs13_eq pb] at hadm_no44
                simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_contra h44
                push Not at h44
                exact hadm_no44 h44.1 h44.2 (by rw [← hvtx_eq pa, ← hvtx_eq pb]; exact hadj_ij)
              unfold checkEntryFast at hce
              dsimp only at hce
              have hadjOk' := hadjOk
              dsimp only [widths11, degs13] at hadjOk'
              simp only [hgoDeg, hcutsOk, hadjOk', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hce
              have hePos_eq :
                  (prefBefore widths11 e.val 0 0 + (if d.back then unpackAt packed 0 - 1 else 0)) =
                  CurvatureRing.prefix (ElevenWord.widthAt v) e.val + (Center.MarkedCenterWord.tip d w).val := by
                have hpref_inv : ∀ (rem j : Nat) (hj : j + rem = 11) (hjle : j ≤ e.val) (acc : Nat),
                    prefBefore widths11 e.val j acc =
                    acc + (CurvatureRing.prefix (ElevenWord.widthAt v) e.val - CurvatureRing.prefix (ElevenWord.widthAt v) j) := by
                  intro rem
                  induction rem with
                  | zero =>
                    intro j hj hjle _
                    have := e.isLt
                    omega
                  | succ rem ih =>
                    intro j hj hjle acc
                    have hjlt : j < 11 := by omega
                    unfold prefBefore
                    simp only [hjlt, ↓reduceIte]
                    by_cases heq : j == e.val
                    · have hj_eq : j = e.val := beq_iff_eq.mp heq
                      subst hj_eq
                      simp
                    · have hjne : j ≠ e.val := fun h => heq (beq_iff_eq.mpr h)
                      have hw_j := hw11_eq ⟨j, hjlt⟩
                      have hle1 : j + 1 ≤ e.val := by omega
                      have hsucc : CurvatureRing.prefix (ElevenWord.widthAt v) (j + 1) =
                          CurvatureRing.prefix (ElevenWord.widthAt v) j + ElevenWord.widthAt v ⟨j, hjlt⟩ :=
                        prefix_succ _ j hjlt
                      have hle_pe : CurvatureRing.prefix (ElevenWord.widthAt v) (j + 1) ≤
                          CurvatureRing.prefix (ElevenWord.widthAt v) e.val := by
                        have hadd1 := prefix_add_rem (ElevenWord.widthAt v) (j + 1) (by omega)
                        have hadd2 := prefix_add_rem (ElevenWord.widthAt v) e.val e.isLt.le
                        have hs_sub : (∑ i : ElevenGraph.Rim, if e.val ≤ i.val then ElevenWord.widthAt v i else 0) ≤
                            ∑ i : ElevenGraph.Rim, if j + 1 ≤ i.val then ElevenWord.widthAt v i else 0 := by
                          apply Finset.sum_le_sum
                          intro i _; split_ifs <;> omega
                        omega
                      simp only [heq, Bool.false_eq_true, ↓reduceIte, hw_j]
                      rw [ih (j + 1) (by omega) hle1 (acc + ElevenWord.widthAt v ⟨j, hjlt⟩), hsucc]
                      omega
                have hpref0 := hpref_inv 11 0 rfl (Nat.zero_le _) 0
                simp only [CurvatureRing.prefix, Finset.range_zero, Finset.sum_empty, Nat.sub_zero, zero_add] at hpref0
                rw [hpref0]
                apply congrArg (CurvatureRing.prefix (ElevenWord.widthAt v) e.val + ·)
                have hpack0 := hpack_wd 0
                simp only [Fin.val_zero, ↓reduceIte] at hpack0
                simp only [Center.MarkedCenterWord.tip, Rings.RingMesh.advance, hpack0]
                cases d.back
                · simp only [Bool.false_eq_true, ↓reduceIte]
                · simp only [↓reduceIte]; omega
              have hcount_v : ∑ i : ElevenGraph.Rim, ElevenWord.widthAt v i = 16 := by
                have hsum_site : (∑ u : ElevenGraph.Rim, ElevenWord.widthAt v (d.site u)) =
                    ∑ i : ElevenGraph.Rim, ElevenWord.widthAt v i := by
                  let eqv : ElevenGraph.Rim ≃ ElevenGraph.Rim :=
                    ⟨d.site, Center.MarkedCenterWord.undo d, undo_site d, site_undo d⟩
                  exact Equiv.sum_comp eqv (ElevenWord.widthAt v)
                rw [← hsum_site]
                have hterm_u (u : ElevenGraph.Rim) :
                    ElevenWord.widthAt v (d.site u) = (w.step u).val - (if u.val = 0 then 1 else 0) := by
                  rw [widthAt_read_site d w hw_ear u]; split_ifs <;> rfl
                simp_rw [hterm_u]
                have hsum_step : (∑ u : ElevenGraph.Rim, ((w.step u).val - if u.val = 0 then 1 else 0)) =
                    (∑ u : ElevenGraph.Rim, (w.step u).val) - 1 := by
                  have hsp (u : ElevenGraph.Rim) :
                      ((w.step u).val - if u.val = 0 then 1 else 0) + (if u.val = 0 then 1 else 0) = (w.step u).val := by
                    split_ifs with hu
                    · have hu0 : u = 0 := Fin.ext hu
                      subst hu0; omega
                    · simp
                  have hadd := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => hsp u)
                  rw [Finset.sum_add_distrib] at hadd
                  have h1 : (∑ u : ElevenGraph.Rim, if u.val = 0 then 1 else 0) = 1 := by
                    rw [Finset.sum_eq_single (0 : ElevenGraph.Rim)]
                    · simp
                    · intro b _ hb
                      have hbv : b.val ≠ 0 := fun h => hb (Fin.ext h)
                      simp only [hbv, ↓reduceIte]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  omega
                rw [hsum_step]
                have hsum_fold : (∑ u : ElevenGraph.Rim, (w.step u).val) = 17 := by
                  have hfl : ∀ (xs : List ElevenGraph.Rim) (acc : Nat),
                      xs.foldl (fun a i => a + (w.step i).val) acc = acc + (xs.map fun i => (w.step i).val).sum := by
                    intro xs; induction xs with
                    | nil => intro acc; simp
                    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
                  rw [Fin.sum_univ_def]
                  have := hfl (List.finRange 11) 0
                  simpa [zero_add] using this.symm.trans hsum17
                omega
              have hfit_v : (Center.MarkedCenterWord.tip d w).val + 2 ≤ ElevenWord.advance v e := by
                have hadv : ElevenWord.advance v e = (w.step 0).val := by
                  simp only [ElevenWord.advance, v, Center.MarkedCenterWord.read, e, undo_site]
                have hs0_range : 2 ≤ (w.step 0).val ∧ (w.step 0).val ≤ 4 := ⟨hs0_lo, hs0_hi⟩
                simp only [Center.MarkedCenterWord.tip, Rings.RingMesh.advance]
                cases d.back
                · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [↓reduceIte]; omega
              by_cases hone : oneEarRejectsFast ft (buildTileTable ft) degs13 widths11
                  (prefBefore widths11 e.val 0 0 + if d.back = true then unpackAt packed 0 - 1 else 0) = true
              · exfalso
                have hfail := oneEarRejectsFast_sound m v hcount_v rfl hfit_v ft hmt.1 degs13 widths11
                  hdegs13_eq hdeg10 hw11_eq _ hePos_eq hone
                simp only [Center.MarkedCenterStars.admits, Bool.and_eq_true, Bool.not_eq_true'] at hadmits
                rw [hfail] at hadmits
                cases hadmits.1.1.1
              · by_cases hmarked : markedRejectsFast ftM (buildTileTableM ftM) degs13 widths11
                    (prefBefore widths11 e.val 0 0 + if d.back = true then unpackAt packed 0 - 1 else 0) = true
                · exfalso
                  have hfail := markedRejectsFast_sound m v hcount_v rfl hfit_v ftM hmt.2 degs13 widths11
                    hdegs13_eq hdeg10 hw11_eq _ hePos_eq hmarked
                  simp only [Center.MarkedCenterStars.admits, Bool.and_eq_true, Bool.not_eq_true'] at hadmits
                  rw [hfail] at hadmits
                  cases hadmits.1.1.2
                · by_cases hpaid : paidFast w (F.faces.map Eleven.MarkedElevenTail.narrow) = true
                  · exact Or.inr (paidFast_sound hpaid)
                  · exfalso
                    have hpaid_f : paidFast w (F.faces.map Eleven.MarkedElevenTail.narrow) = false :=
                      Bool.eq_false_iff.mpr hpaid
                    have hareaf' : areaPaidFast fs
                        (DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (ZeroTaxAtlas.find 11 fs)).val)
                        (DiskCovering.N30.Lower.B17.BareCollar.joint (ZeroTaxAtlas.find 11 fs)) d w = false := by
                      rw [areaPaidFast_eq]; exact hareaf
                    have hacc_f : acceptedFast letters = false := by
                      rw [acceptedFast_eq]; exact hacc
                    dsimp only [w] at hareaf' hangf' hpaid_f hadmits hfeas hcheap
                    have hone' := hone
                    have hmarked' := hmarked
                    dsimp only [widths11, degs13] at hone' hmarked'
                    simp only [hone', hmarked', Bool.false_eq_true, ↓reduceIte, hareaf', hposs, Bool.not_true,
                      hangf', hacc_f, hpaid_f, Bool.or_eq_true, Bool.not_eq_true'] at hce
                    rcases hce with (h1 | h2) | h3
                    · rw [h1] at hadmits; cases hadmits
                    · rw [h2] at hfeas; cases hfeas
                    · rw [h3] at hcheap; cases hcheap
            · exfalso
              set v := Center.MarkedCenterWord.read d w
              have hfold2 : ∀ (xs : List ElevenGraph.Rim) (bm0 : Nat),
                  zm &&& (xs.foldl (fun bm u =>
                    let j := d.site u
                    if u.val > 0 && innerArr.getD j.val 0 == 2 then bm ||| (1 <<< (u.val - 1)) else bm) bm0) ≠ 0 →
                  zm &&& bm0 ≠ 0 ∨ ∃ u ∈ xs, u.val > 0 ∧ innerArr.getD (d.site u).val 0 = 2 ∧ (zm >>> (u.val - 1)) &&& 1 = 1 := by
                intro xs
                induction xs with
                | nil => intro bm0 h; exact Or.inl h
                | cons u xs ih =>
                  intro bm0 h
                  simp only [List.foldl_cons] at h
                  rcases ih _ h with hbm | ⟨u', hu', hgt, hinn, hz⟩
                  · split_ifs at hbm with hc
                    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
                      rcases bit_and_or_ne_zero zm bm0 (u.val - 1) hbm with h0 | h1
                      · exact Or.inl h0
                      · exact Or.inr ⟨u, by simp, hc.1, hc.2, h1⟩
                    · exact Or.inl hbm
                  · exact Or.inr ⟨u', by simp [hu'], hgt, hinn, hz⟩
              have hfold1 : ∀ (zs : List ElevenGraph.Rim) (bm0 : Nat),
                  zm &&& (zs.foldl (fun bm j =>
                    let u := Center.MarkedCenterWord.undo d j
                    if u.val > 0 then bm ||| (1 <<< (u.val - 1)) else bm) bm0) ≠ 0 →
                  zm &&& bm0 ≠ 0 ∨ ∃ j ∈ zs, let u := Center.MarkedCenterWord.undo d j; u.val > 0 ∧ (zm >>> (u.val - 1)) &&& 1 = 1 := by
                intro zs
                induction zs with
                | nil => intro bm0 h; exact Or.inl h
                | cons j zs ih =>
                  intro bm0 h
                  simp only [List.foldl_cons] at h
                  rcases ih _ h with hbm | ⟨j', hj', hgt, hz⟩
                  · split_ifs at hbm with hc
                    · rcases bit_and_or_ne_zero zm bm0 _ hbm with h0 | h1
                      · exact Or.inl h0
                      · exact Or.inr ⟨j, by simp, hc, h1⟩
                    · exact Or.inl hbm
                  · exact Or.inr ⟨j', by simp [hj'], hgt, hz⟩
              rcases hfold2 (List.finRange 11) badMask0 hbad with hbm0 | ⟨u, _, hu0, hinn2, hbit⟩
              · rcases hfold1 zeros 0 hbm0 with h0 | ⟨j, hjz, hu0, hbit⟩
                · simp at h0
                · set u := Center.MarkedCenterWord.undo d j
                  have hstep0 := (hzm_bit u (by omega)).mp hbit
                  have hadv0 : ElevenWord.advance v j = 0 := by
                    simp only [ElevenWord.advance, v, Center.MarkedCenterWord.read]
                    exact hstep0
                  have hzero_c : j ∈ c.zeros := by
                    simp only [c, MarkedPrepared.center, MarkedIncidence.zeroIndex_get]
                    exact hjz
                  simp only [MarkedPrepared.cheap, Bool.and_eq_true, Bool.not_eq_true'] at hcheap
                  have hnot_any := List.any_eq_false.mp hcheap.1.1.1 j hzero_c
                  exact absurd hadv0 (fun h => hnot_any (decide_eq_true h))
              · have hstep0 := (hzm_bit u (by omega)).mp hbit
                have hwidth0 : ElevenWord.widthAt v (d.site u) = 0 := by
                  rw [widthAt_read_site d w hw_ear u]
                  simp [hstep0]
                have hinn_eq : innerArr.getD (d.site u).val 0 = g.inner (.inl (d.site u)) := by simp [innerArr]
                have hdeg3 : MarkedPrepared.degree c v (.inl (d.site u)) = 3 := by
                  simp only [MarkedPrepared.degree, c, MarkedPrepared.center, vector_get_ofFn, hwidth0]
                  rw [← hinn_eq, hinn2]
                simp only [MarkedPrepared.cheap, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheap
                have h4 := hcheap.1.2 (ZeroElevenBase.slot (.inl (d.site u))) (List.mem_finRange _)
                change 4 ≤ MarkedPrepared.degree c v _ ∧ MarkedPrepared.degree c v _ ≤ 10 at h4
                rw [slot_decode_bij.2, hdeg3] at h4
                omega
          · exact Or.inl (Bool.eq_false_iff.mpr hfeas_m)
        · by_cases hfeas_m : MarkedFinite.feasible m d (digits letters) = true
          · exfalso
            have hcheap := MarkedPrepared.cheap_of_feasible m d (digits letters) hfeas_m
            simp only [MarkedPrepared.cheap, Bool.and_eq_true, List.all_eq_true] at hcheap
            have hcuts_all := hcheap.1.1.2
            simp only [Center.MarkedCenterWord.read] at hcuts_all
            rw [List.all_eq_true] at hcuts_all
            have hcuts_false : (cuts.all fun (s, q) => !q || decide (e ∈ Model.ZeroCutWords.sites s true)) = false :=
              Bool.eq_false_iff.mpr hcuts_e
            rw [List.all_eq_false] at hcuts_false
            obtain ⟨⟨s, q⟩, hmem_c, hcond⟩ := hcuts_false
            have hcond_f : (!q || decide (e ∈ Model.ZeroCutWords.sites s true)) = false :=
              Bool.eq_false_iff.mpr hcond
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hcond_f
            rcases hcond_f with ⟨hq_t, hnot_in⟩
            subst hq_t
            have hag := hcuts_all (s, true) (by simpa [c, MarkedPrepared.center, fs, cuts] using hmem_c)
            simp only [MarkedLocalRules.agrees, ↓reduceIte, decide_eq_true_eq] at hag
            exact hnot_in (by simpa [e] using hag.2.2.1)
          · exact Or.inl (Bool.eq_false_iff.mpr hfeas_m)
      · have hmt_cond : (!modelTilesOk m ft || !modelMarkedTilesOk m ftM) = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true']
          exact Classical.not_and_iff_not_or_not.mp hmt |>.imp Bool.eq_false_iff.mpr Bool.eq_false_iff.mpr
        simp [hmt_cond] at h
    · have hbad_bool : (4 ≤ deep0 && deep0 ≤ 10 && 4 ≤ deep1 && deep1 ≤ 10 && eDeep ≤ 21) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hbad_bool, Bool.not_false, ↓reduceIte] at h
      intro d letters _
      by_cases hfeas_m : MarkedFinite.feasible m d (digits letters) = true
      · exfalso
        have hcheap := MarkedPrepared.cheap_of_feasible m d (digits letters) hfeas_m
        simp only [MarkedPrepared.cheap, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          forall_true_left, decide_eq_true_eq] at hcheap
        rcases hcheap with ⟨⟨_, hbounds⟩, hen⟩
        have hbounds' : ∀ x : ElevenGraph.Vertex, 4 ≤ MarkedPrepared.degree (MarkedPrepared.center m) (Center.MarkedCenterWord.read d (digits letters)) x ∧
            MarkedPrepared.degree (MarkedPrepared.center m) (Center.MarkedCenterWord.read d (digits letters)) x ≤ 10 := by
          intro x
          have := hbounds (ZeroElevenBase.slot x)
          rwa [slot_decode_bij.2] at this
        have hb0 := hbounds' (.inr 0)
        have hb1 := hbounds' (.inr 1)
        have hdeg0 : MarkedPrepared.degree (MarkedPrepared.center m) (Center.MarkedCenterWord.read d (digits letters)) (.inr 0) = deep0 := by
          simp [MarkedPrepared.degree, MarkedPrepared.center, mn, g, deep0, vector_get_ofFn]
        have hdeg1 : MarkedPrepared.degree (MarkedPrepared.center m) (Center.MarkedCenterWord.read d (digits letters)) (.inr 1) = deep1 := by
          simp [MarkedPrepared.degree, MarkedPrepared.center, mn, g, deep1, vector_get_ofFn]
        rw [hdeg0] at hb0
        rw [hdeg1] at hb1
        have hsum_en := energy_eq_sum_devSq (MarkedPrepared.center m) (Center.MarkedCenterWord.read d (digits letters)) hbounds
        change (CurvatureMass.energy fun i => ⟨min 9 (MarkedPrepared.degree (MarkedPrepared.center m)
          (Center.MarkedCenterWord.read d (digits letters)) (ZeroTaxOriginal.decode i) - 4), _⟩) ≤ 21 at hen
        rw [hsum_en] at hen
        have hdc0 : (MarkedPrepared.center m).deep.get 0 = deep0 := by simp [MarkedPrepared.center, mn, g, deep0, vector_get_ofFn]
        have hdc1 : (MarkedPrepared.center m).deep.get 1 = deep1 := by simp [MarkedPrepared.center, mn, g, deep1, vector_get_ofFn]
        rw [hdc0, hdc1] at hen
        have hnn : 0 ≤ ∑ j : ElevenGraph.Rim, devSqArr.getD (MarkedPrepared.degree (MarkedPrepared.center m) (Center.MarkedCenterWord.read d (digits letters)) (.inl j)) 0 :=
          Finset.sum_nonneg fun j _ => devSq_nonneg _
        omega
      · exact Or.inl (Bool.eq_false_iff.mpr hfeas_m)

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast

