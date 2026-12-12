module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFastBase
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFinalTrials

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas
open DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
open DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows
open DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredPhysical
open DiskCovering.N30.Lower.B17.Unmarked.ZeroOnePhysical
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod
open Rings.RingMesh
open Leaves.K9.LeafNineTariff
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

structure RotRestoredData where
  fs : List Triangle
  fsLen : Nat
  fitsBase : Bool
  legs : List (Nat × Nat)

structure RestoredCtx where
  cOpt : Option ZeroRestoredRows.Center
  tickVal : Nat
  rotData : Array RotRestoredData

def rotIdx (s : Motion 11) : Nat :=
  s.start.val * 2 + if s.back then 1 else 0

def rotAt (idx : Fin 22) : Motion 11 :=
  ⟨⟨idx.val / 2, by omega⟩, decide (idx.val % 2 = 1)⟩

private theorem rotIdx_lt (s : Motion 11) : rotIdx s < 22 := by
  rcases s with ⟨⟨i, hi⟩, b⟩
  cases b <;> simp [rotIdx] <;> omega

private theorem rotAt_rotIdx (s : Motion 11) :
    rotAt ⟨rotIdx s, rotIdx_lt s⟩ = s := by
  rcases s with ⟨⟨i, hi⟩, b⟩
  cases b
  · simp [rotAt, rotIdx]
  · simp [rotAt, rotIdx, Fin.ext_iff]
    omega

def mkRotRestoredData (m : Fin 664) (fs : Cells) (cList : List Triangle)
    (cOpt : Option ZeroRestoredRows.Center) (s : Motion 11) : RotRestoredData :=
  let sortedFs := ZeroRestoredRows.sorted m s
  let movedCells := Model.ZeroMovedDisk.transformed s fs
  let fitsBase := sortedFs.all fun t => decide (ZeroLocal.names t ∈ movedCells)
  let legs := match cOpt with
    | none => []
    | some c =>
      let old := cList.zipIdx.flatMap fun (t, i) =>
        (ZeroRestoredRows.corners t).zipIdx.map fun (v, j) =>
          ((ZeroRestoredRows.triple s t, ZeroRestoredRows.key s v), c.raw.getD (3 * i + j) (0, 1))
      sortedFs.flatMap fun t => (ZeroRestoredRows.corners t).map fun v =>
        ((old.find? (fun pair => pair.1 == (t, v))).map Prod.snd).getD (0, 1)
  ⟨sortedFs, sortedFs.length, fitsBase, legs⟩

def mkRestoredCtx (m : Fin 664) (fs : Cells) (cList : List Triangle) (tax2 : ℚ) : RestoredCtx :=
  let cOpt := ZeroElevenRestored.meshArr[m.val]?
  let tickVal := ZeroRestoredRows.tick tax2
  let rotData := Array.ofFn fun idx : Fin 22 => mkRotRestoredData m fs cList cOpt (rotAt idx)
  ⟨cOpt, tickVal, rotData⟩

def scaledLegsAt (legs : List (Nat × Nat)) (a : ZeroRestoredRows.Annulus) : List Nat :=
  a.rods ++ legs.map fun (x, y) =>
    let top := 1024 * a.central * x
    let den := a.unit * y
    (2 * top + den) / (2 * den)

def offerAt (tickVal : Nat) (a : ZeroRestoredRows.Annulus) :
    DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.Offer :=
  ⟨⟨a.widths, [], 0, tickVal, [], [], a.polygon⟩, a.knobs, a.tie⟩

def fitsWord (ws : List Nat) (fLen : Nat) : Bool :=
  decide (ZeroLocal.chartOK 11 (Model.ZeroBareRows.u 11 ws)) &&
  decide ((ZeroCapRows.rimRows 11 (Model.ZeroBareRows.u 11 ws)).length +
    (ZeroCapRows.ownerRows 11 (Model.ZeroBareRows.u 11 ws)).length + fLen = 41) &&
  (List.finRange 17).all fun i =>
    let t := (ZeroCapRows.ownerRows 11 (Model.ZeroBareRows.u 11 ws)).getD i.val (0, 0, 0)
    decide (t ∈ ZeroCapRows.ownerRows 11 (Model.ZeroBareRows.u 11 ws) ∧
      34 ≤ t.1 ∧ t.1 < 34 + 11 ∧ t.2 = (ZeroCapRows.own i.val, ZeroCapRows.own (i.val + 1)))

private theorem fitsWord_and_base (ws : List Nat) (F : List Triangle) (f : Cells) :
    (fitsWord ws F.length && F.all (fun t => decide (ZeroLocal.names t ∈ f))) =
      decide (ZeroBareChart.Fits 11 ws F f) := by
  have hlen : (Model.ZeroBareRows.source 11 ws F).faces.length =
      (ZeroCapRows.rimRows 11 (Model.ZeroBareRows.u 11 ws)).length +
      (ZeroCapRows.ownerRows 11 (Model.ZeroBareRows.u 11 ws)).length + F.length := by
    unfold Model.ZeroBareRows.source
    simp [List.length_append, List.length_map, Nat.add_assoc]
  apply Bool.eq_iff_iff.mpr
  unfold fitsWord ZeroBareChart.Fits
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]
  rw [hlen]
  tauto

def paidAt (tickVal : Nat) (rd : RotRestoredData) (a : ZeroRestoredRows.Annulus)
    (search : Bool := true) : Bool :=
  fitsWord a.widths rd.fsLen && rd.fitsBase &&
    ZeroRestoredRows.directOrGram a.widths rd.fs (offerAt tickVal a) (scaledLegsAt rd.legs a) a search

def restoredAt (ctx : RestoredCtx) (w : Code 11) (search : Bool := true) : Bool :=
  match ctx.cOpt with
  | none => false
  | some _ =>
    (alignments w).any fun (s, key) =>
      match Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.index[key]? with
      | none => false
      | some a =>
        let rd := ctx.rotData.getD (rotIdx s) ⟨[], 0, false, []⟩
        ((List.finRange 11).all fun j =>
            decide (advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u 11 a.widths)) j = advance w (s.site j))) &&
          paidAt ctx.tickVal rd a search

theorem restoredAt_eq (m : Fin 664) (w : Code 11) (search : Bool) :
    restoredAt (mkRestoredCtx m (eleven m) (core m) (fee m).2) w search =
      ZeroElevenRestored.attempted m w search := by
  unfold restoredAt mkRestoredCtx ZeroElevenRestored.attempted
  dsimp only
  cases hmesh : ZeroElevenRestored.meshArr[m.val]? with
  | none => simp
  | some c =>
    simp only [Option.any_some]
    apply congrArg (List.any (alignments w))
    funext ⟨s, key⟩
    cases hidx : Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.index[key]? with
    | none => simp
    | some a =>
      simp only [Option.any_some]
      have hrd : (Array.ofFn fun idx : Fin 22 =>
          mkRotRestoredData m (eleven m) (core m) (some c) (rotAt idx)).getD (rotIdx s) ⟨[], 0, false, []⟩ =
          mkRotRestoredData m (eleven m) (core m) (some c) s := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (rotIdx_lt s), Option.getD_some, rotAt_rotIdx]
      rw [hrd]
      unfold ZeroElevenRestored.framed paidAt ZeroRestoredRows.paid
      dsimp only
      have halign : ((List.finRange 11).all fun j =>
          decide (advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u 11 a.widths)) j = advance w (s.site j))) =
          decide (∀ j : Fin 11, advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u 11 a.widths)) j = advance w (s.site j)) := by
        apply Bool.eq_iff_iff.mpr
        simp [List.all_eq_true, List.mem_finRange]
      have hleg : scaledLegsAt (mkRotRestoredData m (eleven m) (core m) (some c) s).legs a =
          ZeroRestoredRows.scaledLegs m s c a := by
        unfold scaledLegsAt mkRotRestoredData ZeroRestoredRows.scaledLegs
        dsimp only
        rw [List.map_flatMap]
        congr 2
      have hoff : offerAt (ZeroRestoredRows.tick (fee m).2) a = ZeroRestoredRows.offer m a := rfl
      have hfs : (mkRotRestoredData m (eleven m) (core m) (some c) s).fs = ZeroRestoredRows.sorted m s := rfl
      have hfits : (fitsWord a.widths (mkRotRestoredData m (eleven m) (core m) (some c) s).fsLen &&
          (mkRotRestoredData m (eleven m) (core m) (some c) s).fitsBase) =
          decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits 11 a.widths (ZeroRestoredRows.sorted m s)
            (Model.ZeroMovedDisk.transformed s (eleven m))) := by
        unfold mkRotRestoredData
        exact fitsWord_and_base a.widths (ZeroRestoredRows.sorted m s) (Model.ZeroMovedDisk.transformed s (eleven m))
      rw [halign, ← Bool.and_assoc, hfits, Bool.and_assoc, hleg, hoff, hfs]

def orbitRots (m : Fin 664) : List (Motion 11 × Bool) :=
  let el := eleven m
  ((rotations 11).flatMap fun s => [(s, false), (s, true)]).filter fun (s, b) =>
    decide (Model.ZeroMovedDisk.stable el s b)

theorem orbitRots_sound {m : Fin 664} {s : Motion 11} {b : Bool}
    (h : (s, b) ∈ orbitRots m) : Model.ZeroMovedDisk.stable (eleven m) s b := by
  unfold orbitRots at h
  exact of_decide_eq_true (List.mem_filter.mp h).2

def fxScale : Int := 4194304

def ratToFx (q : ℚ) : Int :=
  (q.num * fxScale) / q.den

def floatCholeskyN (n : Nat) (ar0 ai0 : Array Int) : Bool := Id.run do
  let mut ar := ar0
  let mut ai := ai0
  for k in [0:n] do
    let p := ar[k * n + k]!
    if p <= 0 then
      return false
    for i in [k + 1:n] do
      let aki := ar[k * n + i]!
      let bki := ai[k * n + i]!
      if aki != 0 || bki != 0 then
        let ii := i * n + i
        ar := ar.set! ii (ar[ii]! - (aki * aki + bki * bki) / p)
        for j in [i + 1:n] do
          let akj := ar[k * n + j]!
          let bkj := ai[k * n + j]!
          if akj != 0 || bkj != 0 then
            let da := (aki * akj + bki * bkj) / p
            let db := (aki * bkj - bki * akj) / p
            let ij := i * n + j
            ar := ar.set! ij (ar[ij]! - da)
            ai := ai.set! ij (ai[ij]! - db)
  return true

def floatBase47P (moved : Code 11) (fs : List MarkedEars.MarkedLayout.Triangle)
    (ws : Array Nat) : Array Int × Array Int × Array Int × Int := Id.run do
  let p := MarkedEars.MarkedLayout.state moved fs 1024 ws MarkedEars.MarkedGram.grid #[]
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
    A := A.set! idx0 (A[idx0]! + Int.ofNat n0 * sh)
    let j1 := 17 + ((i + 1) % 17)
    let r1 := max i j1
    let c1 := min i j1
    let idx1 := r1 * 47 + c1
    A := A.set! idx1 (A[idx1]! + Int.ofNat n1 * sh)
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
        A := A.set! idx (A[idx]! + (w0 * w1) / tot)
      if v0 != v2 && v0 < 47 && v2 < 47 then
        let idx := (max v0 v2) * 47 + (min v0 v2)
        A := A.set! idx (A[idx]! + (w0 * w2) / tot)
      if v1 != v2 && v1 < 47 && v2 < 47 then
        let idx := (max v1 v2) * 47 + (min v1 v2)
        A := A.set! idx (A[idx]! + (w1 * w2) / tot)
  for index in [0:30] do
    let pv := 46 - index
    let mut ns : Array Nat := #[]
    let mut total : Int := 0
    for i in [0:pv] do
      let v := A[pv * 47 + i]!
      if v > 0 then
        ns := ns.push i
        total := total + v
    if total > 0 then
      for idx1 in [0:ns.size] do
        let i := ns[idx1]!
        let vi := A[pv * 47 + i]!
        for idx2 in [0:idx1] do
          let j := ns[idx2]!
          let ij := i * 47 + j
          A := A.set! ij (A[ij]! + (vi * A[pv * 47 + j]!) / total)
  let mut ar : Array Int := Array.replicate (17 * 17) 0
  let mut ai : Array Int := Array.replicate (17 * 17) 0
  for i in [0:17] do
    for j in [0:i] do
      let cf := A[i * 47 + j]!
      if cf != 0 then
        let u := 16 - i
        let v := 16 - j
        let uu := u * 17 + u; let vv := v * 17 + v
        let uv := u * 17 + v; let vu := v * 17 + u
        ar := ar.set! uu (ar[uu]! + 2 * cf)
        ar := ar.set! vv (ar[vv]! + 2 * cf)
        ar := ar.set! uv (ar[uv]! - 2 * cf)
        ar := ar.set! vu (ar[vu]! - 2 * cf)
  for (c, a) in MarkedEars.MarkedResponse.objective do
    let cf := -(ratToFx c)
    match a with
    | .norm i =>
      let idx := i.val * 17 + i.val
      ar := ar.set! idx (ar[idx]! + 2 * cf)
    | .rod i j =>
      let ii := i.val * 17 + i.val; let jj := j.val * 17 + j.val
      let ij := i.val * 17 + j.val; let ji := j.val * 17 + i.val
      ar := ar.set! ii (ar[ii]! + 2 * cf)
      ar := ar.set! jj (ar[jj]! + 2 * cf)
      ar := ar.set! ij (ar[ij]! - 2 * cf)
      ar := ar.set! ji (ar[ji]! - 2 * cf)
    | .cross i j =>
      let ij := i.val * 17 + j.val; let ji := j.val * 17 + i.val
      ai := ai.set! ij (ai[ij]! + cf)
      ai := ai.set! ji (ai[ji]! - cf)
  let mut P : Array Int := Array.replicate (17 * 17) 0
  let qtr : Int := fxScale / 4
  let eighth : Int := fxScale / 8
  for i in [0:17] do
    let mut total : Int := 0
    for j in [0:17] do
      let r := max i j
      let c := min i j
      total := total + A[r * 47 + c]!
    for j in [0:17] do
      let val :=
        if i == j then qtr - total
        else
          let r := max i j
          let c := min i j
          let ring : Int := if (i + 1) % 17 == j || (j + 1) % 17 == i then eighth else 0
          A[r * 47 + c]! - ring
      P := P.set! (i * 17 + j) val
  let budgetQ : ℚ := (MarkedEars.MarkedGram.grid : ℚ) * ZeroTerminalRod.target -
    (wc : ℚ) * (DiskCovering.N30.Root.upperRadiusQ ^ 2)
  let maxSum : Int := budgetQ.ceil + 10
  return (ar, ai, P, maxSum)

def floatPin17Ok (maxDiagSum : Int) (br bi : Array Int) (d : Array Int) : Bool := Id.run do
  if d.size != 17 then return false
  let mut sumD : Int := 0
  for x in d do
    sumD := sumD + x
  if sumD >= maxDiagSum then return false
  let gridI : Int := Int.ofNat MarkedEars.MarkedGram.grid
  let mut ar := br
  for j in [0:17] do
    let u := 16 - j
    let idx := u * 17 + u
    ar := ar.set! idx (ar[idx]! + (2 * d[j]! * fxScale) / gridI)
  return floatCholeskyN 17 ar bi

def floatNorm8 (v : Array Int) : Array Int := Id.run do
  let mut d2 : Int := 0
  for x in v do d2 := d2 + x * x
  if d2 <= 0 then
    return (Array.replicate 8 0).set! 0 fxScale
  let len := Int.ofNat (Nat.sqrt d2.toNat)
  if len <= 0 then
    return (Array.replicate 8 0).set! 0 fxScale
  return v.map (fun x => (x * fxScale) / len)

def floatSeed8 : Array (Array Int) :=
  MarkedEars.MarkedBook.seed.map fun row =>
    floatNorm8 (row.map (· * fxScale))

def floatPointUpdate (P : Array Int) (V : Array (Array Int)) (i : Nat) : Array Int := Id.run do
  let left := V[(i + 16) % 17]!
  let right := V[(i + 1) % 17]!
  let quarter := fxScale / 4
  let mut out : Array Int := Array.replicate 8 0
  for k in [0:8] do
    let mut s : Int := 0
    for j in [0:17] do
      let vj := V[j]!
      s := s + P[i * 17 + j]! * vj.getD k 0
    let rk := if k % 2 == 0 then right[k + 1]! - left[k + 1]! else left[k - 1]! - right[k - 1]!
    out := out.set! k ((s + quarter * rk) / fxScale)
  return out

def floatPointUpdateNoDiag (P : Array Int) (V : Array (Array Int)) (i : Nat) : Array Int := Id.run do
  let left := V[(i + 16) % 17]!
  let right := V[(i + 1) % 17]!
  let quarter := fxScale / 4
  let mut out : Array Int := Array.replicate 8 0
  for k in [0:8] do
    let mut s : Int := 0
    for j in [0:17] do
      if j != i then
        let vj := V[j]!
        s := s + P[i * 17 + j]! * vj.getD k 0
    let rk := if k % 2 == 0 then right[k + 1]! - left[k + 1]! else left[k - 1]! - right[k - 1]!
    out := out.set! k ((s + quarter * rk) / fxScale)
  return out

def floatSweep17 (P : Array Int) (V0 : Array (Array Int)) : Array (Array Int) := Id.run do
  let mut V := V0
  for i in [0:17] do
    let step := floatNorm8 (floatPointUpdateNoDiag P V i)
    let old := V[i]!
    let mut comb : Array Int := Array.replicate 8 0
    for k in [0:8] do
      comb := comb.set! k (33 * step[k]! - 13 * old[k]!)
    V := V.set! i (floatNorm8 comb)
  return V

def floatPhases17 (P : Array Int) (V : Array (Array Int)) (ws : Array Nat) : Array Int := Id.run do
  let gridI : Int := Int.ofNat MarkedEars.MarkedGram.grid
  let mut raw : Array Int := Array.replicate 17 0
  for i in [0:17] do
    let v := V[i]!
    let pu := floatPointUpdate P V i
    let mut num : Int := 0
    let mut den : Int := 0
    for k in [0:8] do
      num := num + pu[k]! * v[k]!
      den := den + v[k]! * v[k]!
    let q := if den > 0 then
        let prod := num * gridI
        if prod >= 0 then (prod + den / 2) / den else -((-prod + den / 2) / den)
      else 0
    raw := raw.set! i q
  return ZeroTerminalRod.shifted ws raw

def tryPinOpts (moved : Code 11) (fs : List MarkedEars.MarkedLayout.Triangle) (ws : Array Nat)
    (maxSum : Int) (br bi : Array Int) : List ZeroOneRoles.Choice → Option MarkedEars.MarkedGram.ZRow
  | [] => none
  | c :: cs =>
    let d := ZeroOneRoles.diagonal ws c
    if floatPin17Ok maxSum br bi d &&
        ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d then
      some d
    else tryPinOpts moved fs ws maxSum br bi cs

private theorem tryPinOpts_sound {moved : Code 11} {fs : List MarkedEars.MarkedLayout.Triangle} {ws : Array Nat}
    {maxSum : Int} {br bi : Array Int} {opts : List ZeroOneRoles.Choice} {d : MarkedEars.MarkedGram.ZRow}
    (h : tryPinOpts moved fs ws maxSum br bi opts = some d) :
    ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d = true := by
  induction opts with
  | nil => cases h
  | cons c cs ih =>
    unfold tryPinOpts at h
    dsimp only at h
    split at h
    · rename_i hok
      obtain rfl := Option.some.inj h
      exact (Bool.and_eq_true_iff.mp hok).2
    · exact ih h

abbrev SweepEntry :=
  Array Nat × Array Int × Array Int × Array Int × Int × Array (Array Int)

def stepSweepN (P : Array Int) : Nat → Array (Array Int) → Array (Array Int)
  | 0, V => V
  | k + 1, V => stepSweepN P k (floatSweep17 P V)

def trySweepRound (moved : Code 11) (fs : List MarkedEars.MarkedLayout.Triangle) (steps : Nat) :
    List SweepEntry → List SweepEntry → Option (Array Nat × MarkedEars.MarkedGram.ZRow) × List SweepEntry
  | acc, [] => (none, acc)
  | acc, (ws, br, bi, P, maxSum, V) :: rest =>
    let V' := stepSweepN P steps V
    let d := floatPhases17 P V' ws
    if floatPin17Ok maxSum br bi d &&
        ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d then
      (some (ws, d), acc)
    else trySweepRound moved fs steps ((ws, br, bi, P, maxSum, V') :: acc) rest

private theorem trySweepRound_sound {moved : Code 11} {fs : List MarkedEars.MarkedLayout.Triangle}
    {steps : Nat} {acc entries : List SweepEntry} {ws : Array Nat} {d : MarkedEars.MarkedGram.ZRow}
    (h : (trySweepRound moved fs steps acc entries).1 = some (ws, d)) :
    ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d = true := by
  induction entries generalizing acc with
  | nil => cases h
  | cons e rest ih =>
    rcases e with ⟨ws', br', bi', P', maxSum', V'⟩
    unfold trySweepRound at h
    dsimp only at h
    split at h
    · rename_i hok
      injection h with hp
      injection hp with hws hd
      subst hws; subst hd
      exact (Bool.and_eq_true_iff.mp hok).2
    · exact ih h

def trySweepRounds (moved : Code 11) (fs : List MarkedEars.MarkedLayout.Triangle)
    (entries : List SweepEntry) : List Nat → Option (Array Nat × MarkedEars.MarkedGram.ZRow)
  | [] => none
  | steps :: more =>
    let r := trySweepRound moved fs steps [] entries
    match r.1 with
    | some p => some p
    | none => trySweepRounds moved fs r.2 more

private theorem trySweepRounds_sound {moved : Code 11} {fs : List MarkedEars.MarkedLayout.Triangle}
    {entries : List SweepEntry} {rounds : List Nat} {ws : Array Nat} {d : MarkedEars.MarkedGram.ZRow}
    (h : trySweepRounds moved fs entries rounds = some (ws, d)) :
    ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d = true := by
  induction rounds generalizing entries with
  | nil => cases h
  | cons st more ih =>
    unfold trySweepRounds at h
    dsimp only at h
    generalize hrr : trySweepRound moved fs st [] entries = rr at h
    cases hr1 : rr.1 with
    | some p =>
      rw [hr1] at h
      obtain rfl := Option.some.inj h
      have hr1' : (trySweepRound moved fs st [] entries).1 = some (ws, d) := by
        rw [hrr]; exact hr1
      exact trySweepRound_sound hr1'
    | none =>
      rw [hr1] at h
      dsimp only at h
      exact ih h

def sweepPinLoop (moved : Code 11) (fs : List MarkedEars.MarkedLayout.Triangle) (ws : Array Nat)
    (maxSum : Int) (br bi P : Array Int) : Nat → Array (Array Int) → Option MarkedEars.MarkedGram.ZRow
  | 0, _ => none
  | n + 1, V =>
    let V' := floatSweep17 P V
    let step := 64 - n
    if step == 2 || step == 4 || step == 8 || step == 16 || step == 32 || step == 64 then
      let d := floatPhases17 P V' ws
      if floatPin17Ok maxSum br bi d &&
          ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d then
        some d
      else sweepPinLoop moved fs ws maxSum br bi P n V'
    else sweepPinLoop moved fs ws maxSum br bi P n V'

private theorem sweepPinLoop_sound {moved : Code 11} {fs : List MarkedEars.MarkedLayout.Triangle} {ws : Array Nat}
    {maxSum : Int} {br bi P : Array Int} {n : Nat} {V : Array (Array Int)}
    {d : MarkedEars.MarkedGram.ZRow} (h : sweepPinLoop moved fs ws maxSum br bi P n V = some d) :
    ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d = true := by
  induction n generalizing V with
  | zero => cases h
  | succ k ih =>
    unfold sweepPinLoop at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hok
        obtain rfl := Option.some.inj h
        exact (Bool.and_eq_true_iff.mp hok).2
      · exact ih h
    · exact ih h

def fastFindPinCheck (moved : Code 11) (fs : List MarkedEars.MarkedLayout.Triangle)
    (ws : Array Nat) (opts : List ZeroOneRoles.Choice) : Option MarkedEars.MarkedGram.ZRow :=
  let (br, bi, P, maxSum) := floatBase47P moved fs ws
  match tryPinOpts moved fs ws maxSum br bi opts with
  | some d => some d
  | none => sweepPinLoop moved fs ws maxSum br bi P 64 floatSeed8

theorem fastFindPinCheck_sound {moved : Code 11} {fs : List MarkedEars.MarkedLayout.Triangle}
    {ws : Array Nat} {opts : List ZeroOneRoles.Choice} {d : MarkedEars.MarkedGram.ZRow}
    (h : fastFindPinCheck moved fs ws opts = some d) :
    ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d = true := by
  unfold fastFindPinCheck at h
  dsimp only at h
  split at h
  · rename_i d' hopt
    obtain rfl := Option.some.inj h
    exact tryPinOpts_sound hopt
  · exact sweepPinLoop_sound h

def tryTermPropose (moved : Code 11) (fs : List MarkedEars.MarkedLayout.Triangle)
    (rates : List (Nat × Nat)) (up : Bool)
    (acc : List SweepEntry) : List ZeroTerminalPrices.Selector →
    Option (Array Nat × MarkedEars.MarkedGram.ZRow) × List SweepEntry
  | [] => (none, acc)
  | c :: cs =>
    let ws := ZeroTerminalPrices.rodsAt rates c up
    let (br, bi, P, maxSum) := floatBase47P moved fs ws
    let d0 := ZeroTerminalPrices.propose moved fs ws c
    if floatPin17Ok maxSum br bi d0 &&
        ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d0 then
      (some (ws, d0), acc)
    else
      tryTermPropose moved fs rates up ((ws, br, bi, P, maxSum, floatSeed8) :: acc) cs

private theorem tryTermPropose_sound {moved : Code 11} {fs : List MarkedEars.MarkedLayout.Triangle}
    {rates : List (Nat × Nat)} {up : Bool}
    {acc : List SweepEntry} {ss : List ZeroTerminalPrices.Selector}
    {ws : Array Nat} {d : MarkedEars.MarkedGram.ZRow}
    (h : (tryTermPropose moved fs rates up acc ss).1 = some (ws, d)) :
    ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d = true := by
  induction ss generalizing acc with
  | nil => cases h
  | cons c cs ih =>
    unfold tryTermPropose at h
    dsimp only at h
    split at h
    · rename_i hok
      injection h with hpair
      injection hpair with hws hd
      subst hws; subst hd
      exact (Bool.and_eq_true_iff.mp hok).2
    · exact ih h

def fastTerminalFind (moved : Code 11) (fs : List MarkedEars.MarkedLayout.Triangle)
    (rates : List (Nat × Nat)) (ss : List ZeroTerminalPrices.Selector) :
    Option (Array Nat × MarkedEars.MarkedGram.ZRow) :=
  let rF := tryTermPropose moved fs rates false [] ss
  match rF.1 with
  | some p => some p
  | none =>
    let rT := tryTermPropose moved fs rates true rF.2 ss
    match rT.1 with
    | some p => some p
    | none => trySweepRounds moved fs rT.2 [2, 6, 8, 16, 32]

theorem fastTerminalFind_sound {moved : Code 11} {fs : List MarkedEars.MarkedLayout.Triangle}
    {rates : List (Nat × Nat)} {ss : List ZeroTerminalPrices.Selector}
    {ws : Array Nat} {d : MarkedEars.MarkedGram.ZRow}
    (h : fastTerminalFind moved fs rates ss = some (ws, d)) :
    ZeroElevenTerminal.pinCheck (MarkedEars.MarkedGram.responseFee moved fs ws) ws.size d = true := by
  unfold fastTerminalFind at h
  dsimp only at h
  generalize hrf : tryTermPropose moved fs rates false [] ss = rF at h
  cases hF : rF.1 with
  | some p =>
    rw [hF] at h
    injection h with hp
    subst hp
    have hF' : (tryTermPropose moved fs rates false [] ss).1 = some (ws, d) := by
      rw [hrf]; exact hF
    exact tryTermPropose_sound hF'
  | none =>
    rw [hF] at h
    dsimp only at h
    generalize hrt : tryTermPropose moved fs rates true rF.2 ss = rT at h
    cases hT : rT.1 with
    | some p =>
      rw [hT] at h
      injection h with hp
      subst hp
      have hT' : (tryTermPropose moved fs rates true rF.2 ss).1 = some (ws, d) := by
        rw [hrt]; exact hT
      exact tryTermPropose_sound hT'
    | none =>
      rw [hT] at h
      dsimp only at h
      exact trySweepRounds_sound h

def floatAnchor17 (ts : Energy.Schur.Exact.HermitianSchur.Terms 88) :
    Option (Array Int × Array Int) := Id.run do
  let mut ar : Array Int := Array.replicate (88 * 88) 0
  let mut ai : Array Int := Array.replicate (88 * 88) 0
  for (c, a) in ts do
    let cf := ratToFx c
    match a with
    | .norm i =>
      let idx := i.val * 88 + i.val
      ar := ar.set! idx (ar[idx]! + 2 * cf)
    | .rod i j =>
      let ii := i.val * 88 + i.val
      let jj := j.val * 88 + j.val
      let ij := i.val * 88 + j.val
      let ji := j.val * 88 + i.val
      ar := ar.set! ii (ar[ii]! + 2 * cf)
      ar := ar.set! jj (ar[jj]! + 2 * cf)
      ar := ar.set! ij (ar[ij]! - 2 * cf)
      ar := ar.set! ji (ar[ji]! - 2 * cf)
    | .cross i j =>
      let ij := i.val * 88 + j.val
      let ji := j.val * 88 + i.val
      ai := ai.set! ij (ai[ij]! + cf)
      ai := ai.set! ji (ai[ji]! - cf)
  for k in [0:71] do
    let p := ar[k * 88 + k]!
    if p <= 1 then
      if p < -1 then return none
      for i in [k + 1:88] do
        if (ar[k * 88 + i]!).natAbs > 1 || (ai[k * 88 + i]!).natAbs > 1 then
          return none
    else
      let mut act : Array Nat := #[]
      for i in [k + 1:88] do
        let rik := ar[k * 88 + i]!
        let iik := ai[k * 88 + i]!
        if rik != 0 || iik != 0 then
          act := act.push i
      for idx1 in [0:act.size] do
        let i := act[idx1]!
        let aki := ar[k * 88 + i]!
        let bki := ai[k * 88 + i]!
        let ii := i * 88 + i
        ar := ar.set! ii (ar[ii]! - (aki * aki + bki * bki) / p)
        for idx2 in [idx1 + 1:act.size] do
          let j := act[idx2]!
          let akj := ar[k * 88 + j]!
          let bkj := ai[k * 88 + j]!
          let da := (aki * akj + bki * bkj) / p
          let db := (aki * bkj - bki * akj) / p
          let ij := i * 88 + j
          let ji := j * 88 + i
          ar := ar.set! ij (ar[ij]! - da)
          ar := ar.set! ji (ar[ji]! - da)
          ai := ai.set! ij (ai[ij]! - db)
          ai := ai.set! ji (ai[ji]! + db)
  let mut sr : Array Int := Array.replicate (17 * 17) 0
  let mut si : Array Int := Array.replicate (17 * 17) 0
  for i in [0:17] do
    for j in [0:17] do
      sr := sr.set! (i * 17 + j) (ar[(i + 71) * 88 + (j + 71)]!)
      si := si.set! (i * 17 + j) (ai[(i + 71) * 88 + (j + 71)]!)
  return some (sr, si)

def floatGramApplyRow (mr mi : Array Int) (V : Array (Array Int)) (i : Nat) (diag : Bool) : Array Int := Id.run do
  let mut out : Array Int := Array.replicate 8 0
  for k in [0:8] do
    let mut sum : Int := 0
    for j in [0:17] do
      if j != i || diag then
        let a := mr[i * 17 + j]!
        let b := mi[i * 17 + j]!
        let v := V[j]!
        let h := if k % 2 == 0 then -b * v.getD (k + 1) 0 else b * v.getD (k - 1) 0
        sum := sum + a * v.getD k 0 + h
    out := out.set! k (sum / fxScale)
  return out

def floatGramSweep (mr mi : Array Int) (V0 : Array (Array Int)) : Array (Array Int) := Id.run do
  let mut V := V0
  for i in [0:17] do
    let dst := floatNorm8 (floatGramApplyRow mr mi V i false)
    let old := V[i]!
    let mut comb : Array Int := Array.replicate 8 0
    for k in [0:8] do
      comb := comb.set! k (33 * dst[k]! - 13 * old[k]!)
    V := V.set! i (floatNorm8 comb)
  return V

def floatGramSug (mr mi : Array Int) (V : Array (Array Int)) (prior : List Int) : List Int := Id.run do
  let smallI : Int := Model.ZeroJointGram.smallGrid
  let pow44 : Int := 17592186044416
  let mut out : Array Int := Array.replicate 17 0
  let prArr := prior.toArray
  for i in [0:17] do
    let z := V[i]!
    let az := floatGramApplyRow mr mi V i true
    let mut h : Int := 0
    let mut zz : Int := 0
    for k in [0:8] do
      let zk := z[k]!
      h := h + az[k]! * zk
      zz := zz + zk * zk
    let delta := if zz > 0 then (h * pow44) / (smallI * zz) else 0
    out := out.set! i (prArr.getD i 0 + delta)
  return out.toList

def floatOrbit17Ok (sr0 si : Array Int) (prior d : List Int) : Bool := Id.run do
  let mut sr := sr0
  let prArr := prior.toArray
  let dArr := d.toArray
  if dArr.size != 17 then return false
  for u in [0:17] do
    let diff := dArr[u]! - prArr.getD u 0
    let idx := u * 17 + u
    sr := sr.set! idx (sr[idx]! + (2 * diff) / fxScale)
  return floatCholeskyN 17 sr si

def orbitSweepLoop (fs : List Triangle) (off : DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.Offer)
    (legs : List Nat) (a : ZeroRestoredRows.Annulus) (sr si mr mi : Array Int) (prior : List Int) :
    Nat → Array (Array Int) → Option (List Int)
  | 0, _ => none
  | n + 1, V =>
    let V' := floatGramSweep mr mi V
    let step := 160 - n
    if step == 1 || step == 2 || step == 4 || step == 8 || step == 16 || step == 32 ||
        step == 64 || step == 96 || step == 160 then
      let prop := floatGramSug mr mi V' prior
      let d := ZeroRestoredRows.shifts off legs { a with phases := prop }
      if floatOrbit17Ok sr si prior d && ZeroRestoredPhysical.check a.widths fs off legs d then
        some d
      else orbitSweepLoop fs off legs a sr si mr mi prior n V'
    else orbitSweepLoop fs off legs a sr si mr mi prior n V'

private theorem orbitSweepLoop_sound {fs : List Triangle}
    {off : DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.Offer} {legs : List Nat}
    {a : ZeroRestoredRows.Annulus} {sr si mr mi : Array Int} {prior : List Int}
    {n : Nat} {V : Array (Array Int)} {d : List Int}
    (h : orbitSweepLoop fs off legs a sr si mr mi prior n V = some d) :
    ZeroRestoredPhysical.check a.widths fs off legs d = true := by
  induction n generalizing V with
  | zero => cases h
  | succ k ih =>
    unfold orbitSweepLoop at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hok
        obtain rfl := Option.some.inj h
        exact (Bool.and_eq_true_iff.mp hok).2
      · exact ih h
    · exact ih h

def findRestoredDiagFast (tickVal : Nat) (rd : RotRestoredData) (a : ZeroRestoredRows.Annulus) :
    Option (List Int) :=
  if !(fitsWord a.widths rd.fsLen && rd.fitsBase) then none
  else
    let off := offerAt tickVal a
    let legs := scaledLegsAt rd.legs a
    let prior := ZeroRestoredRows.shifts off legs a
    let ts := Classification.UnifiedKernels.HermitianBudget.charged
        (ZeroRestoredPhysical.system a.widths rd.fs off legs prior) ++
      Classification.UnifiedKernels.HermitianBudget.scale (-1) ZeroCapRows.objective
    match floatAnchor17 ts with
    | none => none
    | some (sr, si) =>
      if floatCholeskyN 17 sr si && ZeroRestoredPhysical.check a.widths rd.fs off legs prior then
        some prior
      else
        let sg := Model.ZeroJointGram.smallGrid
        let mr := sr.map (fun x => -(x * sg) / 2)
        let mi := si.map (fun x => -(x * sg) / 2)
        orbitSweepLoop rd.fs off legs a sr si mr mi prior 160 floatSeed8

theorem findRestoredDiagFast_sound {tickVal : Nat} {rd : RotRestoredData} {a : ZeroRestoredRows.Annulus}
    {d : List Int} (h : findRestoredDiagFast tickVal rd a = some d) :
    (fitsWord a.widths rd.fsLen && rd.fitsBase) = true ∧
    ZeroRestoredPhysical.check a.widths rd.fs (offerAt tickVal a) (scaledLegsAt rd.legs a) d = true := by
  unfold findRestoredDiagFast at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hfit
    have hfit' : (fitsWord a.widths rd.fsLen && rd.fitsBase) = true := by
      cases hf : fitsWord a.widths rd.fsLen && rd.fitsBase <;> simp_all
    refine ⟨hfit', ?_⟩
    split at h
    · cases h
    · split at h
      · rename_i hprior
        obtain rfl := Option.some.inj h
        exact (Bool.and_eq_true_iff.mp hprior).2
      · exact orbitSweepLoop_sound h

def directPriorFast (tickVal : Nat) (rd : RotRestoredData) (a : ZeroRestoredRows.Annulus) : Bool :=
  if !(fitsWord a.widths rd.fsLen && rd.fitsBase) then false
  else
    let off := offerAt tickVal a
    let legs := scaledLegsAt rd.legs a
    let prior := ZeroRestoredRows.shifts off legs a
    let ts := Classification.UnifiedKernels.HermitianBudget.charged
        (ZeroRestoredPhysical.system a.widths rd.fs off legs prior) ++
      Classification.UnifiedKernels.HermitianBudget.scale (-1) ZeroCapRows.objective
    match floatAnchor17 ts with
    | none => false
    | some (sr, si) => floatCholeskyN 17 sr si && ZeroRestoredPhysical.check a.widths rd.fs off legs prior

theorem directPriorFast_implies_paid {tickVal : Nat} {rd : RotRestoredData} {a : ZeroRestoredRows.Annulus}
    (h : directPriorFast tickVal rd a = true) : paidAt tickVal rd a false = true := by
  unfold directPriorFast at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hfit
    have hfit' : (fitsWord a.widths rd.fsLen && rd.fitsBase) = true := by
      cases hf : fitsWord a.widths rd.fsLen && rd.fitsBase <;> simp_all
    split at h
    · cases h
    · have hchk := (Bool.and_eq_true_iff.mp h).2
      unfold paidAt ZeroRestoredRows.directOrGram
      dsimp only
      rw [hfit', Bool.true_and, hchk, Bool.true_or]

def restoredPriorFast (ctx : RestoredCtx) (w : Code 11) : Bool :=
  match ctx.cOpt with
  | none => false
  | some _ =>
    (alignments w).any fun (s, key) =>
      match Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.index[key]? with
      | none => false
      | some a =>
        let rd := ctx.rotData.getD (rotIdx s) ⟨[], 0, false, []⟩
        ((List.finRange 11).all fun j =>
            decide (advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u 11 a.widths)) j = advance w (s.site j))) &&
          directPriorFast ctx.tickVal rd a

theorem restoredPriorFast_implies_restoredAt {ctx : RestoredCtx} {w : Code 11}
    (h : restoredPriorFast ctx w = true) : restoredAt ctx w false = true := by
  unfold restoredPriorFast at h
  unfold restoredAt
  cases hc : ctx.cOpt with
  | none => rw [hc] at h; simp at h
  | some _ =>
    rw [hc] at h
    dsimp only at h ⊢
    obtain ⟨⟨s, key⟩, hmem, hhit⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨(s, key), hmem, ?_⟩
    cases hidx : Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.index[key]? with
    | none => simp [hidx] at hhit
    | some a =>
      rw [hidx] at hhit
      dsimp only at hhit ⊢
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hhit
      exact Bool.and_eq_true_iff.mpr ⟨h1, directPriorFast_implies_paid h2⟩

def inOrbitFast (ctx : RestoredCtx) (rots : List (Motion 11 × Bool)) (w : Code 11) : Bool :=
  match ctx.cOpt with
  | none => false
  | some _ =>
    rots.any fun (sOrbit, _) =>
      let w' := copyWord w sOrbit
      (alignments w').any fun (s, key) =>
        match Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.index[key]? with
        | none => false
        | some a =>
          let rd := ctx.rotData.getD (rotIdx s) ⟨[], 0, false, []⟩
          ((List.finRange 11).all fun j =>
              decide (advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u 11 a.widths)) j = advance w' (s.site j))) &&
            (findRestoredDiagFast ctx.tickVal rd a).isSome

noncomputable section
private theorem framedDiag_false {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
    {hk : P.size = 11} {hb : M.diagram.B = 17} {hm : M.diagram.m = 30}
    {whole : originalBlock M.root = Q M.diagram}
    (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram = 0)
    (low : ∃ i ∈ Q M.diagram, (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center i).card ≤ 5)
    {m : Fin 664} {p : Motion 11} {word : Code 11} {inside : Fin 13 → Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside)
    (H : Synchronized M P hk p whole word) (s : Motion 11) (c : ZeroRestoredRows.Center)
    (a : ZeroRestoredRows.Annulus) (d : List Int)
    (id : ∀ j : Fin 11, advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u 11 a.widths)) j = advance word (s.site j))
    (fit : DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits 11 a.widths (ZeroRestoredRows.sorted m s) (Model.ZeroMovedDisk.transformed s (eleven m)))
    (actual : ZeroRestoredPhysical.check a.widths (ZeroRestoredRows.sorted m s) (ZeroRestoredRows.offer m a)
      (ZeroRestoredRows.scaledLegs m s c a) d = true)
    (htax : (0 : ℚ) ≤ (fee m).1 ∧ (ZeroRestoredRows.tick (fee m).2 : ℚ) / 10000 ≤ (fee m).2) : False := by
  let moved := Model.ZeroMovedDisk.mounted M P hk N s
  let r := Model.ZeroBareRows.u 11 a.widths
  have width : ∀ j : Fin 11, advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code r) j = advance word (s.site j) := id
  have net := DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.reframe M P hk hb whole p s H hm none r width
  have pay := DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk p N (eleven_atlas m) (by decide)
  have bare : ((0 : ℚ) : ℝ) ≤ (fee m).1 := by exact_mod_cast htax.1
  have collar : (((ZeroRestoredRows.tick (fee m).2 : ℚ) / 10000) : ℝ) ≤ (fee m).2 := by
    exact_mod_cast htax.2
  apply DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredPhysical.excluded M P hk hb hm whole S none low moved _ _ fit net _ _ d actual
  · simpa [ZeroRestoredRows.offer] using bare.trans pay.1
  · simpa [ZeroRestoredRows.offer] using collar.trans pay.2

theorem inOrbitFast_sound {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
    {hk : P.size = 11} {hb : M.diagram.B = 17} {hm : M.diagram.m = 30}
    {whole : originalBlock M.root = Q M.diagram}
    (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram = 0)
    (low : ∃ i ∈ Q M.diagram, (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center i).card ≤ 5)
    {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13 → Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside)
    (H : Synchronized M P hk p whole w)
    (htax : (0 : ℚ) ≤ (fee m).1 ∧ (ZeroRestoredRows.tick (fee m).2 : ℚ) / 10000 ≤ (fee m).2)
    (yes : inOrbitFast (mkRestoredCtx m (eleven m) (core m) (fee m).2) (orbitRots m) w = true) : False := by
  unfold inOrbitFast mkRestoredCtx at yes
  dsimp only at yes
  cases hmesh : ZeroElevenRestored.meshArr[m.val]? with
  | none => simp [hmesh] at yes
  | some c =>
    rw [hmesh] at yes
    dsimp only at yes
    obtain ⟨⟨sOrbit, bOrbit⟩, horb, hrest⟩ := List.any_eq_true.mp yes
    have hstab : Model.ZeroMovedDisk.stable (eleven m) sOrbit bOrbit := orbitRots_sound horb
    have names := Model.ZeroMovedDisk.stabilized M P hk N sOrbit bOrbit hstab
    have sync := Model.ZeroMovedDisk.mesh M P hk hb hm whole H none sOrbit
    obtain ⟨⟨s, key⟩, _, hhit⟩ := List.any_eq_true.mp hrest
    cases hidx : Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.index[key]? with
    | none => simp [hidx] at hhit
    | some a =>
      rw [hidx] at hhit
      dsimp only at hhit
      obtain ⟨halign, hsome⟩ := Bool.and_eq_true_iff.mp hhit
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
      have hrd : (Array.ofFn fun idx : Fin 22 =>
          mkRotRestoredData m (eleven m) (core m) (some c) (rotAt idx)).getD (rotIdx s) ⟨[], 0, false, []⟩ =
          mkRotRestoredData m (eleven m) (core m) (some c) s := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (rotIdx_lt s), Option.getD_some, rotAt_rotIdx]
      rw [hrd] at hd
      obtain ⟨hfits, hcheck⟩ := findRestoredDiagFast_sound hd
      have hfits' : (fitsWord a.widths (ZeroRestoredRows.sorted m s).length &&
          (ZeroRestoredRows.sorted m s).all (fun t => decide (ZeroLocal.names t ∈ Model.ZeroMovedDisk.transformed s (eleven m)))) = true :=
        hfits
      rw [fitsWord_and_base a.widths (ZeroRestoredRows.sorted m s)
        (Model.ZeroMovedDisk.transformed s (eleven m))] at hfits'
      have hfit := of_decide_eq_true hfits'
      have hid : ∀ j : Fin 11,
          advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u 11 a.widths)) j =
            advance (copyWord w sOrbit) (s.site j) := by
        have ha := List.all_eq_true.mp halign
        intro j
        exact of_decide_eq_true (ha j (List.mem_finRange j))
      have hleg : scaledLegsAt (mkRotRestoredData m (eleven m) (core m) (some c) s).legs a =
          ZeroRestoredRows.scaledLegs m s c a := by
        unfold scaledLegsAt mkRotRestoredData ZeroRestoredRows.scaledLegs
        dsimp only
        rw [List.map_flatMap]
        congr 2
      have hoff : offerAt (ZeroRestoredRows.tick (fee m).2) a = ZeroRestoredRows.offer m a := rfl
      have hfs : (mkRotRestoredData m (eleven m) (core m) (some c) s).fs = ZeroRestoredRows.sorted m s := rfl
      rw [hleg, hoff, hfs] at hcheck
      exact framedDiag_false (hb := hb) (hm := hm) S none low names sync s c a d hid hfit hcheck htax
end

def softAt (fs : Cells) (tax1 tax2 : ℚ) (caps : List Cell) (w : Code 11) : Bool :=
  (requests ZeroOneSoft.index caps ((rotations 11).map fun s => (s, signature (movingWord w s)))).any
    (available ZeroOneSoft.catalogArr fs w tax1 tax2)

theorem softAt_eq (m : Fin 664) (w : Code 11) :
    softAt (eleven m) (fee m).1 (fee m).2 (capsList 11 (eleven m)) w =
      ZeroOneSoft.attempted m w := rfl

def trialAt (grps : List (Group × List ZeroOneRoles.Choice)) (fs : List MarkedEars.MarkedLayout.Triangle)
    (m : Fin 664) (w : Code 11) (s : Motion 11) (flip : Bool) : Bool :=
  if grps.isEmpty then false
  else if !ZeroElevenTerminal.axis m s flip then false
  else
    let moved := copyWord w s
    let names := ZeroOneRoles.field m moved fs
    grps.any fun (key, options) =>
      let rates := names.map (ZeroOneRoles.tariff (Certificates.Eleven.OneRules.Zero11OneRoleBook.book.getD key.1 {}))
      [false, true].any fun up =>
        let wv := rounded rates key.2.1 key.2.2 up
        (fastFindPinCheck moved fs wv options).isSome

def physicalFast (grps : List (Group × List ZeroOneRoles.Choice)) (fs : List MarkedEars.MarkedLayout.Triangle)
    (syms : List (Motion 11 × Bool)) (m : Fin 664) (w : Code 11) : Bool :=
  if grps.isEmpty then false
  else (ZeroElevenTerminal.preferred syms w).any fun (s, b) => trialAt grps fs m w s b

noncomputable section
theorem physicalFast_sound {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
    {hk : P.size = 11} {hb : M.diagram.B = 17} {hm : M.diagram.m = 30}
    {whole : originalBlock M.root = Q M.diagram}
    (hnone : ears M.diagram = 0)
    {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13 → Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside)
    (S : Synchronized M P hk p whole w)
    (yes : physicalFast (groups m).toList (ZeroTerminalRod.cellsOf m) (ZeroElevenTerminal.symmetries m) m w = true) : False := by
  unfold physicalFast at yes
  split at yes
  · cases yes
  · obtain ⟨⟨s, flip⟩, _, t⟩ := List.any_eq_true.mp yes
    unfold trialAt at t
    dsimp only at t
    split at t
    · cases t
    · split at t
      · cases t
      · rename_i haxis
        have real : ZeroElevenTerminal.axis m s flip = true := by
          cases ha : ZeroElevenTerminal.axis m s flip <;> simp_all
        have source (g : MarkedEars.MarkedLayout.Triangle) (mem : g ∈ ZeroTerminalRod.cellsOf m) :
            pulled s flip g ∈ eleven m :=
          of_decide_eq_true (List.all_eq_true.mp real g mem)
        obtain ⟨⟨key, ps⟩, _, ok⟩ := List.any_eq_true.mp t
        obtain ⟨up, _, paid⟩ := List.any_eq_true.mp ok
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp paid
        have hpin := fastFindPinCheck_sound hd
        exact ZeroTerminalRod.actual M P hk hb hm whole N S hnone s flip (ZeroTerminalRod.cellsOf m) source _ d
          (ZeroElevenTerminal.pinCheck_sound _ _ _ d hpin)
end

def singlePred (m : Fin 664) (fs : Cells) (tax : ℚ × ℚ) (caps : List Cell)
    (pos : List (Fin 11) × List (Fin 11 × Bool)) (inner : Array Nat)
    (edges : List (Fin 13 × Fin 13)) (c : List Triangle)
    (rots : List (Motion 11)) (rctx : RestoredCtx) (orbit : List (Motion 11 × Bool))
    (grps : List (Group × List ZeroOneRoles.Choice))
    (cellsM : List MarkedEars.MarkedLayout.Triangle) (syms : List (Motion 11 × Bool))
    (w : Code 11) : Bool :=
  !ZeroElevenFastBase.localDegreesAt pos inner edges m w ||
    softAt fs tax.1 tax.2 caps w ||
    FullStars.FullStarFast.failsBareFast m (originalWord w) ||
    ZeroElevenFastBase.pathsAt m c rots w ||
    restoredPriorFast rctx w ||
    !ZeroElevenFan.possibleWith c fs w ||
    inOrbitFast rctx orbit w ||
    physicalFast grps cellsM syms m w ||
    ZeroElevenRestored.inOrbit m w ||
    ZeroOnePhysical.attempted m w

def singleSlice (m : Fin 664) (lo hi : Nat) : Bool :=
  let fs := eleven m
  if (shellCaps 11 fs).card ≠ 1 || deep m then true else
  let tax := fee m
  let caps := capsList 11 fs
  let pos := positions m
  let inner := innerArr m
  let edges := adjEdges m
  let c := core m
  let rots := ZeroElevenFastBase.pathsRots m
  let rctx := mkRestoredCtx m fs c tax.2
  let orbit := orbitRots m
  let grps := (groups m).toList
  let cellsM := ZeroTerminalRod.cellsOf m
  let syms := ZeroElevenTerminal.symmetries m
  let pred := singlePred m fs tax caps pos inner edges c rots rctx orbit grps cellsM syms
  ((ZeroElevenSearch.cachedEntries.drop lo).take (hi - lo)).all fun (v, k, r) =>
    ZeroElevenSearch.roleAvail r tax.1 tax.2 ||
      ZeroElevenNeutral.available tax.1 tax.2 k ||
      (rotations 11).all fun s => pred (ZeroElevenNecklaces.unfoldWord v s)

def singleFor (m : Fin 664) : Bool :=
  singleSlice m 0 7196

private theorem cachedEntries_length :
    ZeroElevenSearch.cachedEntries.length = 7196 := by
  unfold ZeroElevenSearch.cachedEntries
  rw [List.length_map, List.length_zip,
    ZeroElevenCachedNecklaces.cachedCandidates_length,
    ZeroElevenCachedNecklaces.cachedRoleIdxs_length]
  rfl

private theorem chunk_merge {α : Type*} (xs : List α) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (xs.drop a).take (b - a) ++ (xs.drop b).take (c - b) = (xs.drop a).take (c - a) := by
  have h1 : b - a + (c - b) = c - a := by omega
  have h2 : a + (b - a) = b := by omega
  rw [← h1, List.take_add, List.drop_drop, h2]

theorem singleSlice_merge {m : Fin 664} {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : singleSlice m a b = true) (h2 : singleSlice m b c = true) :
    singleSlice m a c = true := by
  unfold singleSlice at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  by_cases hskip : (decide ((shellCaps 11 (eleven m)).card ≠ 1) || deep m) = true
  · rw [ite_eq_left hskip]
  · rw [ite_eq_right hskip] at h1 h2 ⊢
    rw [← chunk_merge ZeroElevenSearch.cachedEntries hab hbc, List.all_append, h1, h2]
    rfl

noncomputable section
theorem singleFor_excluded {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size = 11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card = 2)
    (hm : M.diagram.m = 30) (hb : M.diagram.B = 17) (whole : originalBlock M.root = Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram = 0)
    (p : Whole.Eleven.ElevenCatalog.Placement) (lim : p.model.val < 664)
    (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (deg : Whole.Eleven.ElevenWord.DegreeRules p.model w)
    (low : ∃ i, Whole.Eleven.ElevenWord.degree p.model w i ≤ 5)
    (count : (shellCaps 11 (eleven ⟨p.model.val, lim⟩)).card = 1)
    (checked : singleFor ⟨p.model.val, lim⟩ = true)
    (htax : (0 : ℚ) ≤ (fee ⟨p.model.val, lim⟩).1 ∧
      (ZeroRestoredRows.tick (fee ⟨p.model.val, lim⟩).2 : ℚ) / 10000 ≤ (fee ⟨p.model.val, lim⟩).2) : False := by
  let m : Fin 664 := ⟨p.model.val, lim⟩
  have original := ZeroElevenBaseTests.deep_real M P hk two hm hb whole none p lim placed
  have hskip' : (decide ((shellCaps 11 (eleven m)).card ≠ 1) || deep m) = false := by
    apply Bool.eq_false_iff.mpr
    intro hbad
    rcases Bool.or_eq_true_iff.mp hbad with hne | hdp
    · exact (of_decide_eq_true hne) count
    · rw [original] at hdp
      exact Bool.false_ne_true hdp
  have hnot : ¬((decide ((shellCaps 11 (eleven m)).card ≠ 1) || deep m) = true) := by
    rw [hskip']
    exact Bool.false_ne_true
  unfold singleFor singleSlice at checked
  dsimp only at checked
  rw [ite_eq_right hnot] at checked
  have hfull : (ZeroElevenSearch.cachedEntries.drop 0).take (7196 - 0) = ZeroElevenSearch.cachedEntries := by
    simp [List.take_of_length_le, cachedEntries_length]
  rw [hfull] at checked
  change ZeroElevenSearch.scanWith m (ZeroElevenNeutral.available (fee m).1 (fee m).2) _ = true at checked
  obtain ⟨v, vm, s, sm, e⟩ := ZeroElevenNecklaces.physical M P hk two hm hb whole S none p lim placed w H deg low
  have outer := Three.ZeroThreeElevenRoles.physical M P hk two hm hb whole S none p lim placed w H low
  have neutral := ZeroElevenNeutral.physical M P hk two hm hb whole S none p lim placed w H low
  have hit := ZeroElevenSearch.foundWith checked vm sm e outer neutral
  have valid := ZeroElevenBaseTests.physical M P hk two hm hb whole S none p lim placed w H deg low
  have N := ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed
  have sync := ZeroElevenBase.sync M P hk whole p w H
  have interior := ZeroElevenBase.source_low M P hk two hm hb whole p w placed H low
  have lowM : ∃ i ∈ Q M.diagram, (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center i).card ≤ 5 := interior
  have soft := ZeroOneSoft.physical M P hk two hm hb whole S none p lim placed w H low
  have paths := ZeroElevenPaths.physical M P hk hb hm whole N sync none
  have angular := ZeroElevenFan.physical M P hk hb whole N sync none
  have firstPrice := ZeroElevenRestored.physical M P hk hb hm whole S none interior N sync false
  have reindexed := ZeroElevenRestored.orbit_physical M P hk hb hm whole S none interior N sync
  have fields := ZeroOnePhysical.physical M P hk hb hm whole N sync none
  have facts := ZeroElevenBaseTests.factors valid
  have hstar : FullStars.FullStarFast.failsBareFast m (originalWord (ZeroElevenBase.word w)) = false :=
    (FullStars.FullStarFast.failsBareFast_eq _ _).trans facts.2
  have hpriorF : restoredPriorFast (mkRestoredCtx m (eleven m) (core m) (fee m).2) (ZeroElevenBase.word w) = false := by
    cases hp : restoredPriorFast (mkRestoredCtx m (eleven m) (core m) (fee m).2) (ZeroElevenBase.word w)
    · rfl
    · have ha := restoredPriorFast_implies_restoredAt hp
      rw [restoredAt_eq, firstPrice] at ha
      exact absurd ha Bool.false_ne_true
  unfold singlePred at hit
  rw [ZeroElevenFastBase.localDegreesAt_eq, softAt_eq, ZeroElevenFastBase.pathsAt_eq,
    ZeroElevenFan.possibleWith_eq,
    facts.1, hstar, soft, paths, hpriorF, angular, reindexed, fields] at hit
  simp only [Bool.not_true, Bool.false_or, Bool.or_false] at hit
  rcases Bool.or_eq_true_iff.mp hit with hio | hph
  · exact inOrbitFast_sound (hb := hb) (hm := hm) S none lowM N sync htax hio
  · exact physicalFast_sound (hb := hb) (hm := hm) none N sync hph
end

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common
