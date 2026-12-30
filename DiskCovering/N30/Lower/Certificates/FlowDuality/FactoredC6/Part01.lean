module

public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part04
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part02
public meta import DiskCovering.N30.Lower.Certificates.FlowDuality.Part05
public meta import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline

@[expose] public section

/-!
# N30 K4 `factoredC6 = 1` Shard Checks (Part 1: Part04, Part02, Part05)

Independent parallel-build shard verifying `checkShardFc6Opt` via `native_decide`
using:
1. Direct flat donor bound `4*max|p| + 8*max|p1| + 32*max|p2| + 8*|cp| ≤ 10000*den`
   (skips `buildDonorMaps` during `native_decide`).
2. `gbStd ∈ {0, 1, 2}` reduction on `buildEar2Shape.bsBase` (25× fewer shapes).
3. Exact `bndIdxMap.getOpt sp` lookup against `(collectUsedSets p).2.toSorted cmpBSpec`.

Verified by `native_decide`.
-/

namespace DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part01

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec (K4Ear2Orient)
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
  (K4RawBundle K4RawSlice DPState BSpec allIdx decodeK4RawBundle sliceAutoParams
   collectUsedSets cmpBSpec buildIndexMap buildEar2Shape orientTag k4HalfNeg scaleFla)
open DiskCovering.N30.Lower.Certificates.FlowDuality

def bndFloorInt : Int := -10000

def maxNatAbs (a : Array Int) : Nat :=
  a.foldl (init := 0) fun acc x => max acc x.natAbs

def checkFc6SliceOpt (bun : K4RawBundle) (sl : K4RawSlice) : Bool :=
  if sl.factoredC6 != 1 then true
  else if sl.a != 0 || sl.e2 != 0 || sl.maxC2 != 1 || sl.e1 > 3 || bun.den ≤ 0 then false
  else
    let mPen := scaleFla sl.M bun.denF
    let baseLb : Int := bndFloorInt * (S : Int)
    if !(k4HalfNeg < baseLb && k4HalfNeg < baseLb - mPen) then false
    else
      match bun.donors[sl.pid]? with
      | none => false
      | some ds =>
        if !(ds.pArr.size < 2 ^ 65 && ds.p1Arr.size < 2 ^ 65 && ds.p2Arr.size < 2 ^ 65) then false
        else
          let lb : Nat := 4 * maxNatAbs ds.pArr + 8 * maxNatAbs ds.p1Arr +
                          32 * maxNatAbs ds.p2Arr + 8 * ds.cp.natAbs
          if !(Int.ofNat lb ≤ (-bndFloorInt) * bun.den) then false
          else
            let p := sliceAutoParams bun sl
            let bndKeys := (collectUsedSets p).2.toSorted cmpBSpec
            match buildIndexMap bndKeys with
            | none => false
            | some bndIdxMap =>
              let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
              [0, 1, 2].all fun gb1 =>
                [0, 1, 2].all fun gb2 =>
                  let s1 : DPState := ⟨false, 0, gb1, 0, 0⟩
                  let s2 : DPState := ⟨false, 0, gb2, 0, 0⟩
                  [K4Ear2Orient.left2L, K4Ear2Orient.right2R].all fun orient =>
                    (List.range p.gMax).all fun dgT =>
                      let gT := 1 + dgT
                      let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                      (List.range (gMHi + 1)).all fun gM =>
                        let sh := buildEar2Shape p s1 s2 (orientTag orient) gT gM
                        allIdx (gT + gM) fun t =>
                          let b := sh.bsBase.getD t default
                          allIdx 2 fun kd =>
                            if kd == 1 && sl.e1 == 0 then true
                            else allIdx 2 fun bp =>
                              allIdx 2 fun bn =>
                                if sl.e1 == 0 && (kd != 0 || bp != 0 || bn != 0) then true
                                else if sl.e1 == 1 && kd + bp + bn > 1 then true
                                else
                                  let be : Int := if kd == 1 then 1 else 0
                                  let sp : BSpec := ⟨b, kd, be - (bp : Int), be - (bn : Int)⟩
                                  match bndIdxMap.getOpt sp with
                                  | some idx =>
                                    0 ≤ idx && idx.toNat < bndKeys.size &&
                                    bndKeys.getD idx.toNat default == sp
                                  | none => false

def checkShardFc6Opt (bunPayloads : Array Payload) : Bool :=
  allIdx bunPayloads.size fun bi =>
    match bunPayloads[bi]?.bind Payload.decode |>.bind decodeK4RawBundle with
    | none => false
    | some bun =>
      allIdx bun.slices.size fun si =>
        checkFc6SliceOpt bun (bun.slices.getD si default)

theorem p04_fc6_opt_ok : checkShardFc6Opt Part04.bundlePayloads = true := by native_decide
theorem p02_fc6_opt_ok : checkShardFc6Opt Part02.bundlePayloads = true := by native_decide
theorem p05_fc6_opt_ok : checkShardFc6Opt Part05.bundlePayloads = true := by native_decide

end DiskCovering.N30.Lower.Certificates.FlowDuality.FactoredC6.Part01
