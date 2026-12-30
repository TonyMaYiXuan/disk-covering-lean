module

public import DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity.SliceEnv
import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity

open DiskCovering.Exact.Certificate.CompactStream
open DiskCovering.N30.Lower.NativeKernel
open DiskCovering.N30.Lower.NativeKernel.VoronoiK4
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert K4CondB K4CondC K4IntCoreRow
  K4TransEdge K4FactoredC6Cert matGet checkK4PsiBlock)
open scoped DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity

/-! ## Section 4: Slice Checker Parity (`Online.checkK4OnlineSliceDiag` → `Bridges.FlowDualityOnline.checkK4OnlineSliceBool`) -/

theorem array_getD_range_map {n i : Nat} (hi : i < n) :
    ((List.range n).toArray.map Int.ofNat).getD i 0 = Int.ofNat i := by
  simp [Array.getD, hi]

theorem list_filter_map_eq {α β : Type} (f : α → β) (p1 : α → Bool) (p2 : β → Bool)
    (hp : ∀ x, p2 (f x) = p1 x) (xs : List α) :
    (xs.map f).filter p2 = (xs.filter p1).map f := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.filter_cons, hp]; split_ifs <;> simp [ih]

private theorem a1FanOf_eq {env : SliceEnv} {_p : Online.AutoParams} {c : Online.SliceCtx}
    (hca : env.c.a = c.a) (hce1 : env.c.e1 = c.e1) (hce2 : env.c.e2 = c.e2)
    (s : Online.DPState) (gbP gbN : Nat) :
    let rKB := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf env (toKBDPState s) gbP gbN
    let rNK : Array Online.FKey × Array Online.BBase × Array Online.CutPat × Nat × Nat :=
      if c.a == 1 then
        let (fs, bsL, padOpt, bsR) := Online.sooFanLp s gbP gbN
        match padOpt with
        | some bp => (fs, (bsL.push bp) ++ bsR, Online.expandLpPats bsL.size bsR.size c.e1 c.e2, 1 + s.gL + s.gR, 1)
        | none => (fs, bsL, Online.expandNormPats bsL.size c.e1 c.e2 1, s.g, 0)
      else
        let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
        let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
        let (fs, bs) := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
        (fs, bs, Online.expandNormPats bs.size c.e1 c.e2 0, s.g, 0)
    rKB = (rNK.1.map toKBFKey, rNK.2.1.map toKBBBase, rNK.2.2.1.map toKBCutPat, rNK.2.2.2.1, rNK.2.2.2.2) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf
  rw [hca, hce1, hce2]
  simp only [show (toKBDPState s).g = s.g from rfl]
  by_cases ha : (c.a == 1) = true
  · simp only [ha, ↓reduceIte]
    rw [sooFanLp_eq]; dsimp only
    rcases hfan : Online.sooFanLp s gbP gbN with ⟨fs, bsL, padOpt, bsR⟩
    cases padOpt <;> simp only [Option.map_none, Option.map_some, ← Array.map_push, ← Array.map_append,
      Array.size_map, expandNormPats_eq, expandLpPats_eq]; rfl
  · have haf := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.false_eq_true, ↓reduceIte, dpState_svStd_eq, dpState_gbStd_eq, oSharedStd_eq,

      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss = Online.tSO_ss from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L = Online.tSO_L from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R = Online.tSO_R from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in = Online.tSO_in from rfl]
    by_cases hg : (s.g == 0) = true
    · simp only [hg, ↓reduceIte, soKeyStd_eq]
      rw [sooFanStd_eq s.svStd s gbP gbN _ _ (Online.soKeyStd Online.tSO_in s.g) _ (fun _ => rfl)]
      simp only [Array.size_map, expandNormPats_eq]
    · have hgf := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte, soKeyStd_eq]
      rw [sooFanStd_eq s.svStd s gbP gbN _ _ (Online.soKeyStd Online.tSO_in s.g) _ (fun _ => rfl)]
      simp only [Array.size_map, expandNormPats_eq]

theorem a3EarShapeOf_eq {env : SliceEnv} {p : Online.AutoParams} {c : Online.SliceCtx}
    (hp : env.p = toKBAutoParams p) (hca : env.c.a = c.a) (hce1 : env.c.e1 = c.e1) (hce2 : env.c.e2 = c.e2)
    (s1 s2 tip : Online.DPState) :
    let rKB := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf env (toKBDPState s1) (toKBDPState s2) (toKBDPState tip)
    rKB =
      if c.a == 1 then
        let ekSS := Online.ssKeyLp s1 s2
        let oL := Online.oSharedLp s1.gbR tip.gbL
        let oR := Online.oSharedLp tip.gbR s2.gbL
        let ekL := Online.ssKeyLp s1 tip
        let ekR := Online.ssKeyLp tip s2
        let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨tip.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
        let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp tip false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨tip.sv, some (Online.soKeyLp s1 true oL), 1⟩
        let fR := Online.canonFKey Online.tSSO ⟨tip.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp tip true oR), 1⟩
        let (fFan, bsL, padOpt, bsR) := Online.sooFanLp tip s1.gbR s2.gbL
        match padOpt with
        | some bp => (toKBVKey tip.sv, toKBEKey ekSS, (#[fSSS, fL, fR] ++ fFan).map toKBFKey,
            ((bsL.push bp) ++ bsR).map toKBBBase, (Online.expandLpPats bsL.size bsR.size c.e1 c.e2).map toKBCutPat,
            1 + tip.gL + tip.gR, 1, tip.gbL, tip.gbR)
        | none => (toKBVKey tip.sv, toKBEKey ekSS, (#[fSSS, fL, fR] ++ fFan).map toKBFKey,
            bsL.map toKBBBase, (Online.expandNormPats bsL.size c.e1 c.e2 1).map toKBCutPat,
            tip.g, 0, tip.gbL, tip.gbR)
      else
        let sh := Online.buildEar1StdShape p s1 s2 tip.g
        (toKBVKey sh.svT, toKBEKey sh.ekSS, sh.fsBase.map toKBFKey, sh.bsBase.map toKBBBase,
          (Online.expandNormPats sh.bsBase.size c.e1 c.e2 0).map toKBCutPat, tip.g, 0, sh.gbT, sh.gbT) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarShapeOf
  rw [hp, hca, hce1, hce2]
  split_ifs
  · simp only [dpState_sv_eq, dpState_gbL_eq, dpState_gbR_eq, oSharedLp_eq, ssKeyLp_eq, soKeyLp_eq, sooFanLp_eq]
    have h1 := canonFKey_eq Online.tSSS ⟨s1.sv, some (Online.ssKeyLp tip s2), 1⟩ ⟨tip.sv, some (Online.ssKeyLp s1 s2), -1⟩ ⟨s2.sv, some (Online.ssKeyLp s1 tip), 1⟩
    have h2 := canonFKey_eq Online.tSSO ⟨s1.sv, some (Online.soKeyLp tip false (Online.oSharedLp s1.gbR tip.gbL)), -1⟩ ⟨Online.oSharedLp s1.gbR tip.gbL, some (Online.ssKeyLp s1 tip), -1⟩ ⟨tip.sv, some (Online.soKeyLp s1 true (Online.oSharedLp s1.gbR tip.gbL)), 1⟩
    have h3 := canonFKey_eq Online.tSSO ⟨tip.sv, some (Online.soKeyLp s2 false (Online.oSharedLp tip.gbR s2.gbL)), -1⟩ ⟨Online.oSharedLp tip.gbR s2.gbL, some (Online.ssKeyLp tip s2), -1⟩ ⟨s2.sv, some (Online.soKeyLp tip true (Online.oSharedLp tip.gbR s2.gbL)), 1⟩
    dsimp only [toKBFCorner] at h1 h2 h3
    simp only [Option.map_some] at h1 h2 h3
    rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS = Online.tSSS from rfl, show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO = Online.tSSO from rfl, h1, h2, h3]
    rcases hfan : Online.sooFanLp tip s1.gbR s2.gbL with ⟨fFan, bsL, padOpt, bsR⟩
    cases padOpt <;> simp only [Option.map_none, Option.map_some, Array.map_append, Array.map_push,
      List.map_toArray, List.map_cons, List.map_nil, Array.size_map, expandNormPats_eq, expandLpPats_eq] <;> rfl
  · rw [buildEar1StdShape_eq]; dsimp only [toKBEar1Shape]
    simp only [Array.size_map, expandNormPats_eq]; rfl

private theorem a1_relax_step_eq
    {nL : Nat} {halfNeg negInf : Int} {pi0 arr arrOut : Array Int}
    {src dst : Nat} {w : Int}
    (hsrc : src < nL) (hdst : dst = nL + (dst - nL)) (hidx1 : dst - nL < nL)
    (hnf : negInf = halfNeg * 2)
    (hnv : halfNeg < pi0.getD src 0 + w)
    (harr' : arrOut = (if arr.getD (dst - nL) negInf ≤ halfNeg || arr.getD (dst - nL) negInf < pi0.getD src 0 + w
      then arr.set! (dst - nL) (pi0.getD src 0 + w) else arr)) :
    (let idx0 := src; let idx1 := dst - nL
     if idx0 < nL && dst == nL + idx1 && idx1 < nL then
       let nv := pi0.getD idx0 0 + w
       if halfNeg < nv then
         let cur := arr.getD idx1 (halfNeg * 2)
         some (if cur ≤ halfNeg || cur < nv then arr.set! idx1 nv else arr)
       else none
     else none) = some arrOut := by
  dsimp only
  rw [ite_eq_left (by rw [hdst]; simp only [hsrc, hidx1, decide_true, beq_self_eq_true, Bool.and_self, Nat.add_sub_cancel_left]), ite_eq_left hnv, ← hnf, harr']

private theorem a1_pb_loop_eq
    {env : SliceEnv} {nPB nQ nL : Nat} {halfNeg negInf : Int} {pi0 pi1 pi1Out : Array Int}
    {q1 q2 : Nat} {w : Int} {mkE : Bool → DiskCovering.N30.Lower.Energy.FlowDuality.K4TransEdge}
    (hnPB : nPB = if env.c.useN3 then 2 else 1) (hnL : env.nL = nL)
    (_hhn : env.c.halfNeg = halfNeg) (hni : negInf = halfNeg * 2) (_hpi0 : env.pi0 = pi0)
    (hq1 : q1 < nQ) (hq2 : q2 < nQ) (hL : nL = nPB * nQ)
    (hsrc : ∀ pb, (mkE pb).src = (if env.c.useN3 && pb then 1 else 0) * nQ + q1)
    (hdst : ∀ pb, (mkE pb).dst = nL + ((if env.c.useN3 && pb then 1 else 0) * nQ + q2))
    (hfor : forIn (m := Except String) [0:nPB] pi1 (fun pb arr => do
      let nv := pi0.getD (pb * nQ + q1) 0 + w
      if nv ≤ halfNeg then throw "a1_underflow"
      let idx1 := pb * nQ + q2
      let cur := arr.getD idx1 negInf
      pure (ForInStep.yield (if cur ≤ halfNeg || cur < nv then arr.set! idx1 nv else arr))) = .ok pi1Out) :
    env.pbList.foldlM (init := pi1) (fun arr pb =>
      let e := mkE pb
      let idx0 := e.src; let idx1 := e.dst - nL
      if idx0 < nL && e.dst == nL + idx1 && idx1 < nL then
        let nv := pi0.getD idx0 0 + w
        if halfNeg < nv then
          let cur := arr.getD idx1 (halfNeg * 2)
          some (if cur ≤ halfNeg || cur < nv then arr.set! idx1 nv else arr)
        else none
      else none) = some pi1Out := by
  unfold SliceEnv.pbList
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hfor
  cases hu : env.c.useN3 with
  | false =>
    simp only [hu, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add] at hnPB hfor hsrc hdst ⊢
    subst hnPB; subst hL; simp only [Nat.one_mul] at hfor hsrc hdst ⊢
    rw [show ([0:1] : Std.Legacy.Range).size = 1 by decide,
      show List.range' 0 1 1 = [0] by decide] at hfor
    simp only [List.forIn_cons, List.forIn_nil,
      Bind.bind, Except.bind, Pure.pure, Except.pure, List.foldlM_cons, List.foldlM_nil,
      throw, throwThe, MonadExceptOf.throw, Nat.zero_mul, Nat.zero_add] at hfor ⊢
    have hopt_id : ∀ {α : Type} (x : Option α), x.bind (fun init => some init) = x := fun x => by cases x <;> rfl
    rw [hopt_id]
    by_cases hle : pi0.getD q1 0 + w ≤ halfNeg
    · simp only [hle, ↓reduceIte] at hfor; cases hfor
    · simp only [hle, ↓reduceIte, Except.ok.injEq] at hfor
      have hgt : halfNeg < pi0.getD q1 0 + w := by omega
      exact a1_relax_step_eq (arr := pi1) (arrOut := pi1Out) (src := (mkE false).src) (dst := (mkE false).dst)
        (by rw [hsrc false]; exact hq1) (by rw [hdst false]; exact congrArg (nQ + ·) (Nat.add_sub_cancel_left nQ q2).symm) (by rw [hdst false]; simp only [Nat.add_sub_cancel_left]; exact hq2) hni
        (by rw [hsrc false]; exact hgt)
        (by simpa only [hsrc false, hdst false, Nat.add_sub_cancel_left] using hfor.symm)
  | true =>
    simp only [hu, Bool.true_and, ↓reduceIte] at hnPB hfor hsrc hdst ⊢
    subst hnPB; subst hL
    rw [show ([0:2] : Std.Legacy.Range).size = 2 by decide,
      show List.range' 0 2 1 = [0, 1] by decide] at hfor
    simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw,
      Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hfor
    simp only [List.foldlM_cons, List.foldlM_nil]
    by_cases hle0 : pi0.getD q1 0 + w ≤ halfNeg
    · simp only [hle0, ↓reduceIte] at hfor; cases hfor
    · simp only [hle0, ↓reduceIte] at hfor
      set arr1 := if pi1.getD q2 negInf ≤ halfNeg || pi1.getD q2 negInf < pi0.getD q1 0 + w
        then pi1.set! q2 (pi0.getD q1 0 + w) else pi1
      by_cases hle1 : pi0.getD (nQ + q1) 0 + w ≤ halfNeg
      · simp only [hle1, ↓reduceIte] at hfor; cases hfor
      · simp only [hle1, ↓reduceIte, Except.ok.injEq] at hfor
        have hstep0 := a1_relax_step_eq (nL := 2 * nQ) (pi0 := pi0) (arr := pi1) (arrOut := arr1)
          (src := (mkE false).src) (dst := (mkE false).dst) (w := w)
          (by rw [hsrc false]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; omega)
          (by rw [hdst false]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; omega)
          (by rw [hdst false]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; omega)
          hni
          (by rw [hsrc false]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; omega)
          (by rw [hsrc false, hdst false]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel_left]; rfl)
        rw [hstep0]; dsimp only [Option.bind_eq_bind, Option.bind_some]
        rw [show ∀ (o : Option (Array Int)), (o.bind fun init => pure init) = o from fun o => by cases o <;> rfl]
        exact a1_relax_step_eq (nL := 2 * nQ) (pi0 := pi0) (arr := arr1) (arrOut := pi1Out)
          (src := (mkE true).src) (dst := (mkE true).dst) (w := w)
          (by rw [hsrc true]; simp only [↓reduceIte, Nat.one_mul]; omega)
          (by rw [hdst true]; simp only [↓reduceIte, Nat.one_mul]; omega)
          (by rw [hdst true]; simp only [↓reduceIte, Nat.one_mul]; omega)
          hni
          (by rw [hsrc true]; simp only [↓reduceIte, Nat.one_mul]; omega)
          (by rw [hsrc true, hdst true]; simp only [↓reduceIte, Nat.one_mul, Nat.add_sub_cancel_left]; exact hfor.symm)

private theorem foldlM_flatMap {α β σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (l : List α) (g : α → List β) (f : σ → β → m σ) (init : σ) :
    (l.flatMap g).foldlM f init = l.foldlM (fun s a => (g a).foldlM f s) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih => simp only [List.flatMap_cons, List.foldlM_append, List.foldlM_cons, ih]

private theorem fc6EdgeW_parity (env : SliceEnv) (c : Online.SliceCtx) (bsBase : Array Online.BBase)
    (nkCMap : Online.FastMap Online.BSpec)
    (hBnd : ∀ sp v, nkCMap.getOpt sp = some v → ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    (hBndNone : ∀ sp, nkCMap.getOpt sp = none → env.bndSlotOpt (toKBBSpec sp) = none)
    (hce1 : env.c.e1 = c.e1) (hce2 : env.c.e2 = c.e2) (hcM : env.c.M = c.M)
    (hcMe2 : env.c.Me2 = c.Me2) (hcNI : env.c.negInf = c.negInf) :
    let singleMode := c.e1 + c.e2 == 1
    let nkEdgeW := bsBase.map fun b =>
      Array.ofFn fun kdF : Fin 3 =>
        let kd := kdF.val
        let skipKd := (kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)
        let be : Int := if 0 < kd then 1 else 0
        let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
        Array.ofFn fun bpF : Fin 2 =>
          let bp := bpF.val
          Array.ofFn fun bnF : Fin 2 =>
            let bn := bnF.val
            if skipKd || (singleMode && be == 1 && bp == 1) ||
               (singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
               (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then c.negInf
            else match nkCMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
                 | some cv => cv - mPen
                 | none => c.negInf
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env (bsBase.map toKBBBase) = nkEdgeW := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW
  rw [Array.map_map]; apply Array.ext; · simp
  intro i hi _
  have hi' : i < bsBase.size := by simpa using hi
  simp only [Array.getElem_map, Function.comp_apply, hce1, hce2, hcM, hcMe2, hcNI]
  apply Array.ext; · simp
  intro kd hkd _; simp only [Array.getElem_ofFn]
  apply Array.ext; · simp
  intro bp hbp _; simp only [Array.getElem_ofFn]
  apply Array.ext; · simp
  intro bn hbn _; simp only [Array.getElem_ofFn]
  have haux : ∀ (ci cj mPen : Int),
      (match env.bndSlotOpt (toKBBSpec ⟨bsBase[i]'hi', kd, ci, cj⟩) with
        | some (_, cv) => cv - mPen
        | none => c.negInf) =
      (match nkCMap.getOpt ⟨bsBase[i]'hi', kd, ci, cj⟩ with
        | some cv => cv - mPen
        | none => c.negInf) := fun ci cj mPen => by
    cases hg : nkCMap.getOpt ⟨bsBase[i]'hi', kd, ci, cj⟩ with
    | none => rw [hBndNone _ hg]
    | some cv => obtain ⟨idx, hs⟩ := hBnd _ cv hg; rw [hs]
  split_ifs <;> first | rfl | (simp only [Int.ofNat_eq_natCast]; exact haux _ _ _)

theorem fc6EdgeWNoUnderflow_parity (g : Nat) (halfNeg : Int)
    (ew : Array (Array (Array (Array Int)))) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow g halfNeg ew = Online.fc6EdgeWNoUnderflow g halfNeg ew := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow Online.fc6EdgeWNoUnderflow
  simp only [allIdx_eq]; rfl

theorem buildEar2Shape_bsBase_size (p : Online.AutoParams) (s1 s2 : Online.DPState)
    (kindTag gT gM : Nat) :
    (Online.buildEar2Shape p s1 s2 kindTag gT gM).bsBase.size = gT + gM := by
  have hfan : ∀ sv (sig : Online.DPState) gbP gbN ekL ekR inFn,
      (Online.sooFanStd sv sig gbP gbN ekL ekR inFn).2.size = sig.g := by
    intro sv sig gbP gbN ekL ekR inFn
    unfold Online.sooFanStd
    by_cases hg : (sig.g == 0) = true
    · simp [beq_iff_eq.mp hg]
    · simp [hg]
  unfold Online.buildEar2Shape
  dsimp only
  by_cases hk : (kindTag == Online.t2L) = true
  · simp only [hk, ↓reduceIte, Array.size_append, hfan]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, Array.size_append, hfan]; omega

structure Fc6EdgeWShape (g : Nat) (ew : Array (Array (Array (Array Int)))) : Prop where
  sz0 : ew.size = g
  sz1 : ∀ t (ht : t < g), (ew[t]'(sz0 ▸ ht)).size = 3
  sz2 : ∀ t (ht : t < g) kd (hkd : kd < 3), ((ew[t]'(sz0 ▸ ht))[kd]'(sz1 t ht ▸ hkd)).size = 2
  sz3 : ∀ t (ht : t < g) kd (hkd : kd < 3) bp (hbp : bp < 2),
    (((ew[t]'(sz0 ▸ ht))[kd]'(sz1 t ht ▸ hkd))[bp]'(sz2 t ht kd hkd ▸ hbp)).size = 2

def fc6SigOf (g : Nat) (ew : Array (Array (Array (Array Int)))) : Array Int :=
  (List.range g).foldl (init := #[Int.ofNat g]) fun acc t =>
    (List.range 3).foldl (init := acc) fun acc2 kd =>
      let tbl := ew.getD t #[]
      let m := tbl.getD kd #[]
      let r0 := m.getD 0 #[]
      let r1 := m.getD 1 #[]
      (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)

private theorem fc6SigOf_push_step (g : Nat) (ew : Array (Array (Array (Array Int)))) :
    (fc6SigOf g ew).size = 1 + 12 * g ∧
    (fc6SigOf g ew).getD 0 0 = Int.ofNat g ∧
    ∀ t < g, ∀ kd < 3, ∀ bp < 2, ∀ bn < 2,
      (fc6SigOf g ew).getD (1 + 12 * t + 4 * kd + 2 * bp + bn) 0 =
        (((ew.getD t #[]).getD kd #[]).getD bp #[]).getD bn 0 := by
  have hgetLt : ∀ (a : Array Int) (x : Int) (idx : Nat), idx < a.size →
      (a.push x).getD idx 0 = a.getD idx 0 := fun a x idx hidx => by
    simp [Array.getD, hidx, show idx < a.size + 1 by omega, Array.getElem_push]
  have hgetEq : ∀ (a : Array Int) (x : Int), (a.push x).getD a.size 0 = x := fun a x => by
    simp [Array.getD]
  have hpush4 : ∀ (a : Array Int) (x0 x1 x2 x3 : Int),
      ((((a.push x0).push x1).push x2).push x3).size = a.size + 4 ∧
      (∀ idx < a.size, ((((a.push x0).push x1).push x2).push x3).getD idx 0 = a.getD idx 0) ∧
      ((((a.push x0).push x1).push x2).push x3).getD a.size 0 = x0 ∧
      ((((a.push x0).push x1).push x2).push x3).getD (a.size + 1) 0 = x1 ∧
      ((((a.push x0).push x1).push x2).push x3).getD (a.size + 2) 0 = x2 ∧
      ((((a.push x0).push x1).push x2).push x3).getD (a.size + 3) 0 = x3 := by
    intro a x0 x1 x2 x3
    refine ⟨by simp, fun idx hidx => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgetLt _ x3 idx (by simp; omega), hgetLt _ x2 idx (by simp; omega),
        hgetLt _ x1 idx (by simp; omega), hgetLt _ x0 idx hidx]
    · rw [hgetLt _ x3 a.size (by simp only [Array.size_push]; omega),
        hgetLt _ x2 a.size (by simp only [Array.size_push]; omega),
        hgetLt _ x1 a.size (by simp only [Array.size_push]; omega)]
      exact hgetEq a x0
    · rw [hgetLt _ x3 (a.size + 1) (by simp only [Array.size_push]; omega),
        hgetLt _ x2 (a.size + 1) (by simp only [Array.size_push]; omega)]
      have h1 : (a.push x0).size = a.size + 1 := Array.size_push x0
      rw [← h1]; exact hgetEq (a.push x0) x1
    · rw [hgetLt _ x3 (a.size + 2) (by simp only [Array.size_push]; omega)]
      have h2 : ((a.push x0).push x1).size = a.size + 2 := by simp only [Array.size_push]
      rw [← h2]; exact hgetEq ((a.push x0).push x1) x2
    · have h3 : (((a.push x0).push x1).push x2).size = a.size + 3 := by simp only [Array.size_push]
      rw [← h3]; exact hgetEq (((a.push x0).push x1).push x2) x3
  have hstep3 : ∀ (acc : Array Int) (t : Nat),
      let r := (List.range 3).foldl (init := acc) fun acc2 kd =>
        let tbl := ew.getD t #[]
        let m := tbl.getD kd #[]
        let r0 := m.getD 0 #[]
        let r1 := m.getD 1 #[]
        (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)
      r.size = acc.size + 12 ∧
      (∀ idx < acc.size, r.getD idx 0 = acc.getD idx 0) ∧
      (∀ kd < 3, ∀ bp < 2, ∀ bn < 2,
        r.getD (acc.size + 4 * kd + 2 * bp + bn) 0 =
          (((ew.getD t #[]).getD kd #[]).getD bp #[]).getD bn 0) := by
    intro acc t
    have hr3 : List.range 3 = [0, 1, 2] := by decide
    simp only [hr3, List.foldl_cons, List.foldl_nil]
    set a0 := ((((acc.push ((((ew.getD t #[]).getD 0 #[]).getD 0 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 0 #[]).getD 0 #[]).getD 1 0)).push
        ((((ew.getD t #[]).getD 0 #[]).getD 1 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 0 #[]).getD 1 #[]).getD 1 0))
    set a1 := ((((a0.push ((((ew.getD t #[]).getD 1 #[]).getD 0 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 1 #[]).getD 0 #[]).getD 1 0)).push
        ((((ew.getD t #[]).getD 1 #[]).getD 1 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 1 #[]).getD 1 #[]).getD 1 0))
    set a2 := ((((a1.push ((((ew.getD t #[]).getD 2 #[]).getD 0 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 2 #[]).getD 0 #[]).getD 1 0)).push
        ((((ew.getD t #[]).getD 2 #[]).getD 1 #[]).getD 0 0)).push
        ((((ew.getD t #[]).getD 2 #[]).getD 1 #[]).getD 1 0))
    have h0 := hpush4 acc ((((ew.getD t #[]).getD 0 #[]).getD 0 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 0 #[]).getD 0 #[]).getD 1 0)
      ((((ew.getD t #[]).getD 0 #[]).getD 1 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 0 #[]).getD 1 #[]).getD 1 0)
    have h1 := hpush4 a0 ((((ew.getD t #[]).getD 1 #[]).getD 0 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 1 #[]).getD 0 #[]).getD 1 0)
      ((((ew.getD t #[]).getD 1 #[]).getD 1 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 1 #[]).getD 1 #[]).getD 1 0)
    have h2 := hpush4 a1 ((((ew.getD t #[]).getD 2 #[]).getD 0 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 2 #[]).getD 0 #[]).getD 1 0)
      ((((ew.getD t #[]).getD 2 #[]).getD 1 #[]).getD 0 0)
      ((((ew.getD t #[]).getD 2 #[]).getD 1 #[]).getD 1 0)
    have hs0 : a0.size = acc.size + 4 := h0.1
    have hs1 : a1.size = acc.size + 8 := by rw [h1.1, hs0]
    have hs2 : a2.size = acc.size + 12 := by rw [h2.1, hs1]
    refine ⟨hs2, fun idx hidx => ?_, fun kd hkd bp hbp bn hbn => ?_⟩
    · rw [h2.2.1 idx (by omega), h1.2.1 idx (by omega), h0.2.1 idx hidx]
    · interval_cases kd <;> interval_cases bp <;> interval_cases bn
      · rw [h2.2.1 _ (by omega), h1.2.1 _ (by omega)]; exact h0.2.2.1
      · rw [h2.2.1 _ (by omega), h1.2.1 _ (by omega)]; exact h0.2.2.2.1
      · rw [h2.2.1 _ (by omega), h1.2.1 _ (by omega)]; exact h0.2.2.2.2.1
      · rw [h2.2.1 _ (by omega), h1.2.1 _ (by omega)]; exact h0.2.2.2.2.2
      · rw [h2.2.1 _ (by omega), show acc.size + 4 * 1 + 2 * 0 + 0 = a0.size by omega]; exact h1.2.2.1
      · rw [h2.2.1 _ (by omega), show acc.size + 4 * 1 + 2 * 0 + 1 = a0.size + 1 by omega]; exact h1.2.2.2.1
      · rw [h2.2.1 _ (by omega), show acc.size + 4 * 1 + 2 * 1 + 0 = a0.size + 2 by omega]; exact h1.2.2.2.2.1
      · rw [h2.2.1 _ (by omega), show acc.size + 4 * 1 + 2 * 1 + 1 = a0.size + 3 by omega]; exact h1.2.2.2.2.2
      · rw [show acc.size + 4 * 2 + 2 * 0 + 0 = a1.size by omega]; exact h2.2.2.1
      · rw [show acc.size + 4 * 2 + 2 * 0 + 1 = a1.size + 1 by omega]; exact h2.2.2.2.1
      · rw [show acc.size + 4 * 2 + 2 * 1 + 0 = a1.size + 2 by omega]; exact h2.2.2.2.2.1
      · rw [show acc.size + 4 * 2 + 2 * 1 + 1 = a1.size + 3 by omega]; exact h2.2.2.2.2.2
  have hgo : ∀ n : Nat,
      let r := (List.range n).foldl (init := #[Int.ofNat g]) fun acc t =>
        (List.range 3).foldl (init := acc) fun acc2 kd =>
          let tbl := ew.getD t #[]
          let m := tbl.getD kd #[]
          let r0 := m.getD 0 #[]
          let r1 := m.getD 1 #[]
          (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)
      r.size = 1 + 12 * n ∧
      r.getD 0 0 = Int.ofNat g ∧
      ∀ t < n, ∀ kd < 3, ∀ bp < 2, ∀ bn < 2,
        r.getD (1 + 12 * t + 4 * kd + 2 * bp + bn) 0 =
          (((ew.getD t #[]).getD kd #[]).getD bp #[]).getD bn 0 := by
    intro n; induction n with
    | zero => exact ⟨rfl, rfl, fun _ h => by cases h⟩
    | succ m ih =>
      obtain ⟨hszM, h0M, hgetM⟩ := ih
      dsimp only
      rw [List.range_succ (n := m), List.foldl_append, List.foldl_cons, List.foldl_nil]
      set accM := (List.range m).foldl (init := #[Int.ofNat g]) fun acc t =>
        (List.range 3).foldl (init := acc) fun acc2 kd =>
          let tbl := ew.getD t #[]
          let m' := tbl.getD kd #[]
          let r0 := m'.getD 0 #[]
          let r1 := m'.getD 1 #[]
          (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)
      have hszM' : accM.size = 1 + 12 * m := hszM
      obtain ⟨hs', hpre', hcur'⟩ := hstep3 accM m
      dsimp only at hs' hpre' hcur'
      refine ⟨by omega, ?_, fun t ht kd hkd bp hbp bn hbn => ?_⟩
      · rw [hpre' 0 (by omega)]; exact h0M
      · by_cases htm : t = m
        · subst htm
          have hidx : 1 + 12 * t + 4 * kd + 2 * bp + bn = accM.size + 4 * kd + 2 * bp + bn := by omega
          rw [hidx]; exact hcur' kd hkd bp hbp bn hbn
        · rw [hpre' _ (by omega)]
          exact hgetM t (by omega) kd hkd bp hbp bn hbn
  exact hgo g

theorem fc6SigOf_inj {g1 g2 : Nat} {ew1 ew2 : Array (Array (Array (Array Int)))}
    (h1 : Fc6EdgeWShape g1 ew1) (h2 : Fc6EdgeWShape g2 ew2)
    (heq : fc6SigOf g1 ew1 = fc6SigOf g2 ew2) :
    g1 = g2 ∧ ew1 = ew2 := by
  have hp1 := fc6SigOf_push_step g1 ew1
  have hp2 := fc6SigOf_push_step g2 ew2
  have hg : g1 = g2 := by
    have h0 := congrArg (fun a => a.getD 0 0) heq
    rw [hp1.2.1, hp2.2.1] at h0
    exact Int.ofNat.inj h0
  subst hg
  refine ⟨rfl, ?_⟩
  apply Array.ext
  · rw [h1.sz0, h2.sz0]
  · intro t ht1 ht2
    have htg : t < g1 := h1.sz0 ▸ ht1
    apply Array.ext
    · rw [h1.sz1 t htg, h2.sz1 t htg]
    · intro kd hkd1 hkd2
      have hkd3 : kd < 3 := h1.sz1 t htg ▸ hkd1
      apply Array.ext
      · rw [h1.sz2 t htg kd hkd3, h2.sz2 t htg kd hkd3]
      · intro bp hbp1 hbp2
        have hbp2' : bp < 2 := h1.sz2 t htg kd hkd3 ▸ hbp1
        apply Array.ext
        · rw [h1.sz3 t htg kd hkd3 bp hbp2', h2.sz3 t htg kd hkd3 bp hbp2']
        · intro bn hbn1 hbn2
          have hbn2' : bn < 2 := h1.sz3 t htg kd hkd3 bp hbp2' ▸ hbn1
          have hval := congrArg (fun a => a.getD (1 + 12 * t + 4 * kd + 2 * bp + bn) 0) heq
          rw [hp1.2.2 t htg kd hkd3 bp hbp2' bn hbn2',
              hp2.2.2 t htg kd hkd3 bp hbp2' bn hbn2'] at hval
          simpa [Array.getD, ht1, ht2, hkd1, hkd2, hbp1, hbp2, hbn1, hbn2] using hval

def nkFc6KdStep (c : Online.SliceCtx) (cMap : Online.FastMap Online.BSpec)
    (b : Online.BBase) (kd : Nat) (st : Array (Array (Array Int)) × Array Int) :
    Id (ForInStep (Array (Array (Array Int)) × Array Int)) := do
  let (tbl, sigEW) := st
  let singleMode := c.e1 + c.e2 == 1
  let mut m00 := c.negInf; let mut m01 := c.negInf; let mut m10 := c.negInf; let mut m11 := c.negInf
  if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
    let be : Int := if kd > 0 then 1 else 0
    let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
    for bp in #[0, 1] do
      if singleMode && be == 1 && bp == 1 then continue
      for bn in #[0, 1] do
        if singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then continue
        if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then continue
        match cMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
        | some cv =>
          let wv := cv - mPen
          if bp == 0 && bn == 0 then m00 := wv
          else if bp == 0 then m01 := wv
          else if bn == 0 then m10 := wv
          else m11 := wv
        | none => pure ()
  pure (.yield (tbl.push #[#[m00, m01], #[m10, m11]], (((sigEW.push m00).push m01).push m10).push m11))

theorem nkFc6BuildEW_eq {env : SliceEnv} {c : Online.SliceCtx} {cMap : Online.FastMap Online.BSpec}
    (he1 : env.c.e1 = c.e1) (he2 : env.c.e2 = c.e2) (hM : env.c.M = c.M)
    (hMe2 : env.c.Me2 = c.Me2) (hneg : env.c.negInf = c.negInf)
    (hBndEq : ∀ sp, (env.bndSlotOpt (toKBBSpec sp)).map Prod.snd = cMap.getOpt sp)
    (bsBase : Array Online.BBase) :
    let res := Id.run (forIn (m := Id) bsBase (Array.emptyWithCapacity bsBase.size, #[Int.ofNat bsBase.size]) fun b (ew, sigEW) => do
      let (tbl, sigEW') ← forIn (m := Id) (#[0, 1, 2] : Array Nat) (Array.emptyWithCapacity 3, sigEW) (nkFc6KdStep c cMap b)
      pure (.yield (ew.push tbl, sigEW')))
    res.1 = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env (bsBase.map toKBBBase) ∧
    res.2 = fc6SigOf bsBase.size res.1 ∧
    Fc6EdgeWShape bsBase.size res.1 := by
  have hkdStep : ∀ (b : Online.BBase) (kd : Nat) (tbl0 : Array (Array (Array Int))) (sig : Array Int),
      let cell (bp bn : Nat) : Int :=
        let skipKd := (kd == 1 && env.c.e1 == 0) || (kd == 2 && env.c.e2 == 0)
        let be : Int := if 0 < kd then 1 else 0
        let mPen := if kd == 1 then env.c.M else if kd == 2 then env.c.Me2 else 0
        if skipKd ||
           ((env.c.e1 + env.c.e2 == 1) && be == 1 && bp == 1) ||
           ((env.c.e1 + env.c.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
           (env.c.e1 + env.c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
          env.c.negInf
        else
          match env.bndSlotOpt ⟨toKBBBase b, kd, be - (bp : Int), be - (bn : Int)⟩ with
          | some (_, cv) => cv - mPen
          | none => env.c.negInf
      nkFc6KdStep c cMap b kd (tbl0, sig) = ForInStep.yield
        (tbl0.push #[#[cell 0 0, cell 0 1], #[cell 1 0, cell 1 1]],
         (((sig.push (cell 0 0)).push (cell 0 1)).push (cell 1 0)).push (cell 1 1)) := by
    intro b kd tbl0 sig
    have hget : ∀ bp bn : Nat,
        (match env.bndSlotOpt ⟨toKBBBase b, kd, (if 0 < kd then 1 else 0) - (bp : Int), (if 0 < kd then 1 else 0) - (bn : Int)⟩ with
         | some (_, cv) => cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
         | none => c.negInf) =
        (match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
         | some cv => cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
         | none => c.negInf) := by
      intro bp bn
      have h1 := hBndEq ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩
      simp only [toKBBSpec, Int.ofNat_eq_natCast] at h1 ⊢
      change (env.bndSlotOpt ⟨toKBBBase b, kd, (if 0 < kd then 1 else 0) - (bp : Int), (if 0 < kd then 1 else 0) - (bn : Int)⟩).map Prod.snd = _ at h1
      cases hb1 : env.bndSlotOpt ⟨toKBBBase b, kd, (if 0 < kd then 1 else 0) - (bp : Int), (if 0 < kd then 1 else 0) - (bn : Int)⟩ with
      | none => rw [hb1] at h1; rw [← h1]; rfl
      | some iv => rw [hb1] at h1; rw [← h1]; rfl
    unfold nkFc6KdStep
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [he1, he2, hM, hMe2, hneg]
    by_cases hskip : ((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) = true
    · simp only [hskip, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
    · have hskipF : ((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) = false := Bool.eq_false_iff.mpr hskip
      simp only [hskipF, Bool.not_false, Bool.false_or, ↓reduceIte,
        ← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
      dsimp only [Bind.bind, Pure.pure, Id.run]
      have hvEq : ∀ bp bn : Nat,
          (if ((c.e1 + c.e2 == 1) && (if 0 < kd then (1 : Int) else 0) == 1 && bp == 1) ||
              ((c.e1 + c.e2 == 1) && (((if 0 < kd then (1 : Int) else 0) == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
              (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
            c.negInf
          else
            match env.bndSlotOpt ⟨toKBBBase b, kd, (if 0 < kd then 1 else 0) - (bp : Int), (if 0 < kd then 1 else 0) - (bn : Int)⟩ with
            | some (_, cv) => cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
            | none => c.negInf) =
          (if ((c.e1 + c.e2 == 1) && (if kd > 0 then (1 : Int) else 0) == 1 && bp == 1) ||
              ((c.e1 + c.e2 == 1) && (((if kd > 0 then (1 : Int) else 0) == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
              (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
            c.negInf
          else
            match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
            | some cv => cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
            | none => c.negInf) := fun bp bn => by rw [hget bp bn]
      rw [hvEq 0 0, hvEq 0 1, hvEq 1 0, hvEq 1 1]
      by_cases he0 : c.e1 + c.e2 = 0
      · have h0t : (c.e1 + c.e2 == 0) = true := beq_iff_eq.mpr he0
        have h1f : (c.e1 + c.e2 == 1) = false := beq_false_of_ne (by omega)
        by_cases hkd0 : kd = 0
        · subst hkd0
          simp only [h0t, h1f, show (0 > 0) = False from by decide, show (0 != 0) = false from rfl,
            show (1 != 0) = true from rfl, show (0 == 0) = true from rfl, show (0 == 1) = false from rfl,
            show (1 == 1) = true from rfl,
            Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, ↓reduceIte]
          cases cMap.getOpt ⟨b, 0, 0 - Int.ofNat 0, 0 - Int.ofNat 0⟩ <;> rfl
        · have hne : (kd != 0) = true := bne_iff_ne.mpr hkd0
          simp only [h0t, h1f, hne, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.or_true,
            Bool.false_eq_true, ↓reduceIte]
      · have h0f : (c.e1 + c.e2 == 0) = false := beq_false_of_ne he0
        by_cases he1' : c.e1 + c.e2 = 1
        · have h1t : (c.e1 + c.e2 == 1) = true := beq_iff_eq.mpr he1'
          by_cases hkdP : kd > 0
          · simp only [h0f, h1t, hkdP, show ((1 : Int) == 1) = true from rfl,
              show (0 == 0) = true from rfl, show (0 == 1) = false from rfl,
              show (1 == 1) = true from rfl,
              Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, ↓reduceIte]
            cases cMap.getOpt ⟨b, kd, 1 - Int.ofNat 0, 1 - Int.ofNat 0⟩ <;> rfl
          · simp only [h0f, h1t, hkdP, show ((0 : Int) == 1) = false from rfl,
              show (0 == 0) = true from rfl, show (0 == 1) = false from rfl,
              show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
              Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false, ↓reduceIte]
            cases cMap.getOpt ⟨b, kd, 0 - Int.ofNat 0, 0 - Int.ofNat 0⟩ <;>
            cases cMap.getOpt ⟨b, kd, 0 - Int.ofNat 0, 0 - Int.ofNat 1⟩ <;>
            cases cMap.getOpt ⟨b, kd, 0 - Int.ofNat 1, 0 - Int.ofNat 0⟩ <;> rfl
        · have h1f : (c.e1 + c.e2 == 1) = false := beq_false_of_ne he1'
          simp only [h0f, h1f, show (0 == 0) = true from rfl, show (0 == 1) = false from rfl,
            show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
            Bool.false_and, Bool.true_and, Bool.or_false, ↓reduceIte]
          cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat 0, (if kd > 0 then 1 else 0) - Int.ofNat 0⟩ <;>
          cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat 0, (if kd > 0 then 1 else 0) - Int.ofNat 1⟩ <;>
          cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat 1, (if kd > 0 then 1 else 0) - Int.ofNat 0⟩ <;>
          cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat 1, (if kd > 0 then 1 else 0) - Int.ofNat 1⟩ <;> rfl
  let mkCell (b : Online.BBase) : Array (Array (Array Int)) :=
    Array.ofFn fun kdF : Fin 3 =>
      let kd := kdF.val
      let skipKd := (kd == 1 && env.c.e1 == 0) || (kd == 2 && env.c.e2 == 0)
      let be : Int := if 0 < kd then 1 else 0
      let mPen := if kd == 1 then env.c.M else if kd == 2 then env.c.Me2 else 0
      Array.ofFn fun bpF : Fin 2 =>
        let bp := bpF.val
        Array.ofFn fun bnF : Fin 2 =>
          let bn := bnF.val
          if skipKd ||
             ((env.c.e1 + env.c.e2 == 1) && be == 1 && bp == 1) ||
             ((env.c.e1 + env.c.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) ||
             (env.c.e1 + env.c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) then
            env.c.negInf
          else
            match env.bndSlotOpt ⟨toKBBBase b, kd, be - (bp : Int), be - (bn : Int)⟩ with
            | some (_, cv) => cv - mPen
            | none => env.c.negInf
  have htbl : ∀ (b : Online.BBase) (sig0 : Array Int),
      let step3 : Array (Array (Array Int)) × Array Int :=
        forIn (m := Id) (#[0, 1, 2] : Array Nat) (Array.emptyWithCapacity 3, sig0) (nkFc6KdStep c cMap b)
      step3.1 = mkCell b ∧
      step3.2 = (List.range 3).foldl (init := sig0) (fun acc2 kd =>
        let m := (mkCell b).getD kd #[]
        let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
        (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)) := by
    intro b sig0; dsimp only
    rw [← Array.forIn_toList, show (#[0, 1, 2] : Array Nat).toList = [0, 1, 2] from rfl]
    simp only [List.forIn_cons, List.forIn_nil]
    dsimp only [Bind.bind, Pure.pure, Id.run]
    rw [hkdStep b 0]; dsimp only; rw [hkdStep b 1]; dsimp only; rw [hkdStep b 2]; dsimp only
    have hofFn2 : ∀ (f : Fin 2 → Int), Array.ofFn f = #[f ⟨0, by decide⟩, f ⟨1, by decide⟩] := fun f => by
      apply Array.ext; · simp
      intro i hi _; simp at hi; interval_cases i <;> simp
    have hofFn2A : ∀ (f : Fin 2 → Array Int), Array.ofFn f = #[f ⟨0, by decide⟩, f ⟨1, by decide⟩] := fun f => by
      apply Array.ext; · simp
      intro i hi _; simp at hi; interval_cases i <;> simp
    have hofFn3 : ∀ (f : Fin 3 → Array (Array Int)), Array.ofFn f = #[f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩] := fun f => by
      apply Array.ext; · simp
      intro i hi _; simp at hi; interval_cases i <;> simp
    have hr3 : List.range 3 = [0, 1, 2] := by decide
    rw [hr3, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp only [mkCell, hofFn3, hofFn2A, hofFn2]
    refine ⟨?_, rfl⟩
    apply Array.ext; · simp
    intro i hi _; simp at hi; interval_cases i <;> rfl
  have hgo : ∀ (pref suf : List Online.BBase), pref ++ suf = bsBase.toList →
      let initEW := (pref.map mkCell).toArray
      let initSig := (List.range pref.length).foldl (init := #[Int.ofNat bsBase.size]) fun acc t =>
        (List.range 3).foldl (init := acc) fun acc2 kd =>
          let m := (initEW.getD t #[]).getD kd #[]
          let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
          (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)
      let out := Id.run (forIn (m := Id) suf (initEW, initSig) fun b (ew, sigEW) => do
        let (tbl, sigEW') ← forIn (m := Id) (#[0, 1, 2] : Array Nat) (Array.emptyWithCapacity 3, sigEW) (nkFc6KdStep c cMap b)
        pure (.yield (ew.push tbl, sigEW')))
      out.1 = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env (bsBase.map toKBBBase) ∧
      out.2 = fc6SigOf bsBase.size out.1 := by
    intro pref suf; induction suf generalizing pref with
    | nil =>
      intro hsp; rw [List.append_nil] at hsp
      have hlen : pref.length = bsBase.size := by rw [hsp]; simp
      dsimp only [Id.run, List.forIn_nil, Pure.pure]
      have hew : (pref.map mkCell).toArray = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env (bsBase.map toKBBBase) := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW
        apply Array.ext'
        rw [List.toList_toArray, Array.toList_map, Array.toList_map, ← hsp, List.map_map]; rfl
      exact ⟨hew, by unfold fc6SigOf; rw [hlen]⟩
    | cons b rest ih =>
      intro hsp; dsimp only [Id.run]
      rw [List.forIn_cons]; dsimp only [Bind.bind, Pure.pure]
      rw [(htbl b _).1, (htbl b _).2]
      have hsp' : (pref ++ [b]) ++ rest = bsBase.toList := by simpa [List.append_assoc] using hsp
      have hih := ih (pref ++ [b]) hsp'
      have hewPush : ((pref.map mkCell).toArray.push (mkCell b)) = ((pref ++ [b]).map mkCell).toArray := by
        apply Array.ext'; simp [List.map_append, List.map_cons, List.map_nil]
      have hsigPush :
          (List.range 3).foldl (init := (List.range pref.length).foldl (init := #[Int.ofNat bsBase.size]) fun acc t =>
            (List.range 3).foldl (init := acc) fun acc2 kd =>
              let m := (((pref.map mkCell).toArray).getD t #[]).getD kd #[]
              let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
              (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0))
            (fun acc2 kd =>
              let m := (mkCell b).getD kd #[]
              let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
              (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)) =
          (List.range (pref ++ [b]).length).foldl (init := #[Int.ofNat bsBase.size]) fun acc t =>
            (List.range 3).foldl (init := acc) fun acc2 kd =>
              let m := ((((pref ++ [b]).map mkCell).toArray).getD t #[]).getD kd #[]
              let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
              (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0) := by
        rw [List.length_append, List.length_singleton, List.range_succ (n := pref.length), List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpre : ∀ (l : List Nat) (init : Array Int), (∀ t ∈ l, t < pref.length) →
            l.foldl (init := init) (fun acc t =>
              (List.range 3).foldl (init := acc) fun acc2 kd =>
                let m := (((pref.map mkCell).toArray).getD t #[]).getD kd #[]
                let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
                (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)) =
            l.foldl (init := init) (fun acc t =>
              (List.range 3).foldl (init := acc) fun acc2 kd =>
                let m := ((((pref ++ [b]).map mkCell).toArray).getD t #[]).getD kd #[]
                let r0 := m.getD 0 #[]; let r1 := m.getD 1 #[]
                (((acc2.push (r0.getD 0 0)).push (r0.getD 1 0)).push (r1.getD 0 0)).push (r1.getD 1 0)) := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons t ts iht =>
            intro init hlt
            have ht : t < pref.length := hlt t (List.mem_cons_self ..)
            have hge : ((pref.map mkCell).toArray).getD t #[] = (((pref ++ [b]).map mkCell).toArray).getD t #[] := by
              simp [Array.getD, ht, show t < pref.length + 1 by omega]
            simp only [List.foldl_cons, hge]
            exact iht _ (fun u hu => hlt u (List.mem_cons_of_mem _ hu))
        rw [hpre (List.range pref.length) _ (fun _ ht => List.mem_range.mp ht)]
        have hlast : (((pref ++ [b]).map mkCell).toArray).getD pref.length #[] = mkCell b := by
          simp [Array.getD]
        simp only [hlast]
      rw [hewPush, hsigPush]; exact hih
  have hres := hgo [] bsBase.toList rfl
  rw [← Array.forIn_toList]
  have hsh : Fc6EdgeWShape bsBase.size (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env (bsBase.map toKBBBase)) := by
    refine ⟨by unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW; simp, ?_, ?_, ?_⟩
    · intro t ht; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW
      simp
    · intro t ht kd hkd; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW
      simp
    · intro t ht kd hkd bp hbp; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW
      simp
  refine ⟨hres.1, hres.2, hres.1 ▸ hsh⟩

theorem buildSortedMap_none_iff {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [Inhabited α]
    {keys : Array α} {vals : Array Int} {m : Online.FastMap α}
    (hm : Online.buildSortedMap keys vals = some m) {k : α} (hnone : m.getOpt k = none) :
    ∀ {vals2 : Array Int} {m2 : Online.FastMap α},
      Online.buildSortedMap keys vals2 = some m2 → m2.getOpt k = none := by
  intro vals2 m2 hm2
  have hspec1 := (nk_buildSortedMap_spec hm).2.2 k
  have hspec2 := (nk_buildSortedMap_spec hm2).2.2 k
  rw [hspec1] at hnone; rw [hspec2]
  have hgo : ∀ n, assocLookupPrefix keys vals n k = none → assocLookupPrefix keys vals2 n k = none := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ r ih =>
      intro h; rw [assocLookupPrefix_succ] at h ⊢
      by_cases heq : (keys.getD r default == k) = true
      · simp only [heq, ↓reduceIte] at h; cases h
      · have hf : (keys.getD r default == k) = false := Bool.eq_false_iff.mpr heq
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih h
  exact hgo keys.size hnone

theorem streamAllOpt_of_forall {α β : Type} {items : List α} {f : α → Option β} {ok : β → Bool}
    (h : ∀ x ∈ items, ∃ b, f x = some b ∧ ok b = true) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt items f ok = true := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt
  exact List.all_eq_true.mpr fun x hx => by
    obtain ⟨b, hf, hok⟩ := h x hx; simp [hf, hok]

private theorem streamAllOptSkip_of_forall {α β : Type} {items : List α} {f : α → Option (Option β)}
    {ok : β → Bool}
    (h : ∀ x ∈ items, f x = some none ∨ ∃ b, f x = some (some b) ∧ ok b = true) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOptSkip items f ok = true := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOptSkip
  exact List.all_eq_true.mpr fun x hx => by
    rcases h x hx with hskip | ⟨b, hf, hok⟩
    · simp [hskip]
    · simp [hf, hok]

private theorem getPairs_size_pos' (e1 e2 a : Nat) : 0 < (Online.getPairs e1 e2 a).size := by
  unfold Online.getPairs; split_ifs <;> decide

private theorem pairIdxOfAux_lt_local' (pairs : Array (Nat × Nat)) (p : Nat × Nat) (i : Nat)
    (hpos : 0 < pairs.size) :
    Online.pairIdxOf.go pairs p i < pairs.size := by
  unfold Online.pairIdxOf.go
  by_cases h1 : i < pairs.size
  · rw [dite_eq_left h1]
    by_cases h2 : (pairs[i]'h1 == p) = true
    · rw [ite_eq_left h2]; exact h1
    · rw [ite_eq_right (by simp [Bool.eq_false_iff.mpr h2])]
      exact pairIdxOfAux_lt_local' pairs p (i + 1) hpos
  · rw [dite_eq_right h1]; exact hpos
termination_by pairs.size - i

theorem pairIdxOf_lt_of_getPairs' (e1 e2 a : Nat) (p : Nat × Nat) :
    Online.pairIdxOf (Online.getPairs e1 e2 a) p < (Online.getPairs e1 e2 a).size :=
  pairIdxOfAux_lt_local' _ p 0 (getPairs_size_pos' e1 e2 a)

private theorem enumerateIC_dddFs_ne_pad (p : Online.AutoParams) (fv kCore : Nat) :
    ∀ r ∈ (Online.enumerateIC p fv kCore).toList, ∀ fk ∈ r.dddFs.toList, fk.tag ≠ Online.tPAD := by
  intro r hr
  unfold Online.enumerateIC at hr
  dsimp only at hr
  have hfold : ∀ (l : List Nat) (init : Array Online.ICRow),
      (∀ r0 ∈ init.toList, ∀ fk ∈ r0.dddFs.toList, fk.tag ≠ Online.tPAD) →
      ∀ r' ∈ (l.foldl (init := init) fun out gIdx =>
        let g := (Online.opCatalog p.d)[gIdx]!
        if g.ddd.size != fv then out
        else
          let baseV := Array.ofFn fun i : Fin p.d => 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0
          let minT := Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0
          let badMax := p.degDMax > 0 && (List.range p.d).any fun i => baseV.getD i 0 > p.degDMax
          let minSum := minT.foldl (· + ·) 0
          if badMax || kCore < minSum then out
          else
            let rem := kCore - minSum
            let deltas := Online.compositions rem p.d
            (deltas.foldl (init := (Online.FastSet.empty (deltas.size + 4) (K := Array Nat), out)) fun (seen, acc) delta =>
              let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
              let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
              let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
              let d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
              let okD4 := p.maxD4 < 0 || Int.ofNat d4Cnt ≤ p.maxD4
              let okAdj :=
                p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
                IntStream.allIdx p.d fun i =>
                  if mRaw.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4
                  else true
              if !(okMax && okD4 && okAdj) then (seen, acc)
              else
                let canon := Online.canonAutVec g.auts tVec
                if seen.map.contains canon then (seen, acc)
                else
                  let seen' := seen.add canon
                  if (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', acc)
                  else
                    let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                    let taus := mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)
                    let dddFs := g.ddd.map fun (u, v, w) =>
                      Online.canonFKey Online.tDDD ⟨taus.getD u default, none, 0⟩ ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                    (seen', acc.push ⟨fv, gIdx, canon, g.bVec, mVec, taus, dddFs⟩)).2).toList,
      ∀ fk ∈ r'.dddFs.toList, fk.tag ≠ Online.tPAD := by
    intro l; induction l with
    | nil => intro init hi; exact hi
    | cons gIdx rest ih =>
      intro init hi
      refine ih _ ?_
      dsimp only
      by_cases hg1 : ((Online.opCatalog p.d)[gIdx]!.ddd.size != fv) = true
      · simp only [hg1, ↓reduceIte]; exact hi
      · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
        by_cases hg2 : ((p.degDMax > 0 && (List.range p.d).any fun i => (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 + (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0).getD i 0 > p.degDMax) || kCore < (Array.ofFn fun i : Fin p.d => p.degDMin - (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 + (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0).getD i.val 0).foldl (· + ·) 0) = true
        · simp only [hg2, ↓reduceIte]; exact hi
        · simp only [hg2, Bool.false_eq_true, ↓reduceIte]
          rw [← Array.foldl_toList]
          let g := (Online.opCatalog p.d)[gIdx]!
          let baseV := Array.ofFn fun i : Fin p.d => 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0
          let minT := Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0
          have hstep : ∀ (st0 : Online.FastSet (Array Nat) × Array Online.ICRow) (d : Array Nat),
              (∀ r0 ∈ st0.2.toList, ∀ fk ∈ r0.dddFs.toList, fk.tag ≠ Online.tPAD) →
              let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + d.getD i.val 0
              let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
              let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
              let d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
              let okD4 := p.maxD4 < 0 || Int.ofNat d4Cnt ≤ p.maxD4
              let okAdj :=
                p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
                IntStream.allIdx p.d fun i =>
                  if mRaw.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4
                  else true
              let st1 :=
                if !(okMax && okD4 && okAdj) then st0
                else
                  let canon := Online.canonAutVec g.auts tVec
                  if st0.1.map.contains canon then st0
                  else
                    let seen' := st0.1.add canon
                    if (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', st0.2)
                    else
                      let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                      let taus := mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)
                      let dddFs := g.ddd.map fun (u, v, w) =>
                        Online.canonFKey Online.tDDD ⟨taus.getD u default, none, 0⟩ ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                      (seen', st0.2.push ⟨fv, gIdx, canon, g.bVec, mVec, taus, dddFs⟩)
              ∀ r' ∈ st1.2.toList, ∀ fk ∈ r'.dddFs.toList, fk.tag ≠ Online.tPAD := by
            intro ⟨seen, acc⟩ d h0
            dsimp only
            split
            · exact h0
            · split
              · exact h0
              · split
                · exact h0
                · intro r' hr' fk hfk
                  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr'
                  rcases hr' with hOld | rfl
                  · exact h0 r' hOld fk hfk
                  · dsimp only at hfk
                    rw [Array.toList_map, List.mem_map] at hfk
                    obtain ⟨⟨u, v, w⟩, _, rfl⟩ := hfk
                    rw [canonFKey_tag]; decide
          have hinner : ∀ (dl : List (Array Nat)) (st0 : Online.FastSet (Array Nat) × Array Online.ICRow),
              (∀ r0 ∈ st0.2.toList, ∀ fk ∈ r0.dddFs.toList, fk.tag ≠ Online.tPAD) →
              ∀ r' ∈ (dl.foldl (fun st d =>
                let (seen, acc) := st
                let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + d.getD i.val 0
                let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
                let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
                let d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
                let okD4 := p.maxD4 < 0 || Int.ofNat d4Cnt ≤ p.maxD4
                let okAdj :=
                  p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
                  IntStream.allIdx p.d fun i =>
                    if mRaw.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4
                    else true
                if !(okMax && okD4 && okAdj) then (seen, acc)
                else
                  let canon := Online.canonAutVec g.auts tVec
                  if seen.map.contains canon then (seen, acc)
                  else
                    let seen' := seen.add canon
                    if (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', acc)
                    else
                      let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                      let taus := mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)
                      let dddFs := g.ddd.map fun (u, v, w) =>
                        Online.canonFKey Online.tDDD ⟨taus.getD u default, none, 0⟩ ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                      (seen', acc.push ⟨fv, gIdx, canon, g.bVec, mVec, taus, dddFs⟩)) st0).2.toList,
              ∀ fk ∈ r'.dddFs.toList, fk.tag ≠ Online.tPAD := by
            intro dl; induction dl with
            | nil => intro st0 h0; exact h0
            | cons d ds ihd => intro st0 h0; exact ihd _ (hstep st0 d h0)
          exact hinner _ _ hi
  exact hfold (List.range (Online.opCatalog p.d).size) #[] (fun _ h => by simp at h) r hr

theorem nk_fastSet_foldl_pos {α β : Type} [BEq β] [Hashable β]
    (f : α → β) (l : List α) (n : Nat) (hne : l ≠ []) :
    (l.foldl (init := Online.FastSet.empty n) fun acc x => acc.add (f x)).items.size > 0 := by
  have hwf : ∀ (xs : List α) (fs : Online.FastSet β),
      (fs.items.size > 0 ∨ fs.map.keys.all (·.isNone) = true) →
      (xs ≠ [] ∨ fs.items.size > 0) →
      (xs.foldl (init := fs) fun acc x => acc.add (f x)).items.size > 0 := by
    intro xs; induction xs with
    | nil =>
      intro fs _ h2; exact h2.resolve_left (by simp)
    | cons a rest ih =>
      intro fs h1 _
      have hpos' : (fs.add (f a)).items.size > 0 := by
        unfold Online.FastSet.add
        dsimp only
        rcases h1 with hpos | hall
        · split
          · exact hpos
          · simp [Array.size_push]
        · have hallNone : ∀ (ks : Array (Option β)) (m : Nat) (k : β) (fuel s0 : Nat),
              ks.all (·.isNone) = true → (ks.getD (Online.probeSlotAux ks m k fuel s0) none).isNone = true := by
            intro ks m k fuel
            induction fuel with
            | zero =>
              intro s0 ha; unfold Online.probeSlotAux
              by_cases hlt : s0 < ks.size
              · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
                exact Array.all_eq_true.mp ha s0 hlt
              · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
            | succ r ihr =>
              intro s0 ha; unfold Online.probeSlotAux
              by_cases hlt : s0 < ks.size
              · have hn : (ks.getD s0 none).isNone = true := by
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
                  exact Array.all_eq_true.mp ha s0 hlt
                cases hx : ks.getD s0 none with
                | none =>
                  have hx' : ks[s0]?.getD none = none := by rwa [← Array.getD_eq_getD_getElem?]
                  simp [hx']
                | some _ => simp [hx] at hn
              · have hn : ks.getD s0 none = none := by
                  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
                simp [hn]
          have hnoneK : ∀ (m : Online.FastMap β), m.keys.all (·.isNone) = true →
              (m.rehash (m.keys.size * 2)).keys.all (·.isNone) = true := by
            intro m hm
            have hrec : ∀ (r i : Nat) (acc : Online.FastMap β), m.keys.size - i = r →
                acc.keys.all (·.isNone) = true →
                (Online.FastMap.rehash.go m i acc).keys.all (·.isNone) = true := by
              intro r; induction r with
              | zero =>
                intro i acc hr ha; unfold Online.FastMap.rehash.go
                rw [dite_eq_right (by omega)]; exact ha
              | succ r' ihr =>
                intro i acc hr ha; unfold Online.FastMap.rehash.go
                rw [dite_eq_left (by omega)]
                have hni : m.keys[i]'(by omega) = none := by
                  have := Array.all_eq_true.mp hm i (by omega)
                  cases hx : m.keys[i]'(by omega) with
                  | none => rfl
                  | some _ => simp [hx] at this
                simp only [hni]; exact ihr (i + 1) acc (by omega) ha
            unfold Online.FastMap.rehash
            exact hrec m.keys.size 0 _ (by omega) (Array.all_eq_true.mpr fun _ _ => by simp)
          have hbase : (if (fs.map.count + 1) * 2 > fs.map.keys.size then fs.map.rehash (fs.map.keys.size * 2) else fs.map).keys.all (·.isNone) = true := by
            split_ifs
            · exact hnoneK fs.map hall
            · exact hall
          let m' := if (fs.map.count + 1) * 2 > fs.map.keys.size then fs.map.rehash (fs.map.keys.size * 2) else fs.map
          have hslot := hallNone m'.keys m'.mask (f a) m'.keys.size ((hash (f a)).toNat &&& m'.mask) hbase
          cases hs : m'.keys.getD (Online.probeSlotAux m'.keys m'.mask (f a) m'.keys.size ((hash (f a)).toNat &&& m'.mask)) none with
          | none => simp [Array.size_push]
          | some _ => simp [hs] at hslot
      exact ih (fs.add (f a)) (Or.inl hpos') (Or.inr hpos')
  exact hwf l (Online.FastSet.empty n) (Or.inr (Array.all_eq_true.mpr fun _ _ => by simp [Online.FastSet.empty, Online.FastMap.empty])) (Or.inl hne)

private theorem forIn_list_except_ok_pure {α σ : Type} {l : List α} {s0 s1 : σ}
    {f : α → σ → Except String (ForInStep σ)}
    (P : α → Prop)
    (hstep : ∀ x s, (∀ s', f x s ≠ .ok (.done s')) →
      (match f x s with | .ok (.yield _) => P x | .ok (.done _) => False | .error _ => True))
    (hnd : ∀ x ∈ l, ∀ s s', f x s ≠ .ok (.done s'))
    (h : forIn (m := Except String) l s0 f = .ok s1) :
    ∀ x ∈ l, P x := by
  induction l generalizing s0 with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
    simp only [List.forIn_cons, Bind.bind, Except.bind] at h
    cases hfa : f a s0 with
    | error _ => rw [hfa] at h; cases h
    | ok st =>
      rw [hfa] at h
      cases st with
      | done s' => exact absurd hfa (hnd a (List.mem_cons_self ..) s0 s')
      | yield s' =>
        have hpa : P a := by
          have hs := hstep a s0 (hnd a (List.mem_cons_self ..) s0)
          rwa [hfa] at hs
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hpa
        · exact ih (fun y hy => hnd y (List.mem_cons_of_mem _ hy)) h x hrest

private theorem forIn_list_except_ok_pure_simple {α σ : Type} {l : List α} {s0 s1 : σ}
    {f : α → σ → Except String (ForInStep σ)}
    (P : α → Prop)
    (hstep : ∀ x ∈ l, ∀ s,
      match f x s with
      | .ok (.yield _) => P x
      | .ok (.done _) => False
      | .error _ => True)
    (h : forIn (m := Except String) l s0 f = .ok s1) :
    ∀ x ∈ l, P x := by
  induction l generalizing s0 with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
    simp only [List.forIn_cons, Bind.bind, Except.bind] at h
    have hs := hstep a (List.mem_cons_self ..) s0
    cases hfa : f a s0 with
    | error _ => rw [hfa] at h; cases h
    | ok st =>
      rw [hfa] at hs h
      cases st with
      | done _ => cases hs
      | yield s' =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hs
        · exact ih (fun y hy => hstep y (List.mem_cons_of_mem _ hy)) h x hrest

theorem forIn_array_except_ok_pure {α σ : Type} {a : Array α} {s0 s1 : σ}
    {f : α → σ → Except String (ForInStep σ)}
    (P : α → Prop)
    (hstep : ∀ x ∈ a.toList, ∀ s,
      match f x s with
      | .ok (.yield _) => P x
      | .ok (.done _) => False
      | .error _ => True)
    (h : forIn (m := Except String) a s0 f = .ok s1) :
    ∀ x ∈ a.toList, P x := by
  rw [← Array.forIn_toList] at h
  exact forIn_list_except_ok_pure_simple P hstep h

theorem forIn_range_except_ok_pure {σ : Type} {a b : Nat} {s0 s1 : σ}
    {f : Nat → σ → Except String (ForInStep σ)}
    (P : Nat → Prop)
    (hstep : ∀ i, a ≤ i → i < b → ∀ s,
      match f i s with
      | .ok (.yield _) => P i
      | .ok (.done _) => False
      | .error _ => True)
    (h : forIn (m := Except String) [a:b] s0 f = .ok s1) :
    ∀ i, a ≤ i → i < b → P i := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hall := forIn_list_except_ok_pure_simple P (fun i hi s => by
    simp only [List.mem_range', Std.Legacy.Range.size] at hi
    exact hstep i (by omega) (by omega) s) h
  intro i h1 h2
  exact hall i (by
    simp only [List.mem_range', Std.Legacy.Range.size]
    exact ⟨i - a, by omega, by omega⟩)

theorem forIn_range0_except_ok_pure {σ : Type} {n : Nat} {s0 s1 : σ}
    {f : Nat → σ → Except String (ForInStep σ)}
    (P : Nat → Prop)
    (hstep : ∀ i < n, ∀ s,
      match f i s with
      | .ok (.yield _) => P i
      | .ok (.done _) => False
      | .error _ => True)
    (h : forIn (m := Except String) [0:n] s0 f = .ok s1) :
    ∀ i < n, P i :=
  fun i hi => forIn_range_except_ok_pure P (fun j _ hj => hstep j hj) h i (Nat.zero_le i) hi

private theorem stateIdx_a1_bounds {env : SliceEnv} {nPB nQ : Nat}
    (_hnPB : env.c.nPB = nPB) (hnQ : env.c.nQ = nQ)
    (hnPBeq : env.c.nPB = if env.c.useN3 then 2 else 1)
    (hnQeq : env.c.nQ = env.keptQBs.size * env.c.nP)
    {pb : Bool} {qb pi : Nat} (hqb : qb < env.keptQBs.size) (hpi : pi < env.c.nP) :
    let pbN := if env.c.useN3 && pb then 1 else 0
    pbN * nQ + (qb * env.c.nP + pi) < env.nL ∧
    env.stateIdx .l0 pb qb pi = pbN * nQ + (qb * env.c.nP + pi) ∧
    env.stateIdx .l1 pb qb pi = env.nL + (pbN * nQ + (qb * env.c.nP + pi)) ∧
    env.stateIdx .l2 pb qb pi = 2 * env.nL + (pbN * nQ + (qb * env.c.nP + pi)) := by
  have hq : qb * env.c.nP + pi < env.c.nQ := by
    rw [hnQeq]
    calc qb * env.c.nP + pi < qb * env.c.nP + env.c.nP := Nat.add_lt_add_left hpi _
      _ = (qb + 1) * env.c.nP := by ring
      _ ≤ env.keptQBs.size * env.c.nP := Nat.mul_le_mul_right _ hqb
  have hlt : (if env.c.useN3 && pb then 1 else 0) * nQ + (qb * env.c.nP + pi) < env.nL := by
    unfold SliceEnv.nL; rw [← hnQ, hnPBeq]
    cases env.c.useN3 <;> cases pb <;> simp <;> omega
  exact ⟨hlt, by simp [SliceEnv.stateIdx, hnQ], by simp [SliceEnv.stateIdx, hnQ], by simp [SliceEnv.stateIdx, hnQ]⟩

private theorem a2EdgeOk_of_pb_loop {env : SliceEnv} {pi1 pi2 : Array Int} {nPB nQ nL : Nat}
    {halfNeg negInf : Int} {q2 q3 : Nat} {w : Int}
    (hnPB : nPB = if env.c.useN3 then 2 else 1) (hnL : env.nL = nL) (hL : nL = nPB * nQ)
    (hhn : env.c.halfNeg = halfNeg) (hni : env.c.negInf = negInf) (hpi2 : env.pi2 = pi2)
    (hq2 : q2 < nQ) (hq3 : q3 < nQ)
    (hfor : forIn (m := Except String) [0:nPB] () (fun pb _ => do
      let p1v := pi1.getD (pb * nQ + q2) negInf
      if halfNeg < p1v then
        if p1v + w > pi2.getD (pb * nQ + q3) 0 then throw "a2"
      pure (ForInStep.yield ())) = .ok ()) :
    ∀ pb : Bool,
      let pbN := if env.c.useN3 && pb then 1 else 0
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2EdgeOk env pi1
        ({ src := nL + (pbN * nQ + q2), dst := 2 * nL + (pbN * nQ + q3), kind := .a2Xb1,
           faceIdxs := #[], bndIdxs := #[], padIdxs := #[], piAngleNum := 0,
           extraConst := 0, cXb0 := false, pbIn := false }, w) = true := by
  have hall := forIn_range0_except_ok_pure
    (fun pb => let p1v := pi1.getD (pb * nQ + q2) negInf
      halfNeg < p1v → p1v + w ≤ pi2.getD (pb * nQ + q3) 0)
    (fun pb _ _ => by
      dsimp only
      split_ifs with h1 h2
      · simp [throw, throwThe, MonadExceptOf.throw]
      · exact fun _ => by omega
      · exact fun h => absurd h h1)
    hfor
  intro pb
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2EdgeOk
  dsimp only
  have hpbLt : (if env.c.useN3 && pb then 1 else 0) < nPB := by
    rw [hnPB]; cases env.c.useN3 <;> cases pb <;> simp
  have hidxLt : (if env.c.useN3 && pb then 1 else 0) * nQ + q2 < nL := by
    rw [hL]; calc _ < (if env.c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
      _ = ((if env.c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
      _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
  have hidx2Lt : (if env.c.useN3 && pb then 1 else 0) * nQ + q3 < nL := by
    rw [hL]; calc _ < (if env.c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
      _ = ((if env.c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
      _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
  rw [hnL, hhn, hni, hpi2]
  simp only [Nat.add_sub_cancel_left, beq_self_eq_true, decide_true, hidxLt, hidx2Lt, Bool.true_and,
    Bool.and_true]
  by_cases hgt : halfNeg < pi1.getD ((if env.c.useN3 && pb then 1 else 0) * nQ + q2) negInf
  · rw [ite_eq_left hgt]
    have hpbN : (if env.c.useN3 && pb then 1 else 0) < nPB := hpbLt
    exact decide_eq_true (hall _ hpbN hgt)
  · rw [ite_eq_right hgt]

private theorem a3EdgeOk_of_pb_loop {env : SliceEnv} {pi0 pi2 : Array Int} {nPB nQ nL : Nat}
    {q3 q1 : Nat} {w : Int} {e : DiskCovering.N30.Lower.Energy.FlowDuality.K4TransEdge}
    (hnPB : nPB = if env.c.useN3 then 2 else 1) (hnL : env.nL = nL) (hL : nL = nPB * nQ)
    (hpi0 : env.pi0 = pi0) (hpi2 : env.pi2 = pi2)
    (hq3 : q3 < nQ) (hq1 : q1 < nQ)
    (hfor : forIn (m := Except String) [0:nPB] () (fun pb _ => do
      if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3"
      pure (ForInStep.yield ())) = .ok ())
    {pb : Bool}
    (hsrc : e.src = 2 * nL + ((if env.c.useN3 && pb then 1 else 0) * nQ + q3))
    (hdst : e.dst = (if env.c.useN3 && pb then 1 else 0) * nQ + q1) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env (e, w) = true := by
  have hall := forIn_range0_except_ok_pure
    (fun pb => pi2.getD (pb * nQ + q3) 0 + w ≤ pi0.getD (pb * nQ + q1) 0)
    (fun pb _ _ => by
      simp only
      by_cases h1 : pi0.getD (pb * nQ + q1) 0 < pi2.getD (pb * nQ + q3) 0 + w
      · simp only [h1, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]; trivial
      · simp only [h1, ↓reduceIte, Pure.pure, Except.pure]; exact Int.le_of_not_gt h1)
    hfor
  have hpbLt : (if env.c.useN3 && pb then 1 else 0) < nPB := by
    rw [hnPB]; cases env.c.useN3 <;> cases pb <;> simp
  have hidx2Lt : (if env.c.useN3 && pb then 1 else 0) * nQ + q3 < nL := by
    rw [hL]; calc _ < (if env.c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
      _ = ((if env.c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
      _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
  have hidx1Lt : (if env.c.useN3 && pb then 1 else 0) * nQ + q1 < nL := by
    rw [hL]; calc _ < (if env.c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
      _ = ((if env.c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
      _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk
  dsimp only
  rw [hnL, hpi0, hpi2, hsrc, hdst]
  simp only [Nat.add_sub_cancel_left, beq_self_eq_true, decide_true, hidx2Lt, hidx1Lt, Bool.true_and]
  exact decide_eq_true (hall _ hpbLt)

theorem if_err_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {y : α}
    (h : (if c = true then Except.error msg else k) = .ok y) :
    c = false ∧ k = .ok y := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private theorem match_some_throw_ok {α β : Type} {o : Option α} {msg : String} {f : α → Except String β} {y : β}
    (h : (match o with | some val => f val | none => Except.error msg) = .ok y) :
    ∃ a, o = some a ∧ f a = .ok y := by
  cases o with | none => cases h | some a => exact ⟨a, rfl, h⟩

theorem faceMapM_of_nk
    {nkCache : Online.K2VerifiedCache} {kbCache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache}
    {nkDm : Online.DonorMaps} {kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps} {den : Int}
    (htamp : nkCache.tamperDelta = 0)
    (hFMap : ∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k)
    (hPMap : ∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k)
    (hdmP : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hdmLx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hdmLe : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    {fKeys : Array Online.FKey} {fShifted : Array Int}
    (hfSh : fKeys.mapM (Online.lookupFaceVerified nkCache nkDm den) = .ok fShifted)
    (tagPred : Nat → Bool) :
    let fKs := (fKeys.map toKBFKey).filter fun f => tagPred f.tag
    let fIs := (List.range fKeys.size).filter fun i => tagPred (fKeys.getD i default).tag
    fKs.size = fIs.length →
    (∀ k (hk : k < fKs.size), fKs[k]'hk = toKBFKey (fKeys.getD (fIs.getD k 0) default)) →
    fKs.mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified kbCache kbDm den) =
      some (fIs.map fun i => fShifted.getD i 0).toArray := by
  intro fKs fIs hsz hget
  obtain ⟨_, hfShGet⟩ := array_mapM_except_ok_ex hfSh
  rw [Array.mapM_eq_mapM_toList]
  have hgo : ∀ (k : Nat), k ≤ fKs.size →
      (fKs.toList.drop k).mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified kbCache kbDm den) =
      some ((fIs.drop k).map fun i => fShifted.getD i 0) := by
    intro k; induction hrem : fKs.size - k generalizing k with
    | zero =>
      intro hk; have hkeq : k = fKs.size := by omega
      subst hkeq; rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by omega)]; rfl
    | succ r ih =>
      intro hk
      have hlt : k < fKs.size := by omega
      have hltI : k < fIs.length := hsz ▸ hlt
      rw [List.drop_eq_getElem_cons (by simpa using hlt), List.drop_eq_getElem_cons hltI, List.map_cons, List.mapM_cons]
      have hgk : fKs.toList[k]'(by simpa using hlt) = toKBFKey (fKeys.getD (fIs[k]'hltI) default) := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltI] using hget k hlt
      have hiLt : fIs[k]'hltI < fKeys.size :=
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hltI)).1
      rw [hgk, lookupFaceVerified_eq htamp hFMap hPMap hdmP hdmLx hdmLe (hfShGet _ hiLt), ih (k + 1) (by omega) (by omega)]
      rfl
  simpa using hgo 0 (Nat.zero_le _)

theorem bndMapM_of_nk
    {nkCache : Online.K2VerifiedCache} {kbCache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache}
    {bun : Online.K4RawBundle} {nkDm : Online.DonorMaps} {kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps}
    (htamp : nkCache.tamperDelta = 0)
    (hBMap : ∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k)
    (hdmL : kbDm.L = nkDm.L) (hdmCp : kbDm.cp = nkDm.cp) (hdmPt : kbDm.ptMode = nkDm.ptMode)
    (hdmP : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hdmLx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hdmLe : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (hdmP1 : ∀ v, kbDm.p1Map.getOpt (toKBVKey v) = nkDm.p1Map.getOpt v)
    (hdmP2 : ∀ v, kbDm.p2Map.getOpt (toKBVKey v) = nkDm.p2Map.getOpt v)
    {bKeys : Array Online.BSpec} {bShifted : Array Int}
    (hbSh : bKeys.mapM (Online.lookupBndVerified nkCache bun nkDm) = .ok bShifted) :
    (bKeys.map toKBBSpec).mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified kbCache (toKBRawBundle bun) kbDm) = some bShifted := by
  obtain ⟨hbShSz, hbShGet⟩ := array_mapM_except_ok_ex hbSh
  rw [Array.mapM_eq_mapM_toList, Array.toList_map]
  have hgo : ∀ (k : Nat), k ≤ bKeys.size →
      (bKeys.toList.drop k).mapM (fun sp => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified kbCache (toKBRawBundle bun) kbDm (toKBBSpec sp)) =
      some (bShifted.toList.drop k) := by
    intro k; induction hrem : bKeys.size - k generalizing k with
    | zero =>
      intro hk; have hkeq : k = bKeys.size := by omega
      subst hkeq; rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp; omega)]; rfl
    | succ r ih =>
      intro hk
      have hlt : k < bKeys.size := by omega
      have hltS : k < bShifted.size := hbShSz ▸ hlt
      have hltL : k < bKeys.toList.length := by simpa using hlt
      have hltSL : k < bShifted.toList.length := by simpa using hltS
      rw [List.drop_eq_getElem_cons hltL, List.drop_eq_getElem_cons hltSL, List.mapM_cons]
      have hstep := lookupBndVerified_eq htamp hBMap hdmL hdmCp hdmPt hdmP hdmLx hdmLe hdmP1 hdmP2 (hbShGet k hlt)
      simp only [Array.getD, hlt, hltS, ↓reduceDIte] at hstep
      have hstep' : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified kbCache (toKBRawBundle bun) kbDm (toKBBSpec (bKeys.toList[k]'hltL)) =
          some (bShifted.toList[k]'hltSL) := by
        change DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified kbCache (toKBRawBundle bun) kbDm (toKBBSpec (bKeys[k]'hlt)) = some (bShifted[k]'hltS)
        exact hstep
      rw [hstep', ih (k + 1) (by omega) (by omega)]; rfl
  have aux : ∀ l : List Online.BSpec,
      (l.map toKBBSpec).mapM (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified kbCache (toKBRawBundle bun) kbDm) =
      l.mapM (fun sp => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified kbCache (toKBRawBundle bun) kbDm (toKBBSpec sp)) := by
    intro l; induction l with | nil => rfl | cons a r ih => simp [List.mapM_cons, ih]
  rw [aux]
  have h0 := hgo 0 (Nat.zero_le _)
  rw [List.drop_zero, List.drop_zero] at h0
  rw [h0]
  exact congrArg some (Array.toArray_toList (xs := bShifted))

private theorem except_bind_eq_of_ok {α β : Type} {x : Except String α} {a : α} {f : α → Except String β}
    (h : x = .ok a) : (x >>= f) = f a := by rw [h]; rfl

end DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity.NKRest
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (upperPiRat)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK4 (K4PotSlice K4PsiBlock evalN23Term evalK4Fc6OutMax matGet checkK4PsiBlock reconstructK4PsiBlock gScaleOfBits expandK4Pi02)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK4.Online
open scoped DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity

def a2Loop
    (p : AutoParams) (halfNeg negInf : Int)
    (tauBnd : Array VKey) (sigs : Array DPState) (gbs : Array Nat)
    (isD1Prune : Bool) (activeTau : VKey → Bool)
    (nP nQ nPB nT : Nat) (c : SliceCtx)
    (hMap : FastMap FKey) (tauAllIdx skToIdx : FastMap VKey)
    (qbMap : FastMap (DPState × VKey × Nat))
    (psiBlks : Array K4PsiBlock) (pi1 pi2 : Array Int) (st0 : OnlineStats) :
    Except String OnlineStats := do
  forIn (m := Except String) sigs st0 fun s st => do
    if isD1Prune && s.xb != 0 then return ForInStep.yield st
    let cxb0 := s.xb == 0
    let n2Pen := if cxb0 then c.mu2Lo - c.mu2Hi else 0
    let st' ← forIn (m := Except String) gbs st fun gbN st => do
      if c.a == 1 && s.isLp && gbN == 3 then return ForInStep.yield st
      if s.xb == 0 then
        let st' ← forIn (m := Except String) tauBnd st fun tau st => do
          if !activeTau tau then return ForInStep.yield st
          let some _ := (tauAllIdx.getOpt tau).map Int.toNat | throw "a2_ti"
          let some qb := (qbMap.getOpt (s, tau, gbN)).map Int.toNat | throw "a2_q"
          let st' ← forIn (m := Except String) [0:nP] st fun pi st => do
            let q := qb * nP + pi
            let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
              let p1v := pi1.getD (pb * nQ + q) negInf
              if halfNeg < p1v then
                let npb := if c.useN3 && cxb0 then 1 else 0
                let n3Pen := if c.useN3 && pb == 1 && cxb0 then c.mu3Lo - c.mu3Hi else 0
                if p1v + n2Pen + n3Pen > pi2.getD (npb * nQ + q) 0 then throw "a2_xb0"
              pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
            pure (ForInStep.yield st')
          pure (ForInStep.yield st')
        pure (ForInStep.yield st')
      else if s.xb == 1 then
        let st' ← forIn (m := Except String) tauBnd st fun tL st => do
          let some tiL := (tauAllIdx.getOpt tL).map Int.toNat | throw "a2_tiL"
          let some q2b := (qbMap.getOpt (s, tL, gbN)).map Int.toNat | throw "a2_q2"
          let st' ← forIn (m := Except String) tauBnd st fun tR st => do
            let some tiR := (tauAllIdx.getOpt tR).map Int.toNat | throw "a2_tiR"
            let some q3b := (qbMap.getOpt (s, tR, gbN)).map Int.toNat | throw "a2_q3"
            let some hv := getF hMap (mkSDDFace p s tL tR tSD_L tSD_R) | throw "a2_f"
            let w0 := hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)
            let st' ← forIn (m := Except String) [0:nP] st fun pi st => do
              let q2 := q2b * nP + pi; let q3 := q3b * nP + pi
              let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
                let p1v := pi1.getD (pb * nQ + q2) negInf
                if halfNeg < p1v then
                  if p1v + w0 > pi2.getD q3 0 then throw "a2_xb1"
                pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
              pure (ForInStep.yield st')
            pure (ForInStep.yield st')
          pure (ForInStep.yield st')
        pure (ForInStep.yield st')
      else
        let sk := if c.a == 1 then s.sv else s.svStd
        let bi := (skToIdx.getOpt sk).getD 0 |>.toNat
        let blk := psiBlks[bi]!
        let st' ← forIn (m := Except String) [0:nT] st fun u st => do
          let some q2b := (qbMap.getOpt (s, tauBnd[u]!, gbN)).map Int.toNat | throw "a2p_q2"
          let st' ← forIn (m := Except String) [0:nT] st fun v st => do
            let some q3b := (qbMap.getOpt (s, tauBnd[v]!, gbN)).map Int.toNat | throw "a2p_q3"
            let dv := matGet blk.matD u v halfNeg
            if dv ≤ halfNeg then return ForInStep.yield st
            let st' ← forIn (m := Except String) [0:nP] st fun pi st => do
              let q2 := q2b * nP + pi; let q3 := q3b * nP + pi
              let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
                let p1v := pi1.getD (pb * nQ + q2) negInf
                if halfNeg < p1v then
                  if p1v + dv > pi2.getD q3 0 then throw "a2_xb2"
                pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
              pure (ForInStep.yield st')
            pure (ForInStep.yield st')
          pure (ForInStep.yield st')
        pure (ForInStep.yield st')
    pure (ForInStep.yield st')

def a3Loop
    (p : AutoParams) (tauBnd : Array VKey) (sigs : Array DPState)
    (isD1Prune : Bool) (activeTau : VKey → Bool)
    (nP nQ nPB : Nat) (c : SliceCtx)
    (hMap : FastMap FKey) (tauAllIdx : FastMap VKey)
    (qbMap : FastMap (DPState × VKey × Nat))
    (pi0 pi2 : Array Int) (st0 : OnlineStats) :
    Except String OnlineStats := do
  forIn (m := Except String) sigs st0 fun s1 st => do
    if isD1Prune && s1.xb != 0 then return ForInStep.yield st
    let st' ← forIn (m := Except String) sigs st fun s2 st => do
      if isD1Prune && s2.xb != 0 then return ForInStep.yield st
      if c.a == 1 && s1.isLp && s2.isLp then return ForInStep.yield st
      if c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then return ForInStep.yield st
      let ekSS := if c.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
      let some ssoV := getF hMap (mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)) | throw "a3_sso"
      let st' ← forIn (m := Except String) tauBnd st fun tau st => do
        if !activeTau tau then return ForInStep.yield st
        let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3_ti"
        let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3_dss"
        let w := dssV + ssoV - c.X.getD ti 0
        let some q3b := (qbMap.getOpt (s1, tau, if c.a == 1 then s2.gbL else s2.gbStd)).map Int.toNat | throw "a3_q3"
        let some q1b := (qbMap.getOpt (s2, tau, if c.a == 1 then s1.gbR else s1.gbStd)).map Int.toNat | throw "a3_q1"
        let st' ← forIn (m := Except String) [0:nP] st fun pi st => do
          let q3 := q3b * nP + pi; let q1 := q1b * nP + pi
          let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
            if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3"
            pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
          pure (ForInStep.yield st')
        pure (ForInStep.yield st')
      pure (ForInStep.yield st')
    pure (ForInStep.yield st')

def a3EarLoop
    (dm : DonorMaps) (p : AutoParams) (pairs : Array (Nat × Nat))
    (tauBnd : Array VKey) (sigs : Array DPState)
    (isD1Prune : Bool) (activeTau : VKey → Bool)
    (nP nQ nPB : Nat) (c : SliceCtx)
    (hMap : FastMap FKey) (cMap : FastMap BSpec)
    (tauAllIdx : FastMap VKey) (qbMap : FastMap (DPState × VKey × Nat))
    (pi0 pi2 : Array Int) (st0 : OnlineStats) : Except String OnlineStats :=
  forIn (m := Except String) sigs st0 fun s1 st => do
    if isD1Prune && s1.xb != 0 then return ForInStep.yield st
    let st' ← forIn (m := Except String) sigs st fun s2 st => do
      if isD1Prune && s2.xb != 0 then return ForInStep.yield st
      if c.a == 1 && s1.isLp && s2.isLp then return ForInStep.yield st
      if c.a == 1 then
        let ekSS := ssKeyLp s1 s2
        let st' ← forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] st fun gT st => do
          let sT : DPState := ⟨false, 0, gT, 0, 0⟩
          let some psvT := dm.pMap.getOpt sT.sv | throw "a3e_psvT"
          let svPi := upperPiRat (-2 * psvT) c.den
          let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
          let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
          let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
          let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
          let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
          let (fFan, bFan, _, _) := sooFanLp sT s1.gbR s2.gbL
          let some baseF := sumFArr hMap (#[fSSS, fL, fR] ++ fFan) | throw "a3e_baseF"
          let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
          let pats := expandNormPats bFan.size c.e1 c.e2 1
          let st' ← forIn (m := Except String) pats st fun pat st => do
            let some bSum := sumBPat cMap p.ooCutSep bFan pat | throw "a3e_b"
            let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
            let st' ← forIn (m := Except String) tauBnd st fun tau st => do
              if !activeTau tau then return ForInStep.yield st
              let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3e_ti"
              let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3e_dss"
              let some q3b := (qbMap.getOpt (s1, tau, sT.gbL)).map Int.toNat | throw "a3e_q3"
              let some q1b := (qbMap.getOpt (s2, tau, sT.gbR)).map Int.toNat | throw "a3e_q1"
              let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
              let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
              let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
                if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3e_lp"
                pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
              pure (ForInStep.yield st')
            pure (ForInStep.yield st')
          pure (ForInStep.yield st')
        if !s1.isLp && !s2.isLp then
          let st'' ← forIn (m := Except String) [0:p.gLpMax + 1] st' fun gL st => do
            let st'' ← forIn (m := Except String) [0:p.gLpMax + 1 - gL] st fun gR st => do
              if 1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0 then return ForInStep.yield st
              let sT : DPState := ⟨true, 0, 0, gL, gR⟩
              let some psvT := dm.pMap.getOpt sT.sv | throw "a3elp_psv"
              let svPi := upperPiRat (-2 * psvT) c.den
              let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
              let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
              let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
              let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
              let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
              let (fsLf, bsL, padOpt, bsR) := sooFanLp sT s1.gbR s2.gbL
              let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
              let some baseF := sumFArr hMap (#[fSSS, fL, fR] ++ fsLf) | throw "a3elp_baseF"
              let gCnt := 1 + gL + gR
              let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
              let pats := expandLpPats bsL.size bsR.size c.e1 c.e2
              let st'' ← forIn (m := Except String) pats st fun pat st => do
                let some bSum := sumBPat cMap p.ooCutSep allBs pat | throw "a3elp_b"
                let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
                let st'' ← forIn (m := Except String) tauBnd st fun tau st => do
                  if !activeTau tau then return ForInStep.yield st
                  let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3elp_ti"
                  let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3elp_dss"
                  let some q3b := (qbMap.getOpt (s1, tau, sT.gbL)).map Int.toNat | throw "a3elp_q3"
                  let some q1b := (qbMap.getOpt (s2, tau, sT.gbR)).map Int.toNat | throw "a3elp_q1"
                  let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                    (c.X.getD ti 0 + c.A + Int.ofNat gCnt * c.Bp + c.Leaf + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                  let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                  let st'' ← forIn (m := Except String) [0:nPB] st fun pb st => do
                    if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3elp"
                    pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
                  pure (ForInStep.yield st'')
                pure (ForInStep.yield st'')
              pure (ForInStep.yield st'')
            pure (ForInStep.yield st'')
          pure (ForInStep.yield st'')
        else pure (ForInStep.yield st')
      else
        let st' ← forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] st fun gT st => do
          if p.reg == 0 && gT < 1 then return ForInStep.yield st
          let sh := buildEar1StdShape p s1 s2 gT
          let some psvT := dm.pMap.getOpt sh.svT | throw "a3es_psv"
          let svPi := upperPiRat (-2 * psvT) c.den
          let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
          let pats := expandNormPats sh.bsBase.size c.e1 c.e2 0
          let st' ← forIn (m := Except String) pats st fun pat st => do
            let some fSum := sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat | throw "a3es_f"
            let some bSum := sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3es_b"
            let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
            let st' ← forIn (m := Except String) tauBnd st fun tau st => do
              if !activeTau tau then return ForInStep.yield st
              let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3es_ti"
              let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekSS) | throw "a3es_dss"
              let some q3b := (qbMap.getOpt (s1, tau, sh.gbT)).map Int.toNat | throw "a3es_q3"
              let some q1b := (qbMap.getOpt (s2, tau, sh.gbT)).map Int.toNat | throw "a3es_q1"
              let mCost :=
                if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (mAlphaIndex p tau 0) 0
                else Int.ofNat pat.nc1 * c.M
              let w := svPi + dssV + fSum + bSum + c.lamEar + gBonus -
                (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + mCost + Int.ofNat pat.nc2 * c.Me2)
              let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
              let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
                if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3es"
                pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
              pure (ForInStep.yield st')
            pure (ForInStep.yield st')
          pure (ForInStep.yield st')
        pure (ForInStep.yield st')
    pure (ForInStep.yield st')

def a3Ear2Loop
    (dm : DonorMaps) (p : AutoParams) (halfNeg negInf : Int) (pairs : Array (Nat × Nat))
    (tauBnd : Array VKey) (sigs : Array DPState)
    (isD1Prune : Bool) (activeTau : VKey → Bool)
    (nP nQ nPB : Nat) (c : SliceCtx)
    (hMap : FastMap FKey) (cMap : FastMap BSpec)
    (tauAllIdx : FastMap VKey) (qbMap : FastMap (DPState × VKey × Nat))
    (pi0 pi2 : Array Int) (st0 : OnlineStats) :
    Except String (OnlineStats × Array (Array Int × Array (Array Int))) :=
  let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
  let singleMode := c.e1 + c.e2 == 1
  forIn (m := Except String) sigs (st0, (#[] : Array (Array Int × Array (Array Int)))) fun s1 (st, fc6Memo) => do
    let mut st := st
    let mut fc6Memo := fc6Memo
    if isD1Prune && s1.xb != 0 then return ForInStep.yield (st, fc6Memo)
    for s2 in sigs do
      if isD1Prune && s2.xb != 0 then continue
      for kindTag in #[t2L, t2R] do
        for gT in [1:p.gMax + 1] do
          let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
          for gM in [0:gMHi + 1] do
            let sh := buildEar2Shape p s1 s2 kindTag gT gM
            let some psvT := dm.pMap.getOpt sh.svT | throw "a3e2_psvT"
            let some psvM := dm.pMap.getOpt sh.svM | throw "a3e2_psvM"
            let svPi := upperPiRat (-2 * (psvT + psvM)) c.den
            let gCnt := gT + gM
            let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
            if p.factoredC6 == 1 then
              let some fBase := sumFArr hMap sh.fsBase | throw "fc6_fBase"
              let mut edgeW : Array (Array (Array (Array Int))) := Array.emptyWithCapacity gCnt
              let mut sigEW : Array Int := #[Int.ofNat gCnt]
              for b in sh.bsBase do
                let mut tbl : Array (Array (Array Int)) := Array.emptyWithCapacity 3
                for kd in #[0, 1, 2] do
                  let mut m00 := negInf; let mut m01 := negInf; let mut m10 := negInf; let mut m11 := negInf
                  if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
                    let be : Int := if kd > 0 then 1 else 0
                    let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
                    for bp in #[0, 1] do
                      if singleMode && be == 1 && bp == 1 then continue
                      for bn in #[0, 1] do
                        if singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then continue
                        if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then continue
                        match cMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
                        | some cv =>
                          let wv := cv - mPen
                          if bp == 0 && bn == 0 then m00 := wv
                          else if bp == 0 then m01 := wv
                          else if bn == 0 then m10 := wv
                          else m11 := wv
                        | none => pure ()
                  tbl := tbl.push #[#[m00, m01], #[m10, m11]]
                  sigEW := (((sigEW.push m00).push m01).push m10).push m11
                edgeW := edgeW.push tbl
              if !fc6EdgeWNoUnderflow gCnt halfNeg edgeW then throw "fc6_underflow"
              let mut dpM : Array (Array Int) := #[]
              match fc6Memo.find? (fun (sg, _) => sg == sigEW) with
              | some (_, mat) => dpM := mat
              | none =>
                let mat := evalK4Fc6OutMax gCnt c.e1 c.e2 halfNeg edgeW
                fc6Memo := fc6Memo.push (sigEW, mat)
                dpM := mat
              let baseW := svPi + fBase + gBonus - (2 * c.A + Int.ofNat gCnt * c.Bp + c.M2)
              for tau in tauBnd do
                if !activeTau tau then continue
                let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "fc6_ti"
                let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekRoot) | throw "fc6_dss"
                let tW := baseW + dssV - c.X.getD ti 0
                let some q3b := (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat | throw "fc6_q3"
                let some q1b := (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat | throw "fc6_q1"
                for pLi in [0:nP] do
                  for pRi in [0:nP] do
                    let dvm := matGet dpM pLi pRi negInf
                    if halfNeg < dvm then
                      let w := tW + dvm
                      let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                      for pb in [0:nPB] do
                        if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "fc6"
                st := { st with nFc6Taus := st.nFc6Taus + 1 }
            else
              let pats := expandNormPats sh.bsBase.size c.e1 c.e2 0
              for pat in pats do
                let some fSum := sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat | throw "a3e2_f"
                let some bSum := sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3e2_b"
                let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
                let basePat := svPi + fSum + bSum + gBonus -
                  (2 * c.A + Int.ofNat gCnt * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2 + c.M2)
                for tau in tauBnd do
                  if !activeTau tau then continue
                  let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3e2_ti"
                  let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekRoot) | throw "a3e2_dss"
                  let w := basePat + dssV - c.X.getD ti 0
                  let some q3b := (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat | throw "a3e2_q3"
                  let some q1b := (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat | throw "a3e2_q1"
                  let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                  for pb in [0:nPB] do
                    if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3e2"
                    st := { st with nEdges := st.nEdges + 1 }
    pure (ForInStep.yield (st, fc6Memo))

private def runInline
    (dm : DonorMaps) (p : AutoParams) (halfNeg negInf : Int)
    (pairs : Array (Nat × Nat)) (nP : Nat)
    (tauBnd : Array VKey) (sigs : Array DPState) (gbs : Array Nat)
    (isD1Prune : Bool) (loK hiK : Nat)
    (activeTau : VKey → Bool) (tauAll : Array VKey)
    (nQ nPB nT : Nat) (c : SliceCtx)
    (hMap : FastMap FKey) (cMap : FastMap BSpec)
    (tauAllIdx : FastMap VKey) (qbMap : FastMap (DPState × VKey × Nat))
    (pot : K4PotSlice) : Except String OnlineStats := do
  let getTauAllI (t : VKey) : Option Nat := (tauAllIdx.getOpt t).map Int.toNat
  let getQB (s : DPState) (t : VKey) (gb : Nat) : Option Nat := (qbMap.getOpt (s, t, gb)).map Int.toNat
  let getPTau (t : VKey) : Option Int := dm.pMap.getOpt t
  let mut st : OnlineStats := {}
  if !c.useIc then
    if (c.a == 0 || c.fHi ≥ 1) && !isD1Prune then
      let base := if 0 < c.fHi then c.Fd else c.Cs
      for i0 in [0:tauAll.size] do
        for i1 in [i0:tauAll.size] do
          for i2 in [i1:tauAll.size] do
            let t0 := tauAll[i0]!; let t1 := tauAll[i1]!; let t2 := tauAll[i2]!
            let f :=
              if c.a == 1 then
                let mkDD (a b : VKey) : Option EKey × Int :=
                  let lo := if cmpVKey a b == .gt then b else a
                  let hi := if cmpVKey a b == .gt then a else b
                  (some (mkE2 tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if cmpVKey a b == .lt then 1 else -1)
                let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
                canonFKey tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
              else canonFKey tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
            let some hv := getF hMap f | throw "condB_miss"
            if hv > base + c.Z.getD i0 0 + c.Z.getD i1 0 + c.Z.getD i2 0 then throw "condB"
    let condC :=
      if c.d == 1 then
        (List.range (hiK - loK + 1)).toArray.map fun dt =>
          let tv := loK + dt
          (mkV1 tD (min tv p.degCap), tv, 0, 0)
      else
        (legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
          if tauRaw.tag == tD then
            if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
            else some (tauRaw, tv, bv, rv)
          else
            if tauRaw.a0 < p.degDMin then none
            else
              let tc := capTau p.degCap tauRaw
              if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                some (tc, tv, bv, rv)
              else none
    for (tau, tv, bv, rv) in condC do
      let some ti := getTauAllI tau | throw "condC_ti"
      let some pt := getPTau tau | throw "condC_pt"
      let n23 := evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
      if upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
         2 * Int.ofNat bv * c.Y.getD ti 0 + Int.ofNat rv * c.Z.getD ti 0 + n23 > c.Dd then
        throw "condC"
  else
    let kMax := (Int.ofNat c.K - c.kOff).toNat
    let kVals := if p.icLe == 1 then (List.range (kMax + 1)).toArray else #[kMax]
    for df in [0:c.fHi - c.fLo + 1] do
      let fv := c.fLo + df
      let dc := c.dCore.getD df 0
      for kv in kVals do
        let rows := enumerateIC p fv kv
        for r in rows do
          let some fSum := sumFArr hMap r.dddFs | throw "ic_f"
          let mut lhs := fSum
          for i in [0:c.d] do
            let tau := r.taus[i]!
            let some ti := getTauAllI tau | throw "ic_ti"
            let some pt := getPTau tau | throw "ic_pt"
            let tv := r.tVec[i]!
            let bv := r.bVec[i]!
            let n23 := evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
            lhs := lhs + upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
              2 * Int.ofNat bv * c.Y.getD ti 0 + n23
          if c.mTau then
            for ai in [0:c.mAlpha.size] do
              if mAlphaAdmissible p.degCap ai r then
                if lhs + c.mAlpha.getD ai 0 > dc then throw "ic_mtau"
          else if lhs > dc then throw "ic_fail"
          st := { st with nCoreRows := st.nCoreRows + 1 }
  let psiSigs : Array DPState := if isD1Prune then #[] else sigs.filter (fun s => s.xb == 2)
  let svKeysSet : FastSet VKey := psiSigs.foldl (init := FastSet.empty 16) fun acc s =>
    acc.add (if c.a == 1 then s.sv else s.svStd)
  let svKeys := svKeysSet.toSorted cmpVKey
  if svKeys.size != pot.nBlk then throw s!"psi_blk:{svKeys.size}!={pot.nBlk}"
  let mut psiBlks : Array K4PsiBlock := Array.emptyWithCapacity svKeys.size
  let gScale := gScaleOfBits pot.gBits
  let mStride := if nT > 1 then nT * (nT - 1) else 0
  if svKeys.size > 0 then
    let mut feArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let mut meArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let mut leArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let some skMap := buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) | throw "skMap"
    for s in psiSigs do
      let sk := if c.a == 1 then s.sv else s.svStd
      let bi := (skMap.getOpt sk).getD 0 |>.toNat
      for (stg, tagL, tagR) in #[(0, tSD_L, tSD_M), (1, tSD_M, tSD_M), (2, tSD_M, tSD_R)] do
        for u in [0:nT] do
          let tL := tauBnd[u]!
          let some tiL := getTauAllI tL | throw "psi_tiL"
          for v in [0:nT] do
            let tR := tauBnd[v]!
            let some tiR := getTauAllI tR | throw "psi_tiR"
            let f := mkSDDFace p s tL tR tagL tagR
            let some hv := getF hMap f | throw "psi_f"
            let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
            if stg == 0 then feArr := feArr.set! bi (feArr[bi]!.push (u, v, w))
            else if stg == 1 then meArr := meArr.set! bi (meArr[bi]!.push (u, v, w))
            else leArr := leArr.set! bi (leArr[bi]!.push (u, v, w))
    for bi in [0:svKeys.size] do
      let some blk := reconstructK4PsiBlock nT halfNeg pot.sent gScale pot.psiMnd (bi * mStride)
        feArr[bi]! meArr[bi]! leArr[bi]! | throw "psi_reconstruct"
      if !checkK4PsiBlock blk then throw "psi_check"
      psiBlks := psiBlks.push blk
      st := { st with nPsiBlks := st.nPsiBlks + 1, nPsiIneqs := st.nPsiIneqs + meArr[bi]!.size * nT }
  let some skToIdx := buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) | throw "skToIdx"
  let some (pi0, pi2) := expandK4Pi02 pot | throw "expandPi02"
  let mut pi1 : Array Int := Array.replicate (nPB * nQ) negInf
  for s in sigs do
    if isD1Prune && s.xb != 0 then continue
    if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then continue
    let sv := if c.a == 1 then s.sv else s.svStd
    let some psv := dm.pMap.getOpt sv | throw "a1_psv"
    let svPi := upperPiRat (-2 * psv) c.den
    for gbP in gbs do
      if c.a == 1 && s.isLp && gbP == 3 then continue
      for gbN in gbs do
        if c.a == 1 && s.isLp && gbN == 3 then continue
        let (fsBase, bsAll, pats, gCnt, lfCnt) :=
          if c.a == 1 then
            let (fs, bsL, padOpt, bsR) := sooFanLp s gbP gbN
            match padOpt with
            | some bp => (fs, (bsL.push bp) ++ bsR, expandLpPats bsL.size bsR.size c.e1 c.e2, 1 + s.gL + s.gR, 1)
            | none => (fs, bsL, expandNormPats bsL.size c.e1 c.e2 1, s.g, 0)
          else
            let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
            let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
            let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
            (fs, bs, expandNormPats bs.size c.e1 c.e2 0, s.g, 0)
        let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
        for pat in pats do
          let some fSum := sumFArrOO hMap p.ooCutSep 0 fsBase bsAll pat | throw "a1_f"
          let some bSum := sumBPat cMap p.ooCutSep bsAll pat | throw "a1_b"
          let pLi := pairIdxOf pairs pat.pL
          let pRi := pairIdxOf pairs pat.pR
          for tau in tauBnd do
            if !activeTau tau then continue
            let some _ := getTauAllI tau | throw "a1_ti"
            let some q1b := getQB s tau gbP | throw "a1_q1"
            let some q2b := getQB s tau gbN | throw "a1_q2"
            let mCost :=
              if c.mTau && pat.nc1 == 1 then
                c.mAlpha.getD (mAlphaIndex p tau (if s.xb == 0 then 1 else 0)) 0
              else Int.ofNat pat.nc1 * c.M
            let w := svPi + fSum + bSum + gBonus -
              (c.A + Int.ofNat gCnt * c.Bp + Int.ofNat lfCnt * c.Leaf + mCost + Int.ofNat pat.nc2 * c.Me2)
            let q1 := q1b * nP + pLi
            let q2 := q2b * nP + pRi
            for pb in [0:nPB] do
              let nv := pi0.getD (pb * nQ + q1) 0 + w
              if nv ≤ halfNeg then throw "a1_underflow"
              let idx1 := pb * nQ + q2
              let cur := pi1.getD idx1 negInf
              if cur ≤ halfNeg || cur < nv then pi1 := pi1.set! idx1 nv
              st := { st with nEdges := st.nEdges + 1 }
  for s in sigs do
    if isD1Prune && s.xb != 0 then continue
    let cxb0 := s.xb == 0
    let n2Pen := if cxb0 then c.mu2Lo - c.mu2Hi else 0
    for gbN in gbs do
      if c.a == 1 && s.isLp && gbN == 3 then continue
      if s.xb == 0 then
        for tau in tauBnd do
          if !activeTau tau then continue
          let some _ := getTauAllI tau | throw "a2_ti"
          let some qb := getQB s tau gbN | throw "a2_q"
          for pi in [0:nP] do
            let q := qb * nP + pi
            for pb in [0:nPB] do
              let p1v := pi1.getD (pb * nQ + q) negInf
              if halfNeg < p1v then
                let npb := if c.useN3 && cxb0 then 1 else 0
                let n3Pen := if c.useN3 && pb == 1 && cxb0 then c.mu3Lo - c.mu3Hi else 0
                if p1v + n2Pen + n3Pen > pi2.getD (npb * nQ + q) 0 then throw "a2_xb0"
              st := { st with nEdges := st.nEdges + 1 }
      else if s.xb == 1 then
        for tL in tauBnd do
          let some tiL := getTauAllI tL | throw "a2_tiL"
          let some q2b := getQB s tL gbN | throw "a2_q2"
          for tR in tauBnd do
            let some tiR := getTauAllI tR | throw "a2_tiR"
            let some q3b := getQB s tR gbN | throw "a2_q3"
            let some hv := getF hMap (mkSDDFace p s tL tR tSD_L tSD_R) | throw "a2_f"
            let w0 := hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)
            for pi in [0:nP] do
              let q2 := q2b * nP + pi; let q3 := q3b * nP + pi
              for pb in [0:nPB] do
                let p1v := pi1.getD (pb * nQ + q2) negInf
                if halfNeg < p1v then
                  if p1v + w0 > pi2.getD q3 0 then throw "a2_xb1"
                st := { st with nEdges := st.nEdges + 1 }
      else
        let sk := if c.a == 1 then s.sv else s.svStd
        let bi := (skToIdx.getOpt sk).getD 0 |>.toNat
        let blk := psiBlks[bi]!
        for u in [0:nT] do
          let some q2b := getQB s tauBnd[u]! gbN | throw "a2p_q2"
          for v in [0:nT] do
            let some q3b := getQB s tauBnd[v]! gbN | throw "a2p_q3"
            let dv := matGet blk.matD u v halfNeg
            if dv ≤ halfNeg then continue
            for pi in [0:nP] do
              let q2 := q2b * nP + pi; let q3 := q3b * nP + pi
              for pb in [0:nPB] do
                let p1v := pi1.getD (pb * nQ + q2) negInf
                if halfNeg < p1v then
                  if p1v + dv > pi2.getD q3 0 then throw "a2_xb2"
                st := { st with nEdges := st.nEdges + 1 }
  for s1 in sigs do
    if isD1Prune && s1.xb != 0 then continue
    for s2 in sigs do
      if isD1Prune && s2.xb != 0 then continue
      if c.a == 1 && s1.isLp && s2.isLp then continue
      if c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then continue
      let ekSS := if c.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
      let some ssoV := getF hMap (mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)) | throw "a3_sso"
      for tau in tauBnd do
        if !activeTau tau then continue
        let some ti := getTauAllI tau | throw "a3_ti"
        let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3_dss"
        let w := dssV + ssoV - c.X.getD ti 0
        let some q3b := getQB s1 tau (if c.a == 1 then s2.gbL else s2.gbStd) | throw "a3_q3"
        let some q1b := getQB s2 tau (if c.a == 1 then s1.gbR else s1.gbStd) | throw "a3_q1"
        for pi in [0:nP] do
          let q3 := q3b * nP + pi; let q1 := q1b * nP + pi
          for pb in [0:nPB] do
            if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3"
            st := { st with nEdges := st.nEdges + 1 }
  if c.allowS1 then
    for s1 in sigs do
      if isD1Prune && s1.xb != 0 then continue
      for s2 in sigs do
        if isD1Prune && s2.xb != 0 then continue
        if c.a == 1 && s1.isLp && s2.isLp then continue
        if c.a == 1 then
          let ekSS := ssKeyLp s1 s2
          for gT in [0:min p.gMax p.s1gMax + 1] do
            let sT : DPState := ⟨false, 0, gT, 0, 0⟩
            let some psvT := dm.pMap.getOpt sT.sv | throw "a3e_psvT"
            let svPi := upperPiRat (-2 * psvT) c.den
            let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
            let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
            let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
            let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
            let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
            let (fFan, bFan, _, _) := sooFanLp sT s1.gbR s2.gbL
            let some baseF := sumFArr hMap (#[fSSS, fL, fR] ++ fFan) | throw "a3e_baseF"
            let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
            let pats := expandNormPats bFan.size c.e1 c.e2 1
            for pat in pats do
              let some bSum := sumBPat cMap p.ooCutSep bFan pat | throw "a3e_b"
              let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
              for tau in tauBnd do
                if !activeTau tau then continue
                let some ti := getTauAllI tau | throw "a3e_ti"
                let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3e_dss"
                let some q3b := getQB s1 tau sT.gbL | throw "a3e_q3"
                let some q1b := getQB s2 tau sT.gbR | throw "a3e_q1"
                let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                  (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                for pb in [0:nPB] do
                  if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3e_lp"
                  st := { st with nEdges := st.nEdges + 1 }
          if !s1.isLp && !s2.isLp then
            for gL in [0:p.gLpMax + 1] do
              for gR in [0:p.gLpMax + 1 - gL] do
                if 1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0 then continue
                let sT : DPState := ⟨true, 0, 0, gL, gR⟩
                let some psvT := dm.pMap.getOpt sT.sv | throw "a3elp_psv"
                let svPi := upperPiRat (-2 * psvT) c.den
                let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
                let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
                let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
                let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
                let (fsLf, bsL, padOpt, bsR) := sooFanLp sT s1.gbR s2.gbL
                let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                let some baseF := sumFArr hMap (#[fSSS, fL, fR] ++ fsLf) | throw "a3elp_baseF"
                let gCnt := 1 + gL + gR
                let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
                let pats := expandLpPats bsL.size bsR.size c.e1 c.e2
                for pat in pats do
                  let some bSum := sumBPat cMap p.ooCutSep allBs pat | throw "a3elp_b"
                  let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
                  for tau in tauBnd do
                    if !activeTau tau then continue
                    let some ti := getTauAllI tau | throw "a3elp_ti"
                    let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3elp_dss"
                    let some q3b := getQB s1 tau sT.gbL | throw "a3elp_q3"
                    let some q1b := getQB s2 tau sT.gbR | throw "a3elp_q1"
                    let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                      (c.X.getD ti 0 + c.A + Int.ofNat gCnt * c.Bp + c.Leaf + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                    let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                    for pb in [0:nPB] do
                      if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3elp"
                      st := { st with nEdges := st.nEdges + 1 }
        else
          for gT in [0:min p.gMax p.s1gMax + 1] do
            if p.reg == 0 && gT < 1 then continue
            let sh := buildEar1StdShape p s1 s2 gT
            let some psvT := dm.pMap.getOpt sh.svT | throw "a3es_psv"
            let svPi := upperPiRat (-2 * psvT) c.den
            let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
            let pats := expandNormPats sh.bsBase.size c.e1 c.e2 0
            for pat in pats do
              let some fSum := sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat | throw "a3es_f"
              let some bSum := sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3es_b"
              let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
              for tau in tauBnd do
                if !activeTau tau then continue
                let some ti := getTauAllI tau | throw "a3es_ti"
                let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekSS) | throw "a3es_dss"
                let some q3b := getQB s1 tau sh.gbT | throw "a3es_q3"
                let some q1b := getQB s2 tau sh.gbT | throw "a3es_q1"
                let mCost :=
                  if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (mAlphaIndex p tau 0) 0
                  else Int.ofNat pat.nc1 * c.M
                let w := svPi + dssV + fSum + bSum + c.lamEar + gBonus -
                  (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + mCost + Int.ofNat pat.nc2 * c.Me2)
                let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                for pb in [0:nPB] do
                  if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3es"
                  st := { st with nEdges := st.nEdges + 1 }
  if c.maxC2 then
    let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
    let singleMode := c.e1 + c.e2 == 1
    let mut fc6Memo : Array (Array Int × Array (Array Int)) := #[]
    for s1 in sigs do
      if isD1Prune && s1.xb != 0 then continue
      for s2 in sigs do
        if isD1Prune && s2.xb != 0 then continue
        for kindTag in #[t2L, t2R] do
          for gT in [1:p.gMax + 1] do
            let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
            for gM in [0:gMHi + 1] do
              let sh := buildEar2Shape p s1 s2 kindTag gT gM
              let some psvT := dm.pMap.getOpt sh.svT | throw "a3e2_psvT"
              let some psvM := dm.pMap.getOpt sh.svM | throw "a3e2_psvM"
              let svPi := upperPiRat (-2 * (psvT + psvM)) c.den
              let gCnt := gT + gM
              let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
              if p.factoredC6 == 1 then
                let some fBase := sumFArr hMap sh.fsBase | throw "fc6_fBase"
                let mut edgeW : Array (Array (Array (Array Int))) := Array.emptyWithCapacity gCnt
                let mut sigEW : Array Int := #[Int.ofNat gCnt]
                for b in sh.bsBase do
                  let mut tbl : Array (Array (Array Int)) := Array.emptyWithCapacity 3
                  for kd in #[0, 1, 2] do
                    let mut m00 := negInf; let mut m01 := negInf; let mut m10 := negInf; let mut m11 := negInf
                    if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
                      let be : Int := if kd > 0 then 1 else 0
                      let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
                      for bp in #[0, 1] do
                        if singleMode && be == 1 && bp == 1 then continue
                        for bn in #[0, 1] do
                          if singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then continue
                          if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then continue
                          match cMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
                          | some cv =>
                            let wv := cv - mPen
                            if bp == 0 && bn == 0 then m00 := wv
                            else if bp == 0 then m01 := wv
                            else if bn == 0 then m10 := wv
                            else m11 := wv
                          | none => pure ()
                    tbl := tbl.push #[#[m00, m01], #[m10, m11]]
                    sigEW := (((sigEW.push m00).push m01).push m10).push m11
                  edgeW := edgeW.push tbl
                if !fc6EdgeWNoUnderflow gCnt halfNeg edgeW then throw "fc6_underflow"
                let mut dpM : Array (Array Int) := #[]
                match fc6Memo.find? (fun (sg, _) => sg == sigEW) with
                | some (_, mat) => dpM := mat
                | none =>
                  let mat := evalK4Fc6OutMax gCnt c.e1 c.e2 halfNeg edgeW
                  fc6Memo := fc6Memo.push (sigEW, mat)
                  dpM := mat
                let baseW := svPi + fBase + gBonus - (2 * c.A + Int.ofNat gCnt * c.Bp + c.M2)
                for tau in tauBnd do
                  if !activeTau tau then continue
                  let some ti := getTauAllI tau | throw "fc6_ti"
                  let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekRoot) | throw "fc6_dss"
                  let tW := baseW + dssV - c.X.getD ti 0
                  let some q3b := getQB s1 tau sh.ga1 | throw "fc6_q3"
                  let some q1b := getQB s2 tau sh.gb2 | throw "fc6_q1"
                  for pLi in [0:nP] do
                    for pRi in [0:nP] do
                      let dvm := matGet dpM pLi pRi negInf
                      if halfNeg < dvm then
                        let w := tW + dvm
                        let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                        for pb in [0:nPB] do
                          if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "fc6"
                  st := { st with nFc6Taus := st.nFc6Taus + 1 }
              else
                let pats := expandNormPats sh.bsBase.size c.e1 c.e2 0
                for pat in pats do
                  let some fSum := sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat | throw "a3e2_f"
                  let some bSum := sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3e2_b"
                  let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
                  let basePat := svPi + fSum + bSum + gBonus -
                    (2 * c.A + Int.ofNat gCnt * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2 + c.M2)
                  for tau in tauBnd do
                    if !activeTau tau then continue
                    let some ti := getTauAllI tau | throw "a3e2_ti"
                    let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekRoot) | throw "a3e2_dss"
                    let w := basePat + dssV - c.X.getD ti 0
                    let some q3b := getQB s1 tau sh.ga1 | throw "a3e2_q3"
                    let some q1b := getQB s2 tau sh.gb2 | throw "a3e2_q1"
                    let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                    for pb in [0:nPB] do
                      if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3e2"
                      st := { st with nEdges := st.nEdges + 1 }
    st := { st with nFc6Caps := fc6Memo.size }
  if !checkBudget c then throw "budget"
  pure st


def run
    (dm : DonorMaps) (p : AutoParams) (halfNeg negInf : Int)
    (pairs : Array (Nat × Nat)) (nP : Nat)
    (tauBnd : Array VKey) (sigs : Array DPState) (gbs : Array Nat)
    (isD1Prune : Bool) (loK hiK : Nat)
    (activeTau : VKey → Bool) (tauAll : Array VKey)
    (nQ nPB nT : Nat) (c : SliceCtx)
    (hMap : FastMap FKey) (cMap : FastMap BSpec)
    (tauAllIdx : FastMap VKey) (qbMap : FastMap (DPState × VKey × Nat))
    (pot : K4PotSlice) : Except String OnlineStats := do
  let getTauAllI (t : VKey) : Option Nat := (tauAllIdx.getOpt t).map Int.toNat
  let getQB (s : DPState) (t : VKey) (gb : Nat) : Option Nat := (qbMap.getOpt (s, t, gb)).map Int.toNat
  let getPTau (t : VKey) : Option Int := dm.pMap.getOpt t
  let mut st : OnlineStats := {}
  if !c.useIc then
    if (c.a == 0 || c.fHi ≥ 1) && !isD1Prune then
      let base := if 0 < c.fHi then c.Fd else c.Cs
      for i0 in [0:tauAll.size] do
        for i1 in [i0:tauAll.size] do
          for i2 in [i1:tauAll.size] do
            let t0 := tauAll[i0]!; let t1 := tauAll[i1]!; let t2 := tauAll[i2]!
            let f :=
              if c.a == 1 then
                let mkDD (a b : VKey) : Option EKey × Int :=
                  let lo := if cmpVKey a b == .gt then b else a
                  let hi := if cmpVKey a b == .gt then a else b
                  (some (mkE2 tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if cmpVKey a b == .lt then 1 else -1)
                let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
                canonFKey tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
              else canonFKey tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
            let some hv := getF hMap f | throw "condB_miss"
            if hv > base + c.Z.getD i0 0 + c.Z.getD i1 0 + c.Z.getD i2 0 then throw "condB"
    let condC :=
      if c.d == 1 then
        (List.range (hiK - loK + 1)).toArray.map fun dt =>
          let tv := loK + dt
          (mkV1 tD (min tv p.degCap), tv, 0, 0)
      else
        (legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
          if tauRaw.tag == tD then
            if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
            else some (tauRaw, tv, bv, rv)
          else
            if tauRaw.a0 < p.degDMin then none
            else
              let tc := capTau p.degCap tauRaw
              if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                some (tc, tv, bv, rv)
              else none
    for (tau, tv, bv, rv) in condC do
      let some ti := getTauAllI tau | throw "condC_ti"
      let some pt := getPTau tau | throw "condC_pt"
      let n23 := evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
      if upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
         2 * Int.ofNat bv * c.Y.getD ti 0 + Int.ofNat rv * c.Z.getD ti 0 + n23 > c.Dd then
        throw "condC"
  else
    let kMax := (Int.ofNat c.K - c.kOff).toNat
    let kVals := if p.icLe == 1 then (List.range (kMax + 1)).toArray else #[kMax]
    for df in [0:c.fHi - c.fLo + 1] do
      let fv := c.fLo + df
      let dc := c.dCore.getD df 0
      for kv in kVals do
        let rows := enumerateIC p fv kv
        for r in rows do
          let some fSum := sumFArr hMap r.dddFs | throw "ic_f"
          let mut lhs := fSum
          for i in [0:c.d] do
            let tau := r.taus[i]!
            let some ti := getTauAllI tau | throw "ic_ti"
            let some pt := getPTau tau | throw "ic_pt"
            let tv := r.tVec[i]!
            let bv := r.bVec[i]!
            let n23 := evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
            lhs := lhs + upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
              2 * Int.ofNat bv * c.Y.getD ti 0 + n23
          if c.mTau then
            for ai in [0:c.mAlpha.size] do
              if mAlphaAdmissible p.degCap ai r then
                if lhs + c.mAlpha.getD ai 0 > dc then throw "ic_mtau"
          else if lhs > dc then throw "ic_fail"
          st := { st with nCoreRows := st.nCoreRows + 1 }
  let psiSigs : Array DPState := if isD1Prune then #[] else sigs.filter (fun s => s.xb == 2)
  let svKeysSet : FastSet VKey := psiSigs.foldl (init := FastSet.empty 16) fun acc s =>
    acc.add (if c.a == 1 then s.sv else s.svStd)
  let svKeys := svKeysSet.toSorted cmpVKey
  if svKeys.size != pot.nBlk then throw s!"psi_blk:{svKeys.size}!={pot.nBlk}"
  let mut psiBlks : Array K4PsiBlock := Array.emptyWithCapacity svKeys.size
  let gScale := gScaleOfBits pot.gBits
  let mStride := if nT > 1 then nT * (nT - 1) else 0
  if svKeys.size > 0 then
    let mut feArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let mut meArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let mut leArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let some skMap := buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) | throw "skMap"
    for s in psiSigs do
      let sk := if c.a == 1 then s.sv else s.svStd
      let bi := (skMap.getOpt sk).getD 0 |>.toNat
      for (stg, tagL, tagR) in #[(0, tSD_L, tSD_M), (1, tSD_M, tSD_M), (2, tSD_M, tSD_R)] do
        for u in [0:nT] do
          let tL := tauBnd[u]!
          let some tiL := getTauAllI tL | throw "psi_tiL"
          for v in [0:nT] do
            let tR := tauBnd[v]!
            let some tiR := getTauAllI tR | throw "psi_tiR"
            let f := mkSDDFace p s tL tR tagL tagR
            let some hv := getF hMap f | throw "psi_f"
            let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
            if stg == 0 then feArr := feArr.set! bi (feArr[bi]!.push (u, v, w))
            else if stg == 1 then meArr := meArr.set! bi (meArr[bi]!.push (u, v, w))
            else leArr := leArr.set! bi (leArr[bi]!.push (u, v, w))
    for bi in [0:svKeys.size] do
      let some blk := reconstructK4PsiBlock nT halfNeg pot.sent gScale pot.psiMnd (bi * mStride)
        feArr[bi]! meArr[bi]! leArr[bi]! | throw "psi_reconstruct"
      if !checkK4PsiBlock blk then throw "psi_check"
      psiBlks := psiBlks.push blk
      st := { st with nPsiBlks := st.nPsiBlks + 1, nPsiIneqs := st.nPsiIneqs + meArr[bi]!.size * nT }
  let some skToIdx := buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) | throw "skToIdx"
  let some (pi0, pi2) := expandK4Pi02 pot | throw "expandPi02"
  let mut pi1 : Array Int := Array.replicate (nPB * nQ) negInf
  for s in sigs do
    if isD1Prune && s.xb != 0 then continue
    if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then continue
    let sv := if c.a == 1 then s.sv else s.svStd
    let some psv := dm.pMap.getOpt sv | throw "a1_psv"
    let svPi := upperPiRat (-2 * psv) c.den
    for gbP in gbs do
      if c.a == 1 && s.isLp && gbP == 3 then continue
      for gbN in gbs do
        if c.a == 1 && s.isLp && gbN == 3 then continue
        let (fsBase, bsAll, pats, gCnt, lfCnt) :=
          if c.a == 1 then
            let (fs, bsL, padOpt, bsR) := sooFanLp s gbP gbN
            match padOpt with
            | some bp => (fs, (bsL.push bp) ++ bsR, expandLpPats bsL.size bsR.size c.e1 c.e2, 1 + s.gL + s.gR, 1)
            | none => (fs, bsL, expandNormPats bsL.size c.e1 c.e2 1, s.g, 0)
          else
            let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
            let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
            let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
            (fs, bs, expandNormPats bs.size c.e1 c.e2 0, s.g, 0)
        let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
        for pat in pats do
          let some fSum := sumFArrOO hMap p.ooCutSep 0 fsBase bsAll pat | throw "a1_f"
          let some bSum := sumBPat cMap p.ooCutSep bsAll pat | throw "a1_b"
          let pLi := pairIdxOf pairs pat.pL
          let pRi := pairIdxOf pairs pat.pR
          for tau in tauBnd do
            if !activeTau tau then continue
            let some _ := getTauAllI tau | throw "a1_ti"
            let some q1b := getQB s tau gbP | throw "a1_q1"
            let some q2b := getQB s tau gbN | throw "a1_q2"
            let mCost :=
              if c.mTau && pat.nc1 == 1 then
                c.mAlpha.getD (mAlphaIndex p tau (if s.xb == 0 then 1 else 0)) 0
              else Int.ofNat pat.nc1 * c.M
            let w := svPi + fSum + bSum + gBonus -
              (c.A + Int.ofNat gCnt * c.Bp + Int.ofNat lfCnt * c.Leaf + mCost + Int.ofNat pat.nc2 * c.Me2)
            let q1 := q1b * nP + pLi
            let q2 := q2b * nP + pRi
            for pb in [0:nPB] do
              let nv := pi0.getD (pb * nQ + q1) 0 + w
              if nv ≤ halfNeg then throw "a1_underflow"
              let idx1 := pb * nQ + q2
              let cur := pi1.getD idx1 negInf
              if cur ≤ halfNeg || cur < nv then pi1 := pi1.set! idx1 nv
              st := { st with nEdges := st.nEdges + 1 }
  st ← a2Loop p halfNeg negInf tauBnd sigs gbs isD1Prune activeTau nP nQ nPB nT c hMap tauAllIdx skToIdx qbMap psiBlks pi1 pi2 st
  st ← a3Loop p tauBnd sigs isD1Prune activeTau nP nQ nPB c hMap tauAllIdx qbMap pi0 pi2 st
  if c.allowS1 then
    st ← a3EarLoop dm p pairs tauBnd sigs isD1Prune activeTau nP nQ nPB c hMap cMap tauAllIdx qbMap pi0 pi2 st
  if c.maxC2 then
    let (st', fc6Memo) ← a3Ear2Loop dm p halfNeg negInf pairs tauBnd sigs isD1Prune activeTau nP nQ nPB c hMap cMap tauAllIdx qbMap pi0 pi2 st
    st := { st' with nFc6Caps := fc6Memo.size }
  if !checkBudget c then throw "budget"
  pure st


private theorem runInline_eq_run
    (dm : DonorMaps) (p : AutoParams) (halfNeg negInf : Int)
    (pairs : Array (Nat × Nat)) (nP : Nat)
    (tauBnd : Array VKey) (sigs : Array DPState) (gbs : Array Nat)
    (isD1Prune : Bool) (loK hiK : Nat)
    (activeTau : VKey → Bool) (tauAll : Array VKey)
    (nQ nPB nT : Nat) (c : SliceCtx)
    (hMap : FastMap FKey) (cMap : FastMap BSpec)
    (tauAllIdx : FastMap VKey) (qbMap : FastMap (DPState × VKey × Nat))
    (pot : K4PotSlice) :
    runInline dm p halfNeg negInf pairs nP tauBnd sigs gbs isD1Prune loK hiK activeTau tauAll nQ nPB nT c hMap cMap tauAllIdx qbMap pot =
    run dm p halfNeg negInf pairs nP tauBnd sigs gbs isD1Prune loK hiK activeTau tauAll nQ nPB nT c hMap cMap tauAllIdx qbMap pot := by
  unfold runInline run a2Loop a3Loop a3EarLoop a3Ear2Loop
  generalize upperPiRat = _f0
  generalize matGet = _f1
  generalize getF = _f2
  generalize sumFArr = _f3
  generalize sumFArrOO = _f4
  generalize sumBPat = _f5
  generalize mkSDDFace = _f6
  generalize mkSSOFace = _f7
  generalize mkDSSFace = _f8
  generalize sooFanLp = _f9
  generalize sooFanStd = _f10
  generalize buildEar1StdShape = _f11
  generalize buildEar2Shape = _f12
  generalize expandNormPats = _f13
  generalize expandLpPats = _f14
  generalize pairIdxOf = _f15
  generalize mAlphaIndex = _f16
  generalize fc6EdgeWNoUnderflow = _f17
  generalize evalK4Fc6OutMax = _f18
  generalize checkBudget = _f19
  generalize canonFKey = _f20
  generalize enumerateIC = _f21
  generalize legalTbrTuples = _f22
  generalize reconstructK4PsiBlock = _f23
  generalize checkK4PsiBlock = _f24
  generalize expandK4Pi02 = _f25
  rfl

end DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity.NKRest

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity
open DiskCovering.Exact.Certificate.CompactStream
open DiskCovering.N30.Lower.NativeKernel
open DiskCovering.N30.Lower.NativeKernel.VoronoiK4
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert K4CondB K4CondC K4IntCoreRow
  K4TransEdge K4FactoredC6Cert matGet checkK4PsiBlock)
open scoped DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity

def nkCoreHalfNeg : Int :=
  -(@HPow.hPow Int Nat Int (@instHPow Int Nat (@instPowNat Int Int.instNatPow)) 10 27) / 2

def nkCoreTwoPow65 : Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 65

theorem nkCoreHalfNeg_eq : nkCoreHalfNeg = -(10 ^ 27) / 2 := by
  unfold nkCoreHalfNeg
  rfl

theorem nkCoreTwoPow65_eq : nkCoreTwoPow65 = 2 ^ 65 := by
  unfold nkCoreTwoPow65
  rfl

private theorem opt_none_of_not_some {α : Type} {o : Option α} (h : ∀ a, o = some a → False) :
    o = none := by
  cases o with
  | none => rfl
  | some a => exact (h a rfl).elim

theorem checkK4OnlineSliceDiag_eq_nkRest (nkCache : Online.K2VerifiedCache) (bun : Online.K4RawBundle)
    (sl : Online.K4RawSlice) (pot : VoronoiK4.K4PotSlice) (nkDm : Online.DonorMaps)
    (hbr : (sl.brGuard != 0 || sl.nu != 0) = false)
    (hdm : Online.buildDonorMapsDiag bun.donors[sl.pid]! = .ok nkDm) :
    let p : Online.AutoParams := Online.sliceAutoParams bun sl
    let nFic := if sl.useIc == 1 then sl.fHi - sl.fLo + 1 else 0
    let halfNeg : Int := nkCoreHalfNeg
    let negInf : Int := halfNeg * 2
    let pairs := Online.getPairs sl.e1 sl.e2 sl.a
    let nP := pairs.size
    let tauBnd := Online.buildTauBnd p
    let tauInt := Online.buildTauInt p
    let sigs := Online.buildSigmas p
    let gbs := Online.buildGbs p
    let isD1Prune := sl.d == 1 && p.pruneD1
    let loK := sl.degDMin
    let hiK := if sl.degDMax > 0 then sl.degDMax else min sl.K sl.degCap
    let activeTaus : Array Online.VKey :=
      if !isD1Prune then tauBnd
      else ((List.range (hiK - loK + 1)).foldl (init := Online.FastSet.empty 16) fun acc dt =>
        acc.add (Online.mkV1 Online.tD (min (loK + dt) p.degCap))).toSorted Online.cmpVKey
    let activeTau : Online.VKey → Bool := fun t => if !isD1Prune then true else activeTaus.any (· == t)
    let tauAll := if isD1Prune then activeTaus else tauBnd ++ tauInt
    let keptQBs : Array (Online.DPState × Online.VKey × Nat) :=
      sigs.foldl (init := #[]) fun a1 s =>
        if isD1Prune && s.xb != 0 then a1
        else tauBnd.foldl (init := a1) fun a2 t =>
          if !activeTau t then a2
          else gbs.foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
    let nQ := keptQBs.size * nP
    let nPB := if sl.useN3 == 1 then 2 else 1
    let nT := if isD1Prune then (tauBnd.filter activeTau).size else tauBnd.size
    let bFull := (none : Option Nat).getD (sl.B + if bun.kind == 103 then 1 else 0)
    let c : Online.SliceCtx := {
      kind := bun.kind, nTarget := bun.nTarget, den := bun.den, L := nkDm.L,
      B := sl.B, BFull := bFull, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
      sMin := sl.sMin, exactS := sl.exactS == 1, allowS1 := sl.allowS1 == 1, maxC2 := sl.maxC2 == 1,
      fLo := sl.fLo, fHi := sl.fHi, useN3 := sl.useN3 == 1, useIc := sl.useIc == 1,
      kOff := sl.kOff, no00 := sl.no00 == 1, mTau := sl.mTauMode > 0, gThr := sl.gThrPrice,
      mOrig := if bun.kind == 103 then 3 else 0,
      A := Online.scaleFla sl.A bun.denF, Bp := Online.scaleFla sl.Bp bun.denF, Cs := Online.scaleFla sl.Cs bun.denF,
      Fd := Online.scaleFla sl.Fd bun.denF, Dd := Online.scaleFla sl.Dd bun.denF,
      dCore := (sl.dCoreArr.extract 0 nFic).map (fun v => Online.scaleFla v bun.denF),
      M := Online.scaleFla sl.M bun.denF, mAlpha := sl.mAlphaArr.map (fun v => Online.scaleFla v bun.denF),
      Leaf := Online.scaleFla sl.Leaf bun.denF, Me2 := Online.scaleFla sl.Me2 bun.denF, M2 := Online.scaleFla sl.M2 bun.denF,
      lamEar := Online.scaleFla sl.lamEar bun.denF, lamG := Online.scaleFla sl.lamG bun.denF,
      mu2Lo := Online.scaleFla sl.mu2Lo bun.denF, mu2Hi := Online.scaleFla sl.mu2Hi bun.denF,
      mu3Lo := Online.scaleFla sl.mu3Lo bun.denF, mu3Hi := Online.scaleFla sl.mu3Hi bun.denF,
      X := sl.X.map (fun v => Online.scaleFla v bun.denF), Y := sl.Y.map (fun v => Online.scaleFla v bun.denF),
      Z := sl.Z.map (fun v => Online.scaleFla v bun.denF),
      halfNeg, negInf, nPB, nQ, nT, nP, pairs }
    let fs := Online.collectUsedSets p
    let fKeys := fs.1.toSorted Online.cmpFKey
    let bKeys := fs.2.toSorted Online.cmpBSpec
    Online.checkK4OnlineSliceDiag nkCache bun sl pot none =
    (if !Online.checkHeaderGuards c then Except.error "hdr_guard"
     else if pot.nPB != nPB || pot.nQ != nQ || pot.nT != nT then Except.error s!"pot_dims:{pot.nPB}/{pot.nQ}/{pot.nT}!={nPB}/{nQ}/{nT}"
     else
       fKeys.mapM (Online.lookupFaceVerified nkCache nkDm bun.den) >>= fun fShifted =>
       bKeys.mapM (Online.lookupBndVerified nkCache bun nkDm) >>= fun bShifted =>
       match Online.buildSortedMap fKeys fShifted with
       | some hMap =>
         match Online.buildSortedMap bKeys bShifted with
         | some cMap =>
           match Online.buildSortedMap tauAll ((List.range tauAll.size).toArray.map Int.ofNat) with
           | some tauAllIdx =>
             if !(keptQBs.size < nkCoreTwoPow65) then Except.error "qbMap_cap"
             else
               let qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat) :=
                 (List.range keptQBs.size).foldl (init := Online.FastMap.empty keptQBs.size) fun m i => m.insertRaw keptQBs[i]! (Int.ofNat i)
               NKRest.run nkDm p halfNeg negInf pairs nP tauBnd sigs gbs isD1Prune loK hiK activeTau tauAll nQ nPB nT c hMap cMap tauAllIdx qbMap pot
           | none => Except.error "tauAllIdx"
         | none => Except.error "cMap"
       | none => Except.error "hMap") := by
  unfold Online.checkK4OnlineSliceDiag
  rw [hbr, ite_eq_right Bool.false_ne_true, except_bind_eq_of_ok hdm]
  unfold nkCoreHalfNeg nkCoreTwoPow65
  generalize Online.buildSigmas = fSig
  generalize Online.buildTauBnd = fTB
  generalize Online.buildTauInt = fTI
  generalize Online.buildGbs = fGb
  generalize Online.getPairs = fGp
  generalize Online.scaleFla = fSf
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    Online.sliceAutoParams]
  refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
  congr 1; funext fShifted; congr 1; funext bShifted
  split
  · next hMap heq1 =>
    conv_rhs => arg 2; rw [heq1]
    dsimp -zeta only
    split
    · next cMap heq2 =>
      conv_rhs => arg 2; rw [heq2]
      dsimp -zeta only
      split
      · next tauAllIdx heq3 =>
        conv_rhs => arg 2; rw [heq3]
        dsimp -zeta only
        refine if_congr Iff.rfl rfl ?_
        conv_rhs => rw [← NKRest.runInline_eq_run]
        unfold NKRest.runInline
        dsimp only [Bind.bind, Monad.toBind, Except.instMonad, Except.bind, Except.map, Pure.pure,
          Except.pure, throw, throwThe, MonadExceptOf.throw]
        rfl
      · next hnone3 =>
        conv_rhs => arg 2; rw [opt_none_of_not_some hnone3]
    · next hnone2 =>
      conv_rhs => arg 2; rw [opt_none_of_not_some hnone2]
  · next hnone1 =>
    conv_rhs => arg 2; rw [opt_none_of_not_some hnone1]

/-- Direct slice parity: if `Online.checkK4OnlineSliceDiag` returns `.ok stOut`
under a matching `kbCache`, `checkSliceNativeGuards`, `exclCore = #[]` for `kind ≠ 102`,
and `sl.pid < bun.donors.size`, then `Bridges.FlowDualityOnline.checkK4OnlineSliceBool kbCache ... none = true`. -/

theorem assocLookup_idx_of_some {α : Type} [BEq α] [LawfulBEq α] [Inhabited α]
    (ks : Array α) (vs : Array Int) (k : α) (v : Int)
    (h : assocLookupPrefix ks vs ks.size k = some v) :
    ∃ idx < ks.size, vs.getD idx 0 = v ∧
      assocLookupPrefix ks ((List.range ks.size).toArray.map Int.ofNat) ks.size k = some (Int.ofNat idx) := by
  suffices aux : ∀ n ≤ ks.size, assocLookupPrefix ks vs n k = some v →
      ∃ idx < n, vs.getD idx 0 = v ∧
        assocLookupPrefix ks ((List.range ks.size).toArray.map Int.ofNat) n k = some (Int.ofNat idx) by
    exact aux ks.size (Nat.le_refl _) h
  intro n; induction n with
  | zero => intro _ h0; cases h0
  | succ r ih =>
    intro hr h0
    rw [assocLookupPrefix_succ] at h0 ⊢
    by_cases heq : (ks.getD r default == k) = true
    · rw [ite_eq_left heq] at h0 ⊢
      simp only [Option.some.injEq] at h0
      exact ⟨r, Nat.lt_succ_self r, h0, by rw [array_getD_range_map (by omega)]⟩
    · have hf := Bool.eq_false_iff.mpr heq
      rw [hf] at h0 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      obtain ⟨idx, hidx, hv, hl⟩ := ih (by omega) h0
      exact ⟨idx, by omega, hv, hl⟩

theorem slotOpt_of_getOpt {K : Type} [BEq K] [Hashable K] (m : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap K) (b : Array Int)
    (k : K) (idx : Nat) (v : Int)
    (hidx : idx < b.size) (hlook : m.getOpt k = some (Int.ofNat idx)) (hval : b.getD idx 0 = v) :
    (do let i ← m.getOpt k
        if 0 ≤ i && i.toNat < b.size then some (i.toNat, b.getD i.toNat 0) else none) = some (idx, v) := by
  rw [hlook]
  simp only [Option.bind_eq_bind, Option.bind_some,
    show (0 : Int) ≤ Int.ofNat idx from Int.natCast_nonneg idx,
    show (Int.ofNat idx).toNat = idx from rfl,
    decide_true, hidx, Bool.and_self, ↓reduceIte, hval]

private theorem enumerateIC_fv_eq (p : Online.AutoParams) (fVal kv : Nat)
    (r : Online.ICRow) (hr : r ∈ (Online.enumerateIC p fVal kv).toList) : r.fv = fVal := by
  unfold Online.enumerateIC at hr
  dsimp only at hr
  have houter : ∀ (dl : List Nat) (init : Array Online.ICRow),
      (∀ r0 ∈ init.toList, r0.fv = fVal) →
      ∀ r' ∈ (dl.foldl (fun out gIdx =>
        let g := (Online.opCatalog p.d)[gIdx]!
        if g.ddd.size != fVal then out
        else
          let baseV := Array.ofFn fun i : Fin p.d => 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0
          let minT := Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0
          let badMax := p.degDMax > 0 && (List.range p.d).any fun i => baseV.getD i 0 > p.degDMax
          let minSum := minT.foldl (· + ·) 0
          if badMax || kv < minSum then out
          else
            let rem := kv - minSum
            let deltas := Online.compositions rem p.d
            (deltas.foldl (init := (Online.FastSet.empty (deltas.size + 4) (K := Array Nat), out)) fun (seen, acc) delta =>
              let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
              let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
              let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
              let d4Cnt := mRaw.foldl (fun c' m => if m == 4 then c' + 1 else c') 0
              let okD4 := p.maxD4 < 0 || Int.ofNat d4Cnt ≤ p.maxD4
              let okAdj :=
                p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
                IntStream.allIdx p.d fun i =>
                  if mRaw.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4
                  else true
              if !(okMax && okD4 && okAdj) then (seen, acc)
              else
                let canon := Online.canonAutVec g.auts tVec
                if seen.map.contains canon then (seen, acc)
                else
                  let seen' := seen.add canon
                  if (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', acc)
                  else
                    let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                    let taus := mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)
                    let dddFs := g.ddd.map fun (u, v, w) =>
                      Online.canonFKey Online.tDDD ⟨taus.getD u default, none, 0⟩ ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                    (seen', acc.push ⟨fVal, gIdx, canon, g.bVec, mVec, taus, dddFs⟩)).2) init).toList, r'.fv = fVal := by
    intro dl; induction dl with
    | nil => intro init h0; exact h0
    | cons gIdx rest ihg =>
      intro init h0; refine ihg _ ?_; dsimp only
      by_cases h1 : ((Online.opCatalog p.d)[gIdx]!).ddd.size != fVal
      · simp only [h1, ↓reduceIte]; exact h0
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (decide (p.degDMax > 0) && (List.range p.d).any fun i =>
            (Array.ofFn fun j : Fin p.d => 2 * ((Online.opCatalog p.d)[gIdx]!).bVec.getD j.val 0 + ((Online.opCatalog p.d)[gIdx]!).jVec.getD j.val 0).getD i 0 > p.degDMax) ||
            decide (kv < (Array.ofFn fun j : Fin p.d => p.degDMin - (Array.ofFn fun k : Fin p.d => 2 * ((Online.opCatalog p.d)[gIdx]!).bVec.getD k.val 0 + ((Online.opCatalog p.d)[gIdx]!).jVec.getD k.val 0).getD j.val 0).foldl (· + ·) 0)
        · simp only [h2, ↓reduceIte]; exact h0
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rw [← Array.foldl_toList]
          let g := (Online.opCatalog p.d)[gIdx]!
          let baseV := Array.ofFn fun i : Fin p.d => 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0
          let minT := Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0
          let step (st : Online.FastSet (Array Nat) × Array Online.ICRow) (delta : Array Nat) :=
            let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
            let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
            let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
            let d4Cnt := mRaw.foldl (fun c' m => if m == 4 then c' + 1 else c') 0
            let okD4 := p.maxD4 < 0 || Int.ofNat d4Cnt ≤ p.maxD4
            let okAdj :=
              p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
              IntStream.allIdx p.d fun i =>
                if mRaw.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4
                else true
            if !(okMax && okD4 && okAdj) then st
            else
              let canon := Online.canonAutVec g.auts tVec
              if st.1.map.contains canon then st
              else
                let seen' := st.1.add canon
                if (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', st.2)
                else
                  let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                  let taus := mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)
                  let dddFs := g.ddd.map fun (u, v, w) =>
                    Online.canonFKey Online.tDDD ⟨taus.getD u default, none, 0⟩ ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                  (seen', st.2.push ⟨fVal, gIdx, canon, g.bVec, mVec, taus, dddFs⟩)
          have hin : ∀ (l : List (Array Nat)) (st0 : Online.FastSet (Array Nat) × Array Online.ICRow),
              (∀ r0 ∈ st0.2.toList, r0.fv = fVal) →
              ∀ r' ∈ (l.foldl step st0).2.toList, r'.fv = fVal := by
            intro l; induction l with
            | nil => intro st0 hst; exact hst
            | cons delta rest' ihd =>
              intro st0 hst; refine ihd _ ?_; dsimp only [step]
              split_ifs
              · exact hst
              · exact hst
              · exact hst
              · intro r' hr'
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr'
                rcases hr' with hO | rfl; exact hst r' hO; rfl
          exact hin _ _ h0
  exact houter _ #[] (fun _ h => by simp at h) r hr

theorem match_except_bind_yield {α : Type} {x : Except String α} {P : α → Prop}
    (h : ∀ a, x = .ok a → P a) :
    (match (Except.bind x fun v => (Except.ok (ForInStep.yield v) : Except String (ForInStep α))) with
     | .ok (.yield s') => P s' | .ok (.done _) => False | .error _ => True) := by
  cases x with
  | error _ => trivial
  | ok a => exact h a rfl

theorem coreOk_of_nk
    {env : SliceEnv} {nkDm : Online.DonorMaps} {p : Online.AutoParams}
    {isD1Prune useIcLe : Bool} {loK hiK : Nat}
    {tauAll : Array Online.VKey} {c : Online.SliceCtx}
    {hMap : Online.FastMap Online.FKey} {tauAllIdx : Online.FastMap Online.VKey}
    {st1 : Online.OnlineStats}
    (hEnvC : env.c = toKBSliceCtx c useIcLe)
    (hEnvP : env.p = toKBAutoParams p)
    (hEnvTauAll : env.tauAll = tauAll.map toKBVKey)
    (hEnvIsD1 : env.isD1Prune = isD1Prune)
    (hloK : loK = p.degDMin)
    (hhiK : hiK = if p.degDMax > 0 then p.degDMax else min c.K p.degCap)
    (htauIdx : Online.buildSortedMap tauAll ((List.range tauAll.size).toArray.map Int.ofNat) = some tauAllIdx)
    (hTauEq : ∀ k, env.tauAllIdx.getOpt (toKBVKey k) = tauAllIdx.getOpt k)
    (hdmP : ∀ k, env.dm.pMap.getOpt (toKBVKey k) = nkDm.pMap.getOpt k)
    (hEnvPTauEq : env.certPTau = Array.ofFn fun i : Fin tauAll.size => (nkDm.pMap.getOpt (tauAll.getD i.val default)).getD 0)
    (hhdrOk : Online.checkHeaderGuards c = true)
    (hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hEnvBase : ∀ fc6,
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).d = c.d ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).K = c.K ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).B = c.B ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).den = c.den ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).L = c.L ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).A = c.A ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).Bp = c.Bp ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).Cs = c.Cs ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).Fd = c.Fd ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).Dd = c.Dd ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).M = c.M ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).Me2 = c.Me2 ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).M2 = c.M2 ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).Leaf = c.Leaf ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).lamEar = c.lamEar ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).lamG = c.lamG ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).mu2Lo = c.mu2Lo ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).mu2Hi = c.mu2Hi ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).mu3Lo = c.mu3Lo ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).mu3Hi = c.mu3Hi ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).mTau = c.mTau ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).gThrPrice = c.gThr ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).mAlphaList = c.mAlpha ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).dCoreByF = c.dCore ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).fLo = c.fLo ∧
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).fHi = c.fHi)
    (hEnvPTau : ∀ ti < tauAll.size, env.certPTau.getD ti 0 = (nkDm.pMap.getOpt (tauAll.getD ti default)).getD 0)
    (hEnvX : ∀ ti < tauAll.size, env.certX.getD ti 0 = c.X.getD ti 0)
    (hEnvY : ∀ ti < tauAll.size, env.certY.getD ti 0 = c.Y.getD ti 0)
    (hEnvZ : ∀ ti < tauAll.size, env.certZ.getD ti 0 = c.Z.getD ti 0)
    (hEnvXSz : env.certX.size = tauAll.size)
    (hEnvYSz : env.certY.size = tauAll.size)
    (hEnvZSz : env.certZ.size = tauAll.size)
    (hEnvFB : ∀ fk idx v, env.faceSlotOpt fk = some (idx, v) → env.faceBounds.getD idx 0 = v)
    (hCore :
      if (!c.useIc) = true then
        (((c.a == 0 || decide (c.fHi ≥ 1)) && !isD1Prune) = true →
          ∃ u : PUnit.{1},
            forIn (m := Except String) [0:tauAll.size] PUnit.unit (fun i0 _ => do
              forIn (m := Except String) [i0:tauAll.size] PUnit.unit (fun i1 _ => do
                forIn (m := Except String) [i1:tauAll.size] PUnit.unit (fun i2 _ => do
                  let t0 := tauAll[i0]!; let t1 := tauAll[i1]!; let t2 := tauAll[i2]!
                  let f :=
                    if c.a == 1 then
                      let mkDD (a b : Online.VKey) : Option Online.EKey × Int :=
                        let lo := if Online.cmpVKey a b == .gt then b else a
                        let hi := if Online.cmpVKey a b == .gt then a else b
                        (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if Online.cmpVKey a b == .lt then 1 else -1)
                      let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
                      Online.canonFKey Online.tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
                    else Online.canonFKey Online.tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
                  let some hv := Online.getF hMap f | throw "condB_miss"
                  if hv > (if 0 < c.fHi then c.Fd else c.Cs) + c.Z.getD i0 0 + c.Z.getD i1 0 + c.Z.getD i2 0 then throw "condB"
                  pure (ForInStep.yield PUnit.unit))
                pure (ForInStep.yield PUnit.unit))
              pure (ForInStep.yield PUnit.unit)) = Except.ok u) ∧
        forIn (m := Except String)
          (if c.d == 1 then
            (List.range (hiK - loK + 1)).toArray.map fun dt =>
              let tv := loK + dt
              (Online.mkV1 Online.tD (min tv p.degCap), tv, 0, 0)
          else
            (Online.legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
              if tauRaw.tag == Online.tD then
                if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
                else some (tauRaw, tv, bv, rv)
              else
                if tauRaw.a0 < p.degDMin then none
                else
                  let tc := Online.capTau p.degCap tauRaw
                  if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                    some (tc, tv, bv, rv)
                  else none)
          (PUnit.unit : PUnit.{1}) (fun (tau, tv, bv, rv) _ => do
            let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "condC_ti"
            let some pt := nkDm.pMap.getOpt tau | throw "condC_pt"
            let n23 := VoronoiK4.evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
            if VoronoiK2.upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
               2 * Int.ofNat bv * c.Y.getD ti 0 + Int.ofNat rv * c.Z.getD ti 0 + n23 > c.Dd then
              throw "condC"
            pure (ForInStep.yield PUnit.unit)) = Except.ok (PUnit.unit : PUnit.{1})
      else
        forIn (m := Except String) [0:c.fHi - c.fLo + 1] ({} : Online.OnlineStats) (fun df st => do
          let st' ← forIn (m := Except String)
            (if p.icLe == 1 then (List.range ((Int.ofNat c.K - c.kOff).toNat + 1)).toArray else #[(Int.ofNat c.K - c.kOff).toNat])
            st (fun kv st => do
              let st' ← forIn (m := Except String) (Online.enumerateIC p (c.fLo + df) kv) st (fun r st => do
                let some fSum := Online.sumFArr hMap r.dddFs | throw "ic_f"
                let lhs ← forIn (m := Except String) [0:c.d] fSum (fun i lhs => do
                  let tau := r.taus[i]!
                  let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "ic_ti"
                  let some pt := nkDm.pMap.getOpt tau | throw "ic_pt"
                  let tv := r.tVec[i]!; let bv := r.bVec[i]!
                  let n23 := VoronoiK4.evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
                  pure (ForInStep.yield (lhs + VoronoiK2.upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
                    2 * Int.ofNat bv * c.Y.getD ti 0 + n23)))
                if c.mTau then
                  let _ ← forIn (m := Except String) [0:c.mAlpha.size] PUnit.unit (fun ai _ => do
                    if Online.mAlphaAdmissible p.degCap ai r then
                      if lhs + c.mAlpha.getD ai 0 > c.dCore.getD df 0 then throw "ic_mtau"
                    pure (ForInStep.yield PUnit.unit))
                  pure (ForInStep.yield { st with nCoreRows := st.nCoreRows + 1 })
                else if lhs > c.dCore.getD df 0 then throw "ic_fail"
                else pure (ForInStep.yield { st with nCoreRows := st.nCoreRows + 1 }))
              pure (ForInStep.yield st'))
          pure (ForInStep.yield st')) = Except.ok st1) :
    (if env.c.useIc then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore env
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env) = true := by
  have hcUseIc : env.c.useIc = c.useIc := by rw [hEnvC]; rfl
  rw [hcUseIc]
  by_cases hic : c.useIc = true
  · simp only [hic, ↓reduceIte] at hCore ⊢
    have hIcBd := header_ic_guards hhdrOk hic
    have hIcRows := forIn_range0_except_ok_pure
      (fun df => ∀ kv ∈ (if p.icLe == 1 then (List.range ((Int.ofNat c.K - c.kOff).toNat + 1)).toArray else #[(Int.ofNat c.K - c.kOff).toNat]).toList,
        ∀ r ∈ (Online.enumerateIC p (c.fLo + df) kv).toList,
          ∃ row,
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreRowOf env (toKBICRow r) = some row ∧
            DiskCovering.N30.Lower.Energy.FlowDuality.checkK4IntCoreRow (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]) row = true)
      (fun df hdf stA => by
        dsimp only [Bind.bind, Except.bind]
        cases hkvL : forIn (m := Except String) (if p.icLe == 1 then (List.range ((Int.ofNat c.K - c.kOff).toNat + 1)).toArray else #[(Int.ofNat c.K - c.kOff).toNat]) stA _ with
        | error _ => trivial
        | ok stB =>
          simp only [pure, Except.pure]
          exact forIn_array_except_ok_pure _ (fun kv _ stC => by
            cases hRL : forIn (m := Except String) (Online.enumerateIC p (c.fLo + df) kv) stC _ with
            | error _ => trivial
            | ok stD =>
              simp only [pure, Except.pure]
              exact forIn_array_except_ok_pure _ (fun r hrMem stE => by
                cases hfs : Online.sumFArr hMap r.dddFs with
                | none => simp [throw, throwThe, MonadExceptOf.throw]
                | some fSum =>
                  dsimp only [Bind.bind, Except.bind]
                  cases hD : forIn (m := Except String) [0:c.d] fSum _ with
                  | error _ => trivial
                  | ok lhs =>
                    simp only [pure, Except.pure]
                    have hDinv := forIn_range0_state_push_eq hD
                      (fun i acc => ∃ specs : List DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec,
                        specs.length = i ∧
                        (List.range i).mapM (fun j => do
                          let tau := r.taus.getD j default
                          let ti ← env.getTauAllI (toKBVKey tau)
                          let _ ← env.dm.pMap.getOpt (toKBVKey tau)
                          some (⟨ti, r.tVec.getD j 0, r.bVec.getD j 0⟩ : DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec)) = some specs ∧
                        acc = fSum + specs.foldl (fun a sp =>
                          a + VoronoiK2.upperPiRat (-2 * env.certPTau.getD sp.tauIdx 0) env.c.den +
                            Int.ofNat sp.tVal * env.certX.getD sp.tauIdx 0 +
                            2 * Int.ofNat sp.bVal * env.certY.getD sp.tauIdx 0 +
                            DiskCovering.N30.Lower.Energy.FlowDuality.evalN23Term env.c.mu2Lo env.c.mu2Hi env.c.mu3Lo env.c.mu3Hi sp.tVal sp.bVal) 0)
                      ⟨[], rfl, rfl, by simp⟩
                      (fun i hi acc ⟨specs, hslen, hsm, hacc⟩ => by
                        dsimp only
                        cases hti : (tauAllIdx.getOpt r.taus[i]!).map Int.toNat with
                        | none => trivial
                        | some ti =>
                          dsimp only
                          cases hpt : nkDm.pMap.getOpt r.taus[i]! with
                          | none => trivial
                          | some pt =>
                            dsimp only
                            obtain ⟨htiKB, htiLt⟩ := hEnvTau _ _ (by simpa [array_getD_eq_getBang] using hti)
                            let sp : DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec := ⟨ti, r.tVec.getD i 0, r.bVec.getD i 0⟩
                            refine ⟨specs ++ [sp], by simp [hslen], ?_, ?_⟩
                            · rw [List.range_succ, List.mapM_append, hsm]
                              simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
                                htiKB, hdmP, array_getD_eq_getBang, hpt]; rfl
                            · rw [hacc, List.foldl_append, List.foldl_cons, List.foldl_nil,
                                hEnvPTau ti htiLt, hEnvX ti htiLt, hEnvY ti htiLt]
                              have hpt' : (nkDm.pMap.getOpt (tauAll.getD ti default)).getD 0 = pt := by
                                have htauSpec := (nk_buildSortedMap_spec htauIdx).2.2 r.taus[i]!
                                unfold assocLookup at htauSpec
                                have hfindT : ∀ n ≤ tauAll.size, ∀ v,
                                    assocLookupPrefix tauAll ((List.range tauAll.size).toArray.map Int.ofNat) n r.taus[i]! = some v →
                                    tauAll.getD v.toNat default = r.taus[i]! := by
                                  intro n; induction n with
                                  | zero => intro _ _ h; cases h
                                  | succ m ihm =>
                                    intro hm v h; rw [assocLookupPrefix_succ] at h
                                    by_cases hq : (tauAll.getD m default == r.taus[i]!) = true
                                    · simp only [hq, ↓reduceIte, Option.some.injEq] at h; subst h
                                      rw [array_getD_range_map (by omega)]; exact eq_of_beq hq
                                    · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte] at h
                                      exact ihm (by omega) v h
                                cases htv : tauAllIdx.getOpt r.taus[i]! with
                                | none => rw [htv] at hti; cases hti
                                | some vv =>
                                  rw [htv] at hti; simp only [Option.map_some, Option.some.injEq] at hti; subst hti
                                  rw [hfindT tauAll.size (Nat.le_refl _) vv (by rwa [← htauSpec]), hpt]; rfl
                              rw [hpt', evalN23Term_eq]
                              dsimp only [sp]
                              have hnatB : ∀ (a : Array Nat) (k : Nat), a.getD k 0 = a[k]! := fun a k => by
                                rw [Array.getElem!_eq_getD]; rfl
                              simp only [hEnvC, hnatB, toKBSliceCtx, upperPiRat_parity, Int.ofNat_eq_natCast]; omega)
                    obtain ⟨specs, _, hsm, hlhs⟩ := hDinv
                    obtain ⟨fIdxs, pIdxs, hresF, _⟩ := sumFArr_to_resolveFaceList hEnvFace hEnvPad hfs
                    have hsumMatch : ∀ (fl : List FKey) (fi pi : List Nat) (tot : Int),
                        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env fl = some (fi, pi, tot) →
                        (∀ f ∈ fl, f.tag ≠ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) →
                        fl.mapM (fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx) = some fi ∧
                        DiskCovering.N30.Lower.Energy.FlowDuality.sumBoundIdxs env.faceBounds fi = some tot := by
                      intro fl; induction fl with
                      | nil =>
                        intro fi pi tot h _
                        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList at h; cases h
                        exact ⟨rfl, rfl⟩
                      | cons f rest ihr =>
                        intro fi pi tot h hnp
                        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList at h
                        cases hr : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env rest with
                        | none => rw [hr] at h; cases h
                        | some tr =>
                          rw [hr] at h; dsimp only at h
                          have hne : (f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = false :=
                            beq_false_of_ne (hnp f (List.mem_cons_self ..))
                          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
                          cases hsl : env.faceSlotOpt f with
                          | none => rw [hsl] at h; cases h
                          | some pr =>
                            rw [hsl] at h; cases h
                            obtain ⟨hmpR, hsumR⟩ := ihr tr.1 tr.2.1 tr.2.2 hr (fun g hg => hnp g (List.mem_cons_of_mem _ hg))
                            have hbd : pr.1 < env.faceBounds.size ∧ env.faceBounds.getD pr.1 0 = pr.2 := by
                              unfold SliceEnv.faceSlotOpt at hsl
                              cases hg : env.faceIdxMap.getOpt f with
                              | none => rw [hg] at hsl; cases hsl
                              | some v =>
                                rw [hg] at hsl; simp only [Option.bind_eq_bind, Option.bind_some] at hsl
                                split_ifs at hsl with hb
                                · simp only [Option.some.injEq] at hsl
                                  subst hsl
                                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                                  exact ⟨hb.2, rfl⟩
                            refine ⟨by rw [List.mapM_cons, hsl, hmpR]; rfl, ?_⟩
                            unfold DiskCovering.N30.Lower.Energy.FlowDuality.sumBoundIdxs
                            simp only [show ¬ env.faceBounds.size ≤ pr.1 by omega, ↓reduceIte, hsumR, hbd.2]
                    have hnoP : ∀ f ∈ (r.dddFs.map toKBFKey).toList, f.tag ≠ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD := by
                      intro f hf
                      rw [Array.toList_map, List.mem_map] at hf
                      obtain ⟨fk, hfk, rfl⟩ := hf
                      exact enumerateIC_dddFs_ne_pad p (c.fLo + df) kv r hrMem fk hfk
                    obtain ⟨hfMapM, hFSumEq⟩ := hsumMatch _ fIdxs pIdxs fSum (by simpa [Array.toList_map] using hresF) hnoP
                    have hDSumEq : DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]) specs =
                        some (specs.foldl (fun a sp =>
                          a + VoronoiK2.upperPiRat (-2 * env.certPTau.getD sp.tauIdx 0) env.c.den +
                            Int.ofNat sp.tVal * env.certX.getD sp.tauIdx 0 +
                            2 * Int.ofNat sp.bVal * env.certY.getD sp.tauIdx 0 +
                            DiskCovering.N30.Lower.Energy.FlowDuality.evalN23Term env.c.mu2Lo env.c.mu2Hi env.c.mu3Lo env.c.mu3Hi sp.tVal sp.bVal) 0) := by
                      have hallSpecs : ∀ sp ∈ specs, sp.tauIdx < env.certPTau.size := by
                        have hauxM : ∀ (l : List Nat) (out : List DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec),
                            l.mapM (fun k => do
                              let tau := r.taus.getD k default
                              let ti ← env.getTauAllI (toKBVKey tau)
                              let _ ← env.dm.pMap.getOpt (toKBVKey tau)
                              some (⟨ti, r.tVec.getD k 0, r.bVec.getD k 0⟩ : DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec)) = some out →
                            ∀ sp' ∈ out, sp'.tauIdx < env.certPTau.size := by
                          intro l; induction l with
                          | nil => intro out h; cases h; intro _ hm; cases hm
                          | cons k rest ihj =>
                            intro out h; simp only [List.mapM_cons, Option.bind_eq_bind] at h
                            cases hg : env.getTauAllI (toKBVKey (r.taus.getD k default)) with
                            | none => rw [hg] at h; cases h
                            | some ti =>
                              cases hp' : env.dm.pMap.getOpt (toKBVKey (r.taus.getD k default)) with
                              | none =>
                                simp only [Array.getD_eq_getD_getElem?] at hg hp'
                                dsimp only [Option.bind, Bind.bind] at h
                                simp only [Array.getD_eq_getD_getElem?, hg, hp'] at h
                                cases h
                              | some pv =>
                                simp only [Array.getD_eq_getD_getElem?] at hg hp'
                                dsimp only [Option.bind, Bind.bind] at h
                                simp only [Array.getD_eq_getD_getElem?, hg, hp'] at h
                                simp only [← Array.getD_eq_getD_getElem?] at h
                                split at h
                                · cases h
                                · rename_i tl hr'
                                  simp only [pure, Option.some.injEq] at h
                                  subst h
                                  intro sp' hm
                                  rcases List.mem_cons.mp hm with rfl | htl
                                  · unfold SliceEnv.getTauAllI at hg
                                    cases hvv : env.tauAllIdx.getOpt _ with
                                    | none => rw [hvv] at hg; cases hg
                                    | some vv =>
                                      rw [hvv] at hg; simp only [Option.bind_eq_bind, Option.bind_some] at hg
                                      split_ifs at hg with hb
                                      · simp only [Option.some.injEq] at hg; subst hg
                                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                                        rw [hEnvPTauEq, Array.size_ofFn, ← Array.size_map (f := toKBVKey), ← hEnvTauAll]
                                        exact hb.2
                                  · exact ihj tl (by
                                      have hconv : List.mapM (m := Option) (fun k =>
                                        (env.getTauAllI (toKBVKey (r.taus.getD k default))).bind fun a =>
                                          (env.dm.pMap.getOpt (toKBVKey (r.taus.getD k default))).bind fun _ =>
                                            some ({ tauIdx := a, tVal := r.tVec.getD k 0, bVal := r.bVec.getD k 0 } : DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec)) rest = some tl := by
                                        rw [← hr']; congr 1
                                      exact hconv) sp' htl
                        exact hauxM (List.range c.d) specs hsm
                      have hgoL : ∀ (ls : List DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec) (acc : Int),
                          (∀ sp ∈ ls, sp.tauIdx < env.certPTau.size) →
                          (DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]) ls).map (acc + ·) =
                          some (ls.foldl (fun a sp =>
                            a + VoronoiK2.upperPiRat (-2 * env.certPTau.getD sp.tauIdx 0) env.c.den +
                              Int.ofNat sp.tVal * env.certX.getD sp.tauIdx 0 +
                              2 * Int.ofNat sp.bVal * env.certY.getD sp.tauIdx 0 +
                              DiskCovering.N30.Lower.Energy.FlowDuality.evalN23Term env.c.mu2Lo env.c.mu2Hi env.c.mu3Lo env.c.mu3Hi sp.tVal sp.bVal) acc) := by
                        intro ls; induction ls with
                        | nil => intro acc _; simp [DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs]
                        | cons sp rest ihl =>
                          intro acc hall
                          have htiOk : sp.tauIdx < env.certPTau.size := hall sp (List.mem_cons_self ..)
                          unfold DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs
                          have hsz : ¬ ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).pTau.size ≤ sp.tauIdx ||
                              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).X.size ≤ sp.tauIdx ||
                              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).Y.size ≤ sp.tauIdx) := by
                            have hPtSz : env.certPTau.size = tauAll.size := by rw [hEnvPTauEq]; simp
                            rw [show (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).pTau = env.certPTau from rfl,
                              show (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).X = env.certX from rfl,
                              show (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).Y = env.certY from rfl,
                              hPtSz, hEnvXSz, hEnvYSz]
                            rw [hPtSz] at htiOk
                            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                          have hrec := ihl (acc + (VoronoiK2.upperPiRat (-2 * env.certPTau.getD sp.tauIdx 0) env.c.den +
                            Int.ofNat sp.tVal * env.certX.getD sp.tauIdx 0 +
                            2 * Int.ofNat sp.bVal * env.certY.getD sp.tauIdx 0 +
                            DiskCovering.N30.Lower.Energy.FlowDuality.evalN23Term env.c.mu2Lo env.c.mu2Hi env.c.mu3Lo env.c.mu3Hi sp.tVal sp.bVal))
                            (fun sp' h' => hall sp' (List.mem_cons_of_mem _ h'))
                          simp only [hsz, Bool.false_eq_true, ↓reduceIte]
                          cases hev : DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]) rest with
                          | none => rw [hev] at hrec; cases hrec
                          | some rv =>
                            rw [hev] at hrec; simp only [Option.map_some, Option.some.injEq] at hrec ⊢
                            rw [List.foldl_cons, show ∀ x y z w : Int, acc + x + y + z + w = acc + (x + y + z + w) by intros; omega, ← hrec]
                            dsimp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv]
                            rw [upperPiRat_parity]; simp only [Int.ofNat_eq_natCast]; omega
                      have := hgoL specs 0 hallSpecs
                      cases hev : DiskCovering.N30.Lower.Energy.FlowDuality.evalK4DeepSpecs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]) specs with
                      | none => rw [hev] at this; cases this
                      | some rv => rw [hev] at this; simpa using this
                    have hfvEq : r.fv = c.fLo + df := enumerateIC_fv_eq p (c.fLo + df) kv r hrMem
                    let admAlphas : Array Nat :=
                      if c.mTau then ((List.range c.mAlpha.size).filter fun ai => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible p.degCap ai (toKBICRow r)).toArray
                      else #[]
                    let row : DiskCovering.N30.Lower.Energy.FlowDuality.K4IntCoreRow := ⟨r.fv, (toKBICRow r).toIntCoreTuple, fIdxs.toArray, specs.toArray, admAlphas⟩
                    have hrowEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreRowOf env (toKBICRow r) = some row := by
                      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreRowOf
                      have hfA : (toKBICRow r).dddFs.mapM (m := Option) (fun fk => do let (idx, _) ← env.faceSlotOpt fk; some idx) = some fIdxs.toArray := by
                        rw [Array.mapM_eq_mapM_toList]; simpa [toKBICRow, Function.comp_def] using congrArg (Option.map List.toArray) hfMapM
                      have hspA : (List.range env.c.d).toArray.mapM (m := Option) (fun i => do
                          let tau := (toKBICRow r).taus.getD i default
                          let ti ← env.getTauAllI tau
                          let _ ← env.dm.pMap.getOpt tau
                          some (⟨ti, (toKBICRow r).tVec.getD i 0, (toKBICRow r).bVec.getD i 0⟩ : DiskCovering.N30.Lower.Energy.FlowDuality.K4DeepSpec)) = some specs.toArray := by
                        rw [Array.mapM_eq_mapM_toList, List.toList_toArray]
                        simp only [hEnvC, toKBICRow, array_getD_map_def toKBVKey rfl, toKBSliceCtx]
                        change (List.toArray <$> List.mapM _ (List.range c.d)) = some specs.toArray
                        rw [hsm]; rfl
                      have hfA' : Array.mapM (m := Option) (fun fk => (env.faceSlotOpt fk).bind fun p => some p.1) (toKBICRow r).dddFs = some fIdxs.toArray := hfA
                      simp only [Option.bind_eq_bind, hfA', Option.bind_some, hEnvC, hEnvP, toKBSliceCtx, toKBAutoParams] at hspA ⊢
                      rw [hspA]; rfl
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdCoreB, hfLoB, hfHiB⟩ := hEnvBase #[]
                    by_cases hmt : c.mTau = true
                    · simp only [hmt, ↓reduceIte]
                      cases hmL : forIn (m := Except String) [0:c.mAlpha.size] () _ with
                      | error _ => trivial
                      | ok _ =>
                        refine ⟨row, hrowEq, ?_⟩
                        unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4IntCoreRow
                        simp only [row, hdCoreB, hfLoB, hfHiB,
                          hfvEq, show c.fLo ≤ c.fLo + df by omega, show c.fLo + df ≤ c.fHi by omega,
                          show c.fLo + df - c.fLo < c.dCore.size by omega,
                          decide_true, Bool.true_and,
                          show DiskCovering.N30.Lower.Energy.FlowDuality.sumBoundIdxs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).faceBounds fIdxs = some fSum from hFSumEq,
                          hDSumEq]
                        have hma := forIn_range0_except_ok_pure
                          (fun ai => Online.mAlphaAdmissible p.degCap ai r = true → lhs + c.mAlpha.getD ai 0 ≤ c.dCore.getD df 0)
                          (fun ai _ _ => by
                            have hgetD : ∀ (a : Array Int) (i : Nat), a[i]?.getD 0 = a.getD i 0 := fun a i => by
                              by_cases h : i < a.size <;> simp [Array.getD, h]
                            by_cases h1 : Online.mAlphaAdmissible p.degCap ai r = true
                            · simp only [h1, ↓reduceIte]
                              by_cases h2 : lhs + c.mAlpha.getD ai 0 > c.dCore.getD df 0
                              · simp only [show c.dCore.getD df 0 < lhs + c.mAlpha.getD ai 0 by omega, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                              · simp only [show ¬ (c.dCore.getD df 0 < lhs + c.mAlpha.getD ai 0) by omega, ↓reduceIte]
                                exact fun _ => le_of_not_gt h2
                            · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
                              exact False.elim)
                          hmL
                        have hAllA : ∀ ai ∈ admAlphas.toList, ai < c.mAlpha.size ∧ lhs + c.mAlpha.getD ai 0 - c.dCore.getD df 0 ≤ 0 := by
                          intro ai hai
                          simp only [admAlphas, hmt, ↓reduceIte, List.toList_toArray, List.mem_filter, List.mem_range] at hai
                          have hadm : Online.mAlphaAdmissible p.degCap ai r = true := by
                            rw [← mAlphaAdmissible_eq]; exact hai.2
                          exact ⟨hai.1, by have := hma ai hai.1 hadm; omega⟩
                        have hmAB : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).mAlphaList = c.mAlpha := (hEnvBase #[]).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        have hmTB : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).mTau = c.mTau := (hEnvBase #[]).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        simp only [hmAB, hmTB, hmt, ↓reduceIte, show c.fLo + df - c.fLo = df by omega, ← hlhs]
                        exact List.all_eq_true.mpr fun ai hai => by
                          have h := hAllA ai hai
                          have hgetD : ∀ (a : Array Int) (i : Nat), a[i]?.getD 0 = a.getD i 0 := fun a i => by
                            by_cases hi : i < a.size <;> simp [Array.getD, hi]
                          simp only [h.1, decide_true, Bool.true_and, decide_eq_true_eq]
                          omega
                    · simp only [Bool.eq_false_iff.mpr hmt, Bool.false_eq_true, ↓reduceIte]
                      by_cases hgt : lhs > c.dCore.getD df 0
                      · simp only [hgt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                      · simp only [hgt, ↓reduceIte]
                        refine ⟨row, hrowEq, ?_⟩
                        unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4IntCoreRow
                        have hmTB : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).mTau = c.mTau := (hEnvBase #[]).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        simp only [row, hdCoreB, hfLoB, hfHiB, hmTB,
                          hfvEq, show c.fLo ≤ c.fLo + df by omega, show c.fLo + df ≤ c.fHi by omega,

                          decide_true, Bool.true_and,
                          show DiskCovering.N30.Lower.Energy.FlowDuality.sumBoundIdxs (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]).faceBounds fIdxs = some fSum from hFSumEq,
                          hDSumEq, Bool.eq_false_iff.mpr hmt, Bool.false_eq_true, ↓reduceIte,
                          show c.fLo + df - c.fLo = df by omega, show df < c.dCore.size by omega,
                          decide_true, Bool.true_and, ← hlhs]
                        exact decide_eq_true (by have := le_of_not_gt hgt; omega)) hRL) hkvL) hCore
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineIntCore DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.intCoreItems
    refine streamAllOpt_of_forall fun rK hmem => ?_
    have hcUseIcT : (toKBSliceCtx c useIcLe).useIc = true := hic
    simp only [hEnvC, hEnvP, hcUseIcT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.mem_flatMap, List.mem_range] at hmem
    obtain ⟨df, hdf, kv, hkv, hrM⟩ := hmem
    have hkvA : kv ∈ (if p.icLe == 1 then (List.range ((Int.ofNat c.K - c.kOff).toNat + 1)).toArray else #[(Int.ofNat c.K - c.kOff).toNat]).toList := by
      by_cases hle : (p.icLe == 1) = true
      · simp only [hle, toKBAutoParams, ↓reduceIte, List.toList_toArray, List.mem_range] at hkv ⊢; simpa [toKBSliceCtx] using hkv
      · simp only [toKBAutoParams, Bool.eq_false_iff.mpr hle, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hkv ⊢; simpa [toKBSliceCtx] using hkv
    rw [enumerateIC_eq, Array.toList_map, List.mem_map] at hrM
    obtain ⟨r, hr, rfl⟩ := hrM
    exact hIcRows df hdf kv hkvA r hr
  · simp only [hic, Bool.false_eq_true, ↓reduceIte] at hCore ⊢
    rw [Bool.and_eq_true]
    obtain ⟨hCondB_raw, hCondC_raw⟩ := hCore
    have hCondB_ok : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB env = true := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondB
      refine streamAllOpt_of_forall fun ⟨i0, i1, i2⟩ hmem => ?_
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condBItems at hmem
      have hcUseIcF : env.c.useIc = false := by rw [hEnvC]; exact Bool.eq_false_iff.mpr hic
      simp only [hEnvC, hEnvTauAll] at hmem
      split_ifs at hmem with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hcondNK : (c.a == 0 || c.fHi ≥ 1) = true ∧ isD1Prune = false := by
          exact ⟨hcond.1.2, by simpa [hEnvIsD1] using hcond.2⟩
        obtain ⟨_, hCondB_ok0⟩ := hCondB_raw (by simp [hcondNK.1, hcondNK.2])
        simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
        obtain ⟨i0', hi0', i1', hdi1', di2', hdi2', heq⟩ := hmem
        cases heq
        rw [Array.size_map] at hi0' hdi1' hdi2'
        have h0 : i0 < tauAll.size := hi0'
        have h1 : i0 ≤ i0 + i1' := by omega
        have h1' : i0 + i1' < tauAll.size := by omega
        have h2 : i0 + i1' ≤ i0 + i1' + di2' := by omega
        have h2' : i0 + i1' + di2' < tauAll.size := by omega
        have hI0 : ∀ j0 < tauAll.size, ∀ j1, j0 ≤ j1 → j1 < tauAll.size → ∀ j2, j1 ≤ j2 → j2 < tauAll.size →
            ∃ hv, hMap.getOpt (nkMkDDDFace c.a tauAll[j0]! tauAll[j1]! tauAll[j2]!) = some hv ∧
              hv ≤ (if 0 < c.fHi then c.Fd else c.Cs) + c.Z.getD j0 0 + c.Z.getD j1 0 + c.Z.getD j2 0 := by
          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hCondB_ok0
          have hmem0 : ∀ j0 < tauAll.size, j0 ∈ List.range' ([:tauAll.size] : Std.Legacy.Range).start
              ([:tauAll.size] : Std.Legacy.Range).size ([:tauAll.size] : Std.Legacy.Range).step := by
            intro j0 hj0; simp only [Std.Legacy.Range.size, List.mem_range']; exact ⟨j0, by omega, by omega⟩
          have h0_eq : List.range' ([:tauAll.size] : Std.Legacy.Range).start
              ([:tauAll.size] : Std.Legacy.Range).size ([:tauAll.size] : Std.Legacy.Range).step = List.range tauAll.size := by
            simp [Std.Legacy.Range.size, List.range'_eq_map_range]
          rw [h0_eq] at hCondB_ok0
          intro j0 hj0
          refine forIn_list_except_ok_pure_simple (σ := PUnit.{1}) (s0 := PUnit.unit)
            (fun j0' => ∀ j1, j0' ≤ j1 → j1 < tauAll.size → ∀ j2, j1 ≤ j2 → j2 < tauAll.size →
              ∃ hv, hMap.getOpt (nkMkDDDFace c.a tauAll[j0']! tauAll[j1]! tauAll[j2]!) = some hv ∧
                hv ≤ (if 0 < c.fHi then c.Fd else c.Cs) + c.Z.getD j0' 0 + c.Z.getD j1 0 + c.Z.getD j2 0)
            (fun j0' hj0' _ => ?_) hCondB_ok0 j0 (List.mem_range.mpr hj0)
          cases hL1 : forIn (m := Except String) [j0':tauAll.size] PUnit.unit _ with
          | error _ => trivial
          | ok _ =>
            simp only [pure, Except.pure]
            refine forIn_range_except_ok_pure (σ := PUnit) _ (fun j1 h1a h1b _ => ?_) hL1
            cases hL2 : forIn (m := Except String) [j1:tauAll.size] PUnit.unit _ with
            | error _ => trivial
            | ok _ =>
              simp only [pure, Except.pure]
              refine forIn_range_except_ok_pure (σ := PUnit) _ (fun j2 h2a h2b _ => ?_) hL2
              have hgetF_eq : Online.getF hMap (if (c.a == 1) = true then
                    Online.canonFKey Online.tDDD
                      ⟨tauAll[j0']!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .gt) = true then tauAll[j2]! else tauAll[j1]!)) (.vtx (if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .gt) = true then tauAll[j1]! else tauAll[j2]!))), if (tauAll[j1]! == tauAll[j2]!) = true then 0 else if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .lt) = true then 1 else -1⟩
                      ⟨tauAll[j1]!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .gt) = true then tauAll[j0']! else tauAll[j2]!)) (.vtx (if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .gt) = true then tauAll[j2]! else tauAll[j0']!))), if (tauAll[j2]! == tauAll[j0']!) = true then 0 else if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .lt) = true then 1 else -1⟩
                      ⟨tauAll[j2]!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .gt) = true then tauAll[j1]! else tauAll[j0']!)) (.vtx (if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .gt) = true then tauAll[j0']! else tauAll[j1]!))), if (tauAll[j0']! == tauAll[j1]!) = true then 0 else if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .lt) = true then 1 else -1⟩
                  else Online.canonFKey Online.tDDD ⟨tauAll[j0']!, none, 0⟩ ⟨tauAll[j1]!, none, 0⟩ ⟨tauAll[j2]!, none, 0⟩) =
                  hMap.getOpt (nkMkDDDFace c.a tauAll[j0']! tauAll[j1]! tauAll[j2]!) := rfl
              cases hg : hMap.getOpt (nkMkDDDFace c.a tauAll[j0']! tauAll[j1]! tauAll[j2]!) with
              | none =>
                have hg' : Online.getF hMap (if (c.a == 1) = true then
                    Online.canonFKey Online.tDDD
                      ⟨tauAll[j0']!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .gt) = true then tauAll[j2]! else tauAll[j1]!)) (.vtx (if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .gt) = true then tauAll[j1]! else tauAll[j2]!))), if (tauAll[j1]! == tauAll[j2]!) = true then 0 else if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .lt) = true then 1 else -1⟩
                      ⟨tauAll[j1]!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .gt) = true then tauAll[j0']! else tauAll[j2]!)) (.vtx (if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .gt) = true then tauAll[j2]! else tauAll[j0']!))), if (tauAll[j2]! == tauAll[j0']!) = true then 0 else if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .lt) = true then 1 else -1⟩
                      ⟨tauAll[j2]!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .gt) = true then tauAll[j1]! else tauAll[j0']!)) (.vtx (if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .gt) = true then tauAll[j0']! else tauAll[j1]!))), if (tauAll[j0']! == tauAll[j1]!) = true then 0 else if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .lt) = true then 1 else -1⟩
                  else Online.canonFKey Online.tDDD ⟨tauAll[j0']!, none, 0⟩ ⟨tauAll[j1]!, none, 0⟩ ⟨tauAll[j2]!, none, 0⟩) = none := hg
                rw [hg']; simp only [throw, throwThe, MonadExceptOf.throw]
              | some hv =>
                have hg' : Online.getF hMap (if (c.a == 1) = true then
                    Online.canonFKey Online.tDDD
                      ⟨tauAll[j0']!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .gt) = true then tauAll[j2]! else tauAll[j1]!)) (.vtx (if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .gt) = true then tauAll[j1]! else tauAll[j2]!))), if (tauAll[j1]! == tauAll[j2]!) = true then 0 else if (Online.cmpVKey tauAll[j1]! tauAll[j2]! == .lt) = true then 1 else -1⟩
                      ⟨tauAll[j1]!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .gt) = true then tauAll[j0']! else tauAll[j2]!)) (.vtx (if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .gt) = true then tauAll[j2]! else tauAll[j0']!))), if (tauAll[j2]! == tauAll[j0']!) = true then 0 else if (Online.cmpVKey tauAll[j2]! tauAll[j0']! == .lt) = true then 1 else -1⟩
                      ⟨tauAll[j2]!, some (Online.mkE2 Online.tDD (.vtx (if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .gt) = true then tauAll[j1]! else tauAll[j0']!)) (.vtx (if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .gt) = true then tauAll[j0']! else tauAll[j1]!))), if (tauAll[j0']! == tauAll[j1]!) = true then 0 else if (Online.cmpVKey tauAll[j0']! tauAll[j1]! == .lt) = true then 1 else -1⟩
                  else Online.canonFKey Online.tDDD ⟨tauAll[j0']!, none, 0⟩ ⟨tauAll[j1]!, none, 0⟩ ⟨tauAll[j2]!, none, 0⟩) = some hv := hg
                rw [hg']; dsimp only
                by_cases hfh : 0 < c.fHi
                · simp only [hfh, ↓reduceIte]
                  by_cases hgt : hv > c.Fd + c.Z.getD j0' 0 + c.Z.getD j1 0 + c.Z.getD j2 0
                  · simp only [hgt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
                  · simp only [hgt, ↓reduceIte, pure, Except.pure]; exact ⟨hv, rfl, by omega⟩
                · simp only [hfh, ↓reduceIte]
                  by_cases hgt : hv > c.Cs + c.Z.getD j0' 0 + c.Z.getD j1 0 + c.Z.getD j2 0
                  · simp only [hgt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
                  · simp only [hgt, ↓reduceIte, pure, Except.pure]; exact ⟨hv, rfl, by omega⟩
        obtain ⟨hv, hfg, hle⟩ := hI0 i0 h0 (i0 + i1') h1 h1' (i0 + i1' + di2') h2 h2'
        have hfEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace env.c.a (env.tauAll.getD i0 default)
            (env.tauAll.getD (i0 + i1') default) (env.tauAll.getD (i0 + i1' + di2') default) =
            toKBFKey (nkMkDDDFace c.a tauAll[i0]! tauAll[i0 + i1']! tauAll[i0 + i1' + di2']!) := by
          simp only [hEnvC, hEnvTauAll, array_getD_map_def toKBVKey rfl, array_getD_eq_getBang]
          exact mkDDDFace_eq c.a _ _ _
        obtain ⟨fIdx, hslot⟩ := hEnvFace _ hv (by
          have h := mkDDDFace_ne_pad c.a tauAll[i0]! tauAll[i0 + i1']! tauAll[i0 + i1' + di2']!
          rw [mkDDDFace_eq] at h; exact h) hfg
        refine ⟨⟨i0, i0 + i1', i0 + i1' + di2', fIdx⟩, ?_, ?_⟩
        · unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condBRowOf; simp only [hfEq, hslot]; rfl
        · unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4CondB
          have hfLt : fIdx < env.faceBounds.size := by
            unfold SliceEnv.faceSlotOpt at hslot
            cases hm : env.faceIdxMap.getOpt _ with
            | none => rw [hm] at hslot; cases hslot
            | some vv =>
              rw [hm] at hslot; simp only [Option.bind_eq_bind, Option.bind_some] at hslot
              split_ifs at hslot with hb
              · simp only [Option.some.injEq, Prod.mk.injEq] at hslot
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                exact hslot.1 ▸ hb.2
          simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv, hEnvC, toKBSliceCtx, hfLt, hEnvZSz, h0, h1', h2',
            decide_true, Bool.true_and,
            hEnvFB _ fIdx hv hslot, hEnvZ i0 h0, hEnvZ (i0 + i1') h1', hEnvZ (i0 + i1' + di2') h2']
          exact decide_eq_true (by
            by_cases hfh : 0 < c.fHi
            · simp only [hfh, ↓reduceIte] at hle ⊢; omega
            · simp only [hfh, ↓reduceIte] at hle ⊢; omega)
      · cases hmem
    have hCondC_ok : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC env = true := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkOnlineCondC
      refine streamAllOpt_of_forall fun ⟨tauK, tv, bv, rv⟩ hmem => ?_
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCItems at hmem
      simp only [hEnvC, hEnvP] at hmem
      have hC_eq :
          (if c.d == 1 then
            (List.range (hiK - loK + 1)).map fun dt =>
              let tv := loK + dt; (toKBVKey (Online.mkV1 Online.tD (min tv p.degCap)), tv, 0, 0)
          else
            ((Online.legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
              if tauRaw.tag == Online.tD then
                if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
                else some (tauRaw, tv, bv, rv)
              else
                if tauRaw.a0 < p.degDMin then none
                else
                  let tc := Online.capTau p.degCap tauRaw
                  if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                    some (tc, tv, bv, rv)
                  else none).toList.map fun (t, a, b, d') => (toKBVKey t, a, b, d')) =
          (if c.d == 1 then
            (List.range (hiK - loK + 1)).map fun dt =>
              let tv := loK + dt; (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min tv p.degCap), tv, 0, 0)
          else
            ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
              if tauRaw.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD then
                if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
                else some (tauRaw, tv, bv, rv)
              else
                if tauRaw.a0 < p.degDMin then none
                else
                  let tc := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau p.degCap tauRaw
                  if (env.tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                    some (tc, tv, bv, rv)
                  else none).toList) := by
        split_ifs
        · rfl
        · rw [legalTbrTuples_eq]; simp only [Array.toList_filterMap, Array.toList_map, List.filterMap_map, List.map_filterMap]
          congr 1; funext ⟨tauRaw, a, b, d'⟩
          dsimp only [toKBVKey, Function.comp_def]
          by_cases ht : (tauRaw.tag == Online.tD) = true
          · rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD = Online.tD from rfl]
            simp only [ht, ↓reduceIte]
            by_cases hbad : (decide (tauRaw.a0 < p.degDMin) || decide (p.degDMax > 0) && decide (tauRaw.a0 > p.degDMax)) = true
            · simp only [hbad, ↓reduceIte, Option.map_none]
            · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte, Option.map_some]
          · have htf := Bool.eq_false_iff.mpr ht
            rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD = Online.tD from rfl]
            simp only [htf, Bool.false_eq_true, ↓reduceIte]
            by_cases hmin : tauRaw.a0 < p.degDMin
            · simp only [hmin, ↓reduceIte, Option.map_none]
            · simp only [hmin, ↓reduceIte]
              have hcap : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau p.degCap { tag := tauRaw.tag, arity := tauRaw.arity, a0 := tauRaw.a0, a1 := tauRaw.a1 } =
                  toKBVKey (Online.capTau p.degCap tauRaw) := capTau_eq p.degCap tauRaw
              rw [hcap, hTauEq]
              have hcondEq : ((tauAllIdx.getOpt (Online.capTau p.degCap tauRaw)).isSome &&
                  (p.degDMax == 0 || decide ((toKBVKey (Online.capTau p.degCap tauRaw)).a0 ≤ p.degDMax))) =
                  ((tauAllIdx.getOpt (Online.capTau p.degCap tauRaw)).isSome &&
                  (p.degDMax == 0 || decide ((Online.capTau p.degCap tauRaw).a0 ≤ p.degDMax))) := by
                cases h1 : (tauAllIdx.getOpt (Online.capTau p.degCap tauRaw)).isSome <;>
                  cases h2 : (p.degDMax == 0) <;>
                  by_cases h3 : (Online.capTau p.degCap tauRaw).a0 ≤ p.degDMax <;>
                  simp [h3, toKBVKey]
              rw [hcondEq]
              by_cases hkeep : ((tauAllIdx.getOpt (Online.capTau p.degCap tauRaw)).isSome &&
                  (p.degDMax == 0 || decide ((Online.capTau p.degCap tauRaw).a0 ≤ p.degDMax))) = true
              · simp only [hkeep, ↓reduceIte, Option.map_some, toKBVKey]
              · simp only [Bool.eq_false_iff.mpr hkeep, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      have hC_eq' := hC_eq.symm
      have hmem' : (tauK, tv, bv, rv) ∈
          (if (c.d == 1) = true then
            (List.range (hiK - loK + 1)).map fun dt =>
              let tv := loK + dt; (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min tv p.degCap), tv, 0, 0)
          else
            ((DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
              if tauRaw.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD then
                if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
                else some (tauRaw, tv, bv, rv)
              else
                if tauRaw.a0 < p.degDMin then none
                else
                  let tc := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau p.degCap tauRaw
                  if (env.tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                    some (tc, tv, bv, rv)
                  else none).toList) := by
        simpa only [toKBSliceCtx, toKBAutoParams, hic, Bool.false_eq_true, ↓reduceIte, ← hloK, ← hhiK] using hmem
      rw [hC_eq'] at hmem'
      rename_i hmem_unused
      have hmem := hmem'
      have hC_src : ∃ tau : Online.VKey, tauK = toKBVKey tau ∧
          (tau, tv, bv, rv) ∈ (if c.d == 1 then
            (List.range (hiK - loK + 1)).toArray.map fun dt =>
              let tv := loK + dt; (Online.mkV1 Online.tD (min tv p.degCap), tv, 0, 0)
          else
            (Online.legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
              if tauRaw.tag == Online.tD then
                if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
                else some (tauRaw, tv, bv, rv)
              else
                if tauRaw.a0 < p.degDMin then none
                else
                  let tc := Online.capTau p.degCap tauRaw
                  if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                    some (tc, tv, bv, rv)
                  else none).toList := by
        split_ifs at hmem ⊢
        · simp only [List.mem_map, List.mem_range] at hmem; obtain ⟨dt, hdt, heq⟩ := hmem; cases heq
          exact ⟨_, rfl, by rw [Array.toList_map, List.toList_toArray, List.mem_map]; exact ⟨dt, List.mem_range.mpr hdt, rfl⟩⟩
        · simp only [List.mem_map] at hmem; obtain ⟨⟨t, a, b, d'⟩, hmem2, heq⟩ := hmem; cases heq
          refine ⟨t, rfl, ?_⟩
          rw [Array.toList_filterMap] at hmem2 ⊢
          simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hmem2
      obtain ⟨tau, rfl, hmemNK⟩ := hC_src
      have hCok := forIn_array_except_ok_pure (σ := PUnit.{1})
        (s0 := PUnit.unit)
        (a := if c.d == 1 then
            (List.range (hiK - loK + 1)).toArray.map fun dt =>
              let tv := loK + dt
              (Online.mkV1 Online.tD (min tv p.degCap), tv, 0, 0)
          else
            (Online.legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
              if tauRaw.tag == Online.tD then
                if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
                else some (tauRaw, tv, bv, rv)
              else
                if tauRaw.a0 < p.degDMin then none
                else
                  let tc := Online.capTau p.degCap tauRaw
                  if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                    some (tc, tv, bv, rv)
                  else none)
        (fun it : Online.VKey × Nat × Nat × Nat =>
          ∃ ti pt, (tauAllIdx.getOpt it.1).map Int.toNat = some ti ∧
            nkDm.pMap.getOpt it.1 = some pt ∧
            VoronoiK2.upperPiRat (-2 * pt) c.den + Int.ofNat it.2.1 * c.X.getD ti 0 +
              2 * Int.ofNat it.2.2.1 * c.Y.getD ti 0 + Int.ofNat it.2.2.2 * c.Z.getD ti 0 +
              VoronoiK4.evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi it.2.1 it.2.2.1 ≤ c.Dd)
        (fun ⟨t, a, b, d'⟩ _ _ => by
          cases hti : (tauAllIdx.getOpt t).map Int.toNat with
          | none => simp only [throw, throwThe, MonadExceptOf.throw]
          | some ti =>
            cases hpt : nkDm.pMap.getOpt t with
            | none => simp only [throw, throwThe, MonadExceptOf.throw]
            | some pt =>
              simp only
              split_ifs with hgt
              · simp only [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
              · dsimp only [Pure.pure, Except.pure]
                exact ⟨ti, pt, rfl, rfl, by omega⟩)
        hCondC_raw (tau, tv, bv, rv) hmemNK
      obtain ⟨ti, pt, hti, hpt, hle⟩ := hCok
      obtain ⟨htiKB, htiLt⟩ := hEnvTau tau ti hti
      have htauMatch : tauAll.getD ti default = tau := by
        have htauSpec := (nk_buildSortedMap_spec htauIdx).2.2 tau
        have hfindT : ∀ n ≤ tauAll.size, ∀ v,
            assocLookupPrefix tauAll ((List.range tauAll.size).toArray.map Int.ofNat) n tau = some v →
            tauAll.getD v.toNat default = tau := by
          intro n; induction n with
          | zero => intro _ _ h; cases h
          | succ m ihm =>
            intro hm v h; rw [assocLookupPrefix_succ] at h
            by_cases hq : (tauAll.getD m default == tau) = true
            · simp only [hq, ↓reduceIte, Option.some.injEq] at h; subst h
              rw [array_getD_range_map (by omega)]; exact eq_of_beq hq
            · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte] at h
              exact ihm (by omega) v h
        cases htv : tauAllIdx.getOpt tau with
        | none => rw [htv] at hti; cases hti
        | some vv =>
          rw [htv] at hti; simp only [Option.map_some, Option.some.injEq] at hti; subst hti
          unfold assocLookup at htauSpec
          exact hfindT tauAll.size (Nat.le_refl _) vv (by rwa [← htauSpec])
      refine ⟨⟨ti, tv, bv, rv⟩, ?_, ?_⟩
      · unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.condCRowOf; simp [htiKB, hdmP, hpt]
      · unfold DiskCovering.N30.Lower.Energy.FlowDuality.checkK4CondC
        have hPTauSz : env.certPTau.size = tauAll.size := by simp [hEnvPTauEq]
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv, hEnvC, toKBSliceCtx,
          hPTauSz, hEnvXSz, hEnvYSz, hEnvZSz, htiLt, decide_true, Bool.true_and,
          hEnvPTau ti htiLt, hEnvX ti htiLt, hEnvY ti htiLt, hEnvZ ti htiLt,
          htauMatch, hpt, Option.getD_some, evalN23Term_eq]
        exact decide_eq_true (by rw [← upperPiRat_parity]; simp only [Int.ofNat_eq_natCast] at hle; omega)
    exact ⟨hCondB_ok, hCondC_ok⟩

private theorem a1_pb_pair_snd {nQ : Nat} {halfNeg negInf w : Int} {pi0 : Array Int}
    {q1 q2 : Nat} {xs : List Nat} {st0 : Online.OnlineStats} {a0 : Array Int}
    {res : Online.OnlineStats × Array Int}
    (h : forIn (m := Except String) xs (st0, a0) (fun pb x =>
      if pi0.getD (pb * nQ + q1) 0 + w ≤ halfNeg then Except.error "a1_underflow"
      else if (decide (x.2.getD (pb * nQ + q2) negInf ≤ halfNeg) ||
               decide (x.2.getD (pb * nQ + q2) negInf < pi0.getD (pb * nQ + q1) 0 + w)) = true then
        Except.ok (ForInStep.yield ({ x.1 with nEdges := x.1.nEdges + 1 }, x.2.set! (pb * nQ + q2) (pi0.getD (pb * nQ + q1) 0 + w)))
      else Except.ok (ForInStep.yield ({ x.1 with nEdges := x.1.nEdges + 1 }, x.2))) = .ok res) :
    forIn (m := Except String) xs a0 (fun pb arr => do
      let nv := pi0.getD (pb * nQ + q1) 0 + w
      if nv ≤ halfNeg then throw "a1_underflow"
      let idx1 := pb * nQ + q2
      let cur := arr.getD idx1 negInf
      pure (ForInStep.yield (if cur ≤ halfNeg || cur < nv then arr.set! idx1 nv else arr))) = .ok res.2 := by
  induction xs generalizing st0 a0 with
  | nil => cases h; rfl
  | cons pb rest ih =>
    rw [List.forIn_cons] at h ⊢
    dsimp only [Bind.bind, Except.bind, pure, Except.pure] at h ⊢
    by_cases hnv : pi0.getD (pb * nQ + q1) 0 + w ≤ halfNeg
    · simp only [hnv, ↓reduceIte] at h; cases h
    · by_cases hlt : (decide (a0.getD (pb * nQ + q2) negInf ≤ halfNeg) ||
                      decide (a0.getD (pb * nQ + q2) negInf < pi0.getD (pb * nQ + q1) 0 + w)) = true
      · simp only [hnv, hlt, ↓reduceIte] at h ⊢; exact ih h
      · simp only [hnv, Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih h

theorem a1Relax_of_nk
    {env : SliceEnv} {nkDm : Online.DonorMaps} {p : Online.AutoParams}
    {isD1Prune useIcLe : Bool} {tauBnd activeTaus : Array Online.VKey}
    {activeTau : Online.VKey → Bool} {tauAll : Array Online.VKey}
    {sigs : Array Online.DPState} {gbs : Array Nat} {keptQBs : Array (Online.DPState × Online.VKey × Nat)}
    {nP nQ nPB : Nat} {halfNeg negInf : Int} {pairs : Array (Nat × Nat)}
    {c : Online.SliceCtx} {hMap : Online.FastMap Online.FKey} {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey} {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {pi0 pi1 : Array Int} {st2 st2' : Online.OnlineStats}
    (hEnvC : env.c = toKBSliceCtx c useIcLe)
    (hEnvP : env.p = toKBAutoParams p)
    (hEnvSigs : env.sigs = sigs.map toKBDPState)
    (hEnvIsD1 : env.isD1Prune = isD1Prune)
    (hEnvGbs : env.gbs = gbs)
    (hEnvTauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hEnvActiveTaus : env.activeTaus = activeTaus.map toKBVKey)
    (hEnvPi0 : env.pi0 = pi0)
    (hdmP : ∀ k, env.dm.pMap.getOpt (toKBVKey k) = nkDm.pMap.getOpt k)
    (_hActTausKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf (toKBAutoParams p) = activeTaus.map toKBVKey)
    (hEnvAct : activeTau = fun t => if !isD1Prune then true else activeTaus.any (· == t))
    (hIsD1 : isD1Prune = (p.d == 1 && p.pruneD1))
    (hPairs : pairs = Online.getPairs c.e1 c.e2 c.a)
    (hcPairs : c.pairs = pairs)
    (hnP : nP = pairs.size)
    (hEnvNL : env.nL = nPB * nQ)
    (hNegInf : c.negInf = negInf)
    (hNegInfEq : negInf = halfNeg * 2)
    (hHalfNeg : c.halfNeg = halfNeg)
    (hcNQ : c.nQ = nQ)
    (hcNP : c.nP = nP)
    (hnPB_eq : nPB = if c.useN3 then 2 else 1)
    (hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvBnd : ∀ sp v, cMap.getOpt sp = some v → ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    (hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hEnvQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb → env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < keptQBs.size)
    (hEnvQBLt : ∀ qb, qb < keptQBs.size → ∀ pi, pi < nP → qb * nP + pi < nQ)
    (hA1Loop : forIn (m := Except String) sigs (st2, Array.replicate (nPB * nQ) negInf) (fun s (st, pi1) => do
      if isD1Prune && s.xb != 0 then return ForInStep.yield (st, pi1)
      if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then return ForInStep.yield (st, pi1)
      let sv := if c.a == 1 then s.sv else s.svStd
      let some psv := nkDm.pMap.getOpt sv | throw "a1_psv"
      let svPi := VoronoiK2.upperPiRat (-2 * psv) c.den
      let (st', pi1') ← forIn (m := Except String) gbs (st, pi1) fun gbP (st, pi1) => do
        if c.a == 1 && s.isLp && gbP == 3 then return ForInStep.yield (st, pi1)
        let (st', pi1') ← forIn (m := Except String) gbs (st, pi1) fun gbN (st, pi1) => do
          if c.a == 1 && s.isLp && gbN == 3 then return ForInStep.yield (st, pi1)
          let (fsBase, bsAll, pats, gCnt, lfCnt) :=
            if c.a == 1 then
              let (fs, bsL, padOpt, bsR) := Online.sooFanLp s gbP gbN
              match padOpt with
              | some bp => (fs, (bsL.push bp) ++ bsR, Online.expandLpPats bsL.size bsR.size c.e1 c.e2, 1 + s.gL + s.gR, 1)
              | none => (fs, bsL, Online.expandNormPats bsL.size c.e1 c.e2 1, s.g, 0)
            else
              let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
              let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
              let (fs, bs) := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
              (fs, bs, Online.expandNormPats bs.size c.e1 c.e2 0, s.g, 0)
          let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
          let (st', pi1') ← forIn (m := Except String) pats (st, pi1) fun pat (st, pi1) => do
            let some fSum := Online.sumFArrOO hMap p.ooCutSep 0 fsBase bsAll pat | throw "a1_f"
            let some bSum := Online.sumBPat cMap p.ooCutSep bsAll pat | throw "a1_b"
            let pLi := Online.pairIdxOf pairs pat.pL
            let pRi := Online.pairIdxOf pairs pat.pR
            let (st', pi1') ← forIn (m := Except String) tauBnd (st, pi1) fun tau (st, pi1) => do
              if !activeTau tau then return ForInStep.yield (st, pi1)
              let some _ := (tauAllIdx.getOpt tau).map Int.toNat | throw "a1_ti"
              let some q1b := (qbMap.getOpt (s, tau, gbP)).map Int.toNat | throw "a1_q1"
              let some q2b := (qbMap.getOpt (s, tau, gbN)).map Int.toNat | throw "a1_q2"
              let mCost :=
                if c.mTau && pat.nc1 == 1 then
                  c.mAlpha.getD (Online.mAlphaIndex p tau (if s.xb == 0 then 1 else 0)) 0
                else Int.ofNat pat.nc1 * c.M
              let w := svPi + fSum + bSum + gBonus -
                (c.A + Int.ofNat gCnt * c.Bp + Int.ofNat lfCnt * c.Leaf + mCost + Int.ofNat pat.nc2 * c.Me2)
              let q1 := q1b * nP + pLi
              let q2 := q2b * nP + pRi
              let (st', pi1') ← forIn (m := Except String) [0:nPB] (st, pi1) fun pb (st, pi1) => do
                let nv := pi0.getD (pb * nQ + q1) 0 + w
                if nv ≤ halfNeg then throw "a1_underflow"
                let idx1 := pb * nQ + q2
                let cur := pi1.getD idx1 negInf
                let pi1 ← if cur ≤ halfNeg || cur < nv then pure (pi1.set! idx1 nv) else pure pi1
                pure (ForInStep.yield ({ st with nEdges := st.nEdges + 1 }, pi1))
              pure (ForInStep.yield (st', pi1'))
            pure (ForInStep.yield (st', pi1'))
          pure (ForInStep.yield (st', pi1'))
        pure (ForInStep.yield (st', pi1'))
      pure (ForInStep.yield (st', pi1'))) = Except.ok (st2', pi1)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 env.nL env.c.halfNeg env.pi0
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env)
      (Array.replicate env.nL env.c.negInf) = some pi1 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamRelaxA1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1Items
  simp only [hEnvC, toKBSliceCtx, hEnvP, hEnvSigs, hEnvGbs, hEnvTauBnd, hEnvActiveTaus, hEnvPi0, Array.toList_map,
    list_filter_map_eq toKBVKey activeTau _ (fun t => by rw [hEnvAct, hIsD1]; exact isActiveTau_eq p activeTaus t),
    List.flatMap_map]
  rw [hEnvNL, hEnvIsD1]; simp only [hNegInf, hHalfNeg]
  rw [← Array.forIn_toList] at hA1Loop
  rw [foldlM_flatMap]
  have hS := forIn_list_except_step_inv
    (fun pre (cur : Online.OnlineStats × Array Int) => (pre.map toKBDPState).foldlM (init := Array.replicate (nPB * nQ) negInf) (fun arr s =>
      (if isD1Prune && s.xb != 0 || (toKBAutoParams p).reg == 0 && (if (toKBAutoParams p).a == 1 then s.xb < 1 else s.g < 1)
       then [] else
        gbs.toList.flatMap fun gbP =>
          if c.a == 1 && s.isLp && gbP == 3 then []
          else gbs.toList.flatMap fun gbN =>
            if c.a == 1 && s.isLp && gbN == 3 then []
            else
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf env s gbP gbN).2.2.1.toList.flatMap fun pat =>
                (tauBnd.toList.filter activeTau).flatMap fun tau =>
                  env.pbList.map fun pb => (pb, s, gbP, gbN, pat, toKBVKey tau)).foldlM
      (fun a x => match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env x with
        | none => none
        | some (e, w) =>
          if e.src < nPB * nQ && e.dst == nPB * nQ + (e.dst - nPB * nQ) && e.dst - nPB * nQ < nPB * nQ then
            if halfNeg < pi0.getD e.src 0 + w then
              some (if a.getD (e.dst - nPB * nQ) (halfNeg * 2) ≤ halfNeg || a.getD (e.dst - nPB * nQ) (halfNeg * 2) < pi0.getD e.src 0 + w then a.set! (e.dst - nPB * nQ) (pi0.getD e.src 0 + w) else a)
            else none
          else none) arr) = some cur.2)
    rfl
    (fun pre s post ⟨st0, arr0⟩ hsp hpre => by
      dsimp only at hpre ⊢
      by_cases hs1 : (isD1Prune && s.xb != 0) = true
      · simp only [hs1, ↓reduceIte, pure, Except.pure, List.map_append, List.map_cons, List.map_nil,
          List.foldlM_append, List.foldlM_cons, List.foldlM_nil, hpre, Option.bind_eq_bind, Option.bind_some]
        have hs1' : (isD1Prune && (toKBDPState s).xb != 0 ||
            (toKBAutoParams p).reg == 0 &&
              if (toKBAutoParams p).a == 1 then (toKBDPState s).xb < 1 else (toKBDPState s).g < 1) = true := by
          simp [hs1, toKBDPState]
        simp only [hs1', ↓reduceIte, List.foldlM_nil, Option.bind_some, pure]
      · have hs1F := Bool.eq_false_iff.mpr hs1
        simp only [hs1F, Bool.false_eq_true, ↓reduceIte]
        have hIsD1' : ((p.d == 1 && p.pruneD1) && s.xb != 0) = false := by rwa [← hIsD1]
        by_cases hs2 : (p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1)) = true
        · simp only [hs2, ↓reduceIte, pure, Except.pure, List.map_append, List.map_cons, List.map_nil,
            List.foldlM_append, List.foldlM_cons, List.foldlM_nil, hpre, Option.bind_eq_bind, Option.bind_some]
          have hs2' : (isD1Prune && (toKBDPState s).xb != 0 ||
              (toKBAutoParams p).reg == 0 &&
                if (toKBAutoParams p).a == 1 then (toKBDPState s).xb < 1 else (toKBDPState s).g < 1) = true := by
            simp only [toKBDPState, toKBAutoParams, hs1F, Bool.false_or]
            by_cases hpa : (p.a == 1) = true
            · simp only [hpa, ↓reduceIte] at hs2 ⊢; exact hs2
            · simp only [Bool.eq_false_iff.mpr hpa, Bool.false_eq_true, ↓reduceIte] at hs2 ⊢; exact hs2
          simp only [hs2', ↓reduceIte, List.foldlM_nil, Option.bind_some, pure]
        · have hs2F := Bool.eq_false_iff.mpr hs2
          have _ := hIsD1'
          simp only [hs2F, Bool.false_eq_true, ↓reduceIte]
          cases hpsv : nkDm.pMap.getOpt (if c.a == 1 then s.sv else s.svStd) with
          | none => trivial
          | some psv =>
            dsimp only [Bind.bind, Except.bind]
            cases hgbP : forIn (m := Except String) gbs (st0, arr0) _ with
            | error _ => trivial
            | ok resP =>
              have hs2'F : (isD1Prune && s.xb != 0 ||
                  p.reg == 0 && if (p.a == 1) = true then decide (s.xb < 1) else decide (s.g < 1)) = false := by
                simp only [hs1F, Bool.false_or]
                by_cases hpa : (p.a == 1) = true <;>
                  simp only [hpa, ↓reduceIte, Bool.false_eq_true] at hs2F ⊢ <;> exact hs2F
              have hs2''F : (p.reg == 0 && if (p.a == 1) = true then decide (s.xb < 1) else decide (s.g < 1)) = false := by
                by_cases hpa : (p.a == 1) = true <;>
                  simp only [hpa, ↓reduceIte, Bool.false_eq_true] at hs2F ⊢ <;> exact hs2F
              simp only [show ∀ x : ForInStep (Online.OnlineStats × Array Int), (pure x : Except String _) = Except.ok x from fun _ => rfl]
              simp only [List.map_append, List.map_cons, List.map_nil, List.foldlM_append, List.foldlM_cons,
                List.foldlM_nil, hpre, Option.bind_eq_bind, Option.bind_some]
              have hStep : (if (p.reg == 0 && if (p.a == 1) = true then decide (s.xb < 1) else decide (s.g < 1)) = true then
                  ([] : List (Bool × DPState × Nat × Nat × CutPat × VKey))
                else
                  gbs.toList.flatMap fun gbP =>
                    if (c.a == 1 && s.isLp && gbP == 3) = true then [] else
                      gbs.toList.flatMap fun gbN =>
                        if (c.a == 1 && s.isLp && gbN == 3) = true then [] else
                          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf env { isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR } gbP gbN).2.2.1.toList.flatMap fun pat =>
                            (tauBnd.toList.filter activeTau).flatMap fun tau =>
                              env.pbList.map fun pb => (pb, { isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR }, gbP, gbN, pat, toKBVKey tau)) =
                (gbs.toList.flatMap fun gbP =>
                  if (c.a == 1 && s.isLp && gbP == 3) = true then [] else
                    gbs.toList.flatMap fun gbN =>
                      if (c.a == 1 && s.isLp && gbN == 3) = true then [] else
                        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf env { isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR } gbP gbN).2.2.1.toList.flatMap fun pat =>
                          (tauBnd.toList.filter activeTau).flatMap fun tau =>
                            env.pbList.map fun pb => (pb, { isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR }, gbP, gbN, pat, toKBVKey tau)) := by
                rw [hs2''F]; rfl
              dsimp only [toKBDPState, toKBAutoParams]
              simp only [hs1F, Bool.false_or]
              erw [hStep]
              simp only [foldlM_flatMap]
              rw [← Array.forIn_toList] at hgbP
              rw [show ∀ o : Option (Array Int), o.bind (fun init => pure init) = o from fun o => by cases o <;> rfl]
              refine forIn_list_except_step_inv (fun preP (curP : Online.OnlineStats × Array Int) =>
                preP.foldlM (init := arr0) (fun a gbP =>
                  (if c.a == 1 && s.isLp && gbP == 3 then [] else
                    gbs.toList.flatMap fun gbN =>
                      if c.a == 1 && s.isLp && gbN == 3 then [] else
                        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf env (toKBDPState s) gbP gbN).2.2.1.toList.flatMap fun pat =>
                          (tauBnd.toList.filter activeTau).flatMap fun tau =>
                            env.pbList.map fun pb => (pb, toKBDPState s, gbP, gbN, pat, toKBVKey tau)).foldlM
                    (fun a' x => match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env x with
                      | none => none
                      | some (e, w) =>
                        if e.src < nPB * nQ && e.dst == nPB * nQ + (e.dst - nPB * nQ) && e.dst - nPB * nQ < nPB * nQ then
                          if halfNeg < pi0.getD e.src 0 + w then
                            some (if a'.getD (e.dst - nPB * nQ) (halfNeg * 2) ≤ halfNeg || a'.getD (e.dst - nPB * nQ) (halfNeg * 2) < pi0.getD e.src 0 + w then a'.set! (e.dst - nPB * nQ) (pi0.getD e.src 0 + w) else a')
                          else none
                        else none) a) = some curP.2)
                rfl
                (fun preP gbP postP ⟨stP, aP⟩ _ hpreP => by
                  by_cases hlpP : (c.a == 1 && s.isLp && gbP == 3) = true
                  · simp only [hlpP, ↓reduceIte, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
                      hpreP, Option.bind_eq_bind, Option.bind_some, pure, Except.pure]
                  · have hlpPF := Bool.eq_false_iff.mpr hlpP
                    simp only [hlpPF, Bool.false_eq_true, ↓reduceIte]
                    cases hgbN : forIn (m := Except String) gbs (stP, aP) _ with
                    | error _ => trivial
                    | ok resN =>
                      dsimp only [pure, Except.pure, Bind.bind, Except.bind]
                      simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, hpreP]
                      simp only [Option.bind_eq_bind, Option.bind_some, hlpPF, Bool.false_eq_true, ↓reduceIte, foldlM_flatMap]
                      rw [← Array.forIn_toList] at hgbN
                      rw [show ∀ o : Option (Array Int), o.bind (fun init => pure init) = o from fun o => by cases o <;> rfl]
                      refine forIn_list_except_step_inv (fun preN (curN : Online.OnlineStats × Array Int) =>
                        preN.foldlM (init := aP) (fun a gbN =>
                          (if c.a == 1 && s.isLp && gbN == 3 then [] else
                            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1FanOf env (toKBDPState s) gbP gbN).2.2.1.toList.flatMap fun pat =>
                              (tauBnd.toList.filter activeTau).flatMap fun tau =>
                                env.pbList.map fun pb => (pb, toKBDPState s, gbP, gbN, pat, toKBVKey tau)).foldlM
                            (fun a' x => match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env x with
                              | none => none
                              | some (e, w) =>
                                if e.src < nPB * nQ && e.dst == nPB * nQ + (e.dst - nPB * nQ) && e.dst - nPB * nQ < nPB * nQ then
                                  if halfNeg < pi0.getD e.src 0 + w then
                                    some (if a'.getD (e.dst - nPB * nQ) (halfNeg * 2) ≤ halfNeg || a'.getD (e.dst - nPB * nQ) (halfNeg * 2) < pi0.getD e.src 0 + w then a'.set! (e.dst - nPB * nQ) (pi0.getD e.src 0 + w) else a')
                                  else none
                                else none) a) = some curN.2)
                        rfl
                        (fun preN gbN postN ⟨stN, aN⟩ _ hpreN => by
                          by_cases hlpN : (c.a == 1 && s.isLp && gbN == 3) = true
                          · dsimp only [Pure.pure, Except.pure]
                            simp only [hlpN, ↓reduceIte, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
                              hpreN, Option.bind_eq_bind, Option.bind_some, pure]
                          · have hlpNF := Bool.eq_false_iff.mpr hlpN
                            simp only [hlpNF, Bool.false_eq_true, ↓reduceIte]
                            have hFan := a1FanOf_eq (env := env) (_p := p) (c := c)
                              (by simp [hEnvC, toKBSliceCtx]) (by simp [hEnvC, toKBSliceCtx])
                              (by simp [hEnvC, toKBSliceCtx]) s gbP gbN
                            cases hpad : (Online.sooFanLp s gbP gbN).2.2.1
                            case' none =>
                              simp only [hpad] at hFan ⊢
                              set rNK :=
                                if (c.a == 1) = true then
                                  ((Online.sooFanLp s gbP gbN).1, (Online.sooFanLp s gbP gbN).2.1,
                                    Online.expandNormPats (Online.sooFanLp s gbP gbN).2.1.size c.e1 c.e2 1, s.g, 0)
                                else
                                  ((Online.sooFanStd s.svStd s gbP gbN
                                        (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_L) s.g
                                          (Online.oSharedStd gbP s.gbStd))
                                        (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_R) s.g
                                          (Online.oSharedStd s.gbStd gbN))
                                        (Online.soKeyStd Online.tSO_in s.g)).1,
                                    (Online.sooFanStd s.svStd s gbP gbN
                                        (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_L) s.g
                                          (Online.oSharedStd gbP s.gbStd))
                                        (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_R) s.g
                                          (Online.oSharedStd s.gbStd gbN))
                                        (Online.soKeyStd Online.tSO_in s.g)).2,
                                    Online.expandNormPats
                                      (Online.sooFanStd s.svStd s gbP gbN
                                            (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_L) s.g
                                              (Online.oSharedStd gbP s.gbStd))
                                            (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_R) s.g
                                              (Online.oSharedStd s.gbStd gbN))
                                            (Online.soKeyStd Online.tSO_in s.g)).2.size
                                      c.e1 c.e2 0,
                                    s.g, 0)
                            case' some bp =>
                              simp only [hpad] at hFan ⊢
                              set rNK :=
                                if (c.a == 1) = true then
                                  ((Online.sooFanLp s gbP gbN).1,
                                    (Online.sooFanLp s gbP gbN).2.1.push bp ++ (Online.sooFanLp s gbP gbN).2.2.2,
                                    Online.expandLpPats (Online.sooFanLp s gbP gbN).2.1.size (Online.sooFanLp s gbP gbN).2.2.2.size c.e1 c.e2,
                                    1 + s.gL + s.gR, 1)
                                else
                                  ((Online.sooFanStd s.svStd s gbP gbN
                                        (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_L) s.g
                                          (Online.oSharedStd gbP s.gbStd))
                                        (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_R) s.g
                                          (Online.oSharedStd s.gbStd gbN))
                                        (Online.soKeyStd Online.tSO_in s.g)).1,
                                    (Online.sooFanStd s.svStd s gbP gbN
                                        (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_L) s.g
                                          (Online.oSharedStd gbP s.gbStd))
                                        (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_R) s.g
                                          (Online.oSharedStd s.gbStd gbN))
                                        (Online.soKeyStd Online.tSO_in s.g)).2,
                                    Online.expandNormPats
                                      (Online.sooFanStd s.svStd s gbP gbN
                                            (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_L) s.g
                                              (Online.oSharedStd gbP s.gbStd))
                                            (Online.soKeyStd (if (s.g == 0) = true then Online.tSO_ss else Online.tSO_R) s.g
                                              (Online.oSharedStd s.gbStd gbN))
                                            (Online.soKeyStd Online.tSO_in s.g)).2.size
                                      c.e1 c.e2 0,
                                    s.g, 0)
                            all_goals cases hpatL : forIn (m := Except String) rNK.2.2.1 (stN, aN) _ with
                            | error _ => dsimp only [Pure.pure, Except.pure]
                            | ok resPat =>
                              simp only [show ∀ x : ForInStep (Online.OnlineStats × Array Int), (pure x : Except String _) = Except.ok x from fun _ => rfl]
                              simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, hpreN,
                                Option.bind_eq_bind, Option.bind_some]
                              simp only [hlpNF, Bool.false_eq_true, ↓reduceIte, hFan, Array.toList_map, foldlM_flatMap, List.foldlM_map]
                              rw [← Array.forIn_toList] at hpatL
                              rw [show ∀ o : Option (Array Int), o.bind (fun init => pure init) = o from fun o => by cases o <;> rfl]
                              refine forIn_list_except_step_inv (fun prePat (curPat : Online.OnlineStats × Array Int) =>
                                prePat.foldlM (init := aN) (fun a pat =>
                                  (tauBnd.toList.filter activeTau).foldlM (fun a' tau =>
                                    env.pbList.foldlM (fun a'' pb =>
                                      match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env (pb, toKBDPState s, gbP, gbN, toKBCutPat pat, toKBVKey tau) with
                                      | none => none
                                      | some (e, w) =>
                                        let idx0 := e.src; let idx1 := e.dst - nPB * nQ
                                        if idx0 < nPB * nQ && e.dst == nPB * nQ + idx1 && idx1 < nPB * nQ then
                                          let nv := pi0.getD idx0 0 + w
                                          if halfNeg < nv then
                                            let curV := a''.getD idx1 (halfNeg * 2)
                                            some (if curV ≤ halfNeg || curV < nv then a''.set! idx1 nv else a'')
                                          else none
                                        else none) a') a) = some curPat.2)
                                rfl
                                (fun prePat pat postPat ⟨stPat, aPat⟩ _ hprePat => by
                                  dsimp only at hprePat ⊢
                                  cases hfs : Online.sumFArrOO hMap p.ooCutSep 0 rNK.1 rNK.2.1 pat with
                                  | none => trivial
                                  | some fSum =>
                                    dsimp only
                                    cases hbs : Online.sumBPat cMap p.ooCutSep rNK.2.1 pat with
                                    | none => trivial
                                    | some bSum =>
                                      dsimp only
                                      cases htauL : forIn (m := Except String) tauBnd (stPat, aPat) _ with
                                      | error _ => trivial
                                      | ok resT =>
                                        simp only [show ∀ x : ForInStep (Online.OnlineStats × Array Int), (pure x : Except String _) = Except.ok x from fun _ => rfl]
                                        simp only [List.foldlM_append,
                                            List.foldlM_cons, List.foldlM_nil, hprePat, Option.bind_eq_bind, Option.bind_some]
                                        obtain ⟨fIdxs, pIdxs, hResF, _⟩ := sumFArrOO_to_resolveFaceList hEnvFace hEnvPad hfs
                                        obtain ⟨bIdxs, hResB⟩ := sumBPat_to_resolveBndList (off := 0) (fs := rNK.1.map toKBFKey) hEnvBnd hbs
                                        rw [← Array.forIn_toList] at htauL
                                        rw [show ∀ o : Option (Array Int), o.bind (fun init => pure init) = o from fun o => by cases o <;> rfl]
                                        refine forIn_list_except_step_inv (fun preT (curT : Online.OnlineStats × Array Int) =>
                                          (preT.filter activeTau).foldlM (fun a' tau =>
                                            env.pbList.foldlM (fun a'' pb =>
                                              match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env (pb, toKBDPState s, gbP, gbN, toKBCutPat pat, toKBVKey tau) with
                                              | none => none
                                              | some (e, w) =>
                                                let idx0 := e.src; let idx1 := e.dst - nPB * nQ
                                                if idx0 < nPB * nQ && e.dst == nPB * nQ + idx1 && idx1 < nPB * nQ then
                                                  let nv := pi0.getD idx0 0 + w
                                                  if halfNeg < nv then
                                                    let curV := a''.getD idx1 (halfNeg * 2)
                                                    some (if curV ≤ halfNeg || curV < nv then a''.set! idx1 nv else a'')
                                                  else none
                                                else none) a') aPat = some curT.2)
                                          rfl
                                          (fun preT tau postT ⟨stT, aT⟩ _ hpreT => by
                                            dsimp only at hpreT ⊢
                                            by_cases hact : activeTau tau = true
                                            · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                              cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                                              | none => trivial
                                              | some ti =>
                                                dsimp only
                                                cases hq1 : (qbMap.getOpt (s, tau, gbP)).map Int.toNat with
                                                | none => trivial
                                                | some q1b =>
                                                  dsimp only
                                                  cases hq2 : (qbMap.getOpt (s, tau, gbN)).map Int.toNat with
                                                  | none => trivial
                                                  | some q2b =>
                                                    dsimp only
                                                    cases hpbL : forIn (m := Except String) [0:nPB] (stT, aT) _ with
                                                    | error _ => trivial
                                                    | ok resPB =>
                                                      dsimp only
                                                      rw [List.filter_append, List.filter_cons, List.filter_nil, hact]
                                                      simp only [↓reduceIte, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
                                                        hpreT, Option.bind_eq_bind, Option.bind_some]
                                                      obtain ⟨htiKB, _⟩ := hEnvTau tau ti hti
                                                      obtain ⟨hq1KB, hq1Lt⟩ := hEnvQB s tau gbP q1b hq1
                                                      obtain ⟨hq2KB, hq2Lt⟩ := hEnvQB s tau gbN q2b hq2
                                                      have hpLiLt : Online.pairIdxOf pairs pat.pL < nP := by
                                                        rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pL
                                                      have hpRiLt : Online.pairIdxOf pairs pat.pR < nP := by
                                                        rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pR
                                                      have hEdge : ∀ pb,
                                                          ∃ e w, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env (pb, toKBDPState s, gbP, gbN, toKBCutPat pat, toKBVKey tau) = some (e, w) ∧
                                                            e.src = (if env.c.useN3 && pb then 1 else 0) * nQ + (q1b * nP + Online.pairIdxOf pairs pat.pL) ∧
                                                            e.dst = nPB * nQ + ((if env.c.useN3 && pb then 1 else 0) * nQ + (q2b * nP + Online.pairIdxOf pairs pat.pR)) ∧
                                                            w = VoronoiK2.upperPiRat (-2 * psv) c.den + fSum + bSum +
                                                              (if c.gThr > 0 && rNK.2.2.2.1 ≥ c.gThr then c.lamG else 0) -
                                                              (c.A + Int.ofNat rNK.2.2.2.1 * c.Bp + Int.ofNat rNK.2.2.2.2 * c.Leaf +
                                                                (if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (Online.mAlphaIndex p tau (if s.xb == 0 then 1 else 0)) 0
                                                                 else Int.ofNat pat.nc1 * c.M) + Int.ofNat pat.nc2 * c.Me2) := by
                                                        intro pb
                                                        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf
                                                        dsimp only
                                                        have hsvEq : (if env.c.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) =
                                                            toKBVKey (if c.a == 1 then s.sv else s.svStd) := by
                                                          simp only [hEnvC, toKBSliceCtx, dpState_sv_eq, dpState_svStd_eq]; split_ifs <;> rfl
                                                        rw [hsvEq, show env.dm.pMap.getOpt (toKBVKey (if c.a == 1 then s.sv else s.svStd)) = some psv by rw [hdmP, hpsv]]
                                                        rw [hFan]
                                                        rw [show env.p.ooCutSep = p.ooCutSep by rw [hEnvP]; rfl]
                                                        have hF' := hResF; have hB' := hResB
                                                        cases happ : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat p.ooCutSep 0 (rNK.1.map toKBFKey) (rNK.2.1.map toKBBBase) (toKBCutPat pat) with
                                                        | mk fks bSpecs =>
                                                          have hfk := congrArg Prod.fst happ; have hbs' := congrArg Prod.snd happ
                                                          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat at hfk hbs'; dsimp only at hfk hbs'
                                                          rw [hfk] at hF'; rw [hbs'] at hB'
                                                          simp only [Option.bind_eq_bind, Option.bind_some, hF', hB',
                                                            htiKB, hq1KB, hq2KB]
                                                          refine ⟨_, _, rfl, ?_, ?_, ?_⟩
                                                          · simp [SliceEnv.stateIdx, hEnvC, toKBSliceCtx, hcNQ, hcNP, hcPairs, pairIdxOf_eq, toKBCutPat]
                                                          · simp [SliceEnv.stateIdx, hEnvC, toKBSliceCtx, hEnvNL, hcNQ, hcNP, hnPB_eq, hcPairs, pairIdxOf_eq, toKBCutPat]
                                                          · simp only [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a1ExtraConst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.mAlphaCost, mAlphaIndex_eq, ← upperPiRat_parity,
                                                              hEnvC, toKBSliceCtx, hEnvP, toKBCutPat, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv]
                                                            by_cases h1 : (decide (c.gThr > 0) && decide (rNK.2.2.2.1 ≥ c.gThr)) = true <;>
                                                              by_cases h2 : (c.mTau && pat.nc1 == 1) = true <;>
                                                              by_cases h3 : (s.xb == 0) = true <;>
                                                              simp [h1, h2, h3, toKBDPState] <;> omega
                                                      have hpbRes := a1_pb_loop_eq (env := env) (nPB := nPB) (nQ := nQ) (nL := nPB * nQ)
                                                        (halfNeg := halfNeg) (negInf := negInf) (pi0 := pi0) (pi1 := aT) (pi1Out := resPB.2)
                                                        (q1 := q1b * nP + Online.pairIdxOf pairs pat.pL)
                                                        (q2 := q2b * nP + Online.pairIdxOf pairs pat.pR)
                                                        (w := (hEdge false).choose_spec.choose)
                                                        (by simp [hEnvC, toKBSliceCtx, hnPB_eq]) hEnvNL (by simp [hEnvC, toKBSliceCtx, hHalfNeg]) hNegInfEq hEnvPi0
                                                        (hEnvQBLt q1b hq1Lt _ hpLiLt) (hEnvQBLt q2b hq2Lt _ hpRiLt) rfl
                                                        (mkE := fun pb => (hEdge pb).choose)
                                                        (fun pb => (hEdge pb).choose_spec.choose_spec.2.1)
                                                        (fun pb => (hEdge pb).choose_spec.choose_spec.2.2.1)
                                                        (by
                                                          rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hpbL ⊢
                                                          rw [(hEdge false).choose_spec.choose_spec.2.2.2]
                                                          exact a1_pb_pair_snd (by simpa only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] using hpbL))
                                                      have hE1 : ∀ pb, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a1EdgeOf env (pb, toKBDPState s, gbP, gbN, toKBCutPat pat, toKBVKey tau) =
                                                          some ((hEdge pb).choose, (hEdge pb).choose_spec.choose) :=
                                                        fun pb => (hEdge pb).choose_spec.choose_spec.1
                                                      have hE2 : ∀ pb, (hEdge pb).choose_spec.choose = (hEdge false).choose_spec.choose := by
                                                        intro pb; rw [(hEdge pb).choose_spec.choose_spec.2.2.2, (hEdge false).choose_spec.choose_spec.2.2.2]
                                                      dsimp only [pure, Except.pure, Bind.bind, Option.bind]
                                                      rw [show (fun (a'' : Array Int) (pb : Bool) => match a1EdgeOf env (pb, toKBDPState s, gbP, gbN, toKBCutPat pat, toKBVKey tau) with
                                                        | none => none
                                                        | some (e, w) => if (decide (e.src < nPB * nQ) && e.dst == nPB * nQ + (e.dst - nPB * nQ) && decide (e.dst - nPB * nQ < nPB * nQ)) = true then
                                                            if halfNeg < pi0.getD e.src 0 + w then some (if (decide (a''.getD (e.dst - nPB * nQ) (halfNeg * 2) ≤ halfNeg) || decide (a''.getD (e.dst - nPB * nQ) (halfNeg * 2) < pi0.getD e.src 0 + w)) = true then a''.set! (e.dst - nPB * nQ) (pi0.getD e.src 0 + w) else a'')
                                                            else none
                                                          else none) =
                                                        (fun (a'' : Array Int) (pb : Bool) =>
                                                          if halfNeg < pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose then
                                                            some (if (decide (a''.getD (((hEdge pb).choose).dst - nPB * nQ) (halfNeg * 2) ≤ halfNeg) || decide (a''.getD (((hEdge pb).choose).dst - nPB * nQ) (halfNeg * 2) < pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose)) = true then a''.set! (((hEdge pb).choose).dst - nPB * nQ) (pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose) else a'')
                                                          else none) from funext fun a'' => funext fun pb => by
                                                            have h1 := hE1 pb
                                                            have hrew : ∀ (x : Option (DiskCovering.N30.Lower.Energy.FlowDuality.K4TransEdge × Int)),
                                                                x = some ((hEdge pb).choose, (hEdge pb).choose_spec.choose) →
                                                                (match x with
                                                                 | none => none
                                                                 | some (e, w) =>
                                                                   if (decide (e.src < nPB * nQ) && e.dst == nPB * nQ + (e.dst - nPB * nQ) && decide (e.dst - nPB * nQ < nPB * nQ)) = true then
                                                                     if halfNeg < pi0.getD e.src 0 + w then
                                                                       some (if (decide (a''.getD (e.dst - nPB * nQ) (halfNeg * 2) ≤ halfNeg) || decide (a''.getD (e.dst - nPB * nQ) (halfNeg * 2) < pi0.getD e.src 0 + w)) = true then a''.set! (e.dst - nPB * nQ) (pi0.getD e.src 0 + w) else a'')
                                                                     else none
                                                                   else none) =
                                                                (if halfNeg < pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose then
                                                                   some (if (decide (a''.getD (((hEdge pb).choose).dst - nPB * nQ) (halfNeg * 2) ≤ halfNeg) || decide (a''.getD (((hEdge pb).choose).dst - nPB * nQ) (halfNeg * 2) < pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose)) = true then a''.set! (((hEdge pb).choose).dst - nPB * nQ) (pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose) else a'')
                                                                 else none) := fun x hx => by
                                                              subst hx; dsimp only; rw [hE2 pb]
                                                              have ⟨hsrc, hdst, _⟩ := (hEdge pb).choose_spec.choose_spec.2
                                                              have hpbLt' : (if (env.c.useN3 && pb) = true then 1 else 0) < nPB := by
                                                                simp only [hEnvC, toKBSliceCtx, hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
                                                              have hsrcLt : (hEdge pb).choose.src < nPB * nQ := by
                                                                rw [hsrc]; calc _ < _ + nQ := Nat.add_lt_add_left (hEnvQBLt q1b hq1Lt _ hpLiLt) _
                                                                  _ = ((if (env.c.useN3 && pb) = true then 1 else 0) + 1) * nQ := by ring
                                                                  _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt')
                                                              have hdstSub : (hEdge pb).choose.dst - nPB * nQ < nPB * nQ := by
                                                                rw [hdst, Nat.add_sub_cancel_left]
                                                                calc _ < _ + nQ := Nat.add_lt_add_left (hEnvQBLt q2b hq2Lt _ hpRiLt) _
                                                                  _ = ((if (env.c.useN3 && pb) = true then 1 else 0) + 1) * nQ := by ring
                                                                  _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt')
                                                              have hdstEq : (hEdge pb).choose.dst = nPB * nQ + ((hEdge pb).choose.dst - nPB * nQ) := by rw [hdst]; omega
                                                              have hdstEq' : ((hEdge pb).choose.dst == nPB * nQ + ((hEdge pb).choose.dst - nPB * nQ)) = true := beq_iff_eq.mpr hdstEq
                                                              simp only [hsrcLt, hdstEq', hdstSub, decide_true, Bool.true_and, ↓reduceIte]
                                                            exact hrew _ h1]
                                                      dsimp only at hpbRes
                                                      have hpbRes' : List.foldlM (fun (a'' : Array Int) (pb : Bool) =>
                                                          if halfNeg < pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose then
                                                            some (if (decide (a''.getD (((hEdge pb).choose).dst - nPB * nQ) (halfNeg * 2) ≤ halfNeg) || decide (a''.getD (((hEdge pb).choose).dst - nPB * nQ) (halfNeg * 2) < pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose)) = true then a''.set! (((hEdge pb).choose).dst - nPB * nQ) (pi0.getD ((hEdge pb).choose).src 0 + (hEdge false).choose_spec.choose) else a'')
                                                          else none) aT env.pbList = some resPB.2 := by
                                                        rw [← hpbRes]; congr 1; funext arr pb
                                                        have ⟨hsrc, hdst, _⟩ := (hEdge pb).choose_spec.choose_spec.2
                                                        have hpbLt' : (if (env.c.useN3 && pb) = true then 1 else 0) < nPB := by
                                                          simp only [hEnvC, toKBSliceCtx, hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
                                                        have hsrcLt : (hEdge pb).choose.src < nPB * nQ := by
                                                          rw [hsrc]; calc _ < _ + nQ := Nat.add_lt_add_left (hEnvQBLt q1b hq1Lt _ hpLiLt) _
                                                            _ = ((if (env.c.useN3 && pb) = true then 1 else 0) + 1) * nQ := by ring
                                                            _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt')
                                                        have hdstSub : (hEdge pb).choose.dst - nPB * nQ < nPB * nQ := by
                                                          rw [hdst, Nat.add_sub_cancel_left]
                                                          calc _ < _ + nQ := Nat.add_lt_add_left (hEnvQBLt q2b hq2Lt _ hpRiLt) _
                                                            _ = ((if (env.c.useN3 && pb) = true then 1 else 0) + 1) * nQ := by ring
                                                            _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt')
                                                        have hdstEq' : ((hEdge pb).choose.dst == nPB * nQ + ((hEdge pb).choose.dst - nPB * nQ)) = true := beq_iff_eq.mpr (by rw [hdst]; omega)
                                                        simp only [hsrcLt, hdstEq', hdstSub, decide_true, Bool.true_and, ↓reduceIte]
                                                      change Option.bind (List.foldlM _ aT env.pbList) (fun init => some init) = some resPB.2
                                                      rw [show ∀ o : Option (Array Int), o.bind (fun init => some init) = o from fun o => by cases o <;> rfl]
                                                      exact hpbRes'
                                            · have hactF := Bool.eq_false_iff.mpr hact
                                              simp only [hactF, Bool.not_false, ↓reduceIte, pure, Except.pure]
                                              rw [List.filter_append, List.filter_cons, List.filter_nil, hactF]
                                              simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, hpreT]) htauL) hpatL) hgbN) hgbP) hA1Loop
  rw [List.foldlM_map] at hS
  exact hS


end DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity
