module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
public import DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
import DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity.OnlineSlice
import Mathlib.Tactic

@[expose] public section

/-!
Direct kernel-proved parity theorem bridging `Bridges.NativeFlowDuality.FlowShardVerified`
(i.e. `NativeKernel.VoronoiK4.Online.checkK4OnlineShard` + `checkShardNativeGuardsPayloads`)
directly to `Bridges.FlowDualityOnline.checkK4OnlineShardPayloads (nkK2Evaluator hK2) ... = true`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity

open DiskCovering.Exact.Certificate.CompactStream
open DiskCovering.N30.Lower.NativeKernel
open DiskCovering.N30.Lower.NativeKernel.VoronoiK4
open DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline
open DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert K4CondB K4CondC K4IntCoreRow
  K4TransEdge K4FactoredC6Cert matGet checkK4PsiBlock)
open scoped DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity

private theorem a2Ok_of_nk
    {env : SliceEnv} {p : Online.AutoParams}
    {isD1Prune useIcLe : Bool} {tauBnd activeTaus svKeys : Array Online.VKey}
    {activeTau : Online.VKey → Bool} {tauAll : Array Online.VKey}
    {sigs : Array Online.DPState} {gbs : Array Nat} {keptQBs : Array (Online.DPState × Online.VKey × Nat)}
    {nP nQ nPB nT : Nat} {halfNeg negInf : Int}
    {c : Online.SliceCtx} {hMap : Online.FastMap Online.FKey}
    {tauAllIdx skToIdx : Online.FastMap Online.VKey} {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {psiBlks : Array VoronoiK4.K4PsiBlock} {pi2 pi1 : Array Int} {st2' st3 : Online.OnlineStats}
    (hEnvC : env.c = toKBSliceCtx c useIcLe)
    (hEnvP : env.p = toKBAutoParams p)
    (hEnvSigs : env.sigs = sigs.map toKBDPState)
    (hEnvIsD1 : env.isD1Prune = isD1Prune)
    (hEnvGbs : env.gbs = gbs)
    (hEnvTauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hEnvActiveTaus : env.activeTaus = activeTaus.map toKBVKey)
    (_hEnvSvKeys : env.svKeys = svKeys.map toKBVKey)
    (hEnvPsiBlks : env.psiBlks = psiBlks.map toFDPsiBlock)
    (hEnvPi2 : env.pi2 = pi2)
    (_hActTausKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf (toKBAutoParams p) = activeTaus.map toKBVKey)
    (hEnvAct : activeTau = fun t => if !isD1Prune then true else activeTaus.any (· == t))
    (hIsD1 : isD1Prune = (p.d == 1 && p.pruneD1))
    (hSkEq : ∀ k, env.skMap.getOpt (toKBVKey k) = skToIdx.getOpt k)
    (_hSkInv : svKeys.size > 0 → ∀ bi < svKeys.size, skToIdx.getOpt (svKeys.getD bi default) = some (Int.ofNat bi))
    (hSkBij : ∀ s ∈ sigs.toList, (isD1Prune && s.xb != 0) = false → s.xb = 2 →
      ∃ bi < svKeys.size, skToIdx.getOpt (if c.a == 1 then s.sv else s.svStd) = some (Int.ofNat bi) ∧
        svKeys.getD bi default = (if c.a == 1 then s.sv else s.svStd))
    (hPsiSz : psiBlks.size = svKeys.size)
    (hPsiFields : ∀ bi < svKeys.size, (psiBlks[bi]!).nT = nT ∧ (psiBlks[bi]!).halfNeg = halfNeg)
    (_hTauBndSz : isD1Prune = false → nT = tauBnd.size)
    (hcnT : c.nT = nT)
    (hHalfNeg : c.halfNeg = halfNeg)
    (hNegInf : c.negInf = negInf)
    (hcNQ : c.nQ = nQ)
    (hcNP : c.nP = nP)
    (hnPB_eq : nPB = if c.useN3 then 2 else 1)
    (hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hEnvNL : env.nL = nPB * nQ)
    (hEnvQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb → env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < keptQBs.size)
    (hEnvQBLt : ∀ qb, qb < keptQBs.size → ∀ pi, pi < nP → qb * nP + pi < nQ)
    (hEnvY : ∀ ti < tauAll.size, env.certY.getD ti 0 = c.Y.getD ti 0)
    (hA2Loop : NKRest.a2Loop p halfNeg negInf tauBnd sigs gbs isD1Prune activeTau nP nQ nPB nT c hMap tauAllIdx skToIdx qbMap psiBlks pi1 pi2 st2' = Except.ok st3) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb0Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb0EdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2EdgeOk env pi1) = true ∧
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb1Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb1EdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2EdgeOk env pi1) = true ∧
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOptSkip (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2EdgeOk env pi1) = true := by
  unfold NKRest.a2Loop at hA2Loop
  have hA2Loop' := hA2Loop
  have hA2S := forIn_array_except_ok_pure (fun s =>
    (isD1Prune && s.xb != 0) = false →
    ∀ gbN ∈ gbs.toList, (c.a == 1 && s.isLp && gbN == 3) = false →
    (s.xb = 0 → ∀ tau ∈ tauBnd.toList, activeTau tau = true → ∀ pi < nP,
      ∃ ti qb, (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
        (qbMap.getOpt (s, tau, gbN)).map Int.toNat = some qb ∧
        ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (qb * nP + pi)) negInf →
          pi1.getD (pb * nQ + (qb * nP + pi)) negInf + (c.mu2Lo - c.mu2Hi) +
            (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) ≤
            pi2.getD ((if c.useN3 then 1 else 0) * nQ + (qb * nP + pi)) 0) ∧
    (s.xb = 1 → ∀ tL ∈ tauBnd.toList, ∀ tR ∈ tauBnd.toList, ∀ pi < nP,
      ∃ tiL q2b tiR q3b hv,
        (tauAllIdx.getOpt tL).map Int.toNat = some tiL ∧
        (qbMap.getOpt (s, tL, gbN)).map Int.toNat = some q2b ∧
        (tauAllIdx.getOpt tR).map Int.toNat = some tiR ∧
        (qbMap.getOpt (s, tR, gbN)).map Int.toNat = some q3b ∧
        hMap.getOpt (Online.mkSDDFace p s tL tR Online.tSD_L Online.tSD_R) = some hv ∧
        ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (q2b * nP + pi)) negInf →
          pi1.getD (pb * nQ + (q2b * nP + pi)) negInf + (hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)) ≤
            pi2.getD (q3b * nP + pi) 0) ∧
    (s.xb ≠ 0 → s.xb ≠ 1 → ∀ u < nT, ∀ v < nT, ∀ pi < nP,
      let sk := if c.a == 1 then s.sv else s.svStd
      let bi := (skToIdx.getOpt sk).getD 0 |>.toNat
      let blk := psiBlks[bi]!
      ∃ q2b q3b,
        (qbMap.getOpt (s, tauBnd[u]!, gbN)).map Int.toNat = some q2b ∧
        (qbMap.getOpt (s, tauBnd[v]!, gbN)).map Int.toNat = some q3b ∧
        (let dv := VoronoiK4.matGet blk.matD u v halfNeg
         dv ≤ halfNeg ∨ ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (q2b * nP + pi)) negInf →
           pi1.getD (pb * nQ + (q2b * nP + pi)) negInf + dv ≤ pi2.getD (q3b * nP + pi) 0)))
    (fun s _ _ => by
      by_cases hpr : (isD1Prune && s.xb != 0) = true
      · simp [hpr, pure, Except.pure]
      · have hprF := Bool.eq_false_iff.mpr hpr
        simp only [hprF, Bool.false_eq_true, ↓reduceIte]
        cases hgb : forIn (m := Except String) gbs _ _ with
        | error _ => trivial
        | ok _ =>
          simp only [pure, Except.pure]; intro _
          exact forIn_array_except_ok_pure _ (fun gbN _ _ => by
            by_cases hlp : (c.a == 1 && s.isLp && gbN == 3) = true
            · simp [hlp, pure, Except.pure]
            · have hlpF := Bool.eq_false_iff.mpr hlp
              simp only [hlpF, Bool.false_eq_true, ↓reduceIte]
              by_cases hxb0 : (s.xb == 0) = true
              · simp only [hxb0, ↓reduceIte]
                have hx0 : s.xb = 0 := beq_iff_eq.mp hxb0
                cases hL : forIn (m := Except String) tauBnd _ _ with
                | error _ => simp only [Bind.bind, Except.bind]
                | ok _ =>
                  simp only [Bind.bind, Except.bind, pure, Except.pure]
                  intro _
                  refine ⟨fun _ tau htau hact pi hpi => ?_, fun h => by omega, fun h => by omega⟩
                  exact forIn_array_except_ok_pure (fun t => activeTau t = true → ∀ pi' < nP, ∃ ti qb, (tauAllIdx.getOpt t).map Int.toNat = some ti ∧ (qbMap.getOpt (s, t, gbN)).map Int.toNat = some qb ∧ ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (qb * nP + pi')) negInf → pi1.getD (pb * nQ + (qb * nP + pi')) negInf + (c.mu2Lo - c.mu2Hi) + (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) ≤ pi2.getD ((if c.useN3 then 1 else 0) * nQ + (qb * nP + pi')) 0) (fun t _ _ => by
                    by_cases ha : activeTau t = true
                    · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases hti : (tauAllIdx.getOpt t).map Int.toNat with
                      | none => trivial
                      | some ti =>
                        cases hqb : (qbMap.getOpt (s, t, gbN)).map Int.toNat with
                        | none => trivial
                        | some qb =>
                          dsimp only [Bind.bind, Except.bind]
                          cases hpiL : forIn (m := Except String) [0:nP] _ _ with
                          | error _ => trivial
                          | ok _ =>
                            simp only [pure, Except.pure]; intro _ pi' hpi'
                            refine ⟨ti, qb, rfl, rfl, ?_⟩
                            exact forIn_range0_except_ok_pure
                              (fun pi0' => ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (qb * nP + pi0')) negInf →
                                pi1.getD (pb * nQ + (qb * nP + pi0')) negInf + (c.mu2Lo - c.mu2Hi) +
                                  (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) ≤
                                  pi2.getD ((if c.useN3 then 1 else 0) * nQ + (qb * nP + pi0')) 0)
                              (fun pi0' _ _ => by
                                cases hpbL : forIn (m := Except String) [0:nPB] _ _ with
                                | error _ => trivial
                                | ok _ =>
                                  simp only [pure, Except.pure]
                                  exact forIn_range0_except_ok_pure _ (fun pb _ _ => by
                                    have hgetD : ∀ (a : Array Int) (i : Nat) (d : Int), a[i]?.getD d = a.getD i d :=
                                      fun a i d => by by_cases h' : i < a.size <;> simp [Array.getD, h']
                                    by_cases h1 : halfNeg < pi1.getD (pb * nQ + (qb * nP + pi0')) negInf
                                    · simp only [h1, ↓reduceIte]
                                      by_cases h2 : pi1.getD (pb * nQ + (qb * nP + pi0')) negInf + (c.mu2Lo - c.mu2Hi) +
                                          (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) >
                                          pi2.getD ((if c.useN3 then 1 else 0) * nQ + (qb * nP + pi0')) 0
                                      · simp only [show pi2.getD ((if c.useN3 then 1 else 0) * nQ + (qb * nP + pi0')) 0 <
                                            pi1.getD (pb * nQ + (qb * nP + pi0')) negInf + (c.mu2Lo - c.mu2Hi) +
                                            (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0) by omega,
                                          Bool.and_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                                      · simp only [Bool.and_true,
                                          show ¬ (pi2.getD ((if c.useN3 then 1 else 0) * nQ + (qb * nP + pi0')) 0 <
                                            pi1.getD (pb * nQ + (qb * nP + pi0')) negInf + (c.mu2Lo - c.mu2Hi) +
                                            (if c.useN3 && pb == 1 then c.mu3Lo - c.mu3Hi else 0)) by omega,
                                          ↓reduceIte, pure, Except.pure]
                                        exact fun _ => by omega
                                    · simp only [h1, ↓reduceIte, pure, Except.pure]
                                      exact False.elim) hpbL) hpiL pi' hpi'
                    · simp [ha, pure, Except.pure]) hL tau htau hact pi hpi
              · by_cases hxb1 : (s.xb == 1) = true
                · simp only [hxb1, ↓reduceIte]
                  have hx1 : s.xb = 1 := beq_iff_eq.mp hxb1
                  simp only [hxb0, Bool.false_eq_true, ↓reduceIte]
                  simp only [Bind.bind, Except.bind, pure, Except.pure]
                  apply match_except_bind_yield; intro _ hL _
                  refine And.intro (fun h => by omega) (And.intro (fun _ tL htL tR htR pi hpi => ?_) (fun h => by omega))
                  exact forIn_array_except_ok_pure
                    (fun tL' => ∀ tR' ∈ tauBnd.toList, ∀ pi' < nP,
                      ∃ tiL q2b tiR q3b hv,
                        (tauAllIdx.getOpt tL').map Int.toNat = some tiL ∧
                        (qbMap.getOpt (s, tL', gbN)).map Int.toNat = some q2b ∧
                        (tauAllIdx.getOpt tR').map Int.toNat = some tiR ∧
                        (qbMap.getOpt (s, tR', gbN)).map Int.toNat = some q3b ∧
                        hMap.getOpt (Online.mkSDDFace p s tL' tR' Online.tSD_L Online.tSD_R) = some hv ∧
                        ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (q2b * nP + pi')) negInf →
                          pi1.getD (pb * nQ + (q2b * nP + pi')) negInf + (hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)) ≤
                            pi2.getD (q3b * nP + pi') 0)
                    (fun tL' _ st0 => by
                    cases htiL : (tauAllIdx.getOpt tL').map Int.toNat with
                    | none => trivial
                    | some tiL =>
                      dsimp only
                      cases hq2 : (qbMap.getOpt (s, tL', gbN)).map Int.toNat with
                      | none => trivial
                      | some q2b =>
                        dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                        apply match_except_bind_yield; intro _ hR
                        exact forIn_array_except_ok_pure
                          (fun tR' => ∀ pi' < nP,
                            ∃ tiL' q2b' tiR q3b hv,
                              some tiL = some tiL' ∧ some q2b = some q2b' ∧
                              (tauAllIdx.getOpt tR').map Int.toNat = some tiR ∧
                              (qbMap.getOpt (s, tR', gbN)).map Int.toNat = some q3b ∧
                              hMap.getOpt (Online.mkSDDFace p s tL' tR' Online.tSD_L Online.tSD_R) = some hv ∧
                              ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (q2b' * nP + pi')) negInf →
                                pi1.getD (pb * nQ + (q2b' * nP + pi')) negInf + (hv - (c.Cs + c.Y.getD tiL' 0 + c.Y.getD tiR 0)) ≤
                                  pi2.getD (q3b * nP + pi') 0)
                          (fun tR' _ stR => by
                            cases htiR : (tauAllIdx.getOpt tR').map Int.toNat with
                            | none => trivial
                            | some tiR =>
                              dsimp only
                              cases hq3 : (qbMap.getOpt (s, tR', gbN)).map Int.toNat with
                              | none => trivial
                              | some q3b =>
                                dsimp only
                                cases hfc : hMap.getOpt (Online.mkSDDFace p s tL' tR' Online.tSD_L Online.tSD_R) with
                                | none => simp only [Online.getF, hfc, throw, throwThe, MonadExceptOf.throw]
                                | some hv =>
                                  simp only [Online.getF, hfc]
                                  apply match_except_bind_yield; intro _ hpiL pi' hpi'
                                  exact ⟨tiL, q2b, tiR, q3b, hv, rfl, rfl, rfl, rfl, rfl,
                                    forIn_range0_except_ok_pure
                                      (fun pi0' => ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (q2b * nP + pi0')) negInf →
                                        pi1.getD (pb * nQ + (q2b * nP + pi0')) negInf + (hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)) ≤
                                          pi2.getD (q3b * nP + pi0') 0)
                                      (fun pi0' _ stPi => by
                                        apply match_except_bind_yield; intro _ hpbL
                                        exact forIn_range0_except_ok_pure _ (fun pb _ _ => by
                                          split_ifs with h1 h2
                                          · simp only [throw, throwThe, MonadExceptOf.throw]
                                          · exact fun _ => by omega
                                          · exact fun h => absurd h h1) hpbL) hpiL pi' hpi'⟩) hR) hL tL htL tR htR pi hpi
                · have hx0 : s.xb ≠ 0 := fun h => hxb0 (by simp [h])
                  have hx1 : s.xb ≠ 1 := fun h => hxb1 (by simp [h])
                  cases hU : forIn (m := Except String) [0:nT] _ _ with
                  | error _ => simp only [hxb0, hxb1, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
                  | ok _ =>
                    simp only [hxb0, hxb1, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
                    intro _
                    refine ⟨fun h => absurd h hx0, fun h => absurd h hx1, fun _ _ u hu v hv pi hpi => ?_⟩
                    exact forIn_range0_except_ok_pure
                      (fun u' => ∀ v' < nT, ∀ pi' < nP, ∃ q2b q3b,
                        (qbMap.getOpt (s, tauBnd[u']!, gbN)).map Int.toNat = some q2b ∧
                        (qbMap.getOpt (s, tauBnd[v']!, gbN)).map Int.toNat = some q3b ∧
                        (VoronoiK4.matGet psiBlks[((skToIdx.getOpt (if (c.a == 1) = true then s.sv else s.svStd)).getD 0).toNat]!.matD u' v' halfNeg ≤ halfNeg ∨
                          ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (q2b * nP + pi')) negInf →
                            pi1.getD (pb * nQ + (q2b * nP + pi')) negInf +
                              VoronoiK4.matGet psiBlks[((skToIdx.getOpt (if (c.a == 1) = true then s.sv else s.svStd)).getD 0).toNat]!.matD u' v' halfNeg ≤
                              pi2.getD (q3b * nP + pi') 0))
                      (fun u' _ st0 => by
                      cases hq2 : (qbMap.getOpt (s, tauBnd[u']!, gbN)).map Int.toNat with
                      | none => trivial
                      | some q2b =>
                        dsimp only
                        simp only [Bind.bind, Except.bind, pure, Except.pure]
                        apply match_except_bind_yield; intro _ hV v' hv' pi' hpi'
                        exact forIn_range0_except_ok_pure (fun v' => ∀ pi' < nP, ∃ q2b_1 q3b,
                          some q2b = some q2b_1 ∧ (qbMap.getOpt (s, tauBnd[v']!, gbN)).map Int.toNat = some q3b ∧
                          (VoronoiK4.matGet psiBlks[((skToIdx.getOpt (if (c.a == 1) = true then s.sv else s.svStd)).getD 0).toNat]!.matD u' v' halfNeg ≤ halfNeg ∨
                            ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (q2b_1 * nP + pi')) negInf →
                              pi1.getD (pb * nQ + (q2b_1 * nP + pi')) negInf +
                                VoronoiK4.matGet psiBlks[((skToIdx.getOpt (if (c.a == 1) = true then s.sv else s.svStd)).getD 0).toNat]!.matD u' v' halfNeg ≤
                                pi2.getD (q3b * nP + pi') 0)) (fun v' _ _ => by
                            cases hq3 : (qbMap.getOpt (s, tauBnd[v']!, gbN)).map Int.toNat with
                            | none => trivial
                            | some q3b =>
                              dsimp only
                              by_cases hdv : VoronoiK4.matGet (psiBlks[(skToIdx.getOpt (if c.a == 1 then s.sv else s.svStd)).getD 0 |>.toNat]!).matD u' v' halfNeg ≤ halfNeg
                              · simp only [hdv, ↓reduceIte]; intro _ _; exact ⟨q2b, q3b, rfl, rfl, Or.inl trivial⟩
                              · simp only [hdv, ↓reduceIte]
                                apply match_except_bind_yield; intro _ hpiL pi' hpi'
                                exact ⟨q2b, q3b, rfl, rfl, Or.inr (forIn_range0_except_ok_pure
                                  (fun pi0' => ∀ pb < nPB, halfNeg < pi1.getD (pb * nQ + (q2b * nP + pi0')) negInf →
                                    pi1.getD (pb * nQ + (q2b * nP + pi0')) negInf +
                                      VoronoiK4.matGet psiBlks[((skToIdx.getOpt (if (c.a == 1) = true then s.sv else s.svStd)).getD 0).toNat]!.matD u' v' halfNeg ≤
                                      pi2.getD (q3b * nP + pi0') 0)
                                  (fun pi0' _ stPi => by
                                    apply match_except_bind_yield; intro _ hpbL
                                    exact forIn_range0_except_ok_pure _ (fun pb _ _ => by
                                      by_cases h1 : halfNeg < pi1.getD (pb * nQ + (q2b * nP + pi0')) negInf
                                      · simp only [h1, ↓reduceIte]
                                        by_cases h2 : pi1.getD (pb * nQ + (q2b * nP + pi0')) negInf +
                                            VoronoiK4.matGet psiBlks[((skToIdx.getOpt (if (c.a == 1) = true then s.sv else s.svStd)).getD 0).toNat]!.matD u' v' halfNeg >
                                            pi2.getD (q3b * nP + pi0') 0
                                        · simp only [h2, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, MonadExcept.throw]
                                        · simp only [h2, ↓reduceIte]; exact fun _ => by omega
                                      · simp only [h1, ↓reduceIte]; exact False.elim) hpbL) hpiL pi' hpi')⟩) hV v' hv' pi' hpi') hU u hu v hv pi hpi) hgb)
      hA2Loop'
  refine ⟨?_, ?_, ?_⟩
  · -- `a2Xb0`
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb0Items
    refine List.all_eq_true.mpr fun ⟨pb, sK, gbN, tauK, pi⟩ hmem => ?_
    simp only [hEnvC, hEnvP, hEnvSigs, hEnvGbs, hEnvTauBnd, hEnvActiveTaus, Array.toList_map,
      list_filter_map_eq toKBVKey activeTau _ (fun t => by rw [hEnvAct, hIsD1]; exact isActiveTau_eq p activeTaus t),
      List.flatMap_map, List.mem_flatMap] at hmem
    obtain ⟨s, hsMem, hsRest⟩ := hmem
    split_ifs at hsRest with hsxb
    · cases hsRest
    · simp only [List.mem_flatMap] at hsRest
      obtain ⟨gbN', hgbMem, hgbRest⟩ := hsRest
      split_ifs at hgbRest with hlp
      · cases hgbRest
      · simp only [List.mem_flatMap] at hgbRest
        obtain ⟨tau, htauF, htauRest⟩ := hgbRest
        obtain ⟨htauMem, hact⟩ := List.mem_filter.mp htauF
        simp only [List.mem_range, List.mem_map] at htauRest
        obtain ⟨pi', hpi', pb', hpbMem, heq⟩ := htauRest
        cases heq
        have hx0 : s.xb = 0 := by
          cases hb : (s.xb != 0)
          · simpa using hb
          · simp [hb, toKBDPState] at hsxb
        have hpiN : pi < nP := by rw [← hcNP]; simpa [toKBSliceCtx] using hpi'
        obtain ⟨ti, qb, hti, hqb, hchk⟩ := (hA2S s hsMem (by simp [hx0]) gbN hgbMem (by simpa [toKBSliceCtx, toKBDPState] using hlp)).1 hx0 tau htauMem hact pi hpiN
        obtain ⟨htiKB, _⟩ := hEnvTau tau ti hti
        obtain ⟨hqbKB, hqbLt⟩ := hEnvQB s tau gbN qb hqb
        have hqLt := hEnvQBLt qb hqbLt pi hpiN
        have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by
          rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
        have hnpbLt : (if c.useN3 then 1 else 0) < nPB := by
          rw [hnPB_eq]; cases c.useN3 <;> simp
        have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (qb * nP + pi) < nPB * nQ := by
          calc _ < (if c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
            _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
            _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
        have hdstLt : (if c.useN3 then 1 else 0) * nQ + (qb * nP + pi) < nPB * nQ := by
          calc _ < (if c.useN3 then 1 else 0) * nQ + nQ := by omega
            _ = ((if c.useN3 then 1 else 0) + 1) * nQ := by ring
            _ ≤ nPB * nQ := Nat.mul_le_mul_right _ hnpbLt
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb0EdgeOf
        have hgetD : ∀ (a : Array Int) (i : Nat) (d : Int), a[i]?.getD d = a.getD i d := fun a i d => by
          by_cases h : i < a.size <;> simp [Array.getD, h]
        simp only [htiKB, hqbKB, Option.bind_eq_bind, Option.bind_some, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2EdgeOk,
          SliceEnv.stateIdx, hEnvC, hEnvNL, toKBSliceCtx, hHalfNeg, hNegInf, hcNQ, hcNP,

          Nat.add_sub_cancel_left, beq_self_eq_true, Bool.and_self, hsrcLt, hdstLt,
          decide_true, Bool.true_and]
        by_cases hgt : halfNeg < pi1.getD ((if c.useN3 && pb then 1 else 0) * nQ + (qb * nP + pi)) negInf
        · have hbound := hchk _ hpbLt hgt
          simp only [hgt, ↓reduceIte, hEnvPi2]
          exact decide_eq_true (by
            by_cases hN3 : c.useN3 = true
            · cases pb
              · simp [hN3] at hbound ⊢; omega
              · simp [hN3] at hbound ⊢; omega
            · have hN3F := Bool.eq_false_iff.mpr hN3
              cases pb
              · simp [hN3F] at hbound ⊢; omega
              · simp [hN3F] at hbound ⊢; omega)
        · simp only [hgt, ↓reduceIte]
  · -- `a2Xb1`
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb1Items
    refine List.all_eq_true.mpr fun ⟨pb, sK, gbN, tLK, tRK, pi⟩ hmem => ?_
    simp only [hEnvC, toKBSliceCtx, hEnvIsD1, hEnvSigs, hEnvGbs, hEnvTauBnd, Array.toList_map, List.flatMap_map] at hmem
    split_ifs at hmem with hpr
    · simp at hmem
    · have hprF := Bool.eq_false_iff.mpr hpr
      simp only [List.mem_flatMap] at hmem
      obtain ⟨s, hsMem, hsRest⟩ := hmem
      split_ifs at hsRest with hsxb
      · cases hsRest
      · simp only [List.mem_flatMap] at hsRest
        obtain ⟨gbN', hgbMem, hgbRest⟩ := hsRest
        split_ifs at hgbRest with hlp
        · cases hgbRest
        · simp only [List.mem_flatMap] at hgbRest
          obtain ⟨tL, htLMem, htLRest⟩ := hgbRest
          obtain ⟨tR, htRMem, htRRest⟩ := htLRest
          simp only [List.mem_range, List.mem_map] at htRRest
          obtain ⟨pi', hpi', pb', _, heq⟩ := htRRest
          cases heq
          have hx1 : s.xb = 1 := by
            cases hb : (s.xb != 1)
            · simpa using hb
            · simp [hb, toKBDPState] at hsxb
          have hpiN : pi < nP := by rw [← hcNP]; exact hpi'
          obtain ⟨tiL, q2b, tiR, q3b, hv, htiL, hq2, htiR, hq3, hfc, hchk⟩ :=
            (hA2S s hsMem (by simp [hprF]) gbN hgbMem (by simpa [toKBSliceCtx, toKBDPState] using hlp)).2.1 hx1 tL htLMem tR htRMem pi hpiN
          obtain ⟨htiLKB, htiLLt⟩ := hEnvTau tL tiL htiL
          obtain ⟨htiRKB, htiRLt⟩ := hEnvTau tR tiR htiR
          obtain ⟨hq2KB, hq2Lt⟩ := hEnvQB s tL gbN q2b hq2
          obtain ⟨hq3KB, hq3Lt⟩ := hEnvQB s tR gbN q3b hq3
          have hsd := mkSDDFace_eq p s tL tR Online.tSD_L Online.tSD_R
          obtain ⟨fIdx, hslot⟩ := hEnvFace _ hv (mkSDDFace_ne_pad p s tL tR Online.tSD_L Online.tSD_R) hfc
          have hq2' := hEnvQBLt q2b hq2Lt pi hpiN
          have hq3' := hEnvQBLt q3b hq3Lt pi hpiN
          have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by
            rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
          have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (q2b * nP + pi) < nPB * nQ := by
            calc _ < (if c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
              _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
              _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2Xb1EdgeOf
          simp only [htiLKB, htiRKB, hq2KB, hq3KB, hEnvP, Option.bind_eq_bind, Option.bind_some]
          rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L = Online.tSD_L from rfl, show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R = Online.tSD_R from rfl, hsd]
          have hdstLt : (if false = true then 1 else 0) * nQ + (q3b * nP + pi) < nPB * nQ := by
            have hpb0 : 0 < nPB := by rw [hnPB_eq]; cases c.useN3 <;> simp
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
            calc q3b * nP + pi < nQ := hq3'
              _ = 1 * nQ := (Nat.one_mul _).symm
              _ ≤ nPB * nQ := Nat.mul_le_mul_right _ hpb0
          simp only [hslot, Option.bind_some, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2EdgeOk, SliceEnv.stateIdx, hEnvNL, hEnvPi2,
            hEnvC, toKBSliceCtx, hcNQ, hcNP, hHalfNeg, hNegInf,
            Bool.and_false, Nat.add_sub_cancel_left,
            beq_self_eq_true, decide_true, hsrcLt, hdstLt, Bool.true_and, Bool.and_true]
          by_cases hgt : halfNeg < pi1.getD ((if c.useN3 && pb then 1 else 0) * nQ + (q2b * nP + pi)) negInf
          · have hb := hchk _ hpbLt hgt
            simp only [hgt, ↓reduceIte, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a2Xb1ExtraConst,
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv, hEnvC, toKBSliceCtx, hEnvY tiL htiLLt, hEnvY tiR htiRLt,
              Bool.false_eq_true, Nat.zero_mul, Nat.zero_add]
            exact decide_eq_true (by omega)
          · simp only [hgt, ↓reduceIte]
  · -- `a2Psi`
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOptSkip DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiItems
    refine List.all_eq_true.mpr fun ⟨pb, sK, gbN, u, v, pi⟩ hmem => ?_
    simp only [hEnvC, toKBSliceCtx, hEnvIsD1, hEnvSigs, hEnvGbs, Array.toList_map, List.flatMap_map] at hmem
    split_ifs at hmem with hpr
    · simp at hmem
    · have hprF := Bool.eq_false_iff.mpr hpr
      simp only [List.mem_flatMap] at hmem
      obtain ⟨s, hsMem, hsRest⟩ := hmem
      split_ifs at hsRest with hsxb
      · cases hsRest
      · simp only [List.mem_flatMap] at hsRest
        obtain ⟨gbN', hgbMem, hgbRest⟩ := hsRest
        split_ifs at hgbRest with hlp
        · cases hgbRest
        · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hgbRest
          obtain ⟨u', hu, v', hv, pi', hpi', pb', _, heq⟩ := hgbRest
          cases heq
          have hx2 : s.xb = 2 := by
            cases hb : (s.xb != 2)
            · simpa using hb
            · simp [hb, toKBDPState] at hsxb
          obtain ⟨bi0, hbi0Lt, hbi0Get, _⟩ := hSkBij s hsMem (by simp [hprF]) hx2
          have huN : u < nT := by rw [← hcnT]; exact hu
          have hvN : v < nT := by rw [← hcnT]; exact hv
          have hpiN : pi < nP := by rw [← hcNP]; exact hpi'
          obtain ⟨q2b, q3b, hq2, hq3, hdvOr⟩ :=
            (hA2S s hsMem (by simp [hprF]) gbN hgbMem (by simpa [toKBSliceCtx, toKBDPState] using hlp)).2.2 (by omega) (by omega) u huN v hvN pi hpiN
          have hbiEq : ((skToIdx.getOpt (if c.a == 1 then s.sv else s.svStd)).getD 0).toNat = bi0 := by
            rw [hbi0Get]; simp
          have hskIdxKB : env.getSkIdx (if c.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) = some bi0 := by
            unfold SliceEnv.getSkIdx
            have hskEq' : (if c.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) =
                toKBVKey (if c.a == 1 then s.sv else s.svStd) := by
              simp only [dpState_sv_eq, dpState_svStd_eq]; split_ifs <;> rfl
            rw [hskEq', show env.skMap.getOpt _ = _ from hSkEq _, hbi0Get]
            simp [hEnvPsiBlks, hPsiSz, hbi0Lt]
          have hblkGet : env.psiBlks.getD bi0 ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩ = toFDPsiBlock psiBlks[bi0]! := by
            simp [hEnvPsiBlks, Array.getD, hPsiSz, hbi0Lt]
          have hblkF := hPsiFields bi0 hbi0Lt
          rw [hbiEq] at hdvOr
          obtain ⟨hq2KB, hq2Lt⟩ := hEnvQB s tauBnd[u]! gbN q2b hq2
          obtain ⟨hq3KB, hq3Lt⟩ := hEnvQB s tauBnd[v]! gbN q3b hq3
          have hmatEq : DiskCovering.N30.Lower.Energy.FlowDuality.matGet (toFDPsiBlock psiBlks[bi0]!).matD u v halfNeg =
              VoronoiK4.matGet psiBlks[bi0]!.matD u v halfNeg := rfl
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2PsiEdgeOf
          simp only [hEnvC, hEnvTauBnd, array_getD_map_def toKBVKey rfl,
            array_getD_eq_getBang, hq2KB, hq3KB, Option.bind_eq_bind, Option.bind_some]
          rw [show (toKBSliceCtx c useIcLe).a = c.a from rfl, hskIdxKB]
          simp only [Option.bind_some, hblkGet]
          have hmatEq' : DiskCovering.N30.Lower.Energy.FlowDuality.matGet psiBlks[bi0]!.matD u v halfNeg =
              VoronoiK4.matGet psiBlks[bi0]!.matD u v halfNeg := rfl
          rcases hdvOr with hskip | hchk
          · simp only [toFDPsiBlock, hmatEq', hskip, ↓reduceIte, toKBSliceCtx, hHalfNeg]
          · by_cases hskip : VoronoiK4.matGet psiBlks[bi0]!.matD u v halfNeg ≤ halfNeg
            · simp only [toFDPsiBlock, hmatEq', hskip, ↓reduceIte, toKBSliceCtx, hHalfNeg]
            · have hbad1 : ¬ (psiBlks[bi0]!.nT ≤ u) := by rw [hblkF.1]; omega
              have hbad2 : ¬ (psiBlks[bi0]!.nT ≤ v) := by rw [hblkF.1]; omega
              have hbad3 : psiBlks[bi0]!.halfNeg = halfNeg := hblkF.2
              have hq2' := hEnvQBLt q2b hq2Lt pi hpiN
              have hq3' := hEnvQBLt q3b hq3Lt pi hpiN
              have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by
                rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
              have hpb0 : 0 < nPB := by rw [hnPB_eq]; cases c.useN3 <;> simp
              have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (q2b * nP + pi) < nPB * nQ := by
                calc _ < (if c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
                  _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
                  _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
              have hdstLt : q3b * nP + pi < nPB * nQ := by
                calc q3b * nP + pi < nQ := hq3'
                  _ = 1 * nQ := (Nat.one_mul _).symm
                  _ ≤ nPB * nQ := Nat.mul_le_mul_right _ hpb0
              have hgetD : ∀ (a : Array Int) (i : Nat) (d : Int), a[i]?.getD d = a.getD i d :=
                fun a i d => by by_cases h' : i < a.size <;> simp [Array.getD, h']
              simp only [toFDPsiBlock, hmatEq', toKBSliceCtx, hHalfNeg, hNegInf, hskip, ↓reduceIte,
                hbad1, hbad2, hbad3, bne_self_eq_false, decide_false, Bool.or_false, Bool.false_eq_true,
                DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a2EdgeOk, hEnvC, SliceEnv.stateIdx, hEnvNL, hEnvPi2, hcNQ, hcNP,

                Bool.and_false, Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel_left,
                beq_self_eq_true, hsrcLt, hdstLt, decide_true, Bool.true_and, Bool.and_true]
              by_cases hgt : halfNeg < pi1.getD ((if c.useN3 && pb then 1 else 0) * nQ + (q2b * nP + pi)) negInf
              · simp only [hgt, ↓reduceIte]; exact decide_eq_true (hchk _ hpbLt hgt)
              · simp only [hgt, ↓reduceIte]

private theorem a3Ok_of_nk
    {env : SliceEnv} {p : Online.AutoParams}
    {isD1Prune useIcLe : Bool} {tauBnd activeTaus : Array Online.VKey}
    {activeTau : Online.VKey → Bool} {tauAll : Array Online.VKey}
    {sigs : Array Online.DPState} {keptQBs : Array (Online.DPState × Online.VKey × Nat)}
    {nP nQ nPB : Nat} {c : Online.SliceCtx} {hMap : Online.FastMap Online.FKey}
    {tauAllIdx : Online.FastMap Online.VKey} {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {pi0 pi2 : Array Int} {st3 st4 : Online.OnlineStats}
    (hEnvC : env.c = toKBSliceCtx c useIcLe)
    (hEnvP : env.p = toKBAutoParams p)
    (hEnvSigs : env.sigs = sigs.map toKBDPState)
    (hEnvIsD1 : env.isD1Prune = isD1Prune)
    (hEnvTauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hEnvActiveTaus : env.activeTaus = activeTaus.map toKBVKey)
    (hEnvPi0 : env.pi0 = pi0)
    (hEnvPi2 : env.pi2 = pi2)
    (_hActTausKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf (toKBAutoParams p) = activeTaus.map toKBVKey)
    (hEnvAct : activeTau = fun t => if !isD1Prune then true else activeTaus.any (· == t))
    (hIsD1 : isD1Prune = (p.d == 1 && p.pruneD1))
    (hca_pa : c.a = p.a)
    (hEnvNL : env.nL = nPB * nQ)
    (hcNQ : c.nQ = nQ)
    (hcNP : c.nP = nP)
    (hnPB_eq : nPB = if c.useN3 then 2 else 1)
    (hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hEnvQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb → env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < keptQBs.size)
    (hEnvQBLt : ∀ qb, qb < keptQBs.size → ∀ pi, pi < nP → qb * nP + pi < nQ)
    (hEnvX : ∀ ti < tauAll.size, env.certX.getD ti 0 = c.X.getD ti 0)
    (hA3Loop : NKRest.a3Loop p tauBnd sigs isD1Prune activeTau nP nQ nPB c hMap tauAllIdx qbMap pi0 pi2 st3 = Except.ok st4) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Items env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) = true := by
  unfold NKRest.a3Loop at hA3Loop
  have hA3Loop' := hA3Loop
  have hA3S := forIn_array_except_ok_pure (fun s1 =>
    (isD1Prune && s1.xb != 0) = false →
    ∀ s2 ∈ sigs.toList, (isD1Prune && s2.xb != 0) = false →
    (c.a == 1 && s1.isLp && s2.isLp) = false →
    (c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0) = false →
    let ekSS := if c.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2
    ∃ ssoV, hMap.getOpt (Online.mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)) = some ssoV ∧
      ∀ tau ∈ tauBnd.toList, activeTau tau = true →
      ∃ ti dssV q3b q1b,
        (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
        hMap.getOpt (Online.mkDSSFace p s1 s2 tau ekSS) = some dssV ∧
        (qbMap.getOpt (s1, tau, if c.a == 1 then s2.gbL else s2.gbStd)).map Int.toNat = some q3b ∧
        (qbMap.getOpt (s2, tau, if c.a == 1 then s1.gbR else s1.gbStd)).map Int.toNat = some q1b ∧
        ∀ pi < nP, ∀ pb < nPB,
          pi2.getD (pb * nQ + (q3b * nP + pi)) 0 + (dssV + ssoV - c.X.getD ti 0) ≤
            pi0.getD (pb * nQ + (q1b * nP + pi)) 0)
    (fun s1 _ _ => by
      by_cases h1 : (isD1Prune && s1.xb != 0) = true; · simp [h1, pure, Except.pure]
      simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Bind.bind, Except.bind]
      cases hL2 : forIn (m := Except String) sigs _ _ with
      | error _ => trivial
      | ok _ =>
        simp only [pure, Except.pure]; intro _
        exact forIn_array_except_ok_pure _ (fun s2 _ _ => by
          by_cases h2 : (isD1Prune && s2.xb != 0) = true; · simp [h2, pure, Except.pure]
          simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (c.a == 1 && s1.isLp && s2.isLp) = true; · simp [h3, pure, Except.pure]
          simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0) = true; · simp [h4, pure, Except.pure]
          simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]
          dsimp only [Online.getF]
          cases hsso : hMap.getOpt (Online.mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)) with
          | none => trivial
          | some ssoV =>
            dsimp only [Bind.bind, Except.bind]
            cases hTL : forIn (m := Except String) tauBnd _ _ with
            | error _ => trivial
            | ok _ =>
              simp only [pure, Except.pure]; intro _ _ _
              refine ⟨ssoV, rfl, forIn_array_except_ok_pure _ (fun tau _ _ => by
                by_cases ha : activeTau tau = true
                · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                  | none => trivial
                  | some ti =>
                    cases hdss : hMap.getOpt (Online.mkDSSFace p s1 s2 tau _) with
                    | none => trivial
                    | some dssV =>
                      cases hq3 : (qbMap.getOpt (s1, tau, _)).map Int.toNat with
                      | none => trivial
                      | some q3b =>
                        cases hq1 : (qbMap.getOpt (s2, tau, _)).map Int.toNat with
                        | none => trivial
                        | some q1b =>
                          dsimp only [Bind.bind, Except.bind]
                          cases hpiL : forIn (m := Except String) [0:nP] _ _ with
                          | error _ => trivial
                          | ok _ =>
                            simp only [pure, Except.pure]; intro _
                            refine ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl,
                              forIn_range0_except_ok_pure _ (fun pi _ _ => by
                                cases hpbL : forIn (m := Except String) [0:nPB] _ _ with
                                | error _ => trivial
                                | ok _ =>
                                  simp only [pure, Except.pure]
                                  exact forIn_range0_except_ok_pure _ (fun pb _ _ => by
                                    have hgetD : ∀ (a : Array Int) (i : Nat), a[i]?.getD 0 = a.getD i 0 := fun a i => by
                                      by_cases h : i < a.size <;> simp [Array.getD, h]
                                    by_cases hgt : pi2.getD (pb * nQ + (q3b * nP + pi)) 0 + (dssV + ssoV - c.X.getD ti 0) > pi0.getD (pb * nQ + (q1b * nP + pi)) 0
                                    · simp only [show pi0.getD (pb * nQ + (q1b * nP + pi)) 0 <
                                        pi2.getD (pb * nQ + (q3b * nP + pi)) 0 + (dssV + ssoV - c.X.getD ti 0) by omega,
                                        ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
                                    · simp only [show ¬ (pi0.getD (pb * nQ + (q1b * nP + pi)) 0 <
                                        pi2.getD (pb * nQ + (q3b * nP + pi)) 0 + (dssV + ssoV - c.X.getD ti 0)) by omega,
                                        ↓reduceIte, pure, Except.pure]
                                      exact le_of_not_gt hgt) hpbL) hpiL⟩
                · simp [ha, pure, Except.pure]) hTL⟩) hL2) hA3Loop'
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Items
  refine List.all_eq_true.mpr fun ⟨pb, s1K, s2K, tauK, pi⟩ hmem => ?_
  simp only [hEnvC, hEnvP, hEnvIsD1, hEnvSigs, hEnvTauBnd, hEnvActiveTaus, Array.toList_map,
    list_filter_map_eq toKBVKey activeTau _ (fun t => by rw [hEnvAct, hIsD1]; exact isActiveTau_eq p activeTaus t),
    List.flatMap_map, List.mem_flatMap] at hmem
  obtain ⟨s1, hs1, h1r⟩ := hmem
  split_ifs at h1r with h1b; · cases h1r
  simp only [List.mem_flatMap] at h1r
  obtain ⟨s2, hs2, h2r⟩ := h1r
  split_ifs at h2r with h2b; · cases h2r
  simp only [Bool.or_eq_true] at h2b
  push Not at h2b
  have h2a := Bool.eq_false_iff.mpr h2b.1.1
  have h2c := Bool.eq_false_iff.mpr h2b.1.2
  have h2d := Bool.eq_false_iff.mpr h2b.2
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h2r
  obtain ⟨tau, ⟨htau, hact⟩, pi', hpi', pb', _, heq⟩ := h2r
  cases heq
  have hpiN : pi < nP := by rw [← hcNP]; simpa [toKBSliceCtx] using hpi'
  obtain ⟨ssoV, hsso, hrest⟩ := hA3S s1 hs1 (Bool.eq_false_iff.mpr h1b) s2 hs2 h2a h2c h2d
  obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hchk⟩ := hrest tau htau hact
  obtain ⟨htiKB, htiLt⟩ := hEnvTau tau ti hti
  obtain ⟨hq3KB, hq3Lt⟩ := hEnvQB s1 tau _ q3b hq3
  obtain ⟨hq1KB, hq1Lt⟩ := hEnvQB s2 tau _ q1b hq1
  obtain ⟨fDss, hslotDss⟩ := hEnvFace _ dssV (by unfold Online.mkDSSFace; split_ifs <;> (rw [canonFKey_tag]; decide)) hdss
  obtain ⟨fSso, hslotSso⟩ := hEnvFace _ ssoV (by unfold Online.mkSSOFace; split_ifs <;> (rw [canonFKey_tag]; decide)) hsso
  have hekSS : (if c.a == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp (toKBDPState s1) (toKBDPState s2)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd (toKBDPState s1) (toKBDPState s2)) =
      toKBEKey (if c.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2) := by
    rw [ssKeyLp_eq, ssKeyStd_eq]; split_ifs <;> rfl
  have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by
    rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
  have hq3' := hEnvQBLt q3b hq3Lt pi hpiN
  have hq1' := hEnvQBLt q1b hq1Lt pi hpiN
  have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (q3b * nP + pi) < nPB * nQ := by
    calc _ < (if c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
      _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
      _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
  have hdstLt : (if c.useN3 && pb then 1 else 0) * nQ + (q1b * nP + pi) < nPB * nQ := by
    calc _ < (if c.useN3 && pb then 1 else 0) * nQ + nQ := by omega
      _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
      _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOf
  simp only [hca_pa] at hekSS hslotDss hq3KB hq1KB hslotSso
  simp only [hEnvC, toKBSliceCtx, hEnvP, hEnvPi2, hEnvPi0, hca_pa, dpState_gbL_eq, dpState_gbR_eq, dpState_gbStd_eq,
    hekSS, mkDSSFace_eq, mkSSOFace_eq, hslotDss, hslotSso, htiKB, hq3KB, hq1KB,
    Option.bind_eq_bind, Option.bind_some, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk, SliceEnv.stateIdx,
    hEnvNL, hcNQ, hcNP, Nat.add_sub_cancel_left, beq_self_eq_true, decide_true, hsrcLt, hdstLt, Bool.true_and,
    DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3ExtraConst, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv, hEnvX ti htiLt]
  exact decide_eq_true (by have := hchk pi hpiN _ hpbLt; omega)

private theorem a3EarLp_step_ok
    {env : SliceEnv} {nkDm : Online.DonorMaps} {p : Online.AutoParams}
    {useIcLe : Bool} {tauBnd : Array Online.VKey}
    {activeTau : Online.VKey → Bool} {tauAll : Array Online.VKey}
    {keptQBs : Array (Online.DPState × Online.VKey × Nat)}
    {nP nQ nPB : Nat} {pairs : Array (Nat × Nat)}
    {c : Online.SliceCtx} {hMap : Online.FastMap Online.FKey} {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey} {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {pi0 pi2 : Array Int} {s1 s2 : Online.DPState} {stA stB : Online.OnlineStats}
    (ha1Eq : c.a = 1) (hsep0 : p.ooCutSep = 0) (hmtF : c.mTau = false)
    (hEnvC : env.c = toKBSliceCtx c useIcLe) (hEnvP : env.p = toKBAutoParams p)
    (hEnvPi0 : env.pi0 = pi0) (hEnvPi2 : env.pi2 = pi2)
    (hdmP : ∀ k, env.dm.pMap.getOpt (toKBVKey k) = nkDm.pMap.getOpt k)
    (hPairs : pairs = Online.getPairs c.e1 c.e2 c.a) (hcPairs : c.pairs = pairs) (hnP : nP = pairs.size)
    (hcNQ : c.nQ = nQ) (hcNP : c.nP = nP) (hcNPB : c.nPB = nPB) (hnPB_eq : nPB = if c.useN3 then 2 else 1)
    (hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvBnd : ∀ sp v, cMap.getOpt sp = some v → ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    (hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hEnvQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb → env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < keptQBs.size)
    (hEnvQBLt : ∀ qb, qb < keptQBs.size → ∀ pi, pi < nP → qb * nP + pi < nQ)
    (hEnvX : ∀ ti < tauAll.size, env.certX.getD ti 0 = c.X.getD ti 0)
    (hLoop : (do
      let ekSS := Online.ssKeyLp s1 s2
      let st' ← forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] stA fun gT st => do
        let sT : Online.DPState := ⟨false, 0, gT, 0, 0⟩
        let some psvT := nkDm.pMap.getOpt sT.sv | throw "a3e_psvT"
        let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
        let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
        let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
        let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
        let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
        let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
        let (fFan, bFan, _, _) := Online.sooFanLp sT s1.gbR s2.gbL
        let some baseF := Online.sumFArr hMap (#[fSSS, fL, fR] ++ fFan) | throw "a3e_baseF"
        let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
        let pats := Online.expandNormPats bFan.size c.e1 c.e2 1
        let st' ← forIn (m := Except String) pats st fun pat st => do
          let some bSum := Online.sumBPat cMap p.ooCutSep bFan pat | throw "a3e_b"
          let pLi := Online.pairIdxOf pairs pat.pL; let pRi := Online.pairIdxOf pairs pat.pR
          let st' ← forIn (m := Except String) tauBnd st fun tau st => do
            if !activeTau tau then return ForInStep.yield st
            let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3e_ti"
            let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau ekSS) | throw "a3e_dss"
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
            let sT : Online.DPState := ⟨true, 0, 0, gL, gR⟩
            let some psvT := nkDm.pMap.getOpt sT.sv | throw "a3elp_psv"
            let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
            let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
            let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
            let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
            let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
            let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
            let (fsLf, bsL, padOpt, bsR) := Online.sooFanLp sT s1.gbR s2.gbL
            let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
            let some baseF := Online.sumFArr hMap (#[fSSS, fL, fR] ++ fsLf) | throw "a3elp_baseF"
            let gCnt := 1 + gL + gR
            let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
            let pats := Online.expandLpPats bsL.size bsR.size c.e1 c.e2
            let st'' ← forIn (m := Except String) pats st fun pat st => do
              let some bSum := Online.sumBPat cMap p.ooCutSep allBs pat | throw "a3elp_b"
              let pLi := Online.pairIdxOf pairs pat.pL; let pRi := Online.pairIdxOf pairs pat.pR
              let st'' ← forIn (m := Except String) tauBnd st fun tau st => do
                if !activeTau tau then return ForInStep.yield st
                let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3elp_ti"
                let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau ekSS) | throw "a3elp_dss"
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
      else pure (ForInStep.yield st')) = Except.ok (ForInStep.yield stB))
    {tip : Online.DPState}
    (htipNK : tip ∈ ((List.range (min p.gMax p.s1gMax + 1)).map fun gT => (⟨false, 0, gT, 0, 0⟩ : Online.DPState)) ++
      (if s1.isLp || s2.isLp then [] else
        (List.range (p.gLpMax + 1)).flatMap fun gL =>
          (List.range (p.gLpMax + 1 - gL)).filterMap fun gR =>
            if 1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0 then none
            else some ⟨true, 0, 0, gL, gR⟩))
    {pat : Online.CutPat} {tau : Online.VKey} {pb : Bool}
    (hpatMem : pat ∈ (match (Online.sooFanLp tip s1.gbR s2.gbL).2.2.1 with
      | some _ => Online.expandLpPats (Online.sooFanLp tip s1.gbR s2.gbL).2.1.size (Online.sooFanLp tip s1.gbR s2.gbL).2.2.2.size c.e1 c.e2
      | none => Online.expandNormPats (Online.sooFanLp tip s1.gbR s2.gbL).2.1.size c.e1 c.e2 1).toList)
    (htauMem : tau ∈ tauBnd.toList) (hact : activeTau tau = true) :
    (match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env (pb, toKBDPState s1, toKBDPState s2, toKBDPState tip, toKBCutPat pat, toKBVKey tau) with
      | none => false | some b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env b) = true := by
  have hSh := a3EarShapeOf_eq (env := env) (p := p) (c := c) hEnvP
    (by simp [hEnvC, toKBSliceCtx]) (by simp [hEnvC, toKBSliceCtx]) (by simp [hEnvC, toKBSliceCtx]) s1 s2 tip
  have hgetD : ∀ (a : Array Int) (i : Nat), a[i]?.getD 0 = a.getD i 0 := fun a i => by
    by_cases h : i < a.size <;> simp [Array.getD, h]
  have ha1 : (c.a == 1) = true := by simp [ha1Eq]
  dsimp only [Bind.bind, Except.bind] at hLoop
  cases hG : forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] stA _ with
  | error e => rw [hG] at hLoop; cases hLoop
  | ok st' =>
    rw [hG] at hLoop; dsimp only at hLoop
    rcases List.mem_append.mp htipNK with hNormTip | hLpTip
    · simp only [List.mem_map, List.mem_range] at hNormTip
      obtain ⟨gT, hgT, rfl⟩ := hNormTip
      have hNorm := forIn_range0_except_ok_pure
        (fun gT' =>
          let sT : Online.DPState := ⟨false, 0, gT', 0, 0⟩
          let ekSS := Online.ssKeyLp s1 s2
          let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
          let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
          let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
          let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
          let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
          let fan := Online.sooFanLp sT s1.gbR s2.gbL
          ∃ psvT baseF, nkDm.pMap.getOpt sT.sv = some psvT ∧
            Online.sumFArr hMap (#[fSSS, fL, fR] ++ fan.1) = some baseF ∧
            ∀ pat' ∈ (Online.expandNormPats fan.2.1.size c.e1 c.e2 1).toList,
              ∃ bSum, Online.sumBPat cMap p.ooCutSep fan.2.1 pat' = some bSum ∧
              ∀ tau' ∈ tauBnd.toList, activeTau tau' = true →
                ∃ ti dssV q3b q1b,
                  (tauAllIdx.getOpt tau').map Int.toNat = some ti ∧
                  hMap.getOpt (Online.mkDSSFace p s1 s2 tau' ekSS) = some dssV ∧
                  (qbMap.getOpt (s1, tau', sT.gbL)).map Int.toNat = some q3b ∧
                  (qbMap.getOpt (s2, tau', sT.gbR)).map Int.toNat = some q1b ∧
                  ∀ pb' < nPB,
                    pi2.getD (pb' * nQ + (q3b * nP + Online.pairIdxOf pairs pat'.pL)) 0 +
                      (VoronoiK2.upperPiRat (-2 * psvT) c.den + dssV + baseF + bSum + c.lamEar +
                        (if c.gThr > 0 && gT' ≥ c.gThr then c.lamG else 0) -
                        (c.X.getD ti 0 + c.A + Int.ofNat gT' * c.Bp + Int.ofNat pat'.nc1 * c.M + Int.ofNat pat'.nc2 * c.Me2)) ≤
                      pi0.getD (pb' * nQ + (q1b * nP + Online.pairIdxOf pairs pat'.pR)) 0)
        (fun gT' _ st0 => by
          cases hpsv : nkDm.pMap.getOpt _ with
          | none => trivial
          | some psvT =>
            cases hbf : Online.sumFArr hMap _ with
            | none => trivial
            | some baseF =>
              simp only [hpsv, hbf]
              simp only [pure, Except.pure]
              refine match_except_bind_yield fun _ hP => ?_
              refine ⟨psvT, baseF, rfl, rfl, forIn_array_except_ok_pure _ (fun pat' _ _ => by
                  cases hbs : Online.sumBPat cMap p.ooCutSep _ pat' with
                  | none => trivial
                  | some bSum =>
                    simp only
                    refine match_except_bind_yield fun _ hT => ?_
                    refine ⟨bSum, rfl, forIn_array_except_ok_pure _ (fun tau' _ _ => by
                        by_cases ha : activeTau tau' = true
                        · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          cases hti : (tauAllIdx.getOpt tau').map Int.toNat with
                          | none => simp only [throw, throwThe, MonadExceptOf.throw]
                          | some ti =>
                            dsimp only
                            cases hdss : hMap.getOpt _ with
                            | none => simp only [Online.getF, hdss, throw, throwThe, MonadExceptOf.throw]
                            | some dssV =>
                              simp only [Online.getF, hdss]
                              cases hq3 : (qbMap.getOpt _).map Int.toNat with
                              | none => simp only [throw, throwThe, MonadExceptOf.throw]
                              | some q3b =>
                                dsimp only
                                cases hq1 : (qbMap.getOpt _).map Int.toNat with
                                | none => simp only [throw, throwThe, MonadExceptOf.throw]
                                | some q1b =>
                                  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                  apply match_except_bind_yield; intro _ hpbL _
                                  refine ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl,
                                    forIn_range0_except_ok_pure _ (fun pb' _ _ => by
                                      split_ifs <;> (first | exact (True.intro : True) | (dsimp only; omega))) hpbL⟩
                        · simp [ha]) hT⟩) hP⟩) hG gT hgT
      obtain ⟨psvT, baseF, hpsv, hbf, hPatAll⟩ := hNorm
      rcases hfan : Online.sooFanLp ⟨false, 0, gT, 0, 0⟩ s1.gbR s2.gbL with ⟨fFan, bsL, padOpt, bsR⟩
      have hpadNone : padOpt = none := by
        unfold Online.sooFanLp at hfan; by_cases hg0 : (gT == 0) = true <;> simp [hg0] at hfan <;> exact hfan.2.2.1.symm
      subst hpadNone
      have hpatMem' : pat ∈ (Online.expandNormPats bsL.size c.e1 c.e2 1).toList := by simpa [hfan] using hpatMem
      have hbf' := hbf; simp only [hfan] at hbf'
      have hPatAll' := hPatAll; rw [hfan] at hPatAll'
      obtain ⟨bSum, hbs, hTauAll⟩ := hPatAll' pat hpatMem'
      obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hchk⟩ := hTauAll tau htauMem hact
      obtain ⟨fBaseI, pBaseI, hResF, _⟩ := sumFArr_to_resolveFaceList hEnvFace hEnvPad hbf'
      obtain ⟨bIdxs, hResB⟩ := sumBPat_to_resolveBndList (off := 3) (fs := #[]) hEnvBnd hbs
      obtain ⟨fDss, hslotDss⟩ := hEnvFace _ dssV (by unfold Online.mkDSSFace; split_ifs <;> (rw [canonFKey_tag]; decide)) hdss
      obtain ⟨htiKB, htiLt⟩ := hEnvTau tau ti hti
      obtain ⟨hq3KB, hq3Lt⟩ := hEnvQB s1 tau _ q3b hq3
      obtain ⟨hq1KB, hq1Lt⟩ := hEnvQB s2 tau _ q1b hq1
      have hpLiLt : Online.pairIdxOf pairs pat.pL < nP := by rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pL
      have hpRiLt : Online.pairIdxOf pairs pat.pR < nP := by rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pR
      have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
      have hq3' := hEnvQBLt q3b hq3Lt _ hpLiLt
      have hq1' := hEnvQBLt q1b hq1Lt _ hpRiLt
      have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (q3b * nP + Online.pairIdxOf pairs pat.pL) < nPB * nQ := by
        calc _ < _ + nQ := Nat.add_lt_add_left hq3' _
          _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
          _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
      have hdstLt : (if c.useN3 && pb then 1 else 0) * nQ + (q1b * nP + Online.pairIdxOf pairs pat.pR) < nPB * nQ := by
        calc _ < _ + nQ := Nat.add_lt_add_left hq1' _
          _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
          _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
      have hresCons : ∀ fks, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env fks = some (fBaseI, pBaseI, baseF) →
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) (toKBVKey tau) (toKBEKey (Online.ssKeyLp s1 s2)) :: fks) =
          some (fDss :: fBaseI, pBaseI, dssV + baseF) := fun fks hf => by
        rw [mkDSSFace_eq]
        have hne : ((toKBFKey (Online.mkDSSFace p s1 s2 tau (Online.ssKeyLp s1 s2))).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = false :=
          beq_false_of_ne (by unfold Online.mkDSSFace; split_ifs <;> (dsimp only [toKBFKey]; rw [canonFKey_tag]; decide))
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList
        simp only [hf, Option.bind_eq_bind, Option.bind_some, hne, Bool.false_eq_true, ↓reduceIte, hslotDss]
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf
      dsimp only
      rw [hSh]; simp only [ha1, ↓reduceIte, hfan]
      rw [show env.dm.pMap.getOpt (toKBVKey _) = some psvT by rw [hdmP, hpsv]]
      simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat, hEnvC, toKBSliceCtx, hEnvP, ha1, htiKB, hq3KB, hq1KB,
        Option.bind_eq_bind, Option.bind_some, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk, SliceEnv.stateIdx, SliceEnv.nL,
        hcNQ, hcNP, hcNPB, hcPairs, hEnvPi0, hEnvPi2,
        beq_self_eq_true, ↓reduceIte,
        DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3EarExtraConst, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv, hEnvX ti htiLt,
        hmtF, Bool.false_and, Bool.false_eq_true, pairIdxOf_eq, toKBCutPat]
      have hResB' := hResB
      simp only [hsep0] at hResB'
      rw [hresCons _ hResF, Option.bind_some]
      erw [hResB']
      simp only [Option.bind_some, Nat.add_sub_cancel_left, beq_self_eq_true, hsrcLt, hdstLt, decide_true, Bool.true_and,
        DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.mAlphaCost, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, zero_mul, add_zero, ← upperPiRat_parity]
      exact decide_eq_true (by
        have := hchk _ hpbLt
        by_cases hg1 : 0 < c.gThr <;> by_cases hg2 : c.gThr ≤ gT <;>
          simp only [hg1, hg2, ge_iff_le, decide_true, decide_false, Bool.and_self,
            Bool.false_and, Bool.and_false, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at this ⊢ <;> omega)
    · split_ifs at hLpTip with hlpAB
      · cases hLpTip
      · simp only [Bool.or_eq_true] at hlpAB; push Not at hlpAB
        have hlpT : (!s1.isLp && !s2.isLp) = true := by simp [hlpAB.1, hlpAB.2]
        simp only [hlpT, ↓reduceIte] at hLoop
        cases hGL : forIn (m := Except String) [0:p.gLpMax + 1] st' _ with
        | error e => rw [hGL] at hLoop; cases hLoop
        | ok _ =>
          simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hLpTip
          obtain ⟨gL, hgL, gR, hgR, hsk⟩ := hLpTip
          by_cases hskC : (decide (1 + gL + gR > p.s1gMax + 1) && c.e1 == 0 && c.e2 == 0) = true
          · rw [ite_eq_left hskC] at hsk; cases hsk
          · rw [ite_eq_right hskC] at hsk; cases hsk
            have hLp := forIn_range0_except_ok_pure
              (fun gL' => ∀ gR' < p.gLpMax + 1 - gL',
                (decide (1 + gL' + gR' > p.s1gMax + 1) && c.e1 == 0 && c.e2 == 0) = false →
                let sT : Online.DPState := ⟨true, 0, 0, gL', gR'⟩
                let ekSS := Online.ssKeyLp s1 s2
                let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
                let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
                let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
                let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
                let fan := Online.sooFanLp sT s1.gbR s2.gbL
                let allBs := match fan.2.2.1 with | some bp => (fan.2.1.push bp) ++ fan.2.2.2 | none => fan.2.1
                ∃ psvT baseF, nkDm.pMap.getOpt sT.sv = some psvT ∧
                  Online.sumFArr hMap (#[fSSS, fL, fR] ++ fan.1) = some baseF ∧
                  ∀ pat' ∈ (Online.expandLpPats fan.2.1.size fan.2.2.2.size c.e1 c.e2).toList,
                    ∃ bSum, Online.sumBPat cMap p.ooCutSep allBs pat' = some bSum ∧
                    ∀ tau' ∈ tauBnd.toList, activeTau tau' = true →
                      ∃ ti dssV q3b q1b,
                        (tauAllIdx.getOpt tau').map Int.toNat = some ti ∧
                        hMap.getOpt (Online.mkDSSFace p s1 s2 tau' ekSS) = some dssV ∧
                        (qbMap.getOpt (s1, tau', sT.gbL)).map Int.toNat = some q3b ∧
                        (qbMap.getOpt (s2, tau', sT.gbR)).map Int.toNat = some q1b ∧
                        ∀ pb' < nPB,
                          pi2.getD (pb' * nQ + (q3b * nP + Online.pairIdxOf pairs pat'.pL)) 0 +
                            (VoronoiK2.upperPiRat (-2 * psvT) c.den + dssV + baseF + bSum + c.lamEar +
                              (if c.gThr > 0 && 1 + gL' + gR' ≥ c.gThr then c.lamG else 0) -
                              (c.X.getD ti 0 + c.A + Int.ofNat (1 + gL' + gR') * c.Bp + c.Leaf + Int.ofNat pat'.nc1 * c.M + Int.ofNat pat'.nc2 * c.Me2)) ≤
                            pi0.getD (pb' * nQ + (q1b * nP + Online.pairIdxOf pairs pat'.pR)) 0)
              (fun gL' _ _ => by
                cases hGR : forIn (m := Except String) [0:p.gLpMax + 1 - gL'] _ _ with
                | error _ => trivial
                | ok _ =>
                  simp only [pure, Except.pure]
                  exact forIn_range0_except_ok_pure _ (fun gR' _ st0 => by
                    by_cases hsk' : (decide (1 + gL' + gR' > p.s1gMax + 1) && c.e1 == 0 && c.e2 == 0) = true
                    · simp [hsk', pure, Except.pure]
                    · simp only [Bool.eq_false_iff.mpr hsk', Bool.false_eq_true, ↓reduceIte]
                      cases hpsv : nkDm.pMap.getOpt _ with
                      | none => trivial
                      | some psvT =>
                        cases hbf : Online.sumFArr hMap _ with
                        | none => trivial
                        | some baseF =>
                          simp only
                          simp only [pure, Except.pure]
                          refine match_except_bind_yield fun _ hP => ?_
                          refine fun _ => ⟨psvT, baseF, rfl, rfl, forIn_array_except_ok_pure _ (fun pat' _ _ => by
                              cases hbs : Online.sumBPat cMap p.ooCutSep _ pat' with
                              | none => trivial
                              | some bSum =>
                                simp only
                                refine match_except_bind_yield fun _ hT => ?_
                                refine ⟨bSum, rfl, forIn_array_except_ok_pure _ (fun tau' _ _ => by
                                    by_cases ha : activeTau tau' = true
                                    · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                      cases hti : (tauAllIdx.getOpt tau').map Int.toNat with
                                      | none => simp only [throw, throwThe, MonadExceptOf.throw]
                                      | some ti =>
                                        dsimp only
                                        cases hdss : hMap.getOpt _ with
                                        | none => simp only [Online.getF, hdss, throw, throwThe, MonadExceptOf.throw]
                                        | some dssV =>
                                          simp only [Online.getF, hdss]
                                          cases hq3 : (qbMap.getOpt _).map Int.toNat with
                                          | none => simp only [throw, throwThe, MonadExceptOf.throw]
                                          | some q3b =>
                                            dsimp only
                                            cases hq1 : (qbMap.getOpt _).map Int.toNat with
                                            | none => simp only [throw, throwThe, MonadExceptOf.throw]
                                            | some q1b =>
                                              dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                              apply match_except_bind_yield; intro _ hpbL _
                                              refine ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl,
                                                forIn_range0_except_ok_pure _ (fun pb' _ _ => by
                                                  split_ifs <;> (first | exact (True.intro : True) | (dsimp only; omega))) hpbL⟩
                                    · simp [ha]) hT⟩) hP⟩) hGR) hGL gL hgL gR hgR (Bool.eq_false_iff.mpr hskC)
            obtain ⟨psvT, baseF, hpsv, hbf, hPatAll⟩ := hLp
            rcases hfan : Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL with ⟨fsLf, bsL, padOpt, bsR⟩
            cases padOpt with
            | none => exfalso; unfold Online.sooFanLp at hfan; simp only at hfan; cases hfan
            | some bp =>
              have hpatMem' : pat ∈ (Online.expandLpPats bsL.size bsR.size c.e1 c.e2).toList := by simpa [hfan] using hpatMem
              have hbf' := hbf; simp only [hfan] at hbf'
              have hPatAll' := hPatAll; rw [hfan] at hPatAll'
              obtain ⟨bSum, hbs, hTauAll⟩ := hPatAll' pat hpatMem'
              obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hchk⟩ := hTauAll tau htauMem hact
              obtain ⟨fBaseI, pBaseI, hResF, _⟩ := sumFArr_to_resolveFaceList hEnvFace hEnvPad hbf'
              obtain ⟨bIdxs, hResB⟩ := sumBPat_to_resolveBndList (off := 3) (fs := #[]) hEnvBnd hbs
              obtain ⟨fDss, hslotDss⟩ := hEnvFace _ dssV (by unfold Online.mkDSSFace; split_ifs <;> (rw [canonFKey_tag]; decide)) hdss
              obtain ⟨htiKB, htiLt⟩ := hEnvTau tau ti hti
              obtain ⟨hq3KB, hq3Lt⟩ := hEnvQB s1 tau _ q3b hq3
              obtain ⟨hq1KB, hq1Lt⟩ := hEnvQB s2 tau _ q1b hq1
              have hpLiLt : Online.pairIdxOf pairs pat.pL < nP := by rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pL
              have hpRiLt : Online.pairIdxOf pairs pat.pR < nP := by rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pR
              have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
              have hq3' := hEnvQBLt q3b hq3Lt _ hpLiLt
              have hq1' := hEnvQBLt q1b hq1Lt _ hpRiLt
              have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (q3b * nP + Online.pairIdxOf pairs pat.pL) < nPB * nQ := by
                calc _ < _ + nQ := Nat.add_lt_add_left hq3' _
                  _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
                  _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
              have hdstLt : (if c.useN3 && pb then 1 else 0) * nQ + (q1b * nP + Online.pairIdxOf pairs pat.pR) < nPB * nQ := by
                calc _ < _ + nQ := Nat.add_lt_add_left hq1' _
                  _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
                  _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
              have hresCons : ∀ fks, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env fks = some (fBaseI, pBaseI, baseF) →
                  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env
                    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) (toKBVKey tau) (toKBEKey (Online.ssKeyLp s1 s2)) :: fks) =
                  some (fDss :: fBaseI, pBaseI, dssV + baseF) := fun fks hf => by
                rw [mkDSSFace_eq]
                have hne : ((toKBFKey (Online.mkDSSFace p s1 s2 tau (Online.ssKeyLp s1 s2))).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = false :=
                  beq_false_of_ne (by unfold Online.mkDSSFace; split_ifs <;> (dsimp only [toKBFKey]; rw [canonFKey_tag]; decide))
                unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList
                simp only [hf, Option.bind_eq_bind, Option.bind_some, hne, Bool.false_eq_true, ↓reduceIte, hslotDss]
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf
              dsimp only
              rw [hSh]; simp only [ha1, ↓reduceIte, hfan]
              rw [show env.dm.pMap.getOpt (toKBVKey _) = some psvT by rw [hdmP, hpsv]]
              have hResB' := hResB
              simp only [hsep0] at hResB'
              simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat, hEnvC, toKBSliceCtx, hEnvP, ha1,
                Option.bind_eq_bind, Option.bind_some, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk, SliceEnv.stateIdx, SliceEnv.nL,
                hcNQ, hcNP, hcNPB, hcPairs, hEnvPi0, hEnvPi2,
                beq_self_eq_true,
                DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3EarExtraConst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.mAlphaCost, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv,
                hmtF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                ← upperPiRat_parity, pairIdxOf_eq, toKBCutPat]
              rw [hresCons _ hResF, Option.bind_some]
              erw [hResB']
              simp only [Option.bind_some, htiKB, hq3KB, hq1KB, Nat.add_sub_cancel_left, beq_self_eq_true,
                hsrcLt, hdstLt, decide_true, Bool.true_and]
              exact decide_eq_true (by
                have := hchk _ hpbLt
                simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at this ⊢
                have hgtEq : (if (decide (c.gThr > 0) && decide (1 + gL + gR ≥ c.gThr)) = true then c.lamG else 0) =
                    (if (decide (0 < c.gThr) && decide (c.gThr ≤ 1 + gL + gR)) = true then c.lamG else 0) := by
                  simp only [gt_iff_lt, ge_iff_le]
                rw [hgtEq] at this
                rw [hEnvX ti htiLt]
                omega)

private theorem a3EarStd_step_ok
    {env : SliceEnv} {nkDm : Online.DonorMaps} {p : Online.AutoParams}
    {useIcLe : Bool} {tauBnd : Array Online.VKey}
    {activeTau : Online.VKey → Bool} {tauAll : Array Online.VKey}
    {keptQBs : Array (Online.DPState × Online.VKey × Nat)}
    {nP nQ nPB : Nat} {pairs : Array (Nat × Nat)}
    {c : Online.SliceCtx} {hMap : Online.FastMap Online.FKey} {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey} {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {pi0 pi2 : Array Int} {s1 s2 : Online.DPState} {stA stB : Online.OnlineStats}
    (ha1Ne : c.a ≠ 1)
    (hEnvC : env.c = toKBSliceCtx c useIcLe) (hEnvP : env.p = toKBAutoParams p)
    (hEnvPi0 : env.pi0 = pi0) (hEnvPi2 : env.pi2 = pi2)
    (hdmP : ∀ k, env.dm.pMap.getOpt (toKBVKey k) = nkDm.pMap.getOpt k)
    (hPairs : pairs = Online.getPairs c.e1 c.e2 c.a) (hcPairs : c.pairs = pairs) (hnP : nP = pairs.size)
    (hcNQ : c.nQ = nQ) (hcNP : c.nP = nP) (hcNPB : c.nPB = nPB) (hnPB_eq : nPB = if c.useN3 then 2 else 1)
    (hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvBnd : ∀ sp v, cMap.getOpt sp = some v → ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    (hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hEnvQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb → env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < keptQBs.size)
    (hEnvQBLt : ∀ qb, qb < keptQBs.size → ∀ pi, pi < nP → qb * nP + pi < nQ)
    (hEnvX : ∀ ti < tauAll.size, env.certX.getD ti 0 = c.X.getD ti 0)
    (hLoop : forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] stA (fun gT st => do
      if p.reg == 0 && gT < 1 then return ForInStep.yield st
      let sh := Online.buildEar1StdShape p s1 s2 gT
      let some psvT := nkDm.pMap.getOpt sh.svT | throw "a3es_psv"
      let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
      let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
      let pats := Online.expandNormPats sh.bsBase.size c.e1 c.e2 0
      let st' ← forIn (m := Except String) pats st fun pat st => do
        let some fSum := Online.sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat | throw "a3es_f"
        let some bSum := Online.sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3es_b"
        let pLi := Online.pairIdxOf pairs pat.pL; let pRi := Online.pairIdxOf pairs pat.pR
        let st' ← forIn (m := Except String) tauBnd st fun tau st => do
          if !activeTau tau then return ForInStep.yield st
          let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3es_ti"
          let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekSS) | throw "a3es_dss"
          let some q3b := (qbMap.getOpt (s1, tau, sh.gbT)).map Int.toNat | throw "a3es_q3"
          let some q1b := (qbMap.getOpt (s2, tau, sh.gbT)).map Int.toNat | throw "a3es_q1"
          let mCost :=
            if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (Online.mAlphaIndex p tau 0) 0
            else Int.ofNat pat.nc1 * c.M
          let w := svPi + dssV + fSum + bSum + c.lamEar + gBonus -
            (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + mCost + Int.ofNat pat.nc2 * c.Me2)
          let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
          let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
            if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3es"
            pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
          pure (ForInStep.yield st')
        pure (ForInStep.yield st')
      pure (ForInStep.yield st')) = Except.ok stB)
    {gT : Nat} (hgT : gT < min p.gMax p.s1gMax + 1) (hsk : (p.reg == 0 && gT < 1) = false)
    {pat : Online.CutPat} {tau : Online.VKey} {pb : Bool}
    (hpatMem : pat ∈ (Online.expandNormPats (Online.buildEar1StdShape p s1 s2 gT).bsBase.size c.e1 c.e2 0).toList)
    (htauMem : tau ∈ tauBnd.toList) (hact : activeTau tau = true) :
    (match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env (pb, toKBDPState s1, toKBDPState s2, toKBDPState ⟨false, 0, gT, 0, 0⟩, toKBCutPat pat, toKBVKey tau) with
      | none => false | some b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env b) = true := by
  have hSh := a3EarShapeOf_eq (env := env) (p := p) (c := c) hEnvP
    (by simp [hEnvC, toKBSliceCtx]) (by simp [hEnvC, toKBSliceCtx]) (by simp [hEnvC, toKBSliceCtx]) s1 s2 ⟨false, 0, gT, 0, 0⟩
  have hgetD : ∀ (a : Array Int) (i : Nat), a[i]?.getD 0 = a.getD i 0 := fun a i => by
    by_cases h : i < a.size <;> simp [Array.getD, h]
  have ha1 : (c.a == 1) = false := beq_false_of_ne ha1Ne
  have hAll := forIn_range0_except_ok_pure
    (fun gT' => (p.reg == 0 && gT' < 1) = false →
      let sh := Online.buildEar1StdShape p s1 s2 gT'
      ∃ psvT, nkDm.pMap.getOpt sh.svT = some psvT ∧
        ∀ pat' ∈ (Online.expandNormPats sh.bsBase.size c.e1 c.e2 0).toList,
          ∃ fSum bSum,
            Online.sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat' = some fSum ∧
            Online.sumBPat cMap p.ooCutSep sh.bsBase pat' = some bSum ∧
            ∀ tau' ∈ tauBnd.toList, activeTau tau' = true →
              ∃ ti dssV q3b q1b,
                (tauAllIdx.getOpt tau').map Int.toNat = some ti ∧
                hMap.getOpt (Online.mkDSSFace p s1 s2 tau' sh.ekSS) = some dssV ∧
                (qbMap.getOpt (s1, tau', sh.gbT)).map Int.toNat = some q3b ∧
                (qbMap.getOpt (s2, tau', sh.gbT)).map Int.toNat = some q1b ∧
                ∀ pb' < nPB,
                  pi2.getD (pb' * nQ + (q3b * nP + Online.pairIdxOf pairs pat'.pL)) 0 +
                    (VoronoiK2.upperPiRat (-2 * psvT) c.den + dssV + fSum + bSum + c.lamEar +
                      (if c.gThr > 0 && gT' ≥ c.gThr then c.lamG else 0) -
                      (c.X.getD ti 0 + c.A + Int.ofNat gT' * c.Bp +
                        (if c.mTau && pat'.nc1 == 1 then c.mAlpha.getD (Online.mAlphaIndex p tau' 0) 0 else Int.ofNat pat'.nc1 * c.M) +
                        Int.ofNat pat'.nc2 * c.Me2)) ≤
                    pi0.getD (pb' * nQ + (q1b * nP + Online.pairIdxOf pairs pat'.pR)) 0)
    (fun gT' _ st0 => by
      by_cases hsk' : (p.reg == 0 && decide (gT' < 1)) = true
      · rw [ite_eq_left hsk']; simp only [pure, Except.pure]; exact fun h => absurd (hsk'.symm.trans h) (by decide)
      · simp only [Bool.eq_false_iff.mpr hsk', Bool.false_eq_true, ↓reduceIte]
        cases hpsv : nkDm.pMap.getOpt _ with
        | none => simp [throw, throwThe, MonadExceptOf.throw]
        | some psvT =>
          simp only
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          refine match_except_bind_yield fun _ hP => ?_
          refine fun _ => ⟨psvT, rfl, forIn_array_except_ok_pure _ (fun pat' _ _ => by
              cases hfs : Online.sumFArrOO hMap p.ooCutSep 3 _ _ pat' with
              | none => trivial
              | some fSum =>
                cases hbs : Online.sumBPat cMap p.ooCutSep _ pat' with
                | none => trivial
                | some bSum =>
                  simp only
                  refine match_except_bind_yield fun _ hT => ?_
                  refine ⟨fSum, bSum, rfl, rfl, forIn_array_except_ok_pure _ (fun tau' _ _ => by
                      by_cases ha : activeTau tau' = true
                      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        cases hti : (tauAllIdx.getOpt tau').map Int.toNat with
                        | none => simp only [throw, throwThe, MonadExceptOf.throw]
                        | some ti =>
                          dsimp only
                          cases hdss : hMap.getOpt _ with
                          | none => simp only [Online.getF, hdss, throw, throwThe, MonadExceptOf.throw]
                          | some dssV =>
                            simp only [Online.getF, hdss]
                            cases hq3 : (qbMap.getOpt _).map Int.toNat with
                            | none => simp only [throw, throwThe, MonadExceptOf.throw]
                            | some q3b =>
                              dsimp only
                              cases hq1 : (qbMap.getOpt _).map Int.toNat with
                              | none => simp only [throw, throwThe, MonadExceptOf.throw]
                              | some q1b =>
                                dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                apply match_except_bind_yield; intro _ hpbL _
                                refine ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl,
                                  forIn_range0_except_ok_pure _ (fun pb' _ _ => by
                                    split_ifs <;> (first | exact (True.intro : True) | (dsimp only; omega))) hpbL⟩
                      · simp [ha]) hT⟩) hP⟩) hLoop gT hgT hsk
  obtain ⟨psvT, hpsv, hPatAll⟩ := hAll
  obtain ⟨fSum, bSum, hfs, hbs, hTauAll⟩ := hPatAll pat hpatMem
  obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hchk⟩ := hTauAll tau htauMem hact
  obtain ⟨fBaseI, pBaseI, hResF, _⟩ := sumFArrOO_to_resolveFaceList hEnvFace hEnvPad hfs
  obtain ⟨bIdxs, hResB⟩ := sumBPat_to_resolveBndList (off := 3) (fs := (Online.buildEar1StdShape p s1 s2 gT).fsBase.map toKBFKey) hEnvBnd hbs
  obtain ⟨fDss, hslotDss⟩ := hEnvFace _ dssV (by unfold Online.mkDSSFace; split_ifs <;> (rw [canonFKey_tag]; decide)) hdss
  obtain ⟨htiKB, htiLt⟩ := hEnvTau tau ti hti
  obtain ⟨hq3KB, hq3Lt⟩ := hEnvQB s1 tau _ q3b hq3
  obtain ⟨hq1KB, hq1Lt⟩ := hEnvQB s2 tau _ q1b hq1
  have hpLiLt : Online.pairIdxOf pairs pat.pL < nP := by rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pL
  have hpRiLt : Online.pairIdxOf pairs pat.pR < nP := by rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pR
  have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
  have hq3' := hEnvQBLt q3b hq3Lt _ hpLiLt
  have hq1' := hEnvQBLt q1b hq1Lt _ hpRiLt
  have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (q3b * nP + Online.pairIdxOf pairs pat.pL) < nPB * nQ := by
    calc _ < _ + nQ := Nat.add_lt_add_left hq3' _
      _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
      _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
  have hdstLt : (if c.useN3 && pb then 1 else 0) * nQ + (q1b * nP + Online.pairIdxOf pairs pat.pR) < nPB * nQ := by
    calc _ < _ + nQ := Nat.add_lt_add_left hq1' _
      _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
      _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf
  dsimp only
  rw [hSh]; simp only [ha1, Bool.false_eq_true, ↓reduceIte]
  rw [show env.dm.pMap.getOpt (toKBVKey _) = some psvT by rw [hdmP, hpsv]]
  cases happ : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat p.ooCutSep 3 _ _ (toKBCutPat pat) with
  | mk fksTail bSpecs =>
    have hfk := congrArg Prod.fst happ; have hbs' := congrArg Prod.snd happ
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat at hfk hbs'; dsimp only at hfk hbs'
    rw [hfk] at hResF; rw [hbs'] at hResB
    have hne : ((toKBFKey (Online.mkDSSFace p s1 s2 tau (Online.buildEar1StdShape p s1 s2 gT).ekSS)).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = false :=
      beq_false_of_ne (by unfold Online.mkDSSFace; split_ifs <;> (dsimp only [toKBFKey]; rw [canonFKey_tag]; decide))
    have hresCons : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) (toKBVKey tau) (toKBEKey (Online.buildEar1StdShape p s1 s2 gT).ekSS) :: fksTail) =
        some (fDss :: fBaseI, pBaseI, dssV + fSum) := by
      rw [mkDSSFace_eq]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList
      simp only [hResF, Option.bind_eq_bind, Option.bind_some, hne, Bool.false_eq_true, ↓reduceIte, hslotDss]
    simp only [hEnvC, toKBSliceCtx, hEnvP, show (if c.a == 1 then 0 else (toKBAutoParams p).ooCutSep) = p.ooCutSep by simp [ha1Ne, toKBAutoParams]]
    erw [happ]
    simp only [hresCons, hResB, htiKB, hq3KB, hq1KB, Option.bind_eq_bind, Option.bind_some,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk, SliceEnv.stateIdx, SliceEnv.nL, hEnvC, toKBSliceCtx, hEnvPi0, hEnvPi2, hcNQ, hcNP, hcNPB, hcPairs,
      Nat.add_sub_cancel_left, beq_self_eq_true, decide_true, hsrcLt, hdstLt, Bool.true_and,
      DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3EarExtraConst, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.mAlphaCost, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv, hEnvX ti htiLt,
      mAlphaIndex_eq, ← upperPiRat_parity, pairIdxOf_eq, toKBCutPat]
    exact decide_eq_true (by
      have := hchk _ hpbLt
      by_cases hm : (c.mTau && pat.nc1 == 1) = true <;>
        by_cases hg1 : 0 < c.gThr <;> by_cases hg2 : c.gThr ≤ gT <;>
          simp only [hm, hg1, hg2, ge_iff_le, decide_true, decide_false, Bool.and_self,
            Bool.false_and, Bool.and_false, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at this ⊢ <;> omega)

private theorem forIn_pair_if_ok {α β : Type} (xs : Array α) (st0 stEnd : β)
    (skip1 : α → Bool) (skip2 : α → α → Bool) (f : α → α → β → Except String (ForInStep β))
    (hNoDone : ∀ a b s s', f a b s ≠ Except.ok (ForInStep.done s'))
    (h : forIn (m := Except String) xs st0 (fun a st =>
      if skip1 a = true then Except.ok (ForInStep.yield st)
      else Except.bind (forIn (m := Except String) xs st (fun b st =>
        if skip2 a b = true then Except.ok (ForInStep.yield st)
        else f a b st))
        (fun s' => Except.ok (ForInStep.yield s'))) = Except.ok stEnd) :
    ∀ a ∈ xs.toList, skip1 a = false → ∀ b ∈ xs.toList, skip2 a b = false →
      ∃ stA stB, f a b stA = Except.ok (ForInStep.yield stB) :=
  forIn_array_except_ok_pure
    (fun a => skip1 a = false → ∀ b ∈ xs.toList, skip2 a b = false →
      ∃ stA stB, f a b stA = Except.ok (ForInStep.yield stB))
    (fun a _ stA => by
      by_cases hs1 : skip1 a = true
      · rw [ite_eq_left hs1]; exact fun h => absurd h (by simp [hs1])
      · simp only [Bool.eq_false_iff.mpr hs1, Bool.false_eq_true, ↓reduceIte]
        cases hL2 : forIn (m := Except String) xs stA (fun b st =>
          if skip2 a b = true then Except.ok (ForInStep.yield st) else f a b st) with
        | error _ => trivial
        | ok st2 =>
          simp only [Except.bind]
          refine fun _ => forIn_array_except_ok_pure
            (fun b => skip2 a b = false → ∃ stA' stB, f a b stA' = Except.ok (ForInStep.yield stB))
            (fun b _ stB => by
              by_cases hs2 : skip2 a b = true
              · rw [ite_eq_left hs2]; exact fun h => absurd h (by simp [hs2])
              · simp only [Bool.eq_false_iff.mpr hs2, Bool.false_eq_true, ↓reduceIte]
                cases hf : f a b stB with
                | error _ => trivial
                | ok step =>
                  cases step with
                  | done s' => exact hNoDone a b stB s' hf
                  | yield _ => exact fun _ => ⟨stB, _, hf⟩)
            hL2)
    h

private theorem a3EarOk_of_nk
    {env : SliceEnv} {nkDm : Online.DonorMaps} {p : Online.AutoParams}
    {isD1Prune useIcLe : Bool} {tauBnd activeTaus : Array Online.VKey}
    {activeTau : Online.VKey → Bool} {tauAll : Array Online.VKey}
    {sigs : Array Online.DPState} {keptQBs : Array (Online.DPState × Online.VKey × Nat)}
    {nP nQ nPB : Nat} {pairs : Array (Nat × Nat)}
    {c : Online.SliceCtx} {hMap : Online.FastMap Online.FKey} {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey} {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {pi0 pi2 : Array Int} {st4 st5 : Online.OnlineStats}
    (hEnvC : env.c = toKBSliceCtx c useIcLe)
    (hEnvP : env.p = toKBAutoParams p)
    (hEnvSigs : env.sigs = sigs.map toKBDPState)
    (hEnvIsD1 : env.isD1Prune = isD1Prune)
    (hEnvTauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hEnvActiveTaus : env.activeTaus = activeTaus.map toKBVKey)
    (hEnvPi0 : env.pi0 = pi0)
    (hEnvPi2 : env.pi2 = pi2)
    (hdmP : ∀ k, env.dm.pMap.getOpt (toKBVKey k) = nkDm.pMap.getOpt k)
    (_hActTausKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf (toKBAutoParams p) = activeTaus.map toKBVKey)
    (hEnvAct : activeTau = fun t => if !isD1Prune then true else activeTaus.any (· == t))
    (hIsD1 : isD1Prune = (p.d == 1 && p.pruneD1))
    (hPairs : pairs = Online.getPairs c.e1 c.e2 c.a) (hcPairs : c.pairs = pairs)
    (hnP : nP = pairs.size)
    (hcNQ : c.nQ = nQ)
    (hcNP : c.nP = nP)
    (hcNPB : c.nPB = nPB)
    (hnPB_eq : nPB = if c.useN3 then 2 else 1)
    (ha1Sep : c.a = 1 → p.ooCutSep = 0)
    (ha1MTau : c.a = 1 → c.mTau = false)
    (hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvBnd : ∀ sp v, cMap.getOpt sp = some v → ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    (hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hEnvQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb → env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < keptQBs.size)
    (hEnvQBLt : ∀ qb, qb < keptQBs.size → ∀ pi, pi < nP → qb * nP + pi < nQ)
    (hEnvX : ∀ ti < tauAll.size, env.certX.getD ti 0 = c.X.getD ti 0)
    (hA3EarLoop : if c.allowS1 = true then
      NKRest.a3EarLoop nkDm p pairs tauBnd sigs isD1Prune activeTau nP nQ nPB c hMap cMap tauAllIdx qbMap pi0 pi2 st4 = Except.ok st5
      else st5 = st4) :
    (if env.c.allowS1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarItems env)
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) else true) = true := by
  by_cases hs1On : c.allowS1 = true
  · simp only [hEnvC, toKBSliceCtx, hs1On, ↓reduceIte] at hA3EarLoop ⊢
    unfold NKRest.a3EarLoop at hA3EarLoop
    have hPairOk := forIn_pair_if_ok sigs st4 st5
      (fun a => isD1Prune && a.xb != 0)
      (fun a b => (isD1Prune && b.xb != 0) || (c.a == 1 && a.isLp && b.isLp))
      (fun a b st =>
        if c.a == 1 then
          let ekSS := Online.ssKeyLp a b
          Except.bind (forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] st fun gT st => do
            let sT : Online.DPState := ⟨false, 0, gT, 0, 0⟩
            let some psvT := nkDm.pMap.getOpt sT.sv | throw "a3e_psvT"
            let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
            let oL := Online.oSharedLp a.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR b.gbL
            let ekL := Online.ssKeyLp a sT; let ekR := Online.ssKeyLp sT b
            let fSSS := Online.canonFKey Online.tSSS ⟨a.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨b.sv, some ekL, 1⟩
            let fL := Online.canonFKey Online.tSSO ⟨a.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp a true oL), 1⟩
            let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp b false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨b.sv, some (Online.soKeyLp sT true oR), 1⟩
            let (fFan, bFan, _, _) := Online.sooFanLp sT a.gbR b.gbL
            let some baseF := Online.sumFArr hMap (#[fSSS, fL, fR] ++ fFan) | throw "a3e_baseF"
            let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
            let pats := Online.expandNormPats bFan.size c.e1 c.e2 1
            let st' ← forIn (m := Except String) pats st fun pat st => do
              let some bSum := Online.sumBPat cMap p.ooCutSep bFan pat | throw "a3e_b"
              let pLi := Online.pairIdxOf pairs pat.pL; let pRi := Online.pairIdxOf pairs pat.pR
              let st' ← forIn (m := Except String) tauBnd st fun tau st => do
                if !activeTau tau then return ForInStep.yield st
                let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3e_ti"
                let some dssV := Online.getF hMap (Online.mkDSSFace p a b tau ekSS) | throw "a3e_dss"
                let some q3b := (qbMap.getOpt (a, tau, sT.gbL)).map Int.toNat | throw "a3e_q3"
                let some q1b := (qbMap.getOpt (b, tau, sT.gbR)).map Int.toNat | throw "a3e_q1"
                let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                  (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
                  if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3e_lp"
                  pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
                pure (ForInStep.yield st')
              pure (ForInStep.yield st')
            pure (ForInStep.yield st'))
          (fun st' =>
            if !a.isLp && !b.isLp then
              Except.bind (forIn (m := Except String) [0:p.gLpMax + 1] st' fun gL st => do
                let st'' ← forIn (m := Except String) [0:p.gLpMax + 1 - gL] st fun gR st => do
                  if 1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0 then return ForInStep.yield st
                  let sT : Online.DPState := ⟨true, 0, 0, gL, gR⟩
                  let some psvT := nkDm.pMap.getOpt sT.sv | throw "a3elp_psv"
                  let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
                  let oL := Online.oSharedLp a.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR b.gbL
                  let ekL := Online.ssKeyLp a sT; let ekR := Online.ssKeyLp sT b
                  let fSSS := Online.canonFKey Online.tSSS ⟨a.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨b.sv, some ekL, 1⟩
                  let fL := Online.canonFKey Online.tSSO ⟨a.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp a true oL), 1⟩
                  let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp b false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨b.sv, some (Online.soKeyLp sT true oR), 1⟩
                  let (fsLf, bsL, padOpt, bsR) := Online.sooFanLp sT a.gbR b.gbL
                  let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                  let some baseF := Online.sumFArr hMap (#[fSSS, fL, fR] ++ fsLf) | throw "a3elp_baseF"
                  let gCnt := 1 + gL + gR
                  let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
                  let pats := Online.expandLpPats bsL.size bsR.size c.e1 c.e2
                  let st'' ← forIn (m := Except String) pats st fun pat st => do
                    let some bSum := Online.sumBPat cMap p.ooCutSep allBs pat | throw "a3elp_b"
                    let pLi := Online.pairIdxOf pairs pat.pL; let pRi := Online.pairIdxOf pairs pat.pR
                    let st'' ← forIn (m := Except String) tauBnd st fun tau st => do
                      if !activeTau tau then return ForInStep.yield st
                      let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3elp_ti"
                      let some dssV := Online.getF hMap (Online.mkDSSFace p a b tau ekSS) | throw "a3elp_dss"
                      let some q3b := (qbMap.getOpt (a, tau, sT.gbL)).map Int.toNat | throw "a3elp_q3"
                      let some q1b := (qbMap.getOpt (b, tau, sT.gbR)).map Int.toNat | throw "a3elp_q1"
                      let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                        (c.X.getD ti 0 + c.A + Int.ofNat gCnt * c.Bp + c.Leaf + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                      let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                      let st'' ← forIn (m := Except String) [0:nPB] st fun pb st => do
                        if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3elp"
                        pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
                      pure (ForInStep.yield st'')
                    pure (ForInStep.yield st'')
                  pure (ForInStep.yield st'')
                pure (ForInStep.yield st''))
              (fun st'' => Except.ok (ForInStep.yield st''))
            else Except.ok (ForInStep.yield st'))
        else
          Except.bind (forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] st fun gT st => do
            if p.reg == 0 && gT < 1 then return ForInStep.yield st
            let sh := Online.buildEar1StdShape p a b gT
            let some psvT := nkDm.pMap.getOpt sh.svT | throw "a3es_psv"
            let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
            let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
            let pats := Online.expandNormPats sh.bsBase.size c.e1 c.e2 0
            let st' ← forIn (m := Except String) pats st fun pat st => do
              let some fSum := Online.sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat | throw "a3es_f"
              let some bSum := Online.sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3es_b"
              let pLi := Online.pairIdxOf pairs pat.pL; let pRi := Online.pairIdxOf pairs pat.pR
              let st' ← forIn (m := Except String) tauBnd st fun tau st => do
                if !activeTau tau then return ForInStep.yield st
                let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3es_ti"
                let some dssV := Online.getF hMap (Online.mkDSSFace p a b tau sh.ekSS) | throw "a3es_dss"
                let some q3b := (qbMap.getOpt (a, tau, sh.gbT)).map Int.toNat | throw "a3es_q3"
                let some q1b := (qbMap.getOpt (b, tau, sh.gbT)).map Int.toNat | throw "a3es_q1"
                let mCost :=
                  if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (Online.mAlphaIndex p tau 0) 0
                  else Int.ofNat pat.nc1 * c.M
                let w := svPi + dssV + fSum + bSum + c.lamEar + gBonus -
                  (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + mCost + Int.ofNat pat.nc2 * c.Me2)
                let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
                  if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3es"
                  pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
                pure (ForInStep.yield st')
              pure (ForInStep.yield st')
            pure (ForInStep.yield st'))
          (fun st' => Except.ok (ForInStep.yield st')))
      (by
        intro a b s s' h
        by_cases ha : (c.a == 1) = true
        · simp only [ha, ↓reduceIte] at h
          cases hG : forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] s _ with
          | error _ => rw [hG] at h; cases h
          | ok st' =>
            rw [hG] at h; dsimp only [Except.bind] at h
            by_cases hlp : (!a.isLp && !b.isLp) = true
            · simp only [hlp, ↓reduceIte] at h
              cases hGL : forIn (m := Except String) [0:p.gLpMax + 1] st' _ with
              | error _ => rw [hGL] at h; cases h
              | ok st'' => rw [hGL] at h; cases h
            · simp only [Bool.eq_false_iff.mpr hlp, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte] at h
          cases hS : forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] s _ with
          | error _ => rw [hS] at h; cases h
          | ok st' => rw [hS] at h; cases h)
      (by
        convert hA3EarLoop using 2
        funext a st
        by_cases h1 : (isD1Prune && a.xb != 0) = true
        · simp [h1, pure, Except.pure]
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
          change Except.bind (forIn (m := Except String) sigs st _) _ = Except.bind (forIn (m := Except String) sigs st _) _
          congr 2; funext b st'
          by_cases h2 : (isD1Prune && b.xb != 0) = true
          · simp [h2]
          · by_cases h3 : (c.a == 1 && a.isLp && b.isLp) = true
            · simp [h2, h3]
            · simp only [Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              by_cases ha : (c.a == 1) = true
              · simp only [ha, ↓reduceIte]; congr 1
              · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]; congr 1)
    refine streamAllOpt_of_forall fun x hmem => ?_
    rcases x with ⟨pb, s1K, s2K, tipK, patK, tauK⟩
    unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarItems at hmem
    simp only [hEnvC, toKBSliceCtx, hEnvP, hEnvIsD1, hEnvSigs, hEnvTauBnd, hEnvActiveTaus, hs1On, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Array.toList_map, List.flatMap_map,
      list_filter_map_eq toKBVKey activeTau _ (fun t => by rw [hEnvAct, hIsD1]; exact isActiveTau_eq p activeTaus t),
      List.mem_flatMap] at hmem
    obtain ⟨s1, hs1Mem, h1r⟩ := hmem
    split_ifs at h1r with h1b; · cases h1r
    simp only [List.mem_flatMap] at h1r
    obtain ⟨s2, hs2Mem, h2r⟩ := h1r
    split_ifs at h2r with h2b; · cases h2r
    simp only [Bool.or_eq_true] at h2b; push Not at h2b
    simp only [List.mem_flatMap] at h2r
    have hTips : ∀ (a b : Online.DPState),
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarTipsOf env (toKBDPState a) (toKBDPState b) =
        (if c.a == 1 then
          ((List.range (min p.gMax p.s1gMax + 1)).map fun gT => (⟨false, 0, gT, 0, 0⟩ : Online.DPState)) ++
          (if a.isLp || b.isLp then [] else
            (List.range (p.gLpMax + 1)).flatMap fun gL =>
              (List.range (p.gLpMax + 1 - gL)).filterMap fun gR =>
                if 1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0 then none
                else some ⟨true, 0, 0, gL, gR⟩)
         else
          (List.range (min p.gMax p.s1gMax + 1)).filterMap fun gT =>
            if p.reg == 0 && gT < 1 then none else some ⟨false, 0, gT, 0, 0⟩).map toKBDPState := by
      intro a b; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarTipsOf
      simp only [hEnvC, toKBSliceCtx, hEnvP, toKBAutoParams]
      by_cases ha : (c.a == 1) = true
      · simp only [ha, ↓reduceIte]
        by_cases hlp : (a.isLp || b.isLp) = true
        · simp [hlp, toKBDPState, Function.comp_def]
        · simp only [Bool.eq_false_iff.mpr hlp, Bool.false_eq_true, ↓reduceIte, toKBDPState,
            List.map_append, List.map_flatMap, List.map_filterMap, List.map_map, Function.comp_def]
          congr 1; refine List.flatMap_congr fun x _ => List.filterMap_congr fun y _ => by split_ifs <;> rfl
      · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte, List.map_filterMap]
        exact List.filterMap_congr fun x _ => by split_ifs <;> rfl
    obtain ⟨tipK', htipMem, htipRest⟩ := h2r
    rw [hTips s1 s2, List.mem_map] at htipMem
    obtain ⟨tip, htipNK, rfl⟩ := htipMem
    have hSh := a3EarShapeOf_eq (env := env) (p := p) (c := c) hEnvP
      (by simp [hEnvC, toKBSliceCtx]) (by simp [hEnvC, toKBSliceCtx]) (by simp [hEnvC, toKBSliceCtx]) s1 s2 tip
    rw [hSh] at htipRest
    obtain ⟨stA, stB, hLoopPair⟩ := hPairOk s1 hs1Mem (Bool.eq_false_iff.mpr h1b) s2 hs2Mem
      (by rw [Bool.or_eq_false_iff]; exact ⟨Bool.eq_false_iff.mpr h2b.1, Bool.eq_false_iff.mpr h2b.2⟩)
    by_cases ha1 : (c.a == 1) = true
    · have ha1Eq : c.a = 1 := beq_iff_eq.mp ha1
      simp only [ha1, ↓reduceIte] at hLoopPair
      simp only [ha1, ↓reduceIte] at htipNK htipRest
      rcases List.mem_append.mp htipNK with hNormTip | hLpTip
      · simp only [List.mem_map, List.mem_range] at hNormTip
        obtain ⟨gT, hgT, rfl⟩ := hNormTip
        rcases hfan : Online.sooFanLp ⟨false, 0, gT, 0, 0⟩ s1.gbR s2.gbL with ⟨fFan, bsL, padOpt, bsR⟩
        have hpadNone : padOpt = none := by unfold Online.sooFanLp at hfan; by_cases hg0 : (gT == 0) = true <;> simp [hg0] at hfan <;> exact hfan.2.2.1.symm
        subst hpadNone; simp only [hfan, Array.toList_map, List.mem_map, List.mem_filter] at htipRest
        obtain ⟨_, hpatM, tau, ⟨htauMem, hact⟩, pb', _, heq⟩ := htipRest; cases heq
        obtain ⟨pat, hpatMem, rfl⟩ := hpatM
        have hok := a3EarLp_step_ok (pb := pb) ha1Eq (ha1Sep ha1Eq) (ha1MTau ha1Eq) hEnvC hEnvP hEnvPi0 hEnvPi2 hdmP hPairs hcPairs hnP hcNQ hcNP hcNPB hnPB_eq
          hEnvFace hEnvPad hEnvBnd hEnvTau hEnvQB hEnvQBLt hEnvX hLoopPair htipNK (by simpa [hfan] using hpatMem) htauMem hact
        cases he : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env (pb, toKBDPState s1, toKBDPState s2, toKBDPState ⟨false, 0, gT, 0, 0⟩, toKBCutPat pat, toKBVKey tau) with
        | none => simp [he] at hok
        | some b => simp [he] at hok; exact ⟨b, rfl, hok⟩
      · split_ifs at hLpTip with hlpAB
        · cases hLpTip
        · simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hLpTip
          obtain ⟨gL, hgL, hRestL⟩ := hLpTip
          obtain ⟨gR, hgR, hsk⟩ := hRestL
          by_cases hskC : (1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0) = true
          · simp [hskC] at hsk
          · simp [hskC] at hsk; subst hsk
            rcases hfan : Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL with ⟨fsLf, bsL, padOpt, bsR⟩
            cases padOpt with
            | none => exfalso; unfold Online.sooFanLp at hfan; simp only at hfan; cases hfan
            | some bp =>
              simp only [hfan, Array.toList_map, List.mem_map, List.mem_filter] at htipRest
              obtain ⟨_, hpatM, tau, ⟨htauMem, hact⟩, pb', _, heq⟩ := htipRest; cases heq
              obtain ⟨pat, hpatMem, rfl⟩ := hpatM
              have hok := a3EarLp_step_ok (pb := pb) ha1Eq (ha1Sep ha1Eq) (ha1MTau ha1Eq) hEnvC hEnvP hEnvPi0 hEnvPi2 hdmP hPairs hcPairs hnP hcNQ hcNP hcNPB hnPB_eq
                hEnvFace hEnvPad hEnvBnd hEnvTau hEnvQB hEnvQBLt hEnvX hLoopPair htipNK (by simpa [hfan] using hpatMem) htauMem hact
              cases he : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env (pb, toKBDPState s1, toKBDPState s2, toKBDPState ⟨true, 0, 0, gL, gR⟩, toKBCutPat pat, toKBVKey tau) with
              | none => simp [he] at hok
              | some b => simp [he] at hok; exact ⟨b, rfl, hok⟩
    · have ha1Ne : c.a ≠ 1 := fun h => ha1 (by simp [h])
      simp only [Bool.eq_false_iff.mpr ha1, Bool.false_eq_true, ↓reduceIte] at hLoopPair
      cases hS : forIn (m := Except String) [0:min p.gMax p.s1gMax + 1] stA (fun gT st => do
        if p.reg == 0 && gT < 1 then return ForInStep.yield st
        let sh := Online.buildEar1StdShape p s1 s2 gT
        let some psvT := nkDm.pMap.getOpt sh.svT | throw "a3es_psv"
        let svPi := VoronoiK2.upperPiRat (-2 * psvT) c.den
        let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
        let pats := Online.expandNormPats sh.bsBase.size c.e1 c.e2 0
        let st' ← forIn (m := Except String) pats st fun pat st => do
          let some fSum := Online.sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat | throw "a3es_f"
          let some bSum := Online.sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3es_b"
          let pLi := Online.pairIdxOf pairs pat.pL; let pRi := Online.pairIdxOf pairs pat.pR
          let st' ← forIn (m := Except String) tauBnd st fun tau st => do
            if !activeTau tau then return ForInStep.yield st
            let some ti := (tauAllIdx.getOpt tau).map Int.toNat | throw "a3es_ti"
            let some dssV := Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekSS) | throw "a3es_dss"
            let some q3b := (qbMap.getOpt (s1, tau, sh.gbT)).map Int.toNat | throw "a3es_q3"
            let some q1b := (qbMap.getOpt (s2, tau, sh.gbT)).map Int.toNat | throw "a3es_q1"
            let mCost :=
              if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (Online.mAlphaIndex p tau 0) 0
              else Int.ofNat pat.nc1 * c.M
            let w := svPi + dssV + fSum + bSum + c.lamEar + gBonus -
              (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + mCost + Int.ofNat pat.nc2 * c.Me2)
            let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
            let st' ← forIn (m := Except String) [0:nPB] st fun pb st => do
              if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3es"
              pure (ForInStep.yield { st with nEdges := st.nEdges + 1 })
            pure (ForInStep.yield st')
          pure (ForInStep.yield st')
        pure (ForInStep.yield st')) with
      | error _ => rw [hS] at hLoopPair; cases hLoopPair
      | ok stS =>
        simp only [Bool.eq_false_iff.mpr ha1, Bool.false_eq_true, ↓reduceIte] at htipNK htipRest
        simp only [List.mem_filterMap, List.mem_range] at htipNK
        obtain ⟨gT, hgT, hsk⟩ := htipNK
        by_cases hskC : (p.reg == 0 && decide (gT < 1)) = true
        · simp only [hskC, ↓reduceIte] at hsk; cases hsk
        · simp only [Bool.eq_false_iff.mpr hskC, Bool.false_eq_true, ↓reduceIte] at hsk
          cases hsk
          simp only [Array.toList_map, List.mem_map, List.mem_filter] at htipRest
          obtain ⟨_, hpatM, tau, ⟨htauMem, hact⟩, pb', _, heq⟩ := htipRest; cases heq
          obtain ⟨pat, hpatMem, rfl⟩ := hpatM
          have hok := a3EarStd_step_ok (pb := pb) ha1Ne hEnvC hEnvP hEnvPi0 hEnvPi2 hdmP hPairs hcPairs hnP hcNQ hcNP hcNPB hnPB_eq
            hEnvFace hEnvPad hEnvBnd hEnvTau hEnvQB hEnvQBLt hEnvX hS hgT (Bool.eq_false_iff.mpr hskC) hpatMem htauMem hact
          cases he : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EarEdgeOf env (pb, toKBDPState s1, toKBDPState s2, toKBDPState ⟨false, 0, gT, 0, 0⟩, toKBCutPat pat, toKBVKey tau) with
          | none => simp [he] at hok
          | some b => simp [he] at hok; exact ⟨b, rfl, hok⟩
  · simp [hEnvC, toKBSliceCtx, hs1On]

private theorem forIn_except_of_ok {α β : Type} (xs : List α) (b : β) (f : α → β → Id (ForInStep β)) :
    forIn (m := Except String) xs b (fun a s => Except.ok (Id.run (f a s))) =
    Except.ok (Id.run (forIn (m := Id) xs b f)) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
    rw [List.forIn_cons, List.forIn_cons]
    cases h : f x b with
    | done r => rfl
    | yield r => exact ih r

private theorem nkFc6KdLoop_eq (c : Online.SliceCtx) (cMap : Online.FastMap Online.BSpec)
    (singleMode : Bool) (negInf : Int) (b : Online.BBase) (kd : Nat)
    (__s2 : Array Int × Array (Array (Array Int))) :
    (if (!(kd == 1 && c.e1 == 0 || kd == 2 && c.e2 == 0)) = true then
      Except.bind (forIn (m := Except String) (#[0, 1] : Array Nat) (negInf, negInf, negInf, negInf) fun bp __s3 =>
        if (singleMode && (if kd > 0 then 1 else 0) == 1 && bp == 1) = true then
          Except.ok (ForInStep.yield (__s3.1, __s3.2.1, __s3.2.2.1, __s3.2.2.2))
        else
          Except.bind (forIn (m := Except String) (#[0, 1] : Array Nat) (__s3.1, __s3.2.1, __s3.2.2.1, __s3.2.2.2) fun bn __s4 =>
            if (singleMode && ((if kd > 0 then 1 else 0) == 1 && bn == 1 || bp == 1 && bn == 1)) = true then
              Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else if (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true then
              Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else
              match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
              | some cv =>
                let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
                if (bp == 0 && bn == 0) = true then Except.ok (ForInStep.yield (wv, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
                else if (bp == 0) = true then Except.ok (ForInStep.yield (__s4.1, wv, __s4.2.2.1, __s4.2.2.2))
                else if (bn == 0) = true then Except.ok (ForInStep.yield (__s4.1, __s4.2.1, wv, __s4.2.2.2))
                else Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, wv))
              | none => Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2)))
          fun __r => Except.ok (ForInStep.yield (__r.1, __r.2.1, __r.2.2.1, __r.2.2.2)))
      fun __r => Except.ok (ForInStep.yield ((((__s2.1.push __r.1).push __r.2.1).push __r.2.2.1).push __r.2.2.2, __s2.2.push #[#[__r.1, __r.2.1], #[__r.2.2.1, __r.2.2.2]]))
    else
      Except.ok (ForInStep.yield ((((__s2.1.push negInf).push negInf).push negInf).push negInf, __s2.2.push #[#[negInf, negInf], #[negInf, negInf]]))) =
    Except.ok (Id.run (do
      let mut m00 := negInf; let mut m01 := negInf; let mut m10 := negInf; let mut m11 := negInf
      if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
        let be : Int := if kd > 0 then 1 else 0
        let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
        for bp in (#[0, 1] : Array Nat) do
          if singleMode && be == 1 && bp == 1 then continue
          for bn in (#[0, 1] : Array Nat) do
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
      pure (.yield ((((__s2.1.push m00).push m01).push m10).push m11, __s2.2.push #[#[m00, m01], #[m10, m11]])))) := by
  by_cases hk : (!(kd == 1 && c.e1 == 0 || kd == 2 && c.e2 == 0)) = true
  · simp only [hk, ↓reduceIte]
    let bnStep (bp bn : Nat) (st : Int × Int × Int × Int) : Int × Int × Int × Int :=
      if singleMode && ((if kd > 0 then 1 else 0) == 1 && bn == 1 || bp == 1 && bn == 1) then st
      else if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then st
      else match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
        | some cv =>
          let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
          if bp == 0 && bn == 0 then (wv, st.2.1, st.2.2.1, st.2.2.2)
          else if bp == 0 then (st.1, wv, st.2.2.1, st.2.2.2)
          else if bn == 0 then (st.1, st.2.1, wv, st.2.2.2)
          else (st.1, st.2.1, st.2.2.1, wv)
        | none => st
    let bpStep (bp : Nat) (st : Int × Int × Int × Int) : Int × Int × Int × Int :=
      if singleMode && (if kd > 0 then 1 else 0) == 1 && bp == 1 then st
      else bnStep bp 1 (bnStep bp 0 st)
    have hbnE : ∀ bp st, forIn (m := Except String) (#[0, 1] : Array Nat) st (fun bn __s4 =>
        if (singleMode && ((if kd > 0 then 1 else 0) == 1 && bn == 1 || bp == 1 && bn == 1)) = true then
          Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
        else if (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true then
          Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
        else
          match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
          | some cv =>
            let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
            if (bp == 0 && bn == 0) = true then Except.ok (ForInStep.yield (wv, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else if (bp == 0) = true then Except.ok (ForInStep.yield (__s4.1, wv, __s4.2.2.1, __s4.2.2.2))
            else if (bn == 0) = true then Except.ok (ForInStep.yield (__s4.1, __s4.2.1, wv, __s4.2.2.2))
            else Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, wv))
          | none => Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))) =
        Except.ok (bnStep bp 1 (bnStep bp 0 st)) := by
      intro bp st
      have h1 : ∀ bn s, ((if (singleMode && ((if kd > 0 then 1 else 0) == 1 && bn == 1 || bp == 1 && bn == 1)) = true then
          Except.ok (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))
        else if (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true then
          Except.ok (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))
        else
          match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
          | some cv =>
            let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
            if (bp == 0 && bn == 0) = true then Except.ok (ForInStep.yield (wv, s.2.1, s.2.2.1, s.2.2.2))
            else if (bp == 0) = true then Except.ok (ForInStep.yield (s.1, wv, s.2.2.1, s.2.2.2))
            else if (bn == 0) = true then Except.ok (ForInStep.yield (s.1, s.2.1, wv, s.2.2.2))
            else Except.ok (ForInStep.yield (s.1, s.2.1, s.2.2.1, wv))
          | none => Except.ok (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))) : Except String (ForInStep (Int × Int × Int × Int))) = Except.ok (ForInStep.yield (bnStep bp bn s)) := by
        intro bn s; rcases s with ⟨s1, s2, s3, s4⟩; dsimp only [bnStep]
        by_cases hc1 : (singleMode && ((if kd > 0 then 1 else 0) == 1 && bn == 1 || bp == 1 && bn == 1)) = true
        · simp only [hc1, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte]
          by_cases hc2 : (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true
          · simp only [hc2, ↓reduceIte]
          · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte]
            cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
            | none => rfl
            | some cv => dsimp only; split_ifs <;> rfl
      simp only [← Array.forIn_toList, h1]; rfl
    have hbpE : ∀ bp s, ((if (singleMode && (if kd > 0 then 1 else 0) == 1 && bp == 1) = true then
        Except.ok (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))
      else Except.bind (forIn (m := Except String) (#[0, 1] : Array Nat) (s.1, s.2.1, s.2.2.1, s.2.2.2) (fun bn __s4 =>
        if (singleMode && ((if kd > 0 then 1 else 0) == 1 && bn == 1 || bp == 1 && bn == 1)) = true then
          Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
        else if (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true then
          Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
        else
          match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
          | some cv =>
            let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
            if (bp == 0 && bn == 0) = true then Except.ok (ForInStep.yield (wv, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else if (bp == 0) = true then Except.ok (ForInStep.yield (__s4.1, wv, __s4.2.2.1, __s4.2.2.2))
            else if (bn == 0) = true then Except.ok (ForInStep.yield (__s4.1, __s4.2.1, wv, __s4.2.2.2))
            else Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, wv))
          | none => Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))))
        fun __r => Except.ok (ForInStep.yield (__r.1, __r.2.1, __r.2.2.1, __r.2.2.2))) : Except String (ForInStep (Int × Int × Int × Int))) =
        Except.ok (ForInStep.yield (bpStep bp s)) := by
      intro bp s; dsimp only [bpStep]
      by_cases hcp : (singleMode && (if kd > 0 then 1 else 0) == 1 && bp == 1) = true
      · simp only [hcp, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hcp, Bool.false_eq_true, ↓reduceIte]
        rw [hbnE]; rfl
    have hbnI : ∀ bp st, Id.run (forIn (m := Id) (#[0, 1] : Array Nat) st fun bn __s4 => do
        if singleMode && ((if kd > 0 then (1 : Int) else 0) == 1 && bn == 1 || bp == 1 && bn == 1) then
          pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
        else if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then
          pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
        else
          match cMap.getOpt ⟨b, kd, (if kd > 0 then (1 : Int) else 0) - Int.ofNat bp, (if kd > 0 then (1 : Int) else 0) - Int.ofNat bn⟩ with
          | some cv =>
            let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
            if bp == 0 && bn == 0 then pure (ForInStep.yield (wv, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else if bp == 0 then pure (ForInStep.yield (__s4.1, wv, __s4.2.2.1, __s4.2.2.2))
            else if bn == 0 then pure (ForInStep.yield (__s4.1, __s4.2.1, wv, __s4.2.2.2))
            else pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, wv))
          | none => pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))) = bnStep bp 1 (bnStep bp 0 st) := by
      intro bp st
      have h1 : ∀ bn s, (do
          if singleMode && ((if kd > 0 then (1 : Int) else 0) == 1 && bn == 1 || bp == 1 && bn == 1) then
            pure (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))
          else if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then
            pure (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))
          else
            match cMap.getOpt ⟨b, kd, (if kd > 0 then (1 : Int) else 0) - Int.ofNat bp, (if kd > 0 then (1 : Int) else 0) - Int.ofNat bn⟩ with
            | some cv =>
              let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
              if bp == 0 && bn == 0 then pure (ForInStep.yield (wv, s.2.1, s.2.2.1, s.2.2.2))
              else if bp == 0 then pure (ForInStep.yield (s.1, wv, s.2.2.1, s.2.2.2))
              else if bn == 0 then pure (ForInStep.yield (s.1, s.2.1, wv, s.2.2.2))
              else pure (ForInStep.yield (s.1, s.2.1, s.2.2.1, wv))
            | none => pure (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2)) : Id (ForInStep (Int × Int × Int × Int))) = ForInStep.yield (bnStep bp bn s) := by
        intro bn s; rcases s with ⟨s1, s2, s3, s4⟩; dsimp only [bnStep]
        have hbeEq : ((if kd > 0 then (1 : Int) else 0) == 1) = ((if kd > 0 then (1 : Nat) else 0) == 1) := by cases kd <;> rfl
        rw [hbeEq]
        by_cases hc1 : (singleMode && ((if kd > 0 then (1 : Nat) else 0) == 1 && bn == 1 || bp == 1 && bn == 1)) = true
        · simp only [hc1, ↓reduceIte]; rfl
        · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte]
          by_cases hc2 : (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true
          · simp only [hc2, ↓reduceIte]; rfl
          · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte]
            cases cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
            | none => rfl
            | some cv => dsimp only; split_ifs <;> rfl
      simp only [← Array.forIn_toList, h1]; rfl
    have hbpI : ∀ bp s, (do
        if singleMode && (if kd > 0 then (1 : Int) else 0) == 1 && bp == 1 then
          pure (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))
        else
          let __r ← forIn (m := Id) (#[0, 1] : Array Nat) (s.1, s.2.1, s.2.2.1, s.2.2.2) (fun bn __s4 => do
            if singleMode && ((if kd > 0 then (1 : Int) else 0) == 1 && bn == 1 || bp == 1 && bn == 1) then
              pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then
              pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else
              match cMap.getOpt ⟨b, kd, (if kd > 0 then (1 : Int) else 0) - Int.ofNat bp, (if kd > 0 then (1 : Int) else 0) - Int.ofNat bn⟩ with
              | some cv =>
                let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
                if bp == 0 && bn == 0 then pure (ForInStep.yield (wv, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
                else if bp == 0 then pure (ForInStep.yield (__s4.1, wv, __s4.2.2.1, __s4.2.2.2))
                else if bn == 0 then pure (ForInStep.yield (__s4.1, __s4.2.1, wv, __s4.2.2.2))
                else pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, wv))
              | none => pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2)))
          pure (ForInStep.yield (__r.1, __r.2.1, __r.2.2.1, __r.2.2.2)) : Id (ForInStep (Int × Int × Int × Int))) = ForInStep.yield (bpStep bp s) := by
      intro bp s; dsimp only [bpStep]
      have hbeEq : ((if kd > 0 then (1 : Int) else 0) == 1) = ((if kd > 0 then (1 : Nat) else 0) == 1) := by cases kd <;> rfl
      by_cases hcp : (singleMode && (if kd > 0 then (1 : Nat) else 0) == 1 && bp == 1) = true
      · rw [show (singleMode && (if kd > 0 then (1 : Int) else 0) == 1 && bp == 1) = true by rwa [hbeEq]]
        simp only [hcp, ↓reduceIte]; rfl
      · rw [show (singleMode && (if kd > 0 then (1 : Int) else 0) == 1 && bp == 1) = false by rw [hbeEq]; exact Bool.eq_false_iff.mpr hcp]
        simp only [Bool.eq_false_iff.mpr hcp, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Id.run] at hbnI; rw [hbnI]; rfl
    have hId0 := hbpI 0 (negInf, negInf, negInf, negInf)
    have hId1 := hbpI 1 (bpStep 0 (negInf, negInf, negInf, negInf))
    have hIdLoop : Id.run (forIn (m := Id) (#[0, 1] : Array Nat) (negInf, negInf, negInf, negInf) (fun bp __s3 => do
        if singleMode && (if kd > 0 then (1 : Int) else 0) == 1 && bp == 1 then
          pure (ForInStep.yield (__s3.1, __s3.2.1, __s3.2.2.1, __s3.2.2.2))
        else
          let __r ← forIn (m := Id) (#[0, 1] : Array Nat) (__s3.1, __s3.2.1, __s3.2.2.1, __s3.2.2.2) (fun bn __s4 => do
            if singleMode && ((if kd > 0 then (1 : Int) else 0) == 1 && bn == 1 || bp == 1 && bn == 1) then
              pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then
              pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
            else
              match cMap.getOpt ⟨b, kd, (if kd > 0 then (1 : Int) else 0) - Int.ofNat bp, (if kd > 0 then (1 : Int) else 0) - Int.ofNat bn⟩ with
              | some cv =>
                let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
                if bp == 0 && bn == 0 then pure (ForInStep.yield (wv, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
                else if bp == 0 then pure (ForInStep.yield (__s4.1, wv, __s4.2.2.1, __s4.2.2.2))
                else if bn == 0 then pure (ForInStep.yield (__s4.1, __s4.2.1, wv, __s4.2.2.2))
                else pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, wv))
              | none => pure (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2)))
          pure (ForInStep.yield (__r.1, __r.2.1, __r.2.2.1, __r.2.2.2)))) =
        bpStep 1 (bpStep 0 (negInf, negInf, negInf, negInf)) := by
      rw [← Array.forIn_toList]
      change (Id.run (forIn (m := Id) [0, 1] (negInf, negInf, negInf, negInf) _)) = _
      rw [List.forIn_cons]
      dsimp only [Id.run, Bind.bind, Monad.toBind, Id.instMonad, Pure.pure] at hId0 hId1 ⊢
      erw [hId0]
      dsimp only [Id.run, Bind.bind, Monad.toBind, Id.instMonad, Pure.pure]
      rw [List.forIn_cons]
      dsimp only [Id.run, Bind.bind, Monad.toBind, Id.instMonad, Pure.pure]
      erw [hId1]
      dsimp only [Id.run, Bind.bind, Monad.toBind, Id.instMonad, Pure.pure]
      rw [List.forIn_nil]; rfl
    dsimp only [Id.run, Bind.bind, Monad.toBind, Pure.pure] at hIdLoop ⊢
    simp only [← Array.forIn_toList] at hbpE ⊢
    rw [List.forIn_cons]; erw [hbpE 0 (negInf, negInf, negInf, negInf)]
    dsimp only [Bind.bind, Monad.toBind, Except.instMonad, Except.bind, Pure.pure, Except.pure]
    rw [List.forIn_cons]; erw [hbpE 1 (bpStep 0 (negInf, negInf, negInf, negInf))]
    dsimp only [Bind.bind, Monad.toBind, Except.instMonad, Except.bind, Pure.pure, Except.pure]
    rw [List.forIn_nil]
    dsimp only [Bind.bind, Monad.toBind, Except.instMonad, Except.bind, Pure.pure, Except.pure]
    exact congrArg (fun (r : Int × Int × Int × Int) => Except.ok (ForInStep.yield ((((__s2.1.push r.1).push r.2.1).push r.2.2.1).push r.2.2.2, __s2.2.push #[#[r.1, r.2.1], #[r.2.2.1, r.2.2.2]])))
      (by simp only [← Array.forIn_toList] at hIdLoop
          exact hIdLoop.symm)
  · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte]; rfl

set_option maxHeartbeats 600000 in
private theorem a3Ear2Ok_of_nk
    {env : SliceEnv} {nkDm : Online.DonorMaps} {p : Online.AutoParams}
    {isD1Prune useIcLe : Bool} {tauBnd activeTaus : Array Online.VKey}
    {activeTau : Online.VKey → Bool} {tauAll : Array Online.VKey}
    {sigs : Array Online.DPState} {keptQBs : Array (Online.DPState × Online.VKey × Nat)}
    {nP nQ nPB : Nat} {halfNeg negInf : Int} {pairs : Array (Nat × Nat)}
    {c : Online.SliceCtx} {hMap : Online.FastMap Online.FKey} {cMap : Online.FastMap Online.BSpec}
    {tauAllIdx : Online.FastMap Online.VKey} {qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat)}
    {pi0 pi2 : Array Int} {st5 : Online.OnlineStats}
    (hEnvC : env.c = toKBSliceCtx c useIcLe)
    (hEnvP : env.p = toKBAutoParams p)
    (hEnvIsD1 : env.isD1Prune = isD1Prune)
    (hEnvSigs : env.sigs = sigs.map toKBDPState)
    (hEnvTauBnd : env.tauBnd = tauBnd.map toKBVKey)
    (hEnvActiveTaus : env.activeTaus = activeTaus.map toKBVKey)
    (hEnvPi0 : env.pi0 = pi0)
    (hEnvPi2 : env.pi2 = pi2)
    (hdmP : ∀ k, env.dm.pMap.getOpt (toKBVKey k) = nkDm.pMap.getOpt k)
    (_hActTausKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf (toKBAutoParams p) = activeTaus.map toKBVKey)
    (hEnvAct : activeTau = fun t => if !isD1Prune then true else activeTaus.any (· == t))
    (hIsD1 : isD1Prune = (p.d == 1 && p.pruneD1))
    (hPairs : pairs = Online.getPairs c.e1 c.e2 c.a)
    (hcPairs : c.pairs = pairs)
    (hnP : nP = pairs.size)
    (hcNQ : c.nQ = nQ)
    (hcNP : c.nP = nP)
    (hcNPB : c.nPB = nPB)
    (hHalfNeg : c.halfNeg = halfNeg)
    (hNegInf : c.negInf = negInf)
    (hnPB_eq : nPB = if c.useN3 then 2 else 1)
    (hnPExpRaw : c.maxC2 = true → p.factoredC6 = 1 → pairs.size ≤ if (c.e1 + c.e2 == 1) = true then 3 else 4)
    (hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v → ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    (hEnvBnd : ∀ sp v, cMap.getOpt sp = some v → ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    (hEnvBndNone : ∀ sp, cMap.getOpt sp = none → env.bndSlotOpt (toKBBSpec sp) = none)
    (hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hEnvQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb → env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < keptQBs.size)
    (hEnvQBLt : ∀ qb, qb < keptQBs.size → ∀ pi, pi < nP → qb * nP + pi < nQ)
    (hEnvX : ∀ ti < tauAll.size, env.certX.getD ti 0 = c.X.getD ti 0)
    (hA3Ear2Loop : if c.maxC2 = true then
      ∃ r, NKRest.a3Ear2Loop nkDm p halfNeg negInf pairs tauBnd sigs isD1Prune activeTau nP nQ nPB c hMap cMap tauAllIdx qbMap pi0 pi2 st5 = Except.ok r
      else True) :
    (if !env.c.maxC2 then true
      else if env.p.factoredC6 == 1 then
        match DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6Entries env with
        | none => false
        | some entries => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacItems env entries) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacEdgeOf env entries) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env)
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacItems env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf env) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env)) = true := by
  by_cases hc2 : c.maxC2 = true
  · simp only [hEnvC, toKBSliceCtx, hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA3Ear2Loop ⊢
    obtain ⟨a3Ear2Res, hA3Ear2Loop⟩ := hA3Ear2Loop
    unfold NKRest.a3Ear2Loop at hA3Ear2Loop
    set effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
    set singleMode := c.e1 + c.e2 == 1
    have hDom : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env =
        (sigs.toList.flatMap fun s1 =>
          if isD1Prune && s1.xb != 0 then []
          else sigs.toList.flatMap fun s2 =>
            if isD1Prune && s2.xb != 0 then []
            else [DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient.left2L, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient.right2R].flatMap fun orient =>
              (List.range p.gMax).flatMap fun dgT =>
                let gT := 1 + dgT
                let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
                (List.range (gMHi + 1)).map fun gM => (toKBDPState s1, toKBDPState s2, orient, gT, gM)) := by
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems
      simp only [hEnvC, toKBSliceCtx, hEnvP, hEnvIsD1, hEnvSigs, hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.toList_map, List.flatMap_map, effMp]
      rfl
    by_cases hfac : (p.factoredC6 == 1) = true
    · simp only [hEnvP, toKBAutoParams, hfac, ↓reduceIte]
      have hnPExp : c.nP ≤ (if singleMode then 3 else 4) := by rw [hcNP, hnP]; exact hnPExpRaw hc2 (beq_iff_eq.mp hfac)
      have hBndEqMap : ∀ sp, (env.bndSlotOpt (toKBBSpec sp)).map Prod.snd = cMap.getOpt sp := by
        intro sp; cases hg : cMap.getOpt sp with
        | none => rw [hEnvBndNone sp hg]; rfl
        | some v => obtain ⟨idx, hslot⟩ := hEnvBnd sp v hg; rw [hslot]; rfl
      let MemoInv (memo : Array (Array Int × Array (Array Int))) : Prop :=
        ∀ sg mat, (sg, mat) ∈ memo.toList → ∀ g ew, Fc6EdgeWShape g ew → sg = fc6SigOf g ew →
          mat = VoronoiK4.evalK4Fc6OutMax g c.e1 c.e2 halfNeg ew
      let FacGMProp (s1 s2 : Online.DPState) (kindTag gT gM : Nat) : Prop :=
        let sh := Online.buildEar2Shape p s1 s2 kindTag gT gM
        let gCnt := gT + gM
        let edgeW := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env (sh.bsBase.map toKBBBase)
        let dpM := VoronoiK4.evalK4Fc6OutMax gCnt c.e1 c.e2 halfNeg edgeW
        ∃ psvT psvM fBase,
          nkDm.pMap.getOpt sh.svT = some psvT ∧
          nkDm.pMap.getOpt sh.svM = some psvM ∧
          Online.sumFArr hMap sh.fsBase = some fBase ∧
          Online.fc6EdgeWNoUnderflow gCnt halfNeg edgeW = true ∧
          ∀ tau ∈ tauBnd.toList, activeTau tau = true →
            ∃ ti dssV q3b q1b,
              (tauAllIdx.getOpt tau).map Int.toNat = some ti ∧
              hMap.getOpt (Online.mkDSSFace p s1 s2 tau sh.ekRoot) = some dssV ∧
              (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat = some q3b ∧
              (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat = some q1b ∧
              ∀ pLi < nP, ∀ pRi < nP,
                let dvm := VoronoiK4.matGet dpM pLi pRi negInf
                halfNeg < dvm → ∀ pb < nPB,
                  let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
                  let w := VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fBase + gBonus -
                    (2 * c.A + Int.ofNat gCnt * c.Bp + c.M2) + dssV - c.X.getD ti 0 + dvm
                  pi2.getD (pb * nQ + (q3b * nP + pLi)) 0 + w ≤
                    pi0.getD (pb * nQ + (q1b * nP + pRi)) 0
      have hFacAll : ∀ s1 ∈ sigs.toList, (isD1Prune && s1.xb != 0) = false →
          ∀ s2 ∈ sigs.toList, (isD1Prune && s2.xb != 0) = false →
          ∀ kindTag ∈ [Online.t2L, Online.t2R],
          ∀ gT, 1 ≤ gT → gT < p.gMax + 1 →
          ∀ gM < min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1,
            FacGMProp s1 s2 kindTag gT gM := by
        have houter := hA3Ear2Loop
        rw [← Array.forIn_toList] at houter
        have hInv := forIn_list_except_step_inv
          (fun pre (st : Online.OnlineStats × Array (Array Int × Array (Array Int))) =>
            MemoInv st.2 ∧
            ∀ s1 ∈ pre, (isD1Prune && s1.xb != 0) = false →
              ∀ s2 ∈ sigs.toList, (isD1Prune && s2.xb != 0) = false →
              ∀ kindTag ∈ [Online.t2L, Online.t2R],
              ∀ gT, 1 ≤ gT → gT < p.gMax + 1 →
              ∀ gM < min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1,
                FacGMProp s1 s2 kindTag gT gM)
          ⟨fun _ _ hm => by simp at hm, fun _ hm => by cases hm⟩
          (fun pre s1 post ⟨st0, m0⟩ _ ⟨hM0, hP0⟩ => by
            dsimp only
            by_cases h1 : (isD1Prune && s1.xb != 0) = true
            · simp only [h1, ↓reduceIte]
              refine ⟨hM0, fun a ha hna => ?_⟩
              rcases List.mem_append.mp ha with hO | hN
              · exact hP0 a hO hna
              · simp only [List.mem_singleton] at hN; subst hN; exact absurd h1 (by simp [hna])
            · have h1F := Bool.eq_false_iff.mpr h1
              simp only [h1F, Bool.false_eq_true, ↓reduceIte]
              dsimp only [Bind.bind, Except.bind]
              cases hS2 : forIn (m := Except String) sigs (st0, m0) _ with
              | error _ => trivial
              | ok outS2 =>
                simp only [pure, Except.pure]
                rw [← Array.forIn_toList] at hS2
                have hI2 := forIn_list_except_step_inv
                  (fun pre2 (st : Online.OnlineStats × Array (Array Int × Array (Array Int))) =>
                    MemoInv st.2 ∧
                    ∀ s2 ∈ pre2, (isD1Prune && s2.xb != 0) = false →
                      ∀ kindTag ∈ [Online.t2L, Online.t2R],
                      ∀ gT, 1 ≤ gT → gT < p.gMax + 1 →
                      ∀ gM < min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1,
                        FacGMProp s1 s2 kindTag gT gM)
                  ⟨hM0, fun _ hm => by cases hm⟩
                  (fun pre2 s2 post2 ⟨st2, m2⟩ _ ⟨hM2, hP2⟩ => by
                    dsimp only
                    by_cases h2 : (isD1Prune && s2.xb != 0) = true
                    · simp only [h2, ↓reduceIte]
                      refine ⟨hM2, fun b hb hnb => ?_⟩
                      rcases List.mem_append.mp hb with hO | hN
                      · exact hP2 b hO hnb
                      · simp only [List.mem_singleton] at hN; subst hN; exact absurd h2 (by simp [hnb])
                    · have h2F := Bool.eq_false_iff.mpr h2
                      simp only [h2F, Bool.false_eq_true, ↓reduceIte]
                      cases hKT : forIn (m := Except String) #[Online.t2L, Online.t2R] (st2, m2) _ with
                      | error _ => trivial
                      | ok outKT =>
                        simp only [pure, Except.pure]
                        rw [← Array.forIn_toList] at hKT
                        have hIK := forIn_list_except_step_inv
                          (fun preK (st : Online.OnlineStats × Array (Array Int × Array (Array Int))) =>
                            MemoInv st.2 ∧
                            ∀ kindTag ∈ preK, ∀ gT, 1 ≤ gT → gT < p.gMax + 1 →
                              ∀ gM < min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1,
                                FacGMProp s1 s2 kindTag gT gM)
                          ⟨hM2, fun _ hm => by cases hm⟩
                          (fun preK kindTag postK ⟨stk, mk⟩ _ ⟨hMk, hPk⟩ => by
                            simp only [pure, Except.pure]
                            apply match_except_bind_yield; intro outGT hGT
                            have hGT' := hGT
                            rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hGT'
                            have hrEq : List.range' ([1:p.gMax + 1] : Std.Legacy.Range).start
                                ([1:p.gMax + 1] : Std.Legacy.Range).size
                                ([1:p.gMax + 1] : Std.Legacy.Range).step = List.range' 1 p.gMax := by
                              simp [Std.Legacy.Range.size]
                            rw [hrEq] at hGT'
                            have hIG := forIn_list_except_step_inv
                              (fun preG (st : Online.OnlineStats × Array (Array Int × Array (Array Int))) =>
                                MemoInv st.2 ∧
                                ∀ gT ∈ preG, ∀ gM < min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1,
                                  FacGMProp s1 s2 kindTag gT gM)
                              ⟨hMk, fun _ hm => by cases hm⟩
                              (fun preG gT postG ⟨stg, mg⟩ _ ⟨hMg, hPg⟩ => by
                                dsimp only [Bind.bind, Except.bind]
                                cases hGM : forIn (m := Except String) [0:min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1] (stg, mg) _ with
                                | error _ => trivial
                                | ok outGM =>
                                  simp only
                                  have hGM' := hGM
                                  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hGM'
                                  have hrM : List.range' ([0:min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1] : Std.Legacy.Range).start
                                      ([0:min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1] : Std.Legacy.Range).size
                                      ([0:min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1] : Std.Legacy.Range).step =
                                      List.range (min p.gMax (if gT ≤ effMp then effMp - gT else 0) + 1) := by
                                    simp [Std.Legacy.Range.size, List.range'_eq_map_range]
                                  rw [hrM] at hGM'
                                  have hIM := forIn_list_except_step_inv
                                    (fun preM (st : Online.OnlineStats × Array (Array Int × Array (Array Int))) =>
                                      MemoInv st.2 ∧ ∀ gM ∈ preM, FacGMProp s1 s2 kindTag gT gM)
                                    ⟨hMg, fun _ hm => by cases hm⟩
                                    (fun preM gM postM ⟨stm, mm⟩ _ ⟨hMm, hPm⟩ => by
                                      dsimp only
                                      cases hpsvT : nkDm.pMap.getOpt (Online.buildEar2Shape p s1 s2 kindTag gT gM).svT with
                                      | none => trivial
                                      | some psvT =>
                                        dsimp only
                                        cases hpsvM : nkDm.pMap.getOpt (Online.buildEar2Shape p s1 s2 kindTag gT gM).svM with
                                        | none => trivial
                                        | some psvM =>
                                          dsimp only
                                          simp only [hfac, ↓reduceIte]
                                          cases hfB : Online.sumFArr hMap (Online.buildEar2Shape p s1 s2 kindTag gT gM).fsBase with
                                          | none => trivial
                                          | some fBase =>
                                            dsimp only
                                            let sh := Online.buildEar2Shape p s1 s2 kindTag gT gM
                                            have hShSz : sh.bsBase.size = gT + gM := buildEar2Shape_bsBase_size p s1 s2 kindTag gT gM
                                            have hEW := nkFc6BuildEW_eq (env := env) (c := c) (cMap := cMap)
                                              (by simp [hEnvC, toKBSliceCtx])
                                              (by simp [hEnvC, toKBSliceCtx])
                                              (by simp [hEnvC, toKBSliceCtx])
                                              (by simp [hEnvC, toKBSliceCtx])
                                              (by simp [hEnvC, toKBSliceCtx]) hBndEqMap sh.bsBase
                                            dsimp only at hEW
                                            rw [hShSz] at hEW
                                            generalize hpair : Id.run (forIn (m := Id) sh.bsBase (Array.emptyWithCapacity (gT + gM), #[Int.ofNat (gT + gM)]) fun b (ew, sigEW) => do
                                              let (tbl, sigEW') ← forIn (m := Id) (#[0, 1, 2] : Array Nat) (Array.emptyWithCapacity 3, sigEW) (nkFc6KdStep c cMap b)
                                              pure (.yield (ew.push tbl, sigEW'))) = ewPair
                                            have hEW' : ewPair.1 = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env (sh.bsBase.map toKBBBase) ∧
                                                ewPair.2 = fc6SigOf (gT + gM) ewPair.1 ∧
                                                Fc6EdgeWShape (gT + gM) ewPair.1 := by
                                              rw [← hpair]; exact hEW
                                            have hpairSwap : Id.run (forIn (m := Id) sh.bsBase (Array.emptyWithCapacity (gT + gM), #[Int.ofNat (gT + gM)]) fun b __s => do
                                              let (sigEW, tbl) ← forIn (m := Id) (#[0, 1, 2] : Array Nat) (__s.2, Array.emptyWithCapacity 3) fun kd __s2 => do
                                                let mut m00 := negInf; let mut m01 := negInf; let mut m10 := negInf; let mut m11 := negInf
                                                if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
                                                  let be : Int := if kd > 0 then 1 else 0
                                                  let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
                                                  for bp in (#[0, 1] : Array Nat) do
                                                    if singleMode && be == 1 && bp == 1 then continue
                                                    for bn in (#[0, 1] : Array Nat) do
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
                                                pure (.yield ((((__s2.1.push m00).push m01).push m10).push m11, __s2.2.push #[#[m00, m01], #[m10, m11]]))
                                              pure (.yield (__s.1.push tbl, sigEW))) = ewPair := by
                                              rw [← hpair]
                                              dsimp only [Id.run]
                                              congr 1; funext b __s
                                              have hkd : ∀ (xs : List Nat) (t0 : Array (Array (Array Int))) (sg0 : Array Int),
                                                  (Id.run (forIn (m := Id) xs (sg0, t0) fun kd (sigEW, tbl) => do
                                                    let mut m00 := negInf; let mut m01 := negInf; let mut m10 := negInf; let mut m11 := negInf
                                                    if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
                                                      let be : Int := if kd > 0 then 1 else 0
                                                      let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
                                                      for bp in (#[0, 1] : Array Nat) do
                                                        if singleMode && be == 1 && bp == 1 then continue
                                                        for bn in (#[0, 1] : Array Nat) do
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
                                                    pure (.yield ((((sigEW.push m00).push m01).push m10).push m11, tbl.push #[#[m00, m01], #[m10, m11]])))).swap =
                                                  Id.run (forIn (m := Id) xs (t0, sg0) (nkFc6KdStep c cMap b)) := by
                                                intro xs; induction xs with
                                                | nil => intro t0 sg0; rfl
                                                | cons kd rest ih =>
                                                  intro t0 sg0
                                                  rw [List.forIn_cons, List.forIn_cons]
                                                  simp only [Id.run, Bind.bind, Pure.pure, nkFc6KdStep, hNegInf]
                                                  by_cases hk0 : (kd == 1 && c.e1 == 0 || kd == 2 && c.e2 == 0) = true
                                                  · simp only [hk0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih _ _
                                                  · simp only [Bool.eq_false_iff.mpr hk0, Bool.not_false, ↓reduceIte]; exact ih _ _
                                              have hk3 := hkd [0, 1, 2] (Array.emptyWithCapacity 3) __s.2
                                              simp only [← Array.forIn_toList, Id.run, Bind.bind, Pure.pure] at hk3 ⊢
                                              rw [← hk3]; rfl
                                            have hpairEx : forIn (m := Except String) sh.bsBase (Array.emptyWithCapacity (gT + gM), #[Int.ofNat (gT + gM)]) (fun b __s =>
                                                Except.bind (forIn (m := Except String) (#[0, 1, 2] : Array Nat) (__s.2, Array.emptyWithCapacity 3) fun kd __s2 =>
                                                  Except.ok (Id.run (do
                                                    let mut m00 := negInf; let mut m01 := negInf; let mut m10 := negInf; let mut m11 := negInf
                                                    if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
                                                      let be : Int := if kd > 0 then 1 else 0
                                                      let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
                                                      for bp in (#[0, 1] : Array Nat) do
                                                        if singleMode && be == 1 && bp == 1 then continue
                                                        for bn in (#[0, 1] : Array Nat) do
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
                                                    pure (ForInStep.yield ((((__s2.1.push m00).push m01).push m10).push m11, __s2.2.push #[#[m00, m01], #[m10, m11]])))))
                                                fun __x => Except.ok (ForInStep.yield (__s.1.push __x.2, __x.1))) = Except.ok ewPair := by
                                              rw [← hpairSwap]
                                              rw [← Array.forIn_toList, ← Array.forIn_toList]
                                              have h1 := forIn_except_of_ok sh.bsBase.toList (Array.emptyWithCapacity (gT + gM), #[Int.ofNat (gT + gM)]) (fun b __s => do
                                                let (sigEW, tbl) ← forIn (m := Id) (#[0, 1, 2] : Array Nat) (__s.2, Array.emptyWithCapacity 3) fun kd __s2 => do
                                                  let mut m00 := negInf; let mut m01 := negInf; let mut m10 := negInf; let mut m11 := negInf
                                                  if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
                                                    let be : Int := if kd > 0 then 1 else 0
                                                    let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
                                                    for bp in (#[0, 1] : Array Nat) do
                                                      if singleMode && be == 1 && bp == 1 then continue
                                                      for bn in (#[0, 1] : Array Nat) do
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
                                                  pure (.yield ((((__s2.1.push m00).push m01).push m10).push m11, __s2.2.push #[#[m00, m01], #[m10, m11]]))
                                                pure (.yield (__s.1.push tbl, sigEW)))
                                              rw [← h1]; congr 1; funext b __s
                                              rw [← Array.forIn_toList, forIn_except_of_ok]
                                              rfl
                                            have hpairTarget : forIn (m := Except String) sh.bsBase (Array.emptyWithCapacity (gT + gM), #[Int.ofNat (gT + gM)]) (fun b __s =>
                                                Except.bind (forIn (m := Except String) (#[0, 1, 2] : Array Nat) (__s.2, Array.emptyWithCapacity 3) fun kd __s2 =>
                                                  if (!(kd == 1 && c.e1 == 0 || kd == 2 && c.e2 == 0)) = true then
                                                    Except.bind (forIn (m := Except String) (#[0, 1] : Array Nat) (negInf, negInf, negInf, negInf) fun bp __s3 =>
                                                      if (singleMode && (if kd > 0 then 1 else 0) == 1 && bp == 1) = true then
                                                        Except.ok (ForInStep.yield (__s3.1, __s3.2.1, __s3.2.2.1, __s3.2.2.2))
                                                      else
                                                        Except.bind (forIn (m := Except String) (#[0, 1] : Array Nat) (__s3.1, __s3.2.1, __s3.2.2.1, __s3.2.2.2) fun bn __s4 =>
                                                          if (singleMode && ((if kd > 0 then 1 else 0) == 1 && bn == 1 || bp == 1 && bn == 1)) = true then
                                                            Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
                                                          else if (c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0)) = true then
                                                            Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
                                                          else
                                                            match cMap.getOpt ⟨b, kd, (if kd > 0 then 1 else 0) - Int.ofNat bp, (if kd > 0 then 1 else 0) - Int.ofNat bn⟩ with
                                                            | some cv =>
                                                              let wv := cv - (if kd == 1 then c.M else if kd == 2 then c.Me2 else 0)
                                                              if (bp == 0 && bn == 0) = true then Except.ok (ForInStep.yield (wv, __s4.2.1, __s4.2.2.1, __s4.2.2.2))
                                                              else if (bp == 0) = true then Except.ok (ForInStep.yield (__s4.1, wv, __s4.2.2.1, __s4.2.2.2))
                                                              else if (bn == 0) = true then Except.ok (ForInStep.yield (__s4.1, __s4.2.1, wv, __s4.2.2.2))
                                                              else Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, wv))
                                                            | none => Except.ok (ForInStep.yield (__s4.1, __s4.2.1, __s4.2.2.1, __s4.2.2.2)))
                                                        fun __r => Except.ok (ForInStep.yield (__r.1, __r.2.1, __r.2.2.1, __r.2.2.2)))
                                                    fun __r => Except.ok (ForInStep.yield ((((__s2.1.push __r.1).push __r.2.1).push __r.2.2.1).push __r.2.2.2, __s2.2.push #[#[__r.1, __r.2.1], #[__r.2.2.1, __r.2.2.2]]))
                                                  else
                                                    Except.ok (ForInStep.yield ((((__s2.1.push negInf).push negInf).push negInf).push negInf, __s2.2.push #[#[negInf, negInf], #[negInf, negInf]])))
                                                fun __x => Except.ok (ForInStep.yield (__s.1.push __x.2, __x.1))) = Except.ok ewPair := by
                                              rw [← hpairEx]
                                              refine congrArg (fun f => forIn (m := Except String) sh.bsBase _ f) (funext fun b => funext fun __s =>
                                                congrArg (fun x => Except.bind x _) (congrArg (fun g => forIn (m := Except String) (#[0, 1, 2] : Array Nat) _ g) (funext fun kd => funext fun __s2 => ?_)))
                                              exact nkFc6KdLoop_eq c cMap singleMode negInf b kd __s2
                                            erw [hpairTarget]
                                            by_cases huf : Online.fc6EdgeWNoUnderflow (gT + gM) halfNeg ewPair.1 = true
                                            · simp only [huf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                              have hfc6Tau : ∀ (dpM : Array (Array Int)) (stOut : Online.OnlineStats),
                                                  dpM = VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 halfNeg ewPair.1 →
                                                  forIn (m := Except String) tauBnd stm (fun tau __s =>
                                                    if (!activeTau tau) = true then Except.ok (ForInStep.yield __s)
                                                    else match (tauAllIdx.getOpt tau).map Int.toNat with
                                                    | some ti =>
                                                      match Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekRoot) with
                                                      | some dssV =>
                                                        match (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat with
                                                        | some q3b =>
                                                          match (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat with
                                                          | some q1b =>
                                                            Except.bind (forIn (m := Except String) [0:nP] PUnit.unit fun pLi __s2 =>
                                                              Except.bind (forIn (m := Except String) [0:nP] PUnit.unit fun pRi __s3 =>
                                                                if halfNeg < VoronoiK4.matGet dpM pLi pRi negInf then
                                                                  Except.bind (forIn (m := Except String) [0:nPB] PUnit.unit fun pb __s4 =>
                                                                    if pi2.getD (pb * nQ + (q3b * nP + pLi)) 0 +
                                                                        (VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fBase +
                                                                          (if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0) -
                                                                          (2 * c.A + Int.ofNat (gT + gM) * c.Bp + c.M2) + dssV - c.X.getD ti 0 +
                                                                          VoronoiK4.matGet dpM pLi pRi negInf) >
                                                                        pi0.getD (pb * nQ + (q1b * nP + pRi)) 0 then
                                                                      Except.error "fc6"
                                                                    else Except.ok (ForInStep.yield PUnit.unit))
                                                                  (fun _ => Except.ok (ForInStep.yield PUnit.unit))
                                                                else Except.ok (ForInStep.yield PUnit.unit))
                                                              (fun _ => Except.ok (ForInStep.yield PUnit.unit)))
                                                            (fun _ => Except.ok (ForInStep.yield { __s with nFc6Taus := __s.nFc6Taus + 1 }))
                                                          | _ => Except.error "fc6_q1"
                                                        | _ => Except.error "fc6_q3"
                                                      | _ => Except.error "fc6_dss"
                                                    | _ => Except.error "fc6_ti") = Except.ok stOut →
                                                  ∀ x ∈ (preM ++ [gM]), FacGMProp s1 s2 kindTag gT x := by
                                                intro dpM stOut hmat hTL x hx
                                                rcases List.mem_append.mp hx with hO | hN
                                                · exact hPm x hO
                                                · simp only [List.mem_singleton] at hN; subst hN
                                                  refine ⟨psvT, psvM, fBase, hpsvT, hpsvM, hfB, by rwa [← hEW'.1], ?_⟩
                                                  exact forIn_array_except_ok_pure _ (fun tau _ _ => by
                                                      dsimp only
                                                      by_cases ha : activeTau tau = true
                                                      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                        cases hti : (tauAllIdx.getOpt tau).map Int.toNat with
                                                        | none => trivial
                                                        | some ti =>
                                                          dsimp only
                                                          cases hdss : Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekRoot) with
                                                          | none => trivial
                                                          | some dssV =>
                                                            dsimp only
                                                            cases hq3 : (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat with
                                                            | none => trivial
                                                            | some q3b =>
                                                              dsimp only
                                                              cases hq1 : (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat with
                                                              | none => trivial
                                                              | some q1b =>
                                                                dsimp only
                                                                cases hPL : forIn (m := Except String) [0:nP] _ _ with
                                                                | error _ => trivial
                                                                | ok _ =>
                                                                  intro _
                                                                  refine ⟨ti, dssV, q3b, q1b, rfl, hdss, rfl, rfl, ?_⟩
                                                                  exact forIn_range0_except_ok_pure _ (fun pLi _ _ => by
                                                                    cases hPR : forIn (m := Except String) [0:nP] _ _ with
                                                                    | error _ => trivial
                                                                    | ok _ =>
                                                                      exact forIn_range0_except_ok_pure _ (fun pRi _ _ => by
                                                                        by_cases hgt : halfNeg < VoronoiK4.matGet dpM pLi pRi negInf
                                                                        · simp only [hgt, ↓reduceIte]
                                                                          cases hPB : forIn (m := Except String) [0:nPB] _ _ with
                                                                          | error _ => trivial
                                                                          | ok _ =>
                                                                            exact fun _ pb hpb => by
                                                                              have := forIn_range0_except_ok_pure
                                                                                (fun pb' => pi2.getD (pb' * nQ + (q3b * nP + pLi)) 0 +
                                                                                  (VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fBase +
                                                                                    (if c.gThr > 0 && (gT ≥ c.gThr || x ≥ c.gThr) then c.lamG else 0) -
                                                                                    (2 * c.A + Int.ofNat (gT + x) * c.Bp + c.M2) + dssV - c.X.getD ti 0 +
                                                                                    VoronoiK4.matGet dpM pLi pRi negInf) ≤
                                                                                  pi0.getD (pb' * nQ + (q1b * nP + pRi)) 0)
                                                                                (fun pb' _ _ => by
                                                                                  split_ifs <;> (first | exact (True.intro : True) | omega))
                                                                                hPB pb hpb
                                                                              rw [hmat, hEW'.1] at this; exact this
                                                                        · rw [ite_eq_right hgt]; exact fun h => absurd (by rwa [← hEW'.1, ← hmat] at h) hgt) hPR) hPL
                                                      · simp [ha]) hTL
                                              have hThrMatch : ∀ {α β : Type} (e : String) (x : Except String (ForInStep α)),
                                                  (match (throw e : Except String β) with | Except.error err => Except.error err | Except.ok _ => x) =
                                                  Except.error e := fun _ _ => rfl
                                              cases hfd : mm.find? (fun (sg, _) => sg == ewPair.2) with
                                              | some pM =>
                                                rcases pM with ⟨sg0, mat0⟩
                                                have hmem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hfd)
                                                have hbeq := Array.find?_some hfd; dsimp only at hbeq
                                                have hmat0 := hMm sg0 mat0 hmem (gT + gM) ewPair.1 hEW'.2.2 (by rw [eq_of_beq hbeq, hEW'.2.1])
                                                simp only [throw, throwThe, MonadExceptOf.throw, MonadExcept.throw]
                                                cases hTL : forIn (m := Except String) tauBnd stm _ with
                                                | error _ => trivial
                                                | ok stOut => exact ⟨hMm, hfc6Tau mat0 stOut hmat0 (by
                                                    convert (by simpa only [Except.bind] using hTL) using 2
                                                    funext tau __s
                                                    by_cases ha : (!activeTau tau) = true <;> simp only [ha, ↓reduceIte, Bool.false_eq_true]
                                                    cases (tauAllIdx.getOpt tau).map Int.toNat <;> simp only
                                                    cases Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekRoot) <;> simp only
                                                    cases (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat <;> simp only
                                                    cases (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat <;> simp only [Except.bind])⟩
                                              | none =>
                                                have hMm' : MemoInv (mm.push (ewPair.2, VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 halfNeg ewPair.1)) :=
                                                  fun sg' mat' hm' g' ew' hsh' hsg' => by
                                                    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm'
                                                    rcases hm' with hO | hN
                                                    · exact hMm sg' mat' hO g' ew' hsh' hsg'
                                                    · simp only [Prod.mk.injEq] at hN; rcases hN with ⟨rfl, rfl⟩
                                                      rw [hEW'.2.1] at hsg'
                                                      obtain ⟨rfl, rfl⟩ := fc6SigOf_inj hEW'.2.2 hsh' hsg'
                                                      rfl
                                                simp only [throw, throwThe, MonadExceptOf.throw, MonadExcept.throw]
                                                cases hTL : forIn (m := Except String) tauBnd stm _ with
                                                | error _ => trivial
                                                | ok stOut => exact ⟨hMm', hfc6Tau _ stOut rfl (by
                                                    convert (by simpa only [Except.bind] using hTL) using 2
                                                    funext tau __s
                                                    by_cases ha : (!activeTau tau) = true <;> simp only [ha, ↓reduceIte, Bool.false_eq_true]
                                                    cases (tauAllIdx.getOpt tau).map Int.toNat <;> simp only
                                                    cases Online.getF hMap (Online.mkDSSFace p s1 s2 tau sh.ekRoot) <;> simp only
                                                    cases (qbMap.getOpt (s1, tau, sh.ga1)).map Int.toNat <;> simp only
                                                    cases (qbMap.getOpt (s2, tau, sh.gb2)).map Int.toNat <;> simp only [Except.bind])⟩
                                            · simp only [Bool.eq_false_iff.mpr huf, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]) hGM'
                                  refine ⟨hIM.1, fun gT' hgT' gM' hgM' => ?_⟩
                                  rcases List.mem_append.mp hgT' with hO | hN
                                  · exact hPg gT' hO gM' hgM'
                                  · simp only [List.mem_singleton] at hN; subst hN
                                    exact hIM.2 gM' (List.mem_range.mpr hgM')) hGT'
                            refine ⟨hIG.1, fun k hk gT h1g h2g gM hgM => ?_⟩
                            rcases List.mem_append.mp hk with hO | hN
                            · exact hPk k hO gT h1g h2g gM hgM
                            · simp only [List.mem_singleton] at hN; subst hN
                              exact hIG.2 gT (List.mem_range'.mpr ⟨gT - 1, by omega⟩) gM hgM) hKT
                        refine ⟨hIK.1, fun b hb hnb kindTag hk gT h1g h2g gM hgM => ?_⟩
                        rcases List.mem_append.mp hb with hO | hN
                        · exact hP2 b hO hnb kindTag hk gT h1g h2g gM hgM
                        · simp only [List.mem_singleton] at hN; subst hN
                          exact hIK.2 kindTag (by simpa using hk) gT h1g h2g gM hgM) hS2
                refine ⟨hI2.1, fun a ha hna => ?_⟩
                rcases List.mem_append.mp ha with hO | hN
                · exact hP0 a hO hna
                · simp only [List.mem_singleton] at hN; subst hN; exact hI2.2) houter
        exact hInv.2
      -- Build `entries` by running `buildFc6Entries` over `ear2DomainItems env`
      have hDomFold : ∀ (dl : List (DPState × DPState × DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.K4Ear2Orient × Nat × Nat)) (acc0 : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.Fc6PortEntry),
          (∀ it ∈ dl, ∃ s1 s2, it.1 = toKBDPState s1 ∧ it.2.1 = toKBDPState s2 ∧
            s1 ∈ sigs.toList ∧ (isD1Prune && s1.xb != 0) = false ∧
            s2 ∈ sigs.toList ∧ (isD1Prune && s2.xb != 0) = false ∧
            1 ≤ it.2.2.2.1 ∧ it.2.2.2.1 < p.gMax + 1 ∧
            it.2.2.2.2 < min p.gMax (if it.2.2.2.1 ≤ effMp then effMp - it.2.2.2.1 else 0) + 1) →
          ∃ added : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.Fc6PortEntry,
            dl.foldlM (init := acc0) (fun acc (s1, s2, orient, gT, gM) => do
              let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape env.p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM
              let psvT ← env.dm.pMap.getOpt sh.svT
              let psvM ← env.dm.pMap.getOpt sh.svM
              let (fBaseIdxs, pBaseIdxs, fBaseSum) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env sh.fsBase.toList
              if !pBaseIdxs.isEmpty then none
              else
                let gCnt := gT + gM
                if gCnt == 0 then none
                else
                  let edgeW := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env sh.bsBase
                  if !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW then none
                  else
                    let dpM := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW
                    let add := (List.range env.c.nP).flatMap fun pLi =>
                      (List.range env.c.nP).filterMap fun pRi =>
                        let dvm := DiskCovering.N30.Lower.Energy.FlowDuality.matGet dpM pLi pRi env.c.negInf
                        if env.c.halfNeg < dvm && !(singleMode && pLi / 2 == 1 && pLi % 2 == 1) then
                          some { s1, s2, orient, gT, gM, pLi, pRi, sh, psvT, psvM, fBaseIdxs, fBaseSum, edgeW, dvm }
                        else none
                    some (acc ++ add)) = some (acc0 ++ added) ∧
            ∀ ent ∈ added, ∀ kndE : DiskCovering.N30.Lower.Energy.FlowDuality.K4EdgeKind,
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt
                ((tauBnd.toList.filter activeTau).flatMap fun tau =>
                  env.pbList.map fun pb => (pb, ent, tau))
                (fun (pb, e, tau) => do
                  let svPi := VoronoiK2.upperPiRat (-2 * (e.psvT + e.psvM)) env.c.den
                  let (fDss, dssV) ← env.faceSlotOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace env.p e.s1 e.s2 (toKBVKey tau) e.sh.ekRoot)
                  let ti ← env.getTauAllI (toKBVKey tau)
                  let q3b ← env.getQB e.s1 (toKBVKey tau) e.sh.ga1
                  let q1b ← env.getQB e.s2 (toKBVKey tau) e.sh.gb2
                  let extra := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3Ear2FactoredExtraConst (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env #[]) ti e.gT e.gM
                  let w := svPi + dssV + e.fBaseSum + extra + e.dvm
                  some ({ src := env.stateIdx .l2 pb q3b e.pLi, dst := env.stateIdx .l0 pb q1b e.pRi,
                          kind := kndE, faceIdxs := (fDss :: e.fBaseIdxs).toArray,
                          bndIdxs := #[], padIdxs := #[], piAngleNum := -2 * (e.psvT + e.psvM),
                          extraConst := extra, cXb0 := false, pbIn := false }, w))
                (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk env) = true := by
        intro dl; induction dl with
        | nil => intro acc0 _; exact ⟨[], by simp, fun _ h => by cases h⟩
        | cons it rest ih =>
          intro acc0 hdl
          rcases it with ⟨s1K, s2K, orient, gT, gM⟩
          obtain ⟨s1, s2, hs1Eq, hs2Eq, hs1M, hs1P, hs2M, hs2P, h1g, h2g, hgM⟩ := hdl _ (List.mem_cons_self ..)
          dsimp only at hs1Eq hs2Eq h1g h2g hgM
          subst hs1Eq; subst hs2Eq
          have htagM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient ∈ [Online.t2L, Online.t2R] := by
            cases orient <;> simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag, Online.t2L, Online.t2R, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2R]
          obtain ⟨psvT, psvM, fBase, hpsvT, hpsvM, hfBase, huf, hTauAll⟩ :=
            hFacAll s1 hs1M hs1P s2 hs2M hs2P (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) htagM gT h1g h2g gM hgM
          have hshEq := buildEar2Shape_eq p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM
          obtain ⟨fBaseI, pBaseI, hResF, hNoPad⟩ := sumFArr_to_resolveFaceList hEnvFace hEnvPad hfBase
          have hpEmpty : pBaseI = [] := hNoPad (buildEar2Shape_ne_pad p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM)
          subst hpEmpty
          have hgPos : (gT + gM == 0) = false := by simp; omega
          have hufKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow (gT + gM) env.c.halfNeg
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env ((Online.buildEar2Shape p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).bsBase.map toKBBBase)) = true := by
            rw [hEnvC]; simp only [toKBSliceCtx, hHalfNeg, fc6EdgeWNoUnderflow_parity]; exact huf
          let shKB := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape env.p (toKBDPState s1) (toKBDPState s2) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM
          let edgeW := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env shKB.bsBase
          let dpM := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax (gT + gM) env.c.e1 env.c.e2 env.c.halfNeg edgeW
          let add1 : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.Fc6PortEntry :=
            (List.range env.c.nP).flatMap fun pLi =>
              (List.range env.c.nP).filterMap fun pRi =>
                let dvm := DiskCovering.N30.Lower.Energy.FlowDuality.matGet dpM pLi pRi env.c.negInf
                if env.c.halfNeg < dvm && !(singleMode && pLi / 2 == 1 && pLi % 2 == 1) then
                  some { s1 := toKBDPState s1, s2 := toKBDPState s2, orient, gT, gM, pLi, pRi, sh := shKB,
                         psvT, psvM, fBaseIdxs := fBaseI, fBaseSum := fBase, edgeW, dvm }
                else none
          have hstep : (do
              let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape env.p (toKBDPState s1) (toKBDPState s2) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM
              let psvT' ← env.dm.pMap.getOpt sh.svT
              let psvM' ← env.dm.pMap.getOpt sh.svM
              let (fBaseIdxs, pBaseIdxs, fBaseSum) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env sh.fsBase.toList
              if !pBaseIdxs.isEmpty then none
              else
                let gCnt := gT + gM
                if gCnt == 0 then none
                else
                  let edgeW' := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env sh.bsBase
                  if !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.fc6EdgeWNoUnderflow gCnt env.c.halfNeg edgeW' then none
                  else
                    let dpM' := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.evalK4Fc6OutMax gCnt env.c.e1 env.c.e2 env.c.halfNeg edgeW'
                    let add := (List.range env.c.nP).flatMap fun pLi =>
                      (List.range env.c.nP).filterMap fun pRi =>
                        let dvm := DiskCovering.N30.Lower.Energy.FlowDuality.matGet dpM' pLi pRi env.c.negInf
                        if env.c.halfNeg < dvm && !(singleMode && pLi / 2 == 1 && pLi % 2 == 1) then
                          some { s1 := toKBDPState s1, s2 := toKBDPState s2, orient, gT, gM, pLi, pRi, sh,
                                 psvT := psvT', psvM := psvM', fBaseIdxs, fBaseSum, edgeW := edgeW', dvm }
                        else none
                    some (acc0 ++ add)) = some (acc0 ++ add1) := by
            simp only [show shKB = toKBEar2Shape (Online.buildEar2Shape p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM) by dsimp only [shKB]; rw [hEnvP]; exact hshEq,
              toKBEar2Shape, show env.dm.pMap.getOpt (toKBVKey _) = some psvT by rw [hdmP, hpsvT],
              show env.dm.pMap.getOpt (toKBVKey _) = some psvM by rw [hdmP, hpsvM],

              hResF, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgPos, hufKB,
              Option.bind_eq_bind, Option.bind_some, add1, shKB, edgeW, dpM]
          obtain ⟨addedR, hrest, hokR⟩ := ih (acc0 ++ add1) (fun x hx => hdl x (List.mem_cons_of_mem _ hx))
          refine ⟨add1 ++ addedR, ?_, ?_⟩
          · rw [List.foldlM_cons]; dsimp only
            rw [hstep]; simpa [List.append_assoc] using hrest
          · intro ent hent kndE
            rcases List.mem_append.mp hent with h1' | hR'
            · simp only [add1, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h1'
              obtain ⟨pLi, hpLi, pRi, hpRi, hcond⟩ := h1'
              by_cases hc' : (decide (env.c.halfNeg < DiskCovering.N30.Lower.Energy.FlowDuality.matGet dpM pLi pRi env.c.negInf) &&
                  !(singleMode && pLi / 2 == 1 && pLi % 2 == 1)) = true
              · simp only [hc', ↓reduceIte, Option.some.injEq] at hcond
                subst hcond
                have hgt : halfNeg < VoronoiK4.matGet (VoronoiK4.evalK4Fc6OutMax (gT + gM) c.e1 c.e2 halfNeg
                    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6EdgeW env ((Online.buildEar2Shape p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient) gT gM).bsBase.map toKBBBase))) pLi pRi negInf := by
                  have := (Bool.and_eq_true _ _).mp hc'
                  have h1'' := of_decide_eq_true this.1
                  simp only [dpM, edgeW, shKB, hshEq, toKBEar2Shape, hEnvC, toKBSliceCtx, hEnvP, evalK4Fc6OutMax_eq, hHalfNeg, hNegInf] at h1'' ⊢
                  exact h1''
                refine streamAllOpt_of_forall fun ⟨pb, _, tau⟩ htm => ?_
                simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at htm
                obtain ⟨tau', ⟨htauM, hact⟩, pb', _, heq⟩ := htm
                cases heq
                obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hchk⟩ := hTauAll tau htauM hact
                obtain ⟨htiKB, htiLt⟩ := hEnvTau tau ti hti
                obtain ⟨hq3KB, hq3Lt⟩ := hEnvQB s1 tau _ q3b hq3
                obtain ⟨hq1KB, hq1Lt⟩ := hEnvQB s2 tau _ q1b hq1
                obtain ⟨fDss, hslotDss⟩ := hEnvFace _ dssV (by unfold Online.mkDSSFace; split_ifs <;> (rw [canonFKey_tag]; decide)) hdss
                have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by
                  rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
                have hpLiN : pLi < nP := by rw [← hcNP]; simpa [hEnvC, toKBSliceCtx] using hpLi
                have hpRiN : pRi < nP := by rw [← hcNP]; simpa [hEnvC, toKBSliceCtx] using hpRi
                have hq3' := hEnvQBLt q3b hq3Lt pLi hpLiN
                have hq1' := hEnvQBLt q1b hq1Lt pRi hpRiN
                have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (q3b * nP + pLi) < nPB * nQ := by
                  calc _ < (if c.useN3 && pb then 1 else 0) * nQ + nQ := Nat.add_lt_add_left hq3' _
                    _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
                have hdstLt : (if c.useN3 && pb then 1 else 0) * nQ + (q1b * nP + pRi) < nPB * nQ := by
                  calc _ < (if c.useN3 && pb then 1 else 0) * nQ + nQ := Nat.add_lt_add_left hq1' _
                    _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
                refine ⟨_, by
                  simp only [shKB, hEnvP, hshEq, toKBEar2Shape, mkDSSFace_eq, hslotDss, htiKB, hq3KB, hq1KB,
                    Option.bind_some, Bind.bind]
                  rfl, ?_⟩
                · simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk, SliceEnv.stateIdx, SliceEnv.nL,
                    hEnvC, toKBSliceCtx, hEnvPi0, hEnvPi2,
                    hcNQ, hcNP, hcNPB, hHalfNeg, hNegInf,
                    Nat.add_sub_cancel_left, beq_self_eq_true, decide_true, hsrcLt, hdstLt, Bool.true_and,
                    DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3Ear2FactoredExtraConst, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv, hEnvX ti htiLt
                    ]
                  have hbound := hchk pLi hpLiN pRi hpRiN hgt _ hpbLt
                  exact decide_eq_true (by
                    simp only [dpM, edgeW, shKB, hshEq, toKBEar2Shape, hEnvC, toKBSliceCtx, hEnvP, evalK4Fc6OutMax_eq, hHalfNeg, hNegInf] at hbound ⊢
                    simp only [show ∀ (m : Array (Array Int)) (i j : Nat) (d : Int), DiskCovering.N30.Lower.Energy.FlowDuality.matGet m i j d = VoronoiK4.matGet m i j d from fun _ _ _ _ => rfl] at hbound ⊢
                    by_cases hg1 : 0 < c.gThr <;> by_cases hg2 : c.gThr ≤ gT <;> by_cases hg3 : c.gThr ≤ gM <;>
                      simp [hg1, hg2, hg3, Int.ofNat_eq_natCast, Nat.cast_add] at hbound ⊢ <;> omega)
              · simp only [Bool.eq_false_iff.mpr hc', Bool.false_eq_true, ↓reduceIte] at hcond; cases hcond
            · exact hokR ent hR' kndE
      obtain ⟨entries, hFoldEq, hEntOk⟩ := hDomFold (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ear2DomainItems env) [] (fun it hit => by
        rw [hDom] at hit
        simp only [List.mem_flatMap] at hit
        obtain ⟨s1, hs1, h1r⟩ := hit
        split_ifs at h1r with h1b; · cases h1r
        simp only [List.mem_flatMap] at h1r
        obtain ⟨s2, hs2, h2r⟩ := h1r
        split_ifs at h2r with h2b; · cases h2r
        simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h2r
        obtain ⟨_, _, dgT, hdgT, gM, hgM, rfl⟩ := h2r
        exact ⟨s1, s2, rfl, rfl, hs1, Bool.eq_false_iff.mpr h1b, hs2, Bool.eq_false_iff.mpr h2b, by dsimp only; omega, by dsimp only; omega, hgM⟩)
      have hBuildEq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6Entries env = some entries := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildFc6Entries
        rw [ite_eq_right (by simp [hEnvC, toKBSliceCtx, hEnvP, toKBAutoParams, hc2, hfac])]
        rw [ite_eq_right (by
          simp only [hEnvC, toKBSliceCtx]
          simp only [singleMode, beq_iff_eq] at hnPExp
          by_cases hsm : c.e1 + c.e2 = 1 <;> simp [hsm] at hnPExp ⊢ <;> omega)]
        simp only [Option.bind_eq_bind, Option.bind_none, hEnvC, toKBSliceCtx, hEnvP, List.nil_append] at hFoldEq ⊢
        convert hFoldEq using 3
      rw [hBuildEq]
      refine streamAllOpt_of_forall fun x hmem => ?_
      rcases x with ⟨pb, idx, tauK⟩
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacItems at hmem
      simp only [hEnvP, hEnvTauBnd, hEnvActiveTaus, Array.toList_map,
        List.flatMap_map,
        list_filter_map_eq toKBVKey activeTau _ (fun t => by rw [hEnvAct, hIsD1]; exact isActiveTau_eq p activeTaus t),
        List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map] at hmem
      obtain ⟨idx', hidx, tau, ⟨htauM, hact⟩, pb', hpbM, heq⟩ := hmem
      cases heq
      have hentM : entries[idx] ∈ entries := List.getElem_mem hidx
      have hok1 := hEntOk entries[idx] hentM (.a3Ear2 (some idx))
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.streamAllOpt at hok1
      have hpt := List.all_eq_true.mp hok1 (pb, entries[idx], tau) (by
        simp only [List.mem_flatMap, List.mem_filter, List.mem_map]
        exact ⟨tau, ⟨htauM, hact⟩, pb, hpbM, rfl⟩)
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2FacEdgeOf
      simp only [List.getElem?_eq_getElem hidx, Option.bind_eq_bind, Option.bind_some, hEnvP, upperPiRat_parity] at hpt ⊢
      cases h1 : env.faceSlotOpt (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) entries[idx].s1 entries[idx].s2 (toKBVKey tau) entries[idx].sh.ekRoot) with
      | none => simp [h1] at hpt
      | some fx =>
        simp only [h1, Option.bind_some] at hpt ⊢
        cases h2 : env.getTauAllI (toKBVKey tau) with
        | none => simp [h2] at hpt
        | some ti =>
          simp only [h2, Option.bind_some] at hpt ⊢
          cases h3 : env.getQB entries[idx].s1 (toKBVKey tau) entries[idx].sh.ga1 with
          | none => simp [h3] at hpt
          | some q3b =>
            simp only [h3, Option.bind_some] at hpt ⊢
            cases h4 : env.getQB entries[idx].s2 (toKBVKey tau) entries[idx].sh.gb2 with
            | none => simp [h4] at hpt
            | some q1b =>
              simp only [h4, Option.bind_some] at hpt ⊢
              exact ⟨_, rfl, hpt⟩
    · simp only [hEnvP, toKBAutoParams, Bool.eq_false_iff.mpr hfac, Bool.false_eq_true, ↓reduceIte]
      refine streamAllOpt_of_forall fun x hmem => ?_
      rcases x with ⟨pb, s1K, s2K, orient, gT, gM, patK, tauK⟩
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacItems at hmem
      have hfacF : (p.factoredC6 == 1) = false := Bool.eq_false_iff.mpr hfac
      simp only [hEnvC, toKBSliceCtx, hEnvP, hEnvTauBnd, hEnvActiveTaus, hc2,
        Bool.not_true, Bool.false_or, hDom, Array.toList_map,
        list_filter_map_eq toKBVKey activeTau _ (fun t => by rw [hEnvAct, hIsD1]; exact isActiveTau_eq p activeTaus t),
        List.flatMap_map] at hmem
      simp only [toKBAutoParams, hfacF, Bool.false_eq_true, ↓reduceIte,
        List.mem_flatMap, List.mem_map, List.mem_filter] at hmem
      obtain ⟨item, hitem, patK', hpatM, tauK', htauM, pb', _, heq⟩ := hmem
      obtain ⟨s1, hs1, h1r⟩ := hitem
      split_ifs at h1r with h1b
      · simp at h1r
      simp only [List.mem_flatMap] at h1r
      obtain ⟨s2, hs2, h2r⟩ := h1r
      split_ifs at h2r with h2b
      · simp at h2r
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h2r
      obtain ⟨orient', horM, dgT, hdgT, gM, hgM, rfl⟩ := h2r
      cases heq
      have htagM : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient' ∈ [Online.t2L, Online.t2R] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at horM
        rcases horM with rfl | rfl <;> simp [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag, Online.t2L, Online.t2R, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2R]
      have hshEq := buildEar2Shape_eq p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient') (1 + dgT) gM
      dsimp only [toKBAutoParams] at hshEq
      rw [hshEq] at hpatM
      dsimp only [toKBEar2Shape] at hpatM
      rw [Array.size_map, expandNormPats_eq, Array.toList_map, List.mem_map] at hpatM
      obtain ⟨pat, hpatMem, rfl⟩ := hpatM
      obtain ⟨htauMem, hact⟩ := htauM
      let tau := tauK'
      -- Extract from `hA3Ear2Loop`
      have hUnfac := forIn_array_except_ok_pure (fun a =>
        (isD1Prune && a.xb != 0) = false →
        ∀ b ∈ sigs.toList, (isD1Prune && b.xb != 0) = false →
        ∀ kindTag ∈ [Online.t2L, Online.t2R],
        ∀ gT', 1 ≤ gT' → gT' < p.gMax + 1 →
        ∀ gM' < min p.gMax (if gT' ≤ effMp then effMp - gT' else 0) + 1,
        let sh := Online.buildEar2Shape p a b kindTag gT' gM'
        ∃ psvT psvM, nkDm.pMap.getOpt sh.svT = some psvT ∧ nkDm.pMap.getOpt sh.svM = some psvM ∧
          ∀ pat' ∈ (Online.expandNormPats sh.bsBase.size c.e1 c.e2 0).toList,
            ∃ fSum bSum,
              Online.sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat' = some fSum ∧
              Online.sumBPat cMap p.ooCutSep sh.bsBase pat' = some bSum ∧
              ∀ tau' ∈ tauBnd.toList, activeTau tau' = true →
                ∃ ti dssV q3b q1b,
                  (tauAllIdx.getOpt tau').map Int.toNat = some ti ∧
                  hMap.getOpt (Online.mkDSSFace p a b tau' sh.ekRoot) = some dssV ∧
                  (qbMap.getOpt (a, tau', sh.ga1)).map Int.toNat = some q3b ∧
                  (qbMap.getOpt (b, tau', sh.gb2)).map Int.toNat = some q1b ∧
                  ∀ pb < nPB,
                    pi2.getD (pb * nQ + (q3b * nP + Online.pairIdxOf pairs pat'.pL)) 0 +
                      (VoronoiK2.upperPiRat (-2 * (psvT + psvM)) c.den + fSum + bSum +
                        (if c.gThr > 0 && (gT' ≥ c.gThr || gM' ≥ c.gThr) then c.lamG else 0) -
                        (2 * c.A + Int.ofNat (gT' + gM') * c.Bp + Int.ofNat pat'.nc1 * c.M + Int.ofNat pat'.nc2 * c.Me2 + c.M2) +
                        dssV - c.X.getD ti 0) ≤
                      pi0.getD (pb * nQ + (q1b * nP + Online.pairIdxOf pairs pat'.pR)) 0)
        (fun a _ ⟨st, fc6Memo⟩ => by
          dsimp only
          by_cases h1 : (isD1Prune && a.xb != 0) = true
          · rw [ite_eq_left h1]; simp only [pure, Except.pure]; exact fun h => absurd (h1.symm.trans h) (by decide)
          simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
          cases hL2 : forIn (m := Except String) sigs (st, fc6Memo) _ with
          | error _ => trivial
          | ok _ =>
            dsimp only [Bind.bind, Except.bind, pure, Except.pure]; intro _
            exact forIn_array_except_ok_pure _ (fun b _ _ => by
              by_cases h2 : (isD1Prune && b.xb != 0) = true
              · rw [ite_eq_left h2]; simp only [pure, Except.pure]; exact fun h => absurd (h2.symm.trans h) (by decide)
              simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
              cases hKT : forIn (m := Except String) #[Online.t2L, Online.t2R] _ _ with
              | error _ => trivial
              | ok _ =>
                dsimp only [Bind.bind, Except.bind, pure, Except.pure]; intro _
                exact forIn_array_except_ok_pure _ (fun kindTag _ _ => by
                  cases hGT : forIn (m := Except String) [1:p.gMax + 1] _ _ with
                  | error _ => trivial
                  | ok _ =>
                    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                    exact forIn_range_except_ok_pure _ (fun gT' h1g h2g _ => by
                      cases hGM : forIn (m := Except String) [0:min p.gMax (if gT' ≤ effMp then effMp - gT' else 0) + 1] _ _ with
                      | error _ => trivial
                      | ok _ =>
                        dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                        exact forIn_range0_except_ok_pure _ (fun gM' _ _ => by
                          cases hpsvT : nkDm.pMap.getOpt _ with
                          | none => trivial
                          | some psvT =>
                            dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                            cases hpsvM : nkDm.pMap.getOpt _ with
                            | none => trivial
                            | some psvM =>
                              dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                              simp only [Bool.eq_false_iff.mpr hfac, Bool.false_eq_true, ↓reduceIte]
                              cases hP : forIn (m := Except String)
                                  (Online.expandNormPats (Online.buildEar2Shape p a b kindTag gT' gM').bsBase.size c.e1 c.e2 0) _ _ with
                              | error _ => trivial
                              | ok _ =>
                                dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                refine ⟨psvT, psvM, rfl, rfl, forIn_array_except_ok_pure _ (fun pat' _ _ => by
                                  cases hfs : Online.sumFArrOO hMap p.ooCutSep 5 _ _ pat' with
                                  | none => trivial
                                  | some fSum =>
                                    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                    cases hbs : Online.sumBPat cMap p.ooCutSep _ pat' with
                                    | none => trivial
                                    | some bSum =>
                                      dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                      cases hT : forIn (m := Except String) tauBnd _ _ with
                                      | error _ => trivial
                                      | ok _ =>
                                        dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                        refine ⟨fSum, bSum, rfl, rfl, forIn_array_except_ok_pure _ (fun tau' _ _ => by
                                          by_cases ha : activeTau tau' = true
                                          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                            cases hti : (tauAllIdx.getOpt tau').map Int.toNat with
                                            | none => trivial
                                            | some ti =>
                                              dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                              cases hdss : hMap.getOpt _ with
                                              | none => simp only [Online.getF, hdss, throw, throwThe, MonadExceptOf.throw]
                                              | some dssV =>
                                                simp only [Online.getF, hdss]
                                                cases hq3 : (qbMap.getOpt _).map Int.toNat with
                                                | none => trivial
                                                | some q3b =>
                                                  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                                  cases hq1 : (qbMap.getOpt _).map Int.toNat with
                                                  | none => trivial
                                                  | some q1b =>
                                                    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
                                                    cases hpbL : forIn (m := Except String) [0:nPB] _ _ with
                                                    | error _ => trivial
                                                    | ok _ =>
                                                      dsimp only [Bind.bind, Except.bind, pure, Except.pure]; intro _
                                                      refine ⟨ti, dssV, q3b, q1b, rfl, rfl, rfl, rfl,
                                                        forIn_range0_except_ok_pure _ (fun pb _ _ => by
                                                          split_ifs <;> (first | exact (True.intro : True) | omega)) hpbL⟩
                                          · simp [ha]) hT⟩) hP⟩) hGM) hGT) hKT) hL2)
        hA3Ear2Loop
      obtain ⟨psvT, psvM, hpsvT, hpsvM, hPatAll⟩ :=
        hUnfac s1 hs1 (Bool.eq_false_iff.mpr h1b) s2 hs2 (Bool.eq_false_iff.mpr h2b)
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient') htagM (1 + dgT) (by omega) (by omega) gM (by simpa using hgM)
      obtain ⟨fSum, bSum, hfs, hbs, hTauAll⟩ := hPatAll pat hpatMem
      obtain ⟨ti, dssV, q3b, q1b, hti, hdss, hq3, hq1, hchk⟩ := hTauAll tau htauMem hact
      obtain ⟨fBaseI, pBaseI, hResF, hNoPad⟩ := sumFArrOO_to_resolveFaceList hEnvFace hEnvPad hfs
      have hpEmpty : pBaseI = [] := hNoPad (buildEar2Shape_ne_pad p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient') (1 + dgT) gM)
      subst hpEmpty
      obtain ⟨bIdxs, hResB⟩ := sumBPat_to_resolveBndList (off := 5) (fs := (Online.buildEar2Shape p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient') (1 + dgT) gM).fsBase.map toKBFKey) hEnvBnd hbs
      obtain ⟨fDss, hslotDss⟩ := hEnvFace _ dssV (by unfold Online.mkDSSFace; split_ifs <;> (rw [canonFKey_tag]; decide)) hdss
      obtain ⟨htiKB, htiLt⟩ := hEnvTau tau ti hti
      obtain ⟨hq3KB, hq3Lt⟩ := hEnvQB s1 tau _ q3b hq3
      obtain ⟨hq1KB, hq1Lt⟩ := hEnvQB s2 tau _ q1b hq1
      have hpLiLt : Online.pairIdxOf pairs pat.pL < nP := by rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pL
      have hpRiLt : Online.pairIdxOf pairs pat.pR < nP := by rw [hnP, hPairs]; exact pairIdxOf_lt_of_getPairs' c.e1 c.e2 c.a pat.pR
      have hpbLt : (if c.useN3 && pb then 1 else 0) < nPB := by
        rw [hnPB_eq]; cases c.useN3 <;> cases pb <;> simp
      have hq3' := hEnvQBLt q3b hq3Lt _ hpLiLt
      have hq1' := hEnvQBLt q1b hq1Lt _ hpRiLt
      have hsrcLt : (if c.useN3 && pb then 1 else 0) * nQ + (q3b * nP + Online.pairIdxOf pairs pat.pL) < nPB * nQ := by
        calc _ < _ + nQ := Nat.add_lt_add_left hq3' _
          _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
          _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
      have hdstLt : (if c.useN3 && pb then 1 else 0) * nQ + (q1b * nP + Online.pairIdxOf pairs pat.pR) < nPB * nQ := by
        calc _ < _ + nQ := Nat.add_lt_add_left hq1' _
          _ = ((if c.useN3 && pb then 1 else 0) + 1) * nQ := by ring
          _ ≤ nPB * nQ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpbLt)
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3Ear2UnfacEdgeOf
      rw [hEnvP]; dsimp only [toKBAutoParams]; rw [hshEq]; dsimp only [toKBEar2Shape]
      rw [show env.dm.pMap.getOpt (toKBVKey _) = some psvT by rw [hdmP, hpsvT],
          show env.dm.pMap.getOpt (toKBVKey _) = some psvM by rw [hdmP, hpsvM]]
      cases happ : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat p.ooCutSep 5 _ _ (toKBCutPat pat) with
      | mk fksTail bSpecs =>
        have hfk := congrArg Prod.fst happ; have hbs' := congrArg Prod.snd happ
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat at hfk hbs'; dsimp only at hfk hbs'
        rw [hfk] at hResF; rw [hbs'] at hResB
        have hne : ((toKBFKey (Online.mkDSSFace p s1 s2 tau (Online.buildEar2Shape p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient') (1 + dgT) gM).ekRoot)).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = false :=
          beq_false_of_ne (by unfold Online.mkDSSFace; split_ifs <;> (dsimp only [toKBFKey]; rw [canonFKey_tag]; decide))
        have hresCons : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList env
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) (toKBVKey tau)
              (toKBEKey (Online.buildEar2Shape p s1 s2 (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.orientTag orient') (1 + dgT) gM).ekRoot) :: fksTail) =
            some (fDss :: fBaseI, [], dssV + fSum) := by
          rw [mkDSSFace_eq]; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.resolveFaceList
          simp only [hResF, Option.bind_eq_bind, Option.bind_some, hne, Bool.false_eq_true, ↓reduceIte, hslotDss]
        simp only [Option.bind_eq_bind, Option.bind_some]
        dsimp only [toKBAutoParams] at hresCons
        rw [hresCons]
        simp only [Option.bind_some, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        erw [hResB]
        dsimp only [tau] at htiKB hq3KB hq1KB
        simp only [Option.bind_some, htiKB, hq3KB, hq1KB]
        refine ⟨_, rfl, ?_⟩
        simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.a3EdgeOk, SliceEnv.stateIdx, SliceEnv.nL,
          hEnvC, toKBSliceCtx, hEnvPi0, hEnvPi2, hcNQ, hcNP, hcNPB, hcPairs,
          Nat.add_sub_cancel_left, beq_self_eq_true, decide_true, hsrcLt, hdstLt,
          Bool.true_and, DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.a3Ear2UnfactoredExtraConst, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv,
          hEnvX ti htiLt, ← upperPiRat_parity, pairIdxOf_eq, toKBCutPat]
        exact decide_eq_true (by
          have := hchk _ hpbLt
          simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at this ⊢
          have hgtEq : (if (decide (c.gThr > 0) && (decide (1 + dgT ≥ c.gThr) || decide (gM ≥ c.gThr))) = true then c.lamG else 0) =
              (if (decide (0 < c.gThr) && (decide (c.gThr ≤ 1 + dgT) || decide (c.gThr ≤ gM))) = true then c.lamG else 0) := by
            simp only [gt_iff_lt, ge_iff_le]
          rw [hgtEq] at this
          omega)
  · simp [hEnvC, toKBSliceCtx, hc2]

private theorem psiBuild_of_nk
    {p : Online.AutoParams} {c : Online.SliceCtx} {cKB : SliceCtx}
    {pot : VoronoiK4.K4PotSlice} {tauBnd tauAll : Array Online.VKey}
    {hMap : Online.FastMap Online.FKey} {tauAllIdx skToIdx : Online.FastMap Online.VKey}
    {psiSigs : Array Online.DPState} {svKeys : Array Online.VKey}
    {psiBlks : Array VoronoiK4.K4PsiBlock} {st1 st2 : Online.OnlineStats}
    {nT : Nat} {halfNeg gScale : Int} {mStride : Nat} {useIcLe : Bool}
    {getTauAllI_KB : VKey → Option Nat} {getFaceVal_KB : FKey → Option Int}
    (hcKB_eq : cKB = toKBSliceCtx c useIcLe)
    (hc_nT : c.nT = nT) (hc_hn : c.halfNeg = halfNeg)
    (hgScale : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.gScaleOfBits (toKBPotSlice pot).gBits = gScale)
    (hmStride : mStride = if nT > 1 then nT * (nT - 1) else 0)
    (hnTeqOfPrF : (p.d == 1 && p.pruneD1) = false → nT = tauBnd.size)
    (hGetTauKB : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti → getTauAllI_KB (toKBVKey t) = some ti ∧ ti < tauAll.size)
    (hGetFaceKB : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v → getFaceVal_KB (toKBFKey fk) = some v)
    (hskCheck : svKeys.size > 0 →
      (p.d == 1 && p.pruneD1) = false ∧
      (∀ bi < svKeys.size, skToIdx.getOpt (svKeys.getD bi default) = some (Int.ofNat bi)) ∧
      (∀ s ∈ psiSigs.toList,
        let sk := if c.a == 1 then s.sv else s.svStd
        ∃ bi < svKeys.size, skToIdx.getOpt sk = some (Int.ofNat bi) ∧ svKeys.getD bi default = sk))
    (hPsiPhase : (if svKeys.size > 0 then
        forIn (m := Except String) psiSigs (Array.replicate svKeys.size #[], Array.replicate svKeys.size #[], Array.replicate svKeys.size #[])
          (fun s (feA, meA, leA) => do
            let sk := if c.a == 1 then s.sv else s.svStd
            let bi := (skToIdx.getOpt sk).getD 0 |>.toNat
            let (feA', meA', leA') ← forIn (m := Except String) #[(0, Online.tSD_L, Online.tSD_M), (1, Online.tSD_M, Online.tSD_M), (2, Online.tSD_M, Online.tSD_R)] (feA, meA, leA) fun (stg, tagL, tagR) (f0, m0, l0) => do
              let (f1, m1, l1) ← forIn (m := Except String) [0:nT] (f0, m0, l0) fun u (fu, mu, lu) => do
                let tL := tauBnd[u]!
                let some tiL := (tauAllIdx.getOpt tL).map Int.toNat | throw "psi_tiL"
                let (fv, mv, lv) ← forIn (m := Except String) [0:nT] (fu, mu, lu) fun v (fv, mv, lv) => do
                  let tR := tauBnd[v]!
                  let some tiR := (tauAllIdx.getOpt tR).map Int.toNat | throw "psi_tiR"
                  let f := Online.mkSDDFace p s tL tR tagL tagR
                  let some hv := Online.getF hMap f | throw "psi_f"
                  let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
                  if stg == 0 then pure (ForInStep.yield (fv.set! bi (fv[bi]!.push (u, v, w)), mv, lv))
                  else if stg == 1 then pure (ForInStep.yield (fv, mv.set! bi (mv[bi]!.push (u, v, w)), lv))
                  else pure (ForInStep.yield (fv, mv, lv.set! bi (lv[bi]!.push (u, v, w))))
                pure (ForInStep.yield (fv, mv, lv))
              pure (ForInStep.yield (f1, m1, l1))
            pure (ForInStep.yield (feA', meA', leA'))) >>= fun (fe1, me1, le1) =>
        forIn (m := Except String) [0:svKeys.size] (st1, Array.emptyWithCapacity svKeys.size) (fun bi (st, pb) => do
          let some blk := VoronoiK4.reconstructK4PsiBlock nT halfNeg pot.sent gScale pot.psiMnd (bi * mStride)
            fe1[bi]! me1[bi]! le1[bi]! | throw "psi_reconstruct"
          if !VoronoiK4.checkK4PsiBlock blk then throw "psi_check"
          pure (ForInStep.yield ({ st with nPsiBlks := st.nPsiBlks + 1, nPsiIneqs := st.nPsiIneqs + me1[bi]!.size * nT }, pb.push blk)))
      else Except.ok (st1, Array.emptyWithCapacity svKeys.size)) = Except.ok (st2, psiBlks)) :
    (List.range svKeys.size).toArray.mapM
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock (toKBAutoParams p) cKB (toKBPotSlice pot)
        (tauBnd.map toKBVKey) getTauAllI_KB getFaceVal_KB (psiSigs.map toKBDPState) (svKeys.map toKBVKey)) =
      some (psiBlks.map toFDPsiBlock) ∧
    psiBlks.size = svKeys.size ∧
    (∀ bi < svKeys.size, (psiBlks[bi]!).nT = nT ∧ (psiBlks[bi]!).halfNeg = halfNeg) := by
  by_cases hsvPos : svKeys.size > 0
  · simp only [hsvPos, ↓reduceIte] at hPsiPhase
    obtain ⟨hPrF, hSkInv, hSkBij⟩ := hskCheck hsvPos
    have hnTeq : nT = tauBnd.size := hnTeqOfPrF hPrF
    obtain ⟨⟨fe1, me1, le1⟩, hPush, hPsiPhase⟩ := except_bind_ok' hPsiPhase
    obtain ⟨hfeSz, hmeSz, hleSz, hEdgesEq⟩ := array_of_forIn_push_edges
      (cA := c.a) (cCs := c.Cs) (cY := c.Y)
      (getTau := fun t => (tauAllIdx.getOpt t).map Int.toNat) (getFace := Online.getF hMap)
      rfl rfl rfl rfl hnTeq.symm hSkInv hSkBij hPush
    have hPsiInv := forIn_range0_state_push_eq hPsiPhase
      (fun bi (_, pb) => pb.size = bi ∧
        ∀ j < bi,
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock (toKBAutoParams p) cKB (toKBPotSlice pot)
            (tauBnd.map toKBVKey) getTauAllI_KB getFaceVal_KB
            (psiSigs.map toKBDPState) (svKeys.map toKBVKey) j =
          some (toFDPsiBlock (pb[j]!)) ∧
          (pb[j]!).nT = nT ∧ (pb[j]!).halfNeg = halfNeg)
      ⟨rfl, fun _ hj => by cases hj⟩
      (fun bi hbi ⟨stC, pb⟩ ⟨hpbsz, hpball⟩ => by
        dsimp only
        cases hrec : VoronoiK4.reconstructK4PsiBlock nT halfNeg pot.sent gScale pot.psiMnd
            (bi * mStride) fe1[bi]! me1[bi]! le1[bi]! with
        | none => simp [throw, throwThe, MonadExceptOf.throw]
        | some blk =>
          dsimp only
          by_cases hchk : VoronoiK4.checkK4PsiBlock blk = true
          · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hfields : blk.nT = nT ∧ blk.halfNeg = halfNeg := by
              unfold VoronoiK4.reconstructK4PsiBlock at hrec
              dsimp only at hrec
              by_cases hbad : (decide (halfNeg ≥ 0) || decide (bi * mStride + (if nT > 1 then nT * (nT - 1) else 0) > pot.psiMnd.size)) = true
              · simp only [hbad, ↓reduceIte] at hrec; cases hrec
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrec
                cases h1 : VoronoiK4.buildPsiFMAux nT halfNeg _ fe1[bi]! 0 _ with
                | none => rw [h1] at hrec; cases hrec
                | some mf =>
                  rw [h1] at hrec; dsimp only at hrec
                  cases h2 : VoronoiK4.buildPsiDAux nT halfNeg mf le1[bi]! 0 _ with
                  | none => rw [h2] at hrec; cases hrec
                  | some md => rw [h2] at hrec; cases hrec; exact ⟨rfl, rfl⟩
            have hEdgeConv : ∀ (tagL tagR : Nat) (target : Array (Nat × Nat × Int)),
                (psiSigs.filter fun s => (if c.a == 1 then s.sv else s.svStd) == svKeys.getD bi default).foldlM
                  (init := #[]) (fun a0 s =>
                    (List.range nT).foldlM (init := a0) fun a1 u => do
                      let tL := tauBnd.getD u default
                      let tiL ← (tauAllIdx.getOpt tL).map Int.toNat
                      (List.range nT).foldlM (init := a1) fun a2 v => do
                        let tR := tauBnd.getD v default
                        let tiR ← (tauAllIdx.getOpt tR).map Int.toNat
                        let hv ← hMap.getOpt (Online.mkSDDFace p s tL tR tagL tagR)
                        some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) = some target →
                DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiStageEdges (toKBAutoParams p) cKB (tauBnd.map toKBVKey)
                  getTauAllI_KB getFaceVal_KB (psiSigs.map toKBDPState)
                  ((svKeys.map toKBVKey).getD bi default) tagL tagR = some target := by
              intro tagL tagR target hstE
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiStageEdges
              have hcCs : cKB.Cs = c.Cs := by rw [hcKB_eq]; rfl
              have hcY : cKB.Y = c.Y := by rw [hcKB_eq]; rfl
              simp only [hcCs, hcY]
              have hfilt : (psiSigs.map toKBDPState).filter (fun s => (if cKB.a == 1 then s.sv else s.svStd) == (svKeys.map toKBVKey).getD bi default) =
                  (psiSigs.filter fun s => (if c.a == 1 then s.sv else s.svStd) == svKeys.getD bi default).map toKBDPState := by
                rw [array_getD_map_def toKBVKey rfl, ← Array.toList_inj]
                simp only [Array.toList_filter, Array.toList_map]
                exact list_filter_map_eq toKBDPState _ _ (fun s => by
                  have hca : cKB.a = c.a := by rw [hcKB_eq]; rfl
                  rw [hca]; simp only [dpState_sv_eq, dpState_svStd_eq]
                  split_ifs <;> simp [toKBVKey_inj.eq_iff]) _
              rw [hfilt, Array.size_map, ← hnTeq, ← Array.foldlM_toList, Array.toList_map]
              have hgoS : ∀ (sl' : List Online.DPState) (acc : Array (Nat × Nat × Int)),
                  sl'.foldlM (init := acc) (fun a0 s =>
                    (List.range nT).foldlM (init := a0) fun a1 u => do
                      let tL := tauBnd.getD u default
                      let tiL ← (tauAllIdx.getOpt tL).map Int.toNat
                      (List.range nT).foldlM (init := a1) fun a2 v => do
                        let tR := tauBnd.getD v default
                        let tiR ← (tauAllIdx.getOpt tR).map Int.toNat
                        let hv ← hMap.getOpt (Online.mkSDDFace p s tL tR tagL tagR)
                        some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) = some target →
                  (sl'.map toKBDPState).foldlM (init := acc) (fun a0 s =>
                    (List.range nT).foldlM (init := a0) fun a1 u => do
                      let tL := (tauBnd.map toKBVKey).getD u default
                      let tiL ← getTauAllI_KB tL
                      (List.range nT).foldlM (init := a1) fun a2 v => do
                        let tR := (tauBnd.map toKBVKey).getD v default
                        let tiR ← getTauAllI_KB tR
                        let hv ← getFaceVal_KB (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) s tL tR tagL tagR)
                        some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) = some target := by
                intro sl'; induction sl' with
                | nil => intro acc h; exact h
                | cons s rest ihs =>
                  intro acc h
                  simp only [List.map_cons, List.foldlM_cons, Option.bind_eq_bind] at h ⊢
                  cases hU : (List.range nT).foldlM (init := acc) (fun a1 u =>
                      (Option.map Int.toNat (tauAllIdx.getOpt (tauBnd.getD u default))).bind fun tiL =>
                      (List.range nT).foldlM (init := a1) fun a2 v =>
                        (Option.map Int.toNat (tauAllIdx.getOpt (tauBnd.getD v default))).bind fun tiR =>
                        (hMap.getOpt (Online.mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR)).bind fun hv =>
                        some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) with
                  | none => rw [hU] at h; cases h
                  | some acc1 =>
                    rw [hU] at h
                    have hU' : (List.range nT).foldlM (init := acc) (fun a1 u =>
                        (getTauAllI_KB ((tauBnd.map toKBVKey).getD u default)).bind fun tiL =>
                        (List.range nT).foldlM (init := a1) fun a2 v =>
                          (getTauAllI_KB ((tauBnd.map toKBVKey).getD v default)).bind fun tiR =>
                          (getFaceVal_KB (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) (toKBDPState s) ((tauBnd.map toKBVKey).getD u default) ((tauBnd.map toKBVKey).getD v default) tagL tagR)).bind fun hv =>
                          some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) = some acc1 := by
                      have hgoU : ∀ (ul : List Nat) (au au1 : Array (Nat × Nat × Int)),
                          ul.foldlM (init := au) (fun a1 u =>
                            (Option.map Int.toNat (tauAllIdx.getOpt (tauBnd.getD u default))).bind fun tiL =>
                            (List.range nT).foldlM (init := a1) fun a2 v =>
                              (Option.map Int.toNat (tauAllIdx.getOpt (tauBnd.getD v default))).bind fun tiR =>
                              (hMap.getOpt (Online.mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR)).bind fun hv =>
                              some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) = some au1 →
                          ul.foldlM (init := au) (fun a1 u =>
                            (getTauAllI_KB ((tauBnd.map toKBVKey).getD u default)).bind fun tiL =>
                            (List.range nT).foldlM (init := a1) fun a2 v =>
                              (getTauAllI_KB ((tauBnd.map toKBVKey).getD v default)).bind fun tiR =>
                              (getFaceVal_KB (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) (toKBDPState s) ((tauBnd.map toKBVKey).getD u default) ((tauBnd.map toKBVKey).getD v default) tagL tagR)).bind fun hv =>
                              some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) = some au1 := by
                        intro ul; induction ul with
                        | nil => intro au au1 h; exact h
                        | cons u urest ihu =>
                          intro au au1 h
                          simp only [List.foldlM_cons, Option.bind_eq_bind] at h ⊢
                          cases htL : (tauAllIdx.getOpt (tauBnd.getD u default)).map Int.toNat with
                          | none => rw [htL] at h; cases h
                          | some tiL =>
                            rw [htL] at h
                            dsimp only [Option.bind_some] at h
                            rw [array_getD_map_def toKBVKey rfl, (hGetTauKB _ _ htL).1]
                            dsimp only [Option.bind_some]
                            cases hV : (List.range nT).foldlM (init := au) (fun a2 v =>
                                (Option.map Int.toNat (tauAllIdx.getOpt (tauBnd.getD v default))).bind fun tiR =>
                                (hMap.getOpt (Online.mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR)).bind fun hv =>
                                some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) with
                            | none => rw [hV] at h; cases h
                            | some auM =>
                              rw [hV] at h
                              have hgoV : ∀ (vl : List Nat) (av av1 : Array (Nat × Nat × Int)),
                                  vl.foldlM (init := av) (fun a2 v =>
                                    (Option.map Int.toNat (tauAllIdx.getOpt (tauBnd.getD v default))).bind fun tiR =>
                                    (hMap.getOpt (Online.mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR)).bind fun hv =>
                                    some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) = some av1 →
                                  vl.foldlM (init := av) (fun a2 v =>
                                    (getTauAllI_KB ((tauBnd.map toKBVKey).getD v default)).bind fun tiR =>
                                    (getFaceVal_KB (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) (toKBDPState s) (toKBVKey (tauBnd.getD u default)) ((tauBnd.map toKBVKey).getD v default) tagL tagR)).bind fun hv =>
                                    some (a2.push (u, v, hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0))) = some av1 := by
                                intro vl; induction vl with
                                | nil => intro av av1 h; exact h
                                | cons v vrest ihv =>
                                  intro av av1 h
                                  simp only [List.foldlM_cons, Option.bind_eq_bind] at h ⊢
                                  cases htR : (tauAllIdx.getOpt (tauBnd.getD v default)).map Int.toNat with
                                  | none => rw [htR] at h; cases h
                                  | some tiR =>
                                    rw [htR] at h
                                    cases hfc : hMap.getOpt (Online.mkSDDFace p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) with
                                    | none => rw [hfc] at h; cases h
                                    | some hv =>
                                      rw [hfc] at h
                                      rw [array_getD_map_def toKBVKey rfl, (hGetTauKB _ _ htR).1,
                                          mkSDDFace_eq, hGetFaceKB _ hv (mkSDDFace_ne_pad p s (tauBnd.getD u default) (tauBnd.getD v default) tagL tagR) hfc]
                                      simp only [Option.bind_some]
                                      exact ihv _ av1 h
                              rw [hgoV (List.range nT) au auM hV]; exact ihu auM au1 h
                      exact hgoU (List.range nT) acc acc1 hU
                    rw [hU']; exact ihs acc1 h
              rw [← Array.foldlM_toList] at hstE
              exact hgoS _ #[] hstE
            obtain ⟨hfeE, hmeE, hleE⟩ := hEdgesEq bi hbi #[]
            have hArrDef : (default : Array (Nat × Nat × Int)) = #[] := rfl
            have hfeKB := hEdgeConv Online.tSD_L Online.tSD_M fe1[bi]! (by simpa only [Online.getF, Array.getD_eq_getD_getElem?, Array.getElem!_eq_getD, hArrDef] using hfeE)
            have hmeKB := hEdgeConv Online.tSD_M Online.tSD_M me1[bi]! (by simpa only [Online.getF, Array.getD_eq_getD_getElem?, Array.getElem!_eq_getD, hArrDef] using hmeE)
            have hleKB := hEdgeConv Online.tSD_M Online.tSD_R le1[bi]! (by simpa only [Online.getF, Array.getD_eq_getD_getElem?, Array.getElem!_eq_getD, hArrDef] using hleE)
            have hblkKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock (toKBAutoParams p) cKB (toKBPotSlice pot)
                (tauBnd.map toKBVKey) getTauAllI_KB getFaceVal_KB
                (psiSigs.map toKBDPState) (svKeys.map toKBVKey) bi = some (toFDPsiBlock blk) := by
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock
              dsimp only
              rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L = Online.tSD_L from rfl,
                  show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M = Online.tSD_M from rfl,
                  show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R = Online.tSD_R from rfl,
                  hfeKB, hmeKB, hleKB]
              dsimp only [Option.bind_eq_bind, Option.bind_some]
              rw [show cKB.nT = nT from by rw [hcKB_eq]; exact hc_nT,
                  show cKB.halfNeg = halfNeg from by rw [hcKB_eq]; exact hc_hn,
                  hgScale,
                  reconstructK4PsiBlock_eq]
              rw [← hmStride]
              simp only [toKBPotSlice, hrec, Option.map_some, Option.bind_some,
                checkK4PsiBlockFast_parity, hchk, ↓reduceIte]
            refine ⟨by simp [hpbsz], fun j hj => ?_⟩
            by_cases hjb : j = bi
            · subst hjb
              have : (pb.push blk)[j]! = blk := by
                rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left (by simp [hpbsz])]
                change (pb.push blk)[j]'(by simp [hpbsz]) = blk
                subst hpbsz
                exact Array.getElem_push_eq
              rw [this]; exact ⟨hblkKB, hfields⟩
            · have hjlt : j < bi := by omega
              have : (pb.push blk)[j]! = pb[j]! := by
                rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left (by simp [hpbsz]; omega),
                  Array.getElem!_eq_getD, Array.getD, dite_eq_left (by omega : j < pb.size)]
                exact Array.getElem_push_lt (by omega : j < pb.size)
              rw [this]; exact hpball j hjlt
          · simp [hchk, throw, throwThe, MonadExceptOf.throw])
    have hmapM : (List.range svKeys.size).toArray.mapM
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock (toKBAutoParams p) cKB (toKBPotSlice pot)
          (tauBnd.map toKBVKey) getTauAllI_KB getFaceVal_KB (psiSigs.map toKBDPState) (svKeys.map toKBVKey)) =
        some (psiBlks.map toFDPsiBlock) := by
      rw [Array.mapM_eq_mapM_toList, List.toList_toArray]
      have hgo : ∀ (k : Nat) (hk : k ≤ svKeys.size),
          ((List.range svKeys.size).drop k).mapM
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock (toKBAutoParams p) cKB (toKBPotSlice pot)
              (tauBnd.map toKBVKey) getTauAllI_KB getFaceVal_KB (psiSigs.map toKBDPState) (svKeys.map toKBVKey)) =
          some ((psiBlks.map toFDPsiBlock).toList.drop k) := by
        intro k; induction hrem : svKeys.size - k generalizing k with
        | zero =>
          intro hk; have : k = svKeys.size := by omega
          subst this; rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp [hPsiInv.1])]; rfl
        | succ r ih =>
          intro hk; have hlt : k < svKeys.size := by omega
          rw [List.drop_eq_getElem_cons (l := List.range svKeys.size) (by simp [hlt]),
            List.drop_eq_getElem_cons (l := (psiBlks.map toFDPsiBlock).toList) (by simp [hPsiInv.1, hlt]),
            List.getElem_range, List.mapM_cons]
          have hpt := (hPsiInv.2 k hlt).1
          have hget : (psiBlks.map toFDPsiBlock).toList[k]'(by simp [hPsiInv.1, hlt]) = toFDPsiBlock psiBlks[k]! := by
            simp [hPsiInv.1, hlt]
          rw [hpt, hget, ih (k + 1) (by omega) (by omega)]; rfl
      have hgo0 := hgo 0 (Nat.zero_le _)
      simp only [List.drop_zero] at hgo0
      rw [hgo0]; rfl
    exact ⟨hmapM, hPsiInv.1, fun bi hbi => (hPsiInv.2 bi hbi).2⟩
  · have hsv0 : svKeys.size = 0 := by omega
    simp only [hsvPos, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPsiPhase
    refine ⟨?_, ?_, fun _ h => by omega⟩
    · rw [hsv0, ← hPsiPhase.2, Array.mapM_eq_mapM_toList]; simp [Array.emptyWithCapacity]
    · rw [hsv0, ← hPsiPhase.2]; rfl


private theorem checkK4OnlineSliceBool_of_diag
    (_hK2 : VoronoiK2FastSound)
    {nkCache : Online.K2VerifiedCache} {kbCache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache}
    (htamp : nkCache.tamperDelta = 0)
    (hFMap : ∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k)
    (hPMap : ∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k)
    (hBMap : ∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k)
    {bun : Online.K4RawBundle} {sl : Online.K4RawSlice} {pot : VoronoiK4.K4PotSlice}
    (hGuards : checkSliceNativeGuards bun sl = true)
    (hExcl : bun.kind ≠ 102 → sl.exclCore = #[])
    (hPid : sl.pid < bun.donors.size)
    {stOut : Online.OnlineStats}
    (hdiag : Online.checkK4OnlineSliceDiag nkCache bun sl pot none = .ok stOut) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool kbCache (toKBRawBundle bun) (toKBRawSlice sl) (toKBPotSlice pot) none = true := by
  obtain ⟨hu30, ha1Sep, hnPExpRaw, hskCheck⟩ := checkSliceNativeGuards_unpack' hGuards
  have hdiagOrig := hdiag
  unfold Online.checkK4OnlineSliceDiag at hdiag
  generalize hSc : Online.scaleFla = scFn at hdiag ⊢
  have hbrNu : (sl.brGuard != 0 || sl.nu != 0) = false := by
    cases hbr : (sl.brGuard != 0 || sl.nu != 0) with
    | false => rfl
    | true =>
      rw [hbr] at hdiag; simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdiag
  rw [hbrNu] at hdiag
  have hbrF : (sl.brGuard != 0) = false ∧ (sl.nu != 0) = false := by
    simp only [Bool.or_eq_false_iff] at hbrNu; exact hbrNu
  rw [show (if false = true then _ else _) = _ from ite_eq_right Bool.false_ne_true] at hdiag
  have hdsGet : bun.donors[sl.pid]! = bun.donors[sl.pid]'hPid := by
    simp [hPid]
  rw [hdsGet] at hdiag
  obtain ⟨nkDm, hdm, hdiag⟩ := except_bind_ok' hdiag
  obtain ⟨kbDm, hkbDm, hdmL, hdmCp, hdmPt, hdmP, hdmLx, hdmLe, hdmP1, hdmP2⟩ := buildDonorMaps_of_diag hdm
  let p := Online.sliceAutoParams bun sl
  let nFic := if (sl.useIc == 1) = true then sl.fHi - sl.fLo + 1 else 0
  let halfNeg : Int := -(10 ^ 27) / 2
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
  let tauAll : Array Online.VKey := if isD1Prune then activeTaus else tauBnd ++ tauInt
  let keptQBs : Array (Online.DPState × Online.VKey × Nat) :=
    sigs.foldl (init := #[]) fun a1 s =>
      if isD1Prune && s.xb != 0 then a1
      else tauBnd.foldl (init := a1) fun a2 t =>
        if !activeTau t then a2
        else gbs.foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
  let nQ := keptQBs.size * nP
  let nPB := if sl.useN3 == 1 then 2 else 1
  let nT := if isD1Prune then (tauBnd.filter activeTau).size else tauBnd.size
  let bFull : Nat := (none : Option Nat).getD (sl.B + if bun.kind == 103 then 1 else 0)
  let c : Online.SliceCtx := {
    kind := bun.kind, nTarget := bun.nTarget, den := bun.den, L := nkDm.L,
    B := sl.B, BFull := bFull, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
    sMin := sl.sMin, exactS := sl.exactS == 1, allowS1 := sl.allowS1 == 1, maxC2 := sl.maxC2 == 1,
    fLo := sl.fLo, fHi := sl.fHi, useN3 := sl.useN3 == 1, useIc := sl.useIc == 1,
    kOff := sl.kOff, no00 := sl.no00 == 1, mTau := sl.mTauMode > 0, gThr := sl.gThrPrice,
    mOrig := if bun.kind == 103 then 3 else 0,
    A := scFn sl.A bun.denF, Bp := scFn sl.Bp bun.denF,
    Cs := scFn sl.Cs bun.denF, Fd := scFn sl.Fd bun.denF,
    Dd := scFn sl.Dd bun.denF,
    dCore := (sl.dCoreArr.extract 0 nFic).map (fun v => scFn v bun.denF),
    M := scFn sl.M bun.denF,
    mAlpha := sl.mAlphaArr.map (fun v => scFn v bun.denF),
    Leaf := scFn sl.Leaf bun.denF, Me2 := scFn sl.Me2 bun.denF,
    M2 := scFn sl.M2 bun.denF, lamEar := scFn sl.lamEar bun.denF,
    lamG := scFn sl.lamG bun.denF, mu2Lo := scFn sl.mu2Lo bun.denF,
    mu2Hi := scFn sl.mu2Hi bun.denF, mu3Lo := scFn sl.mu3Lo bun.denF,
    mu3Hi := scFn sl.mu3Hi bun.denF,
    X := sl.X.map (fun v => scFn v bun.denF),
    Y := sl.Y.map (fun v => scFn v bun.denF),
    Z := sl.Z.map (fun v => scFn v bun.denF),
    halfNeg, negInf, nPB, nQ, nT, nP, pairs }
  let fs := Online.collectUsedSets p
  let fSet := fs.1
  let bSet := fs.2
  have hcol : Online.collectUsedSets p = (fSet, bSet) := rfl
  let fKeys := fSet.toSorted Online.cmpFKey
  let bKeys := bSet.toSorted Online.cmpBSpec
  -- Rewrite `hdiagOrig` via `checkK4OnlineSliceDiag_eq_nkRest`
  have hdiagR := (checkK4OnlineSliceDiag_eq_nkRest nkCache bun sl pot nkDm hbrNu (by rwa [hdsGet])).symm.trans hdiagOrig
  dsimp only [Bind.bind, Except.bind] at hdiagR
  rw [show nkCoreHalfNeg = halfNeg from nkCoreHalfNeg_eq, nkCoreTwoPow65_eq] at hdiagR
  have hcEqR : @Eq Online.SliceCtx
    { kind := bun.kind, nTarget := bun.nTarget, den := bun.den, L := nkDm.L,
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
      halfNeg, negInf, nPB, nQ, nT, nP, pairs } c := by
    simp only [c, hSc]
  have hhdr : (!Online.checkHeaderGuards c) = false := by
    by_cases hh : (!Online.checkHeaderGuards c) = true
    · exfalso
      rw [show (if (!Online.checkHeaderGuards _) = true then Except.error "hdr_guard" else _) =
          Except.error "hdr_guard" from by rw [hcEqR, hh]; rfl] at hdiagR
      cases hdiagR
    · exact Bool.eq_false_iff.mpr hh
  change (if (!Online.checkHeaderGuards _) = true then Except.error "hdr_guard" else _) = .ok stOut at hdiagR
  rw [show (!Online.checkHeaderGuards _) = (!Online.checkHeaderGuards c) from
      congrArg (fun x => !Online.checkHeaderGuards x) hcEqR,
      hhdr, ite_eq_right Bool.false_ne_true] at hdiagR
  have hhdrOk : Online.checkHeaderGuards c = true := (Bool.not_eq_false' _).mp hhdr
  obtain ⟨knd, hknd⟩ := decodeK4KindNat_of_header hhdrOk
  have hdenPos : 0 < bun.den := header_den_pos hhdrOk
  have ha1MTau : c.a = 1 → c.mTau = false := header_a1_mtau hhdrOk
  have hdim : (pot.nPB != nPB || pot.nQ != nQ || pot.nT != nT) = false := by
    by_cases hd : (pot.nPB != nPB || pot.nQ != nQ || pot.nT != nT) = true
    · exfalso
      have := hdiagR
      change (if (pot.nPB != nPB || pot.nQ != nQ || pot.nT != nT) = true then Except.error _ else _) = Except.ok stOut at this
      rw [hd] at this; cases this
    · exact Bool.eq_false_iff.mpr hd
  change (if (pot.nPB != nPB || pot.nQ != nQ || pot.nT != nT) = true then Except.error _ else _) = Except.ok stOut at hdiagR
  rw [hdim, ite_eq_right Bool.false_ne_true] at hdiagR
  have hdimEq : pot.nPB = nPB ∧ pot.nQ = nQ ∧ pot.nT = nT := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hdim; exact ⟨hdim.1.1, hdim.1.2, hdim.2⟩
  obtain ⟨fShifted, hfSh, hdiagR⟩ := except_bind_ok' hdiagR
  obtain ⟨bShifted, hbSh, hdiagR⟩ := except_bind_ok' hdiagR
  have hMapsP : ∃ hMap cMap tauAllIdx,
      Online.buildSortedMap fKeys fShifted = some hMap ∧
      Online.buildSortedMap bKeys bShifted = some cMap ∧
      Online.buildSortedMap tauAll ((List.range tauAll.size).toArray.map Int.ofNat) = some tauAllIdx ∧
      (if !(keptQBs.size < 2 ^ 65) = true then Except.error "qbMap_cap"
       else
         let qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat) :=
           (List.range keptQBs.size).foldl (init := Online.FastMap.empty keptQBs.size) fun m i =>
             m.insertRaw keptQBs[i]! (Int.ofNat i)
         NKRest.run nkDm p halfNeg negInf pairs nP tauBnd sigs gbs isD1Prune loK hiK activeTau tauAll nQ nPB nT
           c hMap cMap tauAllIdx qbMap pot) = .ok stOut := by
    cases hhMap : Online.buildSortedMap fKeys fShifted with
    | none => rw [hhMap] at hdiagR; cases hdiagR
    | some hMap =>
      rw [hhMap] at hdiagR
      cases hcMap : Online.buildSortedMap bKeys bShifted with
      | none => rw [hcMap] at hdiagR; cases hdiagR
      | some cMap =>
        rw [hcMap] at hdiagR
        cases htauIdx : Online.buildSortedMap tauAll ((List.range tauAll.size).toArray.map Int.ofNat) with
        | none => rw [htauIdx] at hdiagR; cases hdiagR
        | some tauAllIdx =>
          rw [htauIdx] at hdiagR
          rw [hcEqR] at hdiagR
          exact ⟨hMap, cMap, tauAllIdx, rfl, rfl, rfl, hdiagR⟩
  obtain ⟨hMap, cMap, tauAllIdx, hhMap, hcMap, htauIdx, hdiagR⟩ := hMapsP
  have hqbLt : keptQBs.size < 2 ^ 65 := by
    by_contra h
    simp only [h] at hdiagR
    cases hdiagR
  simp only [hqbLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiagR
  let qbMap : Online.FastMap (Online.DPState × Online.VKey × Nat) :=
    (List.range keptQBs.size).foldl (init := Online.FastMap.empty keptQBs.size) fun m i =>
      m.insertRaw keptQBs[i]! (Int.ofNat i)
  have hkeptEq :
      ((sigs.map toKBDPState).foldl (init := #[]) fun a1 s =>
        if isD1Prune && s.xb != 0 then a1
        else (tauBnd.map toKBVKey).foldl (init := a1) fun a2 t =>
          if !(if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) then a2
          else gbs.foldl (init := a2) fun a3 gb => a3.push (s, t, gb)) =
      keptQBs.map toKBQBKey := by
    have h0 : (#[] : Array (DPState × VKey × Nat)) = (#[] : Array (Online.DPState × Online.VKey × Nat)).map toKBQBKey := by simp
    rw [h0, array_foldl_map]
    dsimp only [keptQBs]
    rw [← Array.foldl_toList (xs := sigs), ← Array.foldl_toList (xs := sigs)]
    refine list_foldl_rel (fun (a : Array (DPState × VKey × Nat)) (b : Array (Online.DPState × Online.VKey × Nat)) => a = b.map toKBQBKey)
      _ _ (fun a b s hab => ?_) sigs.toList _ _ rfl
    subst hab; dsimp only [toKBDPState]
    by_cases hs : (isD1Prune && s.xb != 0) = true
    · simp only [hs, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel (fun (a : Array (DPState × VKey × Nat)) (b : Array (Online.DPState × Online.VKey × Nat)) => a = b.map toKBQBKey)
        _ _ (fun a b t hab => ?_) tauBnd.toList _ _ rfl
      subst hab
      have hact : (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == toKBVKey t)) = activeTau t := by
        rw [Bool.eq_iff_iff]; simp [activeTau, toKBVKey_inj.eq_iff]
      rw [hact]
      by_cases ht : (!activeTau t) = true
      · simp only [ht, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte]
        rw [← Array.foldl_toList, ← Array.foldl_toList]
        exact list_foldl_rel (fun (a : Array (DPState × VKey × Nat)) (b : Array (Online.DPState × Online.VKey × Nat)) => a = b.map toKBQBKey)
          _ _ (fun a b gb hab => by
            subst hab; rw [Array.map_push]; rfl) gbs.toList _ _ rfl
  have hcolRel := collectUsedSets_rel p
  have hfKeysKB : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets (toKBAutoParams p)).1.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey = fKeys.map toKBFKey := by
    rw [hcol] at hcolRel; exact (fastSetRel_toSorted cmpFKey_eq hcolRel.1).symm
  have hbKeysKB : (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets (toKBAutoParams p)).2.toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBSpec = bKeys.map toKBBSpec := by
    rw [hcol] at hcolRel; exact (fastSetRel_toSorted cmpBSpec_eq hcolRel.2).symm
  obtain ⟨hfShSz, hfaceSz, hpadSz, hfaceGet, hpadGet, faceIdxMap, padIdxMap,
    hfmEq, hpmEq, hFaceLookup, hPadLookup⟩ := partition_fMap_parity hhMap
  have hbIdxNK : ∃ bmNK, Online.buildSortedMap bKeys ((List.range bKeys.size).toArray.map Int.ofNat) = some bmNK := by
    have hcap := (nk_buildSortedMap_spec hcMap).2.1
    exact ⟨(List.range bKeys.size).foldl (init := Online.FastMap.empty bKeys.size) fun acc i =>
        acc.insertRaw (bKeys.getD i default) (((List.range bKeys.size).toArray.map Int.ofNat).getD i 0),
      by
        unfold Online.buildSortedMap
        rw [show ((List.range bKeys.size).toArray.map Int.ofNat).size = bKeys.size by simp, bne_self_eq_false]
        split_ifs with h
        · exfalso; simp only [Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h hcap
        · rfl⟩
  obtain ⟨bmNK, hbmNK⟩ := hbIdxNK
  obtain ⟨hbndIdxMap, hbmEq, hBndEq⟩ := buildIndexMap_of_nk toKBBSpec_inj hbmNK
  obtain ⟨htauIdxKB, htmEq, hTauEq⟩ := buildIndexMap_of_nk toKBVKey_inj htauIdx
  obtain ⟨hqbNK, hqbIdxKB, hqmEq, hQBEq⟩ := buildIndexMap_of_qb hqbLt
  obtain ⟨_, hfShGet⟩ := array_mapM_except_ok_ex hfSh
  obtain ⟨hbShSz, hbShGet⟩ := array_mapM_except_ok_ex hbSh
  let fIs := (List.range fKeys.size).filter fun i => (fKeys.getD i default).tag != Online.tPAD
  let pIs := (List.range fKeys.size).filter fun i => (fKeys.getD i default).tag == Online.tPAD
  have hFaceMapM : ((fKeys.map toKBFKey).filter fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD).mapM
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified kbCache kbDm bun.den) =
      some (fIs.map fun i => fShifted.getD i 0).toArray :=
    faceMapM_of_nk htamp hFMap hPMap hdmP hdmLx hdmLe hfSh (fun t => t != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) hfaceSz
      (fun k hk => Eq.trans ((show Array.getD _ k default = _ by rw [Array.getD]; exact dite_eq_left hk).symm) (hfaceGet k hk))
  have hPadMapM : ((fKeys.map toKBFKey).filter fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD).mapM
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified kbCache kbDm bun.den) =
      some (pIs.map fun i => fShifted.getD i 0).toArray :=
    faceMapM_of_nk htamp hFMap hPMap hdmP hdmLx hdmLe hfSh (fun t => t == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) hpadSz
      (fun k hk => Eq.trans ((show Array.getD _ k default = _ by rw [Array.getD]; exact dite_eq_left hk).symm) (hpadGet k hk))
  have hBndMapM : (bKeys.map toKBBSpec).mapM
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified kbCache (toKBRawBundle bun) kbDm) = some bShifted :=
    bndMapM_of_nk htamp hBMap hdmL hdmCp hdmPt hdmP hdmLx hdmLe hdmP1 hdmP2 hbSh
  -- Now peel `NKRest.run` cleanly (ALL bindings opaque!)
  unfold NKRest.run at hdiagR
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdiagR
  obtain ⟨st1, hCore, hdiag⟩ := peel_core_branch (c := !c.useIc)
    (cb := (c.a == 0 || decide (c.fHi ≥ 1)) && !isD1Prune) (st0 := ({} : Online.OnlineStats)) hdiagR
  set psiSigs : Array Online.DPState := if isD1Prune then #[] else sigs.filter (fun s => s.xb == 2)
  set svKeys : Array Online.VKey :=
    (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s =>
      acc.add (if c.a == 1 then s.sv else s.svStd)).toSorted Online.cmpVKey
  obtain ⟨hSvSz, hdiag⟩ := if_err_ok hdiag
  have hSvEq : svKeys.size = pot.nBlk := by
    simpa [bne_eq_false_iff_eq] using hSvSz
  set gScale := VoronoiK4.gScaleOfBits pot.gBits
  set mStride := if nT > 1 then nT * (nT - 1) else 0
  cases hskToIdx : Online.buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) with
  | none =>
    rw [hskToIdx] at hdiag
    by_cases hsvPos : svKeys.size > 0 <;> simp [hsvPos] at hdiag
  | some skToIdx =>
    rw [hskToIdx] at hdiag; dsimp only at hdiag
    obtain ⟨⟨st2, psiBlks⟩, hPsiPhase, hdiag⟩ := peel_psi_no_opt
      (cond := svKeys.size > 0) (d := (st1, Array.emptyWithCapacity svKeys.size)) hdiag
    cases hpi02 : VoronoiK4.expandK4Pi02 pot with
    | none => rw [hpi02] at hdiag; cases hdiag
    | some pi02pair =>
      rcases pi02pair with ⟨pi0, pi2⟩
      rw [hpi02] at hdiag
      obtain ⟨⟨st2', pi1⟩, hA1Loop, hdiag⟩ := except_bind_ok' hdiag
      obtain ⟨st3, hA2Loop, hdiag⟩ := except_bind_ok' hdiag
      obtain ⟨st4, hA3Loop, hdiag⟩ := except_bind_ok' hdiag
      obtain ⟨st5, hA3EarLoop, hdiag⟩ := peel_if_except (cond := c.allowS1 = true) (d := st4) hdiag
      obtain ⟨hA3Ear2Loop, hBudgetF⟩ := peel_if_except_end (cond := c.maxC2 = true) (d := st5)
        (upd := fun (v : Online.OnlineStats × Array (Array Int × Array (Array Int))) =>
          { nEdges := v.1.nEdges, nPsiBlks := v.1.nPsiBlks, nPsiIneqs := v.1.nPsiIneqs,
            nFc6Caps := v.2.size, nFc6Taus := v.1.nFc6Taus, nCoreRows := v.1.nCoreRows }) hdiag
      have hBudgetOk : Online.checkBudget c = true := (Bool.not_eq_false' _).mp hBudgetF
      -- Construct `kbSkMap` and `kbPsiBlks`
      obtain ⟨kbSkMap, hkbSkMap, hSkEq⟩ := buildIndexMap_of_nk toKBVKey_inj hskToIdx
      have hTauBndKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd (toKBAutoParams p) = tauBnd.map toKBVKey := buildTauBnd_eq p
      have hTauIntKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauInt (toKBAutoParams p) = tauInt.map toKBVKey := buildTauInt_eq p
      have hSigsKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSigmas (toKBAutoParams p) = sigs.map toKBDPState := buildSigmas_eq p
      have hGbsKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildGbs (toKBAutoParams p) = gbs := buildGbs_eq p
      have hActTausKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf (toKBAutoParams p) = activeTaus.map toKBVKey := activeTausOf_eq p
      have hTauAllKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf (toKBAutoParams p) = tauAll.map toKBVKey := by
        rw [tauAllOf_eq p]
        dsimp only [tauAll, activeTaus, loK, hiK, isD1Prune, tauBnd, tauInt, p, Online.sliceAutoParams]
        by_cases hd : (sl.d == 1 && bun.kind != 103) = true
        · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply congrArg (Array.map toKBVKey)
          refine congrArg (fun (x : Online.FastSet Online.VKey) => x.toSorted Online.cmpVKey) ?_
          apply congrArg (List.foldl (fun acc dt => acc.add (Online.mkV1 Online.tD (min (sl.degDMin + dt) sl.degCap))) (Online.FastSet.empty 16))
          apply congrArg List.range
          by_cases hm : sl.degDMax > 0 <;> simp [hm]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hIsD1Eq : (sl.d == 1 && (toKBAutoParams p).pruneD1) = isD1Prune := rfl
      have hcKB_eq : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx (toKBRawBundle bun) (toKBRawSlice sl) kbDm none nQ nPB nT =
          toKBSliceCtx c (sl.icLe == 1) := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx toKBSliceCtx
        have hhn : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.k4HalfNeg = halfNeg := by
          unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.k4HalfNeg; norm_num [halfNeg]
        simp only [toKBRawBundle, toKBRawSlice, hdmL, scaleFla_eq, hSc, getPairs_eq,
          hhn, c, nFic, halfNeg, negInf, pairs, nP, bFull, Option.getD_none
          ]
        rfl
      let cKB := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx (toKBRawBundle bun) (toKBRawSlice sl) kbDm none nQ nPB nT
      have hExclF : (bun.kind != 102 && !sl.exclCore.isEmpty) = false := by
        by_cases h102 : bun.kind = 102
        · simp [h102]
        · simp [hExcl h102]
      have hPrep : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep (toKBRawBundle bun) (toKBRawSlice sl) (toKBPotSlice pot) none =
          some { bun := toKBRawBundle bun, sl := toKBRawSlice sl, pot := toKBPotSlice pot,
                 knd := knd, dm := kbDm, p := toKBAutoParams p, c := cKB,
                 isD1Prune := isD1Prune,
                 tauBnd := tauBnd.map toKBVKey, tauInt := tauInt.map toKBVKey,
                 activeTaus := activeTaus.map toKBVKey, tauAll := tauAll.map toKBVKey,
                 sigs := sigs.map toKBDPState, gbs := gbs, keptQBs := keptQBs.map toKBQBKey } := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSlicePrep
        have hbrU : (sl.brGuard != 0 || sl.nu != 0 || !checkU30Scale bun.uNum bun.uDen) = false := by
          simp [hbrF.1, hbrF.2, hu30]
        have hhdrKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards cKB = true := by
          dsimp only [cKB]; rw [hcKB_eq, checkHeaderGuards_eq]; exact hhdrOk
        have hbudKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget cKB = true := by
          dsimp only [cKB]; rw [hcKB_eq, checkBudget_eq]; exact hBudgetOk
        have hdimKB : ((toKBPotSlice pot).nPB != nPB || (toKBPotSlice pot).nQ != nQ || (toKBPotSlice pot).nT != nT) = false := by
          simp [toKBPotSlice, hdimEq.1, hdimEq.2.1, hdimEq.2.2]
        have hnT_eq : (if isD1Prune then ((tauBnd.map toKBVKey).filter (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey))).size
            else (tauBnd.map toKBVKey).size) = nT := by
          simp only [nT]
          split_ifs
          · rw [show (tauBnd.map toKBVKey).filter (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey)) =
                (tauBnd.filter activeTau).map toKBVKey from Array.toList_inj.mp (by
                  rw [Array.toList_filter, Array.toList_map, Array.toList_map, Array.toList_filter]
                  exact list_filter_map_eq toKBVKey activeTau
                    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey))
                    (fun t => by
                      rw [isActiveTau_eq]
                      dsimp only [activeTau, isD1Prune, p, Online.sliceAutoParams]
                      rfl) _),
              Array.size_map]
          · exact Array.size_map ..
        have hbrU' : ((toKBRawSlice sl).brGuard != 0 || (toKBRawSlice sl).nu != 0 || !checkU30Scale (toKBRawBundle bun).uNum (toKBRawBundle bun).uDen) = false := hbrU
        have hExclF' : ((toKBRawBundle bun).kind != 102 && !(toKBRawSlice sl).exclCore.isEmpty) = false := hExclF
        have hknd' : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat (toKBRawBundle bun).kind = some knd := hknd
        have hdon' : (toKBRawBundle bun).donors[(toKBRawSlice sl).pid]? = some (toKBDonorSpec bun.donors[sl.pid]) := by
          change (bun.donors.map toKBDonorSpec)[sl.pid]? = some (toKBDonorSpec bun.donors[sl.pid])
          simp [hPid]
        have hsd' : (toKBRawSlice sl).d = sl.d := rfl
        have hsb' : (toKBRawBundle bun).kind = bun.kind := rfl
        rw [hbrU', ite_eq_right Bool.false_ne_true, hExclF', ite_eq_right Bool.false_ne_true,
          hknd', hdon']
        dsimp only
        rw [hkbDm]; dsimp only
        rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams (toKBRawBundle bun) (toKBRawSlice sl) = toKBAutoParams p from rfl,
          show (toKBRawSlice sl).e1 = sl.e1 from rfl, show (toKBRawSlice sl).e2 = sl.e2 from rfl,
          show (toKBRawSlice sl).a = sl.a from rfl, getPairs_eq,
          hTauBndKB, hTauIntKB, hSigsKB, hGbsKB, hActTausKB, hTauAllKB,
          hsd', hIsD1Eq, Array.size_map]
        have hkept' : ((sigs.map toKBDPState).foldl (init := #[]) fun a1 s =>
            if isD1Prune && s.xb != 0 then a1
            else (tauBnd.map toKBVKey).foldl (init := a1) fun a2 t =>
              if !DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey) t then a2
              else gbs.foldl (init := a2) fun a3 gb => a3.push (s, t, gb)) = keptQBs.map toKBQBKey := by
          have hisAct : ∀ t, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey) t =
              if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t) := by
            intro t; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau; rfl
          simp only [hisAct]; exact hkeptEq
        have hkeptStop : (Array.foldl
            (fun a1 s =>
              if (isD1Prune && s.xb != 0) = true then a1
              else Array.foldl
                (fun a2 t =>
                  if (!DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey) t) = true then a2
                  else Array.foldl (fun a3 gb => a3.push (s, t, gb)) a2 gbs)
                a1 (tauBnd.map toKBVKey) 0 tauBnd.size)
            #[] (sigs.map toKBDPState)) = keptQBs.map toKBQBKey := by
          simpa only [Array.size_map] using hkept'
        have hnTStop : (if isD1Prune = true then
            (Array.filter (fun t => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey) t)
              (tauBnd.map toKBVKey) 0 tauBnd.size).size
          else tauBnd.size) = nT := by
          simpa only [Array.size_map] using hnT_eq
        rw [hkeptStop, Array.size_map, hnTStop]
        rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSliceCtx (toKBRawBundle bun) (toKBRawSlice sl) kbDm none
              (keptQBs.size * (Online.getPairs sl.e1 sl.e2 sl.a).size)
              (if ((toKBRawSlice sl).useN3 == 1) = true then 2 else 1) nT = cKB from rfl]
        simp only [hhdrKB, hbudKB, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        simp only [toKBPotSlice, show (if ((toKBRawSlice sl).useN3 == 1) = true then 2 else 1) = nPB from rfl,
          show keptQBs.size * (Online.getPairs sl.e1 sl.e2 sl.a).size = nQ from rfl,
          hdimEq.1, hdimEq.2.1, hdimEq.2.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hPi02KB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 (toKBPotSlice pot) = some (pi0, pi2) := by
        rw [expandK4Pi02_eq, hpi02]
      let faceKeysKB := (fKeys.map toKBFKey).filter fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD
      let padKeysKB := (fKeys.map toKBFKey).filter fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD
      let faceBoundsKB := (fIs.map fun i => fShifted.getD i 0).toArray
      let padBoundsKB := (pIs.map fun i => fShifted.getD i 0).toArray
      let certPTauKB := Array.ofFn fun i : Fin (tauAll.map toKBVKey).size =>
        (kbDm.pMap.getOpt ((tauAll.map toKBVKey).getD i.val default)).getD 0
      let certXKB := Array.ofFn fun i : Fin (tauAll.map toKBVKey).size => cKB.X.getD i.val 0
      let certYKB := Array.ofFn fun i : Fin (tauAll.map toKBVKey).size => cKB.Y.getD i.val 0
      let certZKB := Array.ofFn fun i : Fin (tauAll.map toKBVKey).size => cKB.Z.getD i.val 0
      have hTables : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables kbCache
          { bun := toKBRawBundle bun, sl := toKBRawSlice sl, pot := toKBPotSlice pot,
            knd := knd, dm := kbDm, p := toKBAutoParams p, c := cKB,
            isD1Prune := isD1Prune,
            tauBnd := tauBnd.map toKBVKey, tauInt := tauInt.map toKBVKey,
            activeTaus := activeTaus.map toKBVKey, tauAll := tauAll.map toKBVKey,
            sigs := sigs.map toKBDPState, gbs := gbs, keptQBs := keptQBs.map toKBQBKey } =
          some { faceKeys := faceKeysKB, padKeys := padKeysKB, bndKeys := bKeys.map toKBBSpec,
                 faceBounds := faceBoundsKB, padBounds := padBoundsKB, bndBounds := bShifted,
                 faceIdxMap := faceIdxMap, padIdxMap := padIdxMap, bndIdxMap := hbndIdxMap,
                 tauAllIdx := htauIdxKB, qbIdxMap := hqbIdxKB,
                 certPTau := certPTauKB, certX := certXKB, certY := certYKB, certZ := certZKB,
                 pi0 := pi0, pi2 := pi2 } := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceTables
        dsimp only
        rw [hfKeysKB, hbKeysKB, show (toKBRawBundle bun).den = bun.den from rfl,
          hFaceMapM, hPadMapM, hBndMapM, hfmEq, hpmEq, hbmEq, htmEq, hqmEq, hPi02KB]
      -- Prepare `psiSigs`, `svKeys`, `psiBlks` correspondence
      have hPsiSigsKB : (if isD1Prune then (#[] : Array DPState)
          else (sigs.map toKBDPState).filter fun s => s.xb == 2) = psiSigs.map toKBDPState := by
        dsimp only [psiSigs]
        split_ifs
        · simp
        · rw [← Array.toList_inj]; simp only [Array.toList_filter, Array.toList_map]
          exact list_filter_map_eq toKBDPState (fun s => s.xb == 2) (fun s => s.xb == 2) (fun _ => rfl) _
      have hSvKeysKB : (((psiSigs.map toKBDPState).foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s =>
          acc.add (if cKB.a == 1 then s.sv else s.svStd)).toSorted DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey) = svKeys.map toKBVKey := by
        have hrel0 : FastSetRel toKBVKey (Online.FastSet.empty 16) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) :=
          fastSetRel_empty toKBVKey 16
        have hrel : FastSetRel toKBVKey
            (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s => acc.add (if c.a == 1 then s.sv else s.svStd))
            ((psiSigs.map toKBDPState).foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) fun acc s => acc.add (if cKB.a == 1 then s.sv else s.svStd)) := by
          rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
          refine list_foldl_rel (FastSetRel toKBVKey) _ _ (fun _ _ s hs => ?_) psiSigs.toList _ _ hrel0
          have hsk : (if cKB.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd) =
              toKBVKey (if c.a == 1 then s.sv else s.svStd) := by
            have hca : cKB.a = c.a := by dsimp only [cKB]; rw [hcKB_eq]; rfl
            rw [hca]; simp only [dpState_sv_eq, dpState_svStd_eq]; split_ifs <;> rfl
          rw [hsk]; exact fastSetRel_add toKBVKey_inj hs _
        exact (fastSetRel_toSorted cmpVKey_eq hrel).symm
      -- Establish `getTauAllI`, `getFaceVal`, `faceSlotOpt`, `padSlotOpt`, `bndSlotOpt`, `getQB`
      let getTauAllI_KB (t : VKey) : Option Nat := do
        let v ← htauIdxKB.getOpt t
        if 0 ≤ v && v.toNat < (tauAll.map toKBVKey).size then some v.toNat else none
      let getFaceVal_KB (f : FKey) : Option Int := do
        let v ← faceIdxMap.getOpt f
        if 0 ≤ v && v.toNat < faceBoundsKB.size then some (faceBoundsKB.getD v.toNat 0) else none
      have hTauSpec : ∀ t, tauAllIdx.getOpt t = assocLookupPrefix tauAll ((List.range tauAll.size).toArray.map Int.ofNat) tauAll.size t :=
        (nk_buildSortedMap_spec htauIdx).2.2
      have hAssocRangeLt : ∀ {α : Type} [BEq α] [LawfulBEq α] [Inhabited α] (ks : Array α) (n : Nat) (k : α) (v : Int),
          n ≤ ks.size → assocLookupPrefix ks ((List.range ks.size).toArray.map Int.ofNat) n k = some v →
          0 ≤ v ∧ v.toNat < ks.size := by
        intro α _ _ _ ks n k v hn h
        induction n with
        | zero => cases h
        | succ r ih =>
          rw [assocLookupPrefix_succ] at h
          split_ifs at h
          · simp only [Option.some.injEq] at h; subst h
            have hrLt : r < ks.size := by omega
            rw [array_getD_range_map hrLt]
            exact ⟨Int.natCast_nonneg r, by simpa using hrLt⟩
          · exact ih (by omega) h
      have hGetTauKB : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
          getTauAllI_KB (toKBVKey t) = some ti ∧ ti < tauAll.size := by
        intro t ti h
        cases hg : tauAllIdx.getOpt t with
        | none => rw [hg] at h; cases h
        | some v =>
          rw [hg] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hbd := hAssocRangeLt tauAll tauAll.size t v (Nat.le_refl _) (by rwa [← hTauSpec])
          refine ⟨?_, hbd.2⟩
          dsimp only [getTauAllI_KB]; rw [hTauEq t, hg]
          simp [hbd.1, hbd.2]
      have hgetD_map_arr : ∀ (xs : List Nat) (idx : Nat), idx < xs.length →
          (xs.map fun i => fShifted.getD i 0).toArray.getD idx 0 = fShifted.getD (xs.getD idx 0) 0 := by
        intro xs idx hlt
        rw [Array.getD, dite_eq_left (by simp [hlt]), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
        change (xs.map fun i => fShifted.getD i 0)[idx]'(by simp [hlt]) = fShifted.getD xs[idx] 0
        exact List.getElem_map ..
      have hFaceSlotOf : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
          ∃ idx < faceBoundsKB.size,
            faceIdxMap.getOpt (toKBFKey fk) = some (Int.ofNat idx) ∧
            faceBoundsKB.getD idx 0 = v := by
        intro fk v hne hg
        obtain ⟨idx, hidx, hlook, hval⟩ := hFaceLookup fk v hne hg
        refine ⟨idx, by rw [show faceBoundsKB.size = fIs.length by simp [faceBoundsKB]]; exact hidx, hlook, ?_⟩
        rw [hgetD_map_arr fIs idx hidx]; exact hval
      have hPadSlotOf : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v →
          ∃ idx < padBoundsKB.size,
            padIdxMap.getOpt (toKBFKey fk) = some (Int.ofNat idx) ∧
            padBoundsKB.getD idx 0 = v := by
        intro fk v heq hg
        obtain ⟨idx, hidx, hlook, hval⟩ := hPadLookup fk v heq hg
        refine ⟨idx, by rw [show padBoundsKB.size = pIs.length by simp [padBoundsKB]]; exact hidx, hlook, ?_⟩
        rw [hgetD_map_arr pIs idx hidx]; exact hval
      have hGetFaceKB : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
          getFaceVal_KB (toKBFKey fk) = some v := by
        intro fk v hne hg
        obtain ⟨idx, hidx, hlook, hval⟩ := hFaceSlotOf fk v hne hg
        dsimp only [getFaceVal_KB]; rw [hlook]
        simp only [Option.bind_eq_bind, Option.bind_some,
          show (0 : Int) ≤ Int.ofNat idx from Int.natCast_nonneg idx,
          show (Int.ofNat idx).toNat = idx from rfl,
          decide_true, hidx, Bool.and_self, ↓reduceIte, hval]
      -- Prove `psiBlks` build succeeds in `initSliceEnv`
      have hPsiBuild := psiBuild_of_nk hcKB_eq rfl rfl rfl rfl
        (fun hPrF => by change (if isD1Prune then _ else tauBnd.size) = tauBnd.size; rw [show isD1Prune = false from hPrF]; rfl)
        hGetTauKB hGetFaceKB (fun hsv => hskCheck skToIdx hsv hskToIdx) hPsiPhase
      -- Assemble `env` and prove `initSliceEnv = some env`
      let env : SliceEnv := {
        bun := toKBRawBundle bun, sl := toKBRawSlice sl, pot := toKBPotSlice pot,
        knd := knd, dm := kbDm, p := toKBAutoParams p, c := cKB,
        isD1Prune := isD1Prune,
        tauBnd := tauBnd.map toKBVKey, tauInt := tauInt.map toKBVKey,
        activeTaus := activeTaus.map toKBVKey, tauAll := tauAll.map toKBVKey,
        sigs := sigs.map toKBDPState, gbs := gbs, keptQBs := keptQBs.map toKBQBKey,
        faceKeys := faceKeysKB, padKeys := padKeysKB, bndKeys := bKeys.map toKBBSpec,
        faceBounds := faceBoundsKB, padBounds := padBoundsKB, bndBounds := bShifted,
        faceIdxMap := faceIdxMap, padIdxMap := padIdxMap, bndIdxMap := hbndIdxMap,
        tauAllIdx := htauIdxKB, qbIdxMap := hqbIdxKB,
        certPTau := certPTauKB, certX := certXKB, certY := certYKB, certZ := certZKB,
        svKeys := svKeys.map toKBVKey, skMap := kbSkMap, psiBlks := psiBlks.map toFDPsiBlock,
        pi0 := pi0, pi2 := pi2 }
      have hInit : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceEnv kbCache (toKBRawBundle bun) (toKBRawSlice sl) (toKBPotSlice pot) none = some env := by
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.initSliceEnv
        rw [hPrep]; dsimp only
        rw [hTables]; dsimp only
        rw [hPsiSigsKB, hSvKeysKB, Array.size_map]
        have hPsiBuildPot : (List.range pot.nBlk).toArray.mapM
            (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildCheckedPsiBlock (toKBAutoParams p) cKB (toKBPotSlice pot)
              (tauBnd.map toKBVKey) getTauAllI_KB getFaceVal_KB (psiSigs.map toKBDPState) (svKeys.map toKBVKey)) =
            some (psiBlks.map toFDPsiBlock) := by
          rw [← hSvEq]; exact hPsiBuild.1
        rw [hSvEq, show (toKBPotSlice pot).nBlk = pot.nBlk from rfl, bne_self_eq_false,
          ite_eq_right Bool.false_ne_true, hkbSkMap, hPsiBuildPot]
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceBool
      rw [hInit]; dsimp only
      -- Helper lookup facts on `env`
      have hEnvNL : env.nL = nPB * nQ := by dsimp only [SliceEnv.nL, env, cKB]; rw [hcKB_eq]; rfl
      have hEnvFace : ∀ fk v, fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
          ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v) := by
        intro fk v hne hg
        obtain ⟨idx, hidx, hlook, hval⟩ := hFaceSlotOf fk v hne hg
        exact ⟨idx, slotOpt_of_getOpt faceIdxMap faceBoundsKB (toKBFKey fk) idx v hidx hlook hval⟩
      have hEnvPad : ∀ fk v, fk.tag = Online.tPAD → hMap.getOpt fk = some v →
          ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v) := by
        intro fk v heq hg
        obtain ⟨idx, hidx, hlook, hval⟩ := hPadSlotOf fk v heq hg
        exact ⟨idx, slotOpt_of_getOpt padIdxMap padBoundsKB (toKBFKey fk) idx v hidx hlook hval⟩
      have hEnvBnd : ∀ sp v, cMap.getOpt sp = some v →
          ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v) := by
        intro sp v hg
        have hspecC := (nk_buildSortedMap_spec hcMap).2.2 sp
        have hspecB := (nk_buildSortedMap_spec hbmNK).2.2 sp
        unfold assocLookup at hspecC hspecB
        obtain ⟨idx, hidx, hval, hlook⟩ := assocLookup_idx_of_some bKeys bShifted sp v (hspecC.symm.trans hg)
        have hlookKB : hbndIdxMap.getOpt (toKBBSpec sp) = some (Int.ofNat idx) := by
          rw [hBndEq sp, hspecB, hlook]
        have hidxB : idx < bShifted.size := by rw [hbShSz]; exact hidx
        exact ⟨idx, slotOpt_of_getOpt hbndIdxMap bShifted (toKBBSpec sp) idx v hidxB hlookKB hval⟩
      have hEnvBndNone : ∀ sp, cMap.getOpt sp = none → env.bndSlotOpt (toKBBSpec sp) = none := by
        intro sp hg
        have hbn := buildSortedMap_none_iff hcMap hg hbmNK
        unfold SliceEnv.bndSlotOpt
        rw [show env.bndIdxMap = hbndIdxMap from rfl, hBndEq sp, hbn]; rfl
      have hEnvTau : ∀ t ti, (tauAllIdx.getOpt t).map Int.toNat = some ti →
          env.getTauAllI (toKBVKey t) = some ti ∧ ti < tauAll.size := by
        intro t ti h; exact hGetTauKB t ti h
      have hEnvQB : ∀ s t gb qb, (qbMap.getOpt (s, t, gb)).map Int.toNat = some qb →
          env.getQB (toKBDPState s) (toKBVKey t) gb = some qb ∧ qb < keptQBs.size := by
        intro s t gb qb h
        cases hg : qbMap.getOpt (s, t, gb) with
        | none => rw [hg] at h; cases h
        | some v =>
          rw [hg] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hspecQB := (nk_buildSortedMap_spec hqbNK).2.2 (s, t, gb)
          unfold assocLookup at hspecQB
          have hbd := hAssocRangeLt keptQBs keptQBs.size (s, t, gb) v (Nat.le_refl _) (hspecQB.symm.trans hg)
          refine ⟨?_, hbd.2⟩
          unfold SliceEnv.getQB
          have hqEq := hQBEq (s, t, gb)
          have hqSz : env.keptQBs.size = keptQBs.size := Array.size_map ..
          rw [show env.qbIdxMap = hqbIdxKB from rfl, show (toKBDPState s, toKBVKey t, gb) = toKBQBKey (s, t, gb) from rfl, hqEq, hg, hqSz]
          simp only [Option.bind_eq_bind, Option.bind_some, decide_eq_true hbd.1, decide_eq_true hbd.2, Bool.and_self, ↓reduceIte]
      have hEnvQBLt : ∀ qb, qb < keptQBs.size → ∀ pi, pi < nP → qb * nP + pi < nQ := by
        intro qb hqb pi hpi
        calc qb * nP + pi < qb * nP + nP := Nat.add_lt_add_left hpi _
          _ = (qb + 1) * nP := by ring
          _ ≤ keptQBs.size * nP := Nat.mul_le_mul_right _ hqb
      have hEnvActTau : ∀ t, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau env.p env.activeTaus (toKBVKey t) = activeTau t := by
        intro t; exact isActiveTau_eq p activeTaus t
      have hEnvBase : ∀ fc6,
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
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv env fc6).fHi = c.fHi := fun _ => by
        dsimp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.baseCertOfEnv, env, cKB]; rw [hcKB_eq]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hEnvPTau : ∀ ti < tauAll.size, env.certPTau.getD ti 0 = (nkDm.pMap.getOpt (tauAll.getD ti default)).getD 0 := by
        intro ti hti; simp [env, certPTauKB, Array.getD, hti, hdmP]
      have hEnvX : ∀ ti < tauAll.size, env.certX.getD ti 0 = c.X.getD ti 0 := by
        intro ti hti
        have hcX : cKB.X = c.X := by dsimp only [cKB]; rw [hcKB_eq]; rfl
        have : (Array.ofFn fun i : Fin (tauAll.map toKBVKey).size => cKB.X.getD i.val 0).getD ti 0 = cKB.X.getD ti 0 := by
          rw [Array.getD, dite_eq_left (by simp [hti])]; exact Array.getElem_ofFn ..
        exact this.trans (congrArg (fun x : Array Int => x.getD ti 0) hcX)
      have hEnvY : ∀ ti < tauAll.size, env.certY.getD ti 0 = c.Y.getD ti 0 := by
        intro ti hti
        have hcY : cKB.Y = c.Y := by dsimp only [cKB]; rw [hcKB_eq]; rfl
        have : (Array.ofFn fun i : Fin (tauAll.map toKBVKey).size => cKB.Y.getD i.val 0).getD ti 0 = cKB.Y.getD ti 0 := by
          rw [Array.getD, dite_eq_left (by simp [hti])]; exact Array.getElem_ofFn ..
        exact this.trans (congrArg (fun x : Array Int => x.getD ti 0) hcY)
      have hEnvZ : ∀ ti < tauAll.size, env.certZ.getD ti 0 = c.Z.getD ti 0 := by
        intro ti hti
        have hcZ : cKB.Z = c.Z := by dsimp only [cKB]; rw [hcKB_eq]; rfl
        have : (Array.ofFn fun i : Fin (tauAll.map toKBVKey).size => cKB.Z.getD i.val 0).getD ti 0 = cKB.Z.getD ti 0 := by
          rw [Array.getD, dite_eq_left (by simp [hti])]; exact Array.getElem_ofFn ..
        exact this.trans (congrArg (fun x : Array Int => x.getD ti 0) hcZ)
      have hEnvFB : ∀ fk idx v, env.faceSlotOpt fk = some (idx, v) → env.faceBounds.getD idx 0 = v := by
        intro fk idx v h; unfold SliceEnv.faceSlotOpt at h
        cases hg : env.faceIdxMap.getOpt fk with
        | none => rw [hg] at h; cases h
        | some j =>
          rw [hg] at h; dsimp only [Option.bind_eq_bind, Option.bind_some] at h
          by_cases hc : (decide (0 ≤ j) && decide (j.toNat < env.faceBounds.size)) = true
          · rw [ite_eq_left hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1, h.2]
          · rw [ite_eq_right hc] at h; cases h
      -- Prove all 6 phases via modular standalone lemmas
      have hEnvC : env.c = toKBSliceCtx c (sl.icLe == 1) := by dsimp only [env, cKB]; exact hcKB_eq
      have hEnvP : env.p = toKBAutoParams p := rfl
      have hEnvTauBnd : env.tauBnd = tauBnd.map toKBVKey := rfl
      have hEnvActiveTaus : env.activeTaus = activeTaus.map toKBVKey := rfl
      have hEnvTauAll : env.tauAll = tauAll.map toKBVKey := rfl
      have hEnvSigs : env.sigs = sigs.map toKBDPState := rfl
      have hEnvGbs : env.gbs = gbs := rfl
      have hEnvPi0 : env.pi0 = pi0 := rfl
      have hEnvPi2 : env.pi2 = pi2 := rfl
      have hEnvSvKeys : env.svKeys = svKeys.map toKBVKey := rfl
      have hEnvPsiBlks : env.psiBlks = psiBlks.map toFDPsiBlock := rfl
      have hEnvPTauEq : env.certPTau = Array.ofFn fun i : Fin tauAll.size => (nkDm.pMap.getOpt (tauAll.getD i.val default)).getD 0 := by
        rw [show env.certPTau = certPTauKB from rfl]
        apply Array.ext
        · simp [certPTauKB]
        · intro i h1 h2
          simp only [certPTauKB, Array.getElem_ofFn, array_getD_map_def toKBVKey rfl, hdmP]
      have hnPB_eq : nPB = if c.useN3 then 2 else 1 := rfl
      have hCoreOk := coreOk_of_nk hEnvC hEnvP hEnvTauAll rfl rfl rfl htauIdx hTauEq hdmP hEnvPTauEq hhdrOk
        hEnvFace hEnvPad hEnvTau hEnvBase hEnvPTau hEnvX hEnvY hEnvZ (by dsimp only [env, certXKB]; simp) (by dsimp only [env, certYKB]; simp) (by dsimp only [env, certZKB]; simp) hEnvFB hCore
      have hA1Relax := a1Relax_of_nk (env := env) (nkDm := nkDm) (p := p) (c := c) (useIcLe := sl.icLe == 1) (isD1Prune := isD1Prune)
        (tauBnd := tauBnd) (activeTaus := activeTaus) (activeTau := activeTau) (tauAll := tauAll)
        (sigs := sigs) (gbs := gbs) (keptQBs := keptQBs) (nP := nP) (nQ := nQ) (nPB := nPB)
        (halfNeg := halfNeg) (negInf := negInf) (pairs := pairs) (hMap := hMap) (cMap := cMap)
        (tauAllIdx := tauAllIdx) (qbMap := qbMap) (pi0 := pi0) (pi1 := pi1) (st2 := st2) (st2' := st2')
        hEnvC hEnvP hEnvSigs rfl hEnvGbs hEnvTauBnd hEnvActiveTaus hEnvPi0 hdmP
        hActTausKB rfl rfl rfl rfl rfl hEnvNL rfl rfl rfl rfl rfl hnPB_eq
        hEnvFace hEnvPad hEnvBnd hEnvTau hEnvQB hEnvQBLt hA1Loop
      have hA2Ok := a2Ok_of_nk (env := env) (p := p) (c := c) (useIcLe := sl.icLe == 1) (isD1Prune := isD1Prune)
        (tauBnd := tauBnd) (activeTaus := activeTaus) (svKeys := svKeys) (activeTau := activeTau) (tauAll := tauAll)
        (sigs := sigs) (gbs := gbs) (keptQBs := keptQBs) (nP := nP) (nQ := nQ) (nPB := nPB) (nT := nT)
        (halfNeg := halfNeg) (negInf := negInf) (hMap := hMap) (tauAllIdx := tauAllIdx) (skToIdx := skToIdx)
        (qbMap := qbMap) (psiBlks := psiBlks) (pi2 := pi2) (pi1 := pi1) (st2' := st2') (st3 := st3)
        hEnvC hEnvP hEnvSigs rfl hEnvGbs hEnvTauBnd hEnvActiveTaus hEnvSvKeys hEnvPsiBlks hEnvPi2
        hActTausKB rfl rfl hSkEq
        (fun hsv => by
          obtain ⟨_, hinv, _⟩ := hskCheck skToIdx hsv hskToIdx
          exact hinv)
        (fun s hs h1 h2 => by
          have hsv : svKeys.size > 0 := by
            by_contra h0; push Not at h0
            have hmem : s ∈ psiSigs.toList := by
              dsimp only [psiSigs]
              have hd : isD1Prune = false := by
                cases h : isD1Prune
                · rfl
                · rw [h] at h1; simp [h2] at h1
              rw [hd]; simp [hs, h2]
            have hpos : (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s' =>
                acc.add (if c.a == 1 then s'.sv else s'.svStd)).items.size > 0 := by
              rw [← Array.foldl_toList]
              exact nk_fastSet_foldl_pos _ psiSigs.toList 16 (List.ne_nil_of_mem hmem)
            have hszEq : svKeys.size = (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s' =>
                acc.add (if c.a == 1 then s'.sv else s'.svStd)).items.size := by
              dsimp only [svKeys]; unfold Online.FastSet.toSorted; exact array_mergeSort_size ..
            omega
          obtain ⟨_, _, hbij⟩ := hskCheck skToIdx hsv hskToIdx
          exact hbij s (by
            dsimp only [psiSigs]
            have hd : isD1Prune = false := by
              cases h : isD1Prune
              · rfl
              · rw [h] at h1; simp [h2] at h1
            rw [hd]; simp [hs, h2]))
        hPsiBuild.2.1 hPsiBuild.2.2
        (fun hd => by dsimp only [nT]; simp [hd]) rfl rfl rfl rfl rfl hnPB_eq
        hEnvFace hEnvTau hEnvNL hEnvQB hEnvQBLt hEnvY hA2Loop
      have hA3Ok := a3Ok_of_nk (env := env) (p := p) (c := c) (useIcLe := sl.icLe == 1) (isD1Prune := isD1Prune)
        (tauBnd := tauBnd) (activeTaus := activeTaus) (activeTau := activeTau) (tauAll := tauAll)
        (sigs := sigs) (keptQBs := keptQBs) (nP := nP) (nQ := nQ) (nPB := nPB) (hMap := hMap)
        (tauAllIdx := tauAllIdx) (qbMap := qbMap) (pi0 := pi0) (pi2 := pi2) (st3 := st3) (st4 := st4)
        hEnvC hEnvP hEnvSigs rfl hEnvTauBnd hEnvActiveTaus hEnvPi0 hEnvPi2
        hActTausKB rfl rfl rfl hEnvNL rfl rfl hnPB_eq hEnvFace hEnvTau hEnvQB hEnvQBLt hEnvX hA3Loop
      have hA3EarOk := a3EarOk_of_nk (env := env) (nkDm := nkDm) (p := p) (c := c) (useIcLe := sl.icLe == 1) (isD1Prune := isD1Prune)
        (tauBnd := tauBnd) (activeTaus := activeTaus) (activeTau := activeTau) (tauAll := tauAll)
        (sigs := sigs) (keptQBs := keptQBs) (nP := nP) (nQ := nQ) (nPB := nPB) (pairs := pairs)
        (hMap := hMap) (cMap := cMap) (tauAllIdx := tauAllIdx) (qbMap := qbMap) (pi0 := pi0) (pi2 := pi2) (st4 := st4) (st5 := st5)
        hEnvC hEnvP hEnvSigs rfl hEnvTauBnd hEnvActiveTaus hEnvPi0 hEnvPi2 hdmP
        hActTausKB rfl rfl rfl rfl rfl rfl rfl rfl hnPB_eq
        (fun ha => ha1Sep (by simpa [c] using ha)) ha1MTau
        hEnvFace hEnvPad hEnvBnd hEnvTau hEnvQB hEnvQBLt hEnvX (by by_cases hs : c.allowS1 = true <;> simpa [hs, qbMap, eq_comm] using hA3EarLoop)
      have hA3Ear2Ok := a3Ear2Ok_of_nk (env := env) (nkDm := nkDm) (p := p) (c := c) (useIcLe := sl.icLe == 1) (isD1Prune := isD1Prune)
        (tauBnd := tauBnd) (activeTaus := activeTaus) (activeTau := activeTau) (tauAll := tauAll)
        (sigs := sigs) (keptQBs := keptQBs) (nP := nP) (nQ := nQ) (nPB := nPB) (halfNeg := halfNeg) (negInf := negInf) (pairs := pairs)
        (hMap := hMap) (cMap := cMap) (tauAllIdx := tauAllIdx) (qbMap := qbMap) (pi0 := pi0) (pi2 := pi2) (st5 := st5)
        hEnvC hEnvP rfl hEnvSigs hEnvTauBnd hEnvActiveTaus hEnvPi0 hEnvPi2 hdmP
        hActTausKB rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hnPB_eq
        (fun hc2 hfac => hnPExpRaw (by simpa [c] using hc2) (by simpa [p, Online.sliceAutoParams] using hfac))
        hEnvFace hEnvPad hEnvBnd hEnvBndNone hEnvTau hEnvQB hEnvQBLt hEnvX hA3Ear2Loop
      -- Combine all phases in `checkK4OnlineSliceEnv`
      unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineSliceEnv
      simp only [hCoreOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA1Relax,
        hA2Ok.1, hA2Ok.2.1, hA2Ok.2.2, hA3Ok, hA3EarOk, Bool.true_and, Bool.and_true]
      exact hA3Ear2Ok

/-- **Top-Level Shard Parity Theorem**:
every shard satisfying `Bridges.NativeFlowDuality.FlowShardVerified` is unconditionally accepted by
`Bridges.FlowDualityOnline.checkK4OnlineShardPayloads (nkK2Evaluator hK2)`. -/
theorem flowShardVerified_imp_checkK4OnlineShardPayloads
    (hK2 : DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.VoronoiK2FastSound)
    {bunPayloads potPayloads : Array DiskCovering.Exact.Certificate.CompactStream.Payload}
    {hintPayload : DiskCovering.Exact.Certificate.CompactStream.Payload}
    (hShard : DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.FlowShardVerified
      bunPayloads potPayloads hintPayload) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineShardPayloads
      (DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.nkK2Evaluator hK2)
      bunPayloads potPayloads hintPayload = true := by
  have hok := hShard.shardOk
  have hGuards := hShard.guardsOk
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineShardPayloads
  cases hRB : bunPayloads.mapM Payload.decode with
  | none => rw [hRB] at hok; cases hok
  | some rawBuns =>
    cases hRP : potPayloads.mapM Payload.decode with
    | none => rw [hRB, hRP] at hok; cases hok
    | some rawPots =>
      cases hHA : hintPayload.decode with
      | none => rw [hRB, hRP, hHA] at hok; cases hok
      | some hintArr =>
        rw [hRB, hRP, hHA] at hok
        dsimp only at hok ⊢
        unfold checkShardNativeGuardsPayloads at hGuards
        rw [hRB] at hGuards; dsimp only at hGuards
        unfold Online.checkK4OnlineShard at hok
        unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineShardBool
        by_cases hne : (rawBuns.size != rawPots.size) = true
        · simp only [hne, ↓reduceIte] at hok; cases hok
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          cases hH : Online.decodeK2HintTable hintArr with
          | none => rw [hH] at hok; cases hok
          | some nkHints =>
            cases hB : rawBuns.mapM Online.decodeK4RawBundle with
            | none => rw [hH, hB] at hok; cases hok
            | some nkBuns =>
              cases hP : rawPots.mapM VoronoiK4.decodeK4Pot with
              | none => rw [hH, hB, hP] at hok; cases hok
              | some nkPotArrs =>
                rw [hH, hB, hP] at hok; dsimp only at hok
                cases hC : Online.verifyShardK2Hints nkBuns nkHints with
                | error _ => rw [hC] at hok; cases hok
                | ok nkCache =>
                  rw [hC] at hok; dsimp only at hok
                  unfold checkShardNativeGuards at hGuards
                  rw [hB] at hGuards; dsimp only at hGuards
                  obtain ⟨kbCache, hkbCache, htamp, hFMap, hPMap, hBMap⟩ :=
                    verifyShardK2Hints_eq hK2 hC
                  obtain ⟨_, _, _, _, _, _, hpidAll⟩ := nk_verifyShardK2Hints_sound hK2 hC
                  have hHkb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK2HintTable hintArr = some (toKBHintTable nkHints) := by
                    rw [← decodeK2HintTable_eq, hH]; rfl
                  have hBkb : rawBuns.mapM DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4RawBundle = some (nkBuns.map toKBRawBundle) := by
                    have hf : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4RawBundle = fun d => (Online.decodeK4RawBundle d).map toKBRawBundle :=
                      funext fun d => (decodeK4RawBundle_eq d).symm
                    rw [hf, array_mapM_opt_map, hB]; rfl
                  have hPkb : rawPots.mapM DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot = some (nkPotArrs.map (Array.map toKBPotSlice)) := by
                    have hf : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4Pot = fun d => (VoronoiK4.decodeK4Pot d).map (Array.map toKBPotSlice) :=
                      funext fun d => (decodeK4Pot_eq d).symm
                    rw [hf, array_mapM_opt_map, hP]; rfl
                  rw [hHkb, hBkb, hPkb]; dsimp only
                  rw [hkbCache]; dsimp only
                  obtain ⟨hBsz, hBget⟩ := array_mapM_some_opt hB
                  rw [allIdx_iff]; intro bi hbi
                  have hbi' : bi < nkBuns.size := by simpa using hbi
                  have hbiR : bi < rawBuns.size := hBsz ▸ hbi'
                  have hbiOk : Online.checkK4OnlineBundleBool nkCache (nkBuns.getD bi default) (nkPotArrs.getD bi default) = true := by
                    rw [allIdx_eq] at hok; exact (allIdx_iff _ _).mp hok bi hbi'
                  have hbiG : checkBundleNativeGuards (nkBuns.getD bi default) = true := by
                    have := Array.all_eq_true.mp hGuards bi hbi'; simpa [Array.getD, hbi'] using this
                  have hbiExcl : ∀ si < (nkBuns.getD bi default).slices.size,
                      (nkBuns.getD bi default).kind ≠ 102 →
                      ((nkBuns.getD bi default).slices.getD si default).exclCore = #[] := by
                    have hdec : Online.decodeK4RawBundle (rawBuns[bi]'hbiR) = some (nkBuns.getD bi default) := by
                      have := hBget bi hbiR; simpa [hbiR, Array.getD, hbi'] using this
                    intro si hsi hne102; exact decodeK4RawBundle_excl_non102 hdec hne102 si hsi
                  rw [array_getD_map_def toKBRawBundle (by change toKBRawBundle ⟨0,0,0,0,0,0,#[],#[]⟩ = ⟨0,0,0,0,0,0,#[],#[]⟩; simp [toKBRawBundle]),
                      array_getD_map_def (Array.map toKBPotSlice) (by change Array.map toKBPotSlice #[] = #[]; simp)]
                  unfold Online.checkK4OnlineBundleBool at hbiOk
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbiOk
                  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4OnlineBundleBool
                  simp only [toKBRawBundle, Array.size_map, hbiOk.1, beq_self_eq_true, Bool.true_and]
                  rw [allIdx_iff]; intro si hsi
                  have hsi' : si < (nkBuns.getD bi default).slices.size := by
                    rw [hbiOk.1]; simpa [Array.getD] using hsi
                  have hslOk : Online.checkK4OnlineSliceBool nkCache (nkBuns.getD bi default)
                      ((nkBuns.getD bi default).slices.getD si default)
                      ((nkPotArrs.getD bi default).getD si default) none = true := by
                    have hbi2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx (nkBuns.getD bi default).slices.size (fun i =>
                        Online.checkK4OnlineSliceBool nkCache (nkBuns.getD bi default)
                          ((nkBuns.getD bi default).slices.getD i default)
                          ((nkPotArrs.getD bi default).getD i default)) = true := by
                      exact (show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allIdx = IntStream.allIdx from by funext n p; exact (allIdx_eq n p).symm) ▸ hbiOk.2
                    exact (allIdx_iff _ _).mp hbi2 si hsi'
                  have hslG : checkSliceNativeGuards (nkBuns.getD bi default)
                      ((nkBuns.getD bi default).slices.getD si default) = true := by
                    unfold checkBundleNativeGuards at hbiG
                    have := Array.all_eq_true.mp hbiG si hsi'
                    rw [Array.getD_eq_getD_getElem? (xs := (nkBuns.getD bi default).slices),
                        Array.getElem?_eq_getElem hsi', Option.getD_some]
                    exact this
                  unfold Online.checkK4OnlineSliceBool at hslOk
                  cases hdiag : Online.checkK4OnlineSliceDiag nkCache (nkBuns.getD bi default)
                      ((nkBuns.getD bi default).slices.getD si default)
                      ((nkPotArrs.getD bi default).getD si default) none with
                  | error _ => rw [hdiag] at hslOk; cases hslOk
                  | ok stOut =>
                    rw [show ((nkBuns.getD bi default).slices.map toKBRawSlice).getD si default =
                        toKBRawSlice ((nkBuns.getD bi default).slices.getD si default) from
                      array_getD_map_def toKBRawSlice rfl _ si,
                        show ((nkPotArrs.getD bi default).map toKBPotSlice).getD si default =
                        toKBPotSlice ((nkPotArrs.getD bi default).getD si default) from
                      array_getD_map_def toKBPotSlice rfl _ si]
                    exact checkK4OnlineSliceBool_of_diag hK2 htamp hFMap hPMap hBMap hslG
                      (hbiExcl si hsi') (hpidAll bi hbi' si hsi') hdiag

end DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity
