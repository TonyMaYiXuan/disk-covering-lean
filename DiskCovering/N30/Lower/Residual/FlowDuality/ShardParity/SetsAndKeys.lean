module

public import DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity.LoopToolkit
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

/-! ## Section 2: Automaton, `buildVEOSets`, `buildDonorMaps`, `collectUsedSets` & K2 Verification Parity -/

private theorem cmpNat_eq (a b : Nat) : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpNat a b = Online.cmpNat a b := rfl
private theorem cmpInt_eq (a b : Int) : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpInt a b = Online.cmpInt a b := rfl
private theorem cmpThen_eq (a b : Ordering) : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpThen a b = Online.cmpThen a b := by
  cases a <;> rfl

theorem cmpVKey_eq (x y : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey (toKBVKey x) (toKBVKey y) = Online.cmpVKey x y := by
  cases x; cases y
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpVKey Online.cmpVKey
  simp only [toKBVKey, cmpThen_eq, cmpNat_eq]

private theorem cmpEAtom_eq (x y : Online.EAtom) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpEAtom (toKBEAtom x) (toKBEAtom y) = Online.cmpEAtom x y := by
  cases x <;> cases y <;> simp only [toKBEAtom, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpEAtom, Online.cmpEAtom, cmpVKey_eq]
  all_goals rfl

private theorem cmpOptAtom_eq (x y : Option Online.EAtom) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpOptAtom (x.map toKBEAtom) (y.map toKBEAtom) = Online.cmpOptAtom x y := by
  cases x <;> cases y <;>
    simp only [Option.map_none, Option.map_some, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpOptAtom, Online.cmpOptAtom, cmpEAtom_eq]

private theorem cmpEKey_eq (x y : Online.EKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpEKey (toKBEKey x) (toKBEKey y) = Online.cmpEKey x y := by
  cases x; cases y
  simp only [toKBEKey, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpEKey, Online.cmpEKey, cmpOptAtom_eq]; rfl

private theorem cmpOptEKey_eq (x y : Option Online.EKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpOptEKey (x.map toKBEKey) (y.map toKBEKey) = Online.cmpOptEKey x y := by
  cases x <;> cases y <;>
    simp only [Option.map_none, Option.map_some, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpOptEKey, Online.cmpOptEKey, cmpEKey_eq]

private theorem cmpFCorner_eq (x y : Online.FCorner) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner (toKBFCorner x) (toKBFCorner y) = Online.cmpFCorner x y := by
  cases x; cases y
  simp only [toKBFCorner, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner, Online.cmpFCorner, cmpVKey_eq, cmpOptEKey_eq]; rfl

theorem cmpFKey_eq (x y : Online.FKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey (toKBFKey x) (toKBFKey y) = Online.cmpFKey x y := by
  cases x; cases y
  simp only [toKBFKey, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFKey, Online.cmpFKey, cmpFCorner_eq]; rfl

private theorem cmpBBase_eq (x y : Online.BBase) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBBase (toKBBBase x) (toKBBBase y) = Online.cmpBBase x y := by
  cases x; cases y
  simp only [toKBBBase, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBBase, Online.cmpBBase, cmpVKey_eq, cmpEKey_eq]; rfl

theorem cmpBSpec_eq (x y : Online.BSpec) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBSpec (toKBBSpec x) (toKBBSpec y) = Online.cmpBSpec x y := by
  cases x; cases y
  simp only [toKBBSpec, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpBSpec, Online.cmpBSpec, cmpBBase_eq]; rfl

private theorem cmpK2FaceKey_eq (x y : Online.K2FaceKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpK2FaceKey (toKBFaceKey x) (toKBFaceKey y) = Online.cmpK2FaceKey x y := by
  cases x; cases y
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpK2FaceKey Online.cmpK2FaceKey
  simp only [toKBFaceKey, cmpThen_eq, cmpInt_eq]

private theorem cmpK2PadKey_eq (x y : Online.K2PadKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpK2PadKey (toKBPadKey x) (toKBPadKey y) = Online.cmpK2PadKey x y := by
  cases x; cases y
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpK2PadKey Online.cmpK2PadKey
  simp only [toKBPadKey, cmpThen_eq, cmpInt_eq]

private theorem cmpK2BndKey_eq (x y : Online.K2BndKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpK2BndKey (toKBBndKey x) (toKBBndKey y) = Online.cmpK2BndKey x y := by
  cases x; cases y
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpK2BndKey Online.cmpK2BndKey
  simp only [toKBBndKey, cmpThen_eq, cmpInt_eq, cmpNat_eq]

private theorem array_any_eq_true_iff_exists {α : Type} (a : Array α) (p : α → Bool) :
    a.any p = true ↔ ∃ x ∈ a.toList, p x = true := by
  rw [← Array.any_toList, List.any_eq_true]

theorem canonFKey_eq (tag : Nat) (a b c : Online.FCorner) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tag (toKBFCorner a) (toKBFCorner b) (toKBFCorner c) =
      toKBFKey (Online.canonFKey tag a b c) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey Online.canonFKey
  let sp1 := fun p q : Online.FCorner => if Online.cmpFCorner q p == Ordering.lt then (q, p) else (p, q)
  let sp2 := fun p q : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner => if DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cmpFCorner q p == Ordering.lt then (q, p) else (p, q)
  have hsp : ∀ p q, sp2 (toKBFCorner p) (toKBFCorner q) = (toKBFCorner (sp1 p q).1, toKBFCorner (sp1 p q).2) := by
    intro p q; dsimp only [sp1, sp2]; rw [cmpFCorner_eq]; by_cases h : (Online.cmpFCorner q p == Ordering.lt) = true <;> simp [h]
  change (let (x, y) := sp2 (toKBFCorner a) (toKBFCorner b)
          let (y, z) := sp2 y (toKBFCorner c)
          let (x, y) := sp2 x y
          ⟨tag, x, y, z⟩) =
    toKBFKey (let (x, y) := sp1 a b; let (y, z) := sp1 y c; let (x, y) := sp1 x y; ⟨tag, x, y, z⟩)
  rw [hsp a b]; dsimp only
  rw [hsp (sp1 a b).2 c]; dsimp only
  rw [hsp]; rfl

theorem dpState_sv_eq (s : Online.DPState) :
    (toKBDPState s).sv = toKBVKey s.sv := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DPState.sv Online.DPState.sv toKBDPState toKBVKey; split_ifs <;> rfl

theorem dpState_svStd_eq (s : Online.DPState) :
    (toKBDPState s).svStd = toKBVKey s.svStd := rfl

theorem dpState_gbL_eq (s : Online.DPState) : (toKBDPState s).gbL = s.gbL := rfl
theorem dpState_gbR_eq (s : Online.DPState) : (toKBDPState s).gbR = s.gbR := rfl
theorem dpState_gbStd_eq (s : Online.DPState) : (toKBDPState s).gbStd = s.gbStd := rfl

theorem oSharedLp_eq (a b : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp a b = toKBVKey (Online.oSharedLp a b) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp Online.oSharedLp; split_ifs <;> rfl

theorem oSharedStd_eq (a b : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd a b = toKBVKey (Online.oSharedStd a b) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd Online.oSharedStd; split_ifs <;> rfl

private theorem o3Std_eq (g pos : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std g pos = toKBVKey (Online.o3Std g pos) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std Online.o3Std; split_ifs <;> rfl

theorem ssKeyStd_eq (s1 s2 : Online.DPState) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd (toKBDPState s1) (toKBDPState s2) = toKBEKey (Online.ssKeyStd s1 s2) := rfl

theorem ssKeyLp_eq (s1 s2 : Online.DPState) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp (toKBDPState s1) (toKBDPState s2) = toKBEKey (Online.ssKeyLp s1 s2) := by
  cases s1; cases s2
  cases ‹Bool› <;> cases ‹Bool› <;> rfl

private theorem sdKeyStd_eq (tag : Nat) (t : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sdKeyStd tag (toKBVKey t) = toKBEKey (Online.sdKeyStd tag t) := rfl

private theorem sdKeyLp_eq (s : Online.DPState) (t : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sdKeyLp (toKBDPState s) (toKBVKey t) = toKBEKey (Online.sdKeyLp s t) := by
  cases s; cases ‹Bool› <;> rfl

theorem soKeyStd_eq (tag g : Nat) (ol : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd tag g (toKBVKey ol) = toKBEKey (Online.soKeyStd tag g ol) := rfl

theorem soKeyLp_eq (s : Online.DPState) (isR : Bool) (ol : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp (toKBDPState s) isR (toKBVKey ol) = toKBEKey (Online.soKeyLp s isR ol) := by
  cases s; cases ‹Bool› <;> cases isR <;> rfl

private theorem mkOO_eq (a b : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO (toKBVKey a) (toKBVKey b) = toKBEKey (Online.mkOO a b) := rfl

theorem newOOEk_eq (old : Online.EKey) (ck ooCutSep : Nat) (ci cj : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk (toKBEKey old) ck ooCutSep ci cj =
      toKBEKey (Online.newOOEk old ck ooCutSep ci cj) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk Online.newOOEk
  cases old with | mk tg a0 a1 a2 a3 a4 =>
  change (if (ooCutSep == 0 || tg != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO) = true then _ else _) =
    toKBEKey (if (ooCutSep == 0 || tg != Online.tOO) = true then _ else _)
  by_cases h1 : (ooCutSep == 0 || tg != Online.tOO) = true
  · have h1' : (ooCutSep == 0 || tg != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO) = true := by
      simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO, Online.tOO] using h1
    rw [ite_eq_left h1', ite_eq_left h1]
  · have h1' : ¬ (ooCutSep == 0 || tg != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO) = true := by
      simpa [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO, Online.tOO] using h1
    rw [ite_eq_right h1', ite_eq_right h1]
    by_cases h2 : ck = 1
    · simp only [h2, beq_self_eq_true, ↓reduceIte]; rfl
    · simp only [show (ck == 1) = false from by simp [h2], Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : ck = 2
      · simp [h3, toKBEKey, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO_CUT2, Online.tOO_CUT2]
      · simp only [show (ck == 2) = false from by simp [h3], Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (2 ≤ ooCutSep && (ci != 0 || cj != 0)) = true <;>
          simp [h4, toKBEKey, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tOO_ADJ, Online.tOO_ADJ]

private theorem renameOOInSOO_eq (fk : Online.FKey) (oldE newE : Online.EKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (toKBFKey fk) (toKBEKey oldE) (toKBEKey newE) =
      toKBFKey (Online.renameOOInSOO fk oldE newE) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO Online.renameOOInSOO
  cases fk with | mk tg c0 c1 c2 =>
  cases c0 with | mk v0 e0 s0 =>
  cases c1 with | mk v1 e1 s1 =>
  cases c2 with | mk v2 e2 s2 =>
  have hstep : ∀ (e : Option Online.EKey),
      (e.map toKBEKey == some (toKBEKey oldE)) = (e == some oldE) := fun e => by
    cases e with
    | none => rfl
    | some ek => simp only [Option.map_some]; rw [Bool.eq_iff_iff]; simp [toKBEKey_inj.eq_iff]
  have hr : ∀ (v : Online.VKey) (e : Option Online.EKey) (s : Int),
      (if (e.map toKBEKey == some (toKBEKey oldE)) = true then ({ v := toKBVKey v, e := some (toKBEKey newE), sgn := s } : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner)
       else ⟨toKBVKey v, e.map toKBEKey, s⟩) =
      toKBFCorner (if (e == some oldE) = true then ⟨v, some newE, s⟩ else ⟨v, e, s⟩) := by
    intro v e s; rw [hstep]; by_cases h : (e == some oldE) = true <;> simp [h, toKBFCorner]
  dsimp only [toKBFKey, toKBFCorner]
  rw [hr v0 e0 s0, hr v1 e1 s1, hr v2 e2 s2]
  exact canonFKey_eq _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩

theorem capTau_eq (degCap : Nat) (t : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau degCap (toKBVKey t) = toKBVKey (Online.capTau degCap t) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau Online.capTau
  cases t with | mk tg ar a0 a1 =>
  dsimp only [toKBVKey]
  rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi = Online.tDi from rfl]
  change (if (tg == Online.tDi && decide (a0 > degCap)) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 Online.tDi degCap else ⟨tg, ar, a0, a1⟩) =
    toKBVKey (if (tg == Online.tDi && decide (a0 > degCap)) = true then Online.mkV1 Online.tDi degCap else ⟨tg, ar, a0, a1⟩)
  by_cases h : (tg == Online.tDi && decide (a0 > degCap)) = true
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem getPairs_eq (e1 e2 a : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs e1 e2 a = Online.getPairs e1 e2 a := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.getPairs Online.getPairs; split_ifs <;> rfl

private theorem pairIdxOf_go_eq (pairs : Array (Nat × Nat)) (p : Nat × Nat) (i : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOfAux pairs p i = Online.pairIdxOf.go pairs p i := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOfAux Online.pairIdxOf.go
  split_ifs with h1 h2
  · rfl
  · exact pairIdxOf_go_eq pairs p (i + 1)
  · rfl
termination_by pairs.size - i

theorem pairIdxOf_eq (pairs : Array (Nat × Nat)) (p : Nat × Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.pairIdxOf pairs p = Online.pairIdxOf pairs p :=
  pairIdxOf_go_eq pairs p 0

private theorem expandNormPatsAux_eq (g e1 e2 : Nat) (sm pl : Bool) (idx c1 c2 : Nat)
    (chosen : Array Nat) (acc : Array Online.CutPat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 sm pl idx c1 c2 chosen (acc.map toKBCutPat) =
      (Online.expandNormPatsAux g e1 e2 sm pl idx c1 c2 chosen acc).map toKBCutPat := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux Online.expandNormPatsAux
  by_cases hlt : idx < g
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    rw [expandNormPatsAux_eq g e1 e2 sm pl (idx + 1) c1 c2 (chosen.push 0) acc]
    have h1 : (if (!pl && decide (c1 < e1)) = true then
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPatsAux g e1 e2 sm pl (idx + 1) (c1 + 1) c2 (chosen.push 1)
          ((Online.expandNormPatsAux g e1 e2 sm pl (idx + 1) c1 c2 (chosen.push 0) acc).map toKBCutPat)
      else (Online.expandNormPatsAux g e1 e2 sm pl (idx + 1) c1 c2 (chosen.push 0) acc).map toKBCutPat) =
      (if (!pl && decide (c1 < e1)) = true then
        Online.expandNormPatsAux g e1 e2 sm pl (idx + 1) (c1 + 1) c2 (chosen.push 1)
          (Online.expandNormPatsAux g e1 e2 sm pl (idx + 1) c1 c2 (chosen.push 0) acc)
       else Online.expandNormPatsAux g e1 e2 sm pl (idx + 1) c1 c2 (chosen.push 0) acc).map toKBCutPat := by
      by_cases hc1 : (!pl && decide (c1 < e1)) = true
      · rw [ite_eq_left hc1, ite_eq_left hc1]; exact expandNormPatsAux_eq ..
      · rw [ite_eq_right hc1, ite_eq_right hc1]
    dsimp only; rw [h1]
    by_cases hc2 : (!pl && decide (c2 < e2)) = true
    · rw [ite_eq_left hc2, ite_eq_left hc2]; exact expandNormPatsAux_eq ..
    · rw [ite_eq_right hc2, ite_eq_right hc2]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    dsimp only
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    set bits := chosen.map fun k => if k > 0 then 1 else 0
    set b0 := bits.getD 0 0
    set bl := bits.getD (g - 1) 0
    set cTot := c1 + c2
    refine list_foldl_rel (fun (a : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.CutPat) (b : Array Online.CutPat) => a = b.map toKBCutPat) _ _
      (fun a b bp hab => ?_) _ _ _ rfl
    subst hab
    by_cases h0 : (sm && (bp == 1) && decide (1 ≤ cTot)) = true
    · simp only [h0, ↓reduceIte]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel (fun (a : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.CutPat) (b : Array Online.CutPat) => a = b.map toKBCutPat) _ _
        (fun a b bn hab => ?_) _ _ _ rfl
      subst hab
      by_cases h1 : (sm && (bn == 1) && (bp == 1 || decide (1 ≤ cTot))) = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (sm && ((bp == 1 && b0 == 1) || (bl == 1 && bn == 1))) = true
        · simp only [h2, ↓reduceIte]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, Array.map_push]
          simp only [toKBCutPat]
          congr 1
termination_by g - idx

theorem expandNormPats_eq (g e1 e2 a : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats g e1 e2 a = (Online.expandNormPats g e1 e2 a).map toKBCutPat := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats Online.expandNormPats
  rw [getPairs_eq]
  by_cases hg0 : (g == 0) = true
  · rw [ite_eq_left hg0, ite_eq_left hg0]
    simp only [Array.map_map]; rfl
  · rw [ite_eq_right hg0, ite_eq_right hg0]
    by_cases h00 : (e1 == 0 && e2 == 0 && a == 0) = true
    · rw [ite_eq_left h00, ite_eq_left h00]
      simp [toKBCutPat]
    · rw [ite_eq_right h00, ite_eq_right h00]
      have hemp : (#[] : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.CutPat) = (#[] : Array Online.CutPat).map toKBCutPat := by simp
      rw [hemp]; exact expandNormPatsAux_eq g e1 e2 _ _ 0 0 0 #[] #[]

private theorem expandLpPatsAux_eq (gL gR e1 e2 idx c1 c2 : Nat)
    (chosen : Array Nat) (acc : Array Online.CutPat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux gL gR e1 e2 idx c1 c2 chosen (acc.map toKBCutPat) =
      (Online.expandLpPatsAux gL gR e1 e2 idx c1 c2 chosen acc).map toKBCutPat := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPatsAux Online.expandLpPatsAux
  by_cases hlt : idx < gL + gR
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    rw [expandLpPatsAux_eq gL gR e1 e2 (idx + 1) c1 c2 (chosen.push 0) acc]
    by_cases hc1 : c1 < e1 <;> by_cases hc2 : c2 < e2
    · simp only [hc1, hc2, ↓reduceIte]
      rw [expandLpPatsAux_eq gL gR e1 e2 (idx + 1) (c1 + 1) c2 (chosen.push 1),
          expandLpPatsAux_eq gL gR e1 e2 (idx + 1) c1 (c2 + 1) (chosen.push 2)]
    · simp only [hc1, hc2, ↓reduceIte]
      rw [expandLpPatsAux_eq gL gR e1 e2 (idx + 1) (c1 + 1) c2 (chosen.push 1)]
    · simp only [hc1, hc2, ↓reduceIte]
      rw [expandLpPatsAux_eq gL gR e1 e2 (idx + 1) c1 (c2 + 1) (chosen.push 2)]
    · simp only [hc1, hc2, ↓reduceIte]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    dsimp only
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    set allK := (chosen.extract 0 gL).push 1 ++ chosen.extract gL (gL + gR)
    set allBitsMid := allK.map fun k => if k > 0 then 1 else 0
    set b0 := allBitsMid.getD 0 1
    set bl := allBitsMid.getD (allBitsMid.size - 1) 1
    refine list_foldl_rel (fun (a : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.CutPat) (b : Array Online.CutPat) => a = b.map toKBCutPat) _ _
      (fun a b bp hab => ?_) _ _ _ rfl
    subst hab
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel (fun (a : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.CutPat) (b : Array Online.CutPat) => a = b.map toKBCutPat) _ _
      (fun a b bn hab => ?_) _ _ _ rfl
    subst hab
    rw [Array.map_push]
    simp only [toKBCutPat]
    congr 1
termination_by gL + gR - idx

theorem expandLpPats_eq (gL gR e1 e2 : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats gL gR e1 e2 = (Online.expandLpPats gL gR e1 e2).map toKBCutPat := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats Online.expandLpPats
  by_cases h1 : (e1 == 0 && e2 == 0 && gL == 0 && gR == 0) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    simp [toKBCutPat]
  · rw [ite_eq_right h1, ite_eq_right h1]
    have hemp : (#[] : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.CutPat) = (#[] : Array Online.CutPat).map toKBCutPat := by simp
    rw [hemp]; exact expandLpPatsAux_eq gL gR e1 e2 0 0 0 #[] #[]

theorem buildTauBnd_eq (p : Online.AutoParams) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd (toKBAutoParams p) = (Online.buildTauBnd p).map toKBVKey := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauBnd Online.buildTauBnd toKBAutoParams
  dsimp only; split_ifs <;> simp [Array.map_map, toKBVKey, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1, Online.mkV1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD, Online.tD]

theorem buildTauInt_eq (p : Online.AutoParams) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauInt (toKBAutoParams p) = (Online.buildTauInt p).map toKBVKey := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildTauInt Online.buildTauInt toKBAutoParams
  dsimp only
  by_cases h1 : p.fHi < 4
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : min p.d (p.fHi + 1) ≤ 4
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have hmap : ((List.range (min p.d (p.fHi + 1) - 4)).toArray.map fun dr =>
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (4 + dr)) =
          ((List.range (min p.d (p.fHi + 1) - 4)).toArray.map fun dr =>
            Online.mkV1 Online.tDi (4 + dr)).map toKBVKey := by
        simp only [Array.map_map]; rfl
      rw [hmap]
      have hany : (((List.range (min p.d (p.fHi + 1) - 4)).toArray.map fun dr =>
            Online.mkV1 Online.tDi (4 + dr)).map toKBVKey).any (fun t => decide (t.a0 > p.degCap)) =
          ((List.range (min p.d (p.fHi + 1) - 4)).toArray.map fun dr =>
            Online.mkV1 Online.tDi (4 + dr)).any (fun t => decide (t.a0 > p.degCap)) := by
        rw [Array.any_map]; rfl
      rw [hany]
      by_cases hcap : (!(p.a == 1 || decide (p.e1 > 0) || decide (p.e2 > 0) || decide (p.degDMin > 4) ||
          ((List.range (min p.d (p.fHi + 1) - 4)).toArray.map fun dr => Online.mkV1 Online.tDi (4 + dr)).any (fun t => decide (t.a0 > p.degCap)))) = true
      · simp only [hcap, ↓reduceIte]
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
        have hrel' := list_foldl_rel (fun (b : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey) (a : Online.FastSet Online.VKey) => FastSetRel toKBVKey a b)
          (fun (st : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey) t => st.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.capTau p.degCap (toKBVKey t)))
          (fun (st : Online.FastSet Online.VKey) t => st.add (Online.capTau p.degCap t))
          (fun b a t hab => by rw [capTau_eq]; exact fastSetRel_add toKBVKey_inj hab _)
          ((List.range (min p.d (p.fHi + 1) - 4)).toArray.map fun dr => Online.mkV1 Online.tDi (4 + dr)).toList
          (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty (min p.d (p.fHi + 1) - 4)) (Online.FastSet.empty (min p.d (p.fHi + 1) - 4))
          (fastSetRel_empty toKBVKey (min p.d (p.fHi + 1) - 4))
        rw [Array.size_map, show (((List.range (min p.d (p.fHi + 1) - 4)).toArray.map fun dr =>
            Online.mkV1 Online.tDi (4 + dr)).size) = min p.d (p.fHi + 1) - 4 by simp]
        exact (fastSetRel_toSorted cmpVKey_eq hrel').symm

theorem buildSigmas_eq (p : Online.AutoParams) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSigmas (toKBAutoParams p) = (Online.buildSigmas p).map toKBDPState := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSigmas Online.buildSigmas toKBAutoParams
  dsimp only
  have h1 : ∀ (l : List Nat) (acc : Array Online.DPState),
      l.foldl (fun (a1 : Array DPState) xb => (List.range (p.gMax + 1)).foldl (fun a2 g => a2.push ⟨false, xb, g, 0, 0⟩) a1)
        (acc.map toKBDPState) =
      (l.foldl (fun (a1 : Array Online.DPState) xb => (List.range (p.gMax + 1)).foldl (fun a2 g => a2.push ⟨false, xb, g, 0, 0⟩) a1) acc).map toKBDPState := by
    intro l acc
    refine list_foldl_rel (fun (a : Array DPState) (b : Array Online.DPState) => a = b.map toKBDPState) _ _ (fun a b xb hab => ?_) l _ _ rfl
    subst hab
    exact list_foldl_rel (fun (a : Array DPState) (b : Array Online.DPState) => a = b.map toKBDPState) _ _ (fun a b g hab => by
      subst hab; rw [Array.map_push]; rfl) _ _ _ rfl
  have h2 : ∀ (l : List Nat) (acc : Array Online.DPState),
      l.foldl (fun (a1 : Array DPState) xb => (List.range (p.gLpMax + 1)).foldl (fun a2 gL =>
        (List.range (p.gLpMax + 1 - gL)).foldl (fun a3 gR => a3.push ⟨true, xb, 0, gL, gR⟩) a2) a1)
        (acc.map toKBDPState) =
      (l.foldl (fun (a1 : Array Online.DPState) xb => (List.range (p.gLpMax + 1)).foldl (fun a2 gL =>
        (List.range (p.gLpMax + 1 - gL)).foldl (fun a3 gR => a3.push ⟨true, xb, 0, gL, gR⟩) a2) a1) acc).map toKBDPState := by
    intro l acc
    refine list_foldl_rel (fun (a : Array DPState) (b : Array Online.DPState) => a = b.map toKBDPState) _ _ (fun a b xb hab => ?_) l _ _ rfl
    subst hab
    refine list_foldl_rel (fun (a : Array DPState) (b : Array Online.DPState) => a = b.map toKBDPState) _ _ (fun a b gL hab => ?_) _ _ _ rfl
    subst hab
    exact list_foldl_rel (fun (a : Array DPState) (b : Array Online.DPState) => a = b.map toKBDPState) _ _ (fun a b gR hab => by
      subst hab; rw [Array.map_push]; rfl) _ _ _ rfl
  have hemp : (#[] : Array DPState) = (#[] : Array Online.DPState).map toKBDPState := by simp
  split_ifs <;> simp only [← Array.foldl_toList, hemp, h1, h2]

theorem buildGbs_eq (p : Online.AutoParams) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildGbs (toKBAutoParams p) = Online.buildGbs p := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildGbs Online.buildGbs toKBAutoParams
  dsimp only

theorem activeTausOf_eq (p : Online.AutoParams) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf (toKBAutoParams p) =
      (if !(p.d == 1 && p.pruneD1) then Online.buildTauBnd p
       else
         let loK := p.degDMin
         let hiK := if p.degDMax > 0 then p.degDMax else min p.K p.degCap
         ((List.range (hiK - loK + 1)).foldl (init := Online.FastSet.empty 16) fun acc dt =>
           acc.add (Online.mkV1 Online.tD (min (loK + dt) p.degCap))).toSorted Online.cmpVKey).map toKBVKey := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.activeTausOf toKBAutoParams
  dsimp only
  by_cases h : (p.d == 1 && p.pruneD1) = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hrel := list_foldl_rel (fun b a => FastSetRel toKBVKey a b)
      (fun acc dt => acc.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min (p.degDMin + dt) p.degCap)))
      (fun acc dt => acc.add (Online.mkV1 Online.tD (min (p.degDMin + dt) p.degCap)))
      (fun _ _ _ hab => fastSetRel_add toKBVKey_inj hab _)
      (List.range ((if p.degDMax > 0 then p.degDMax else min p.K p.degCap) - p.degDMin + 1))
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) (Online.FastSet.empty 16) (fastSetRel_empty toKBVKey 16)
    exact (fastSetRel_toSorted cmpVKey_eq hrel).symm
  · have hf : (p.d == 1 && p.pruneD1) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.not_false, ↓reduceIte]
    exact buildTauBnd_eq p

theorem isActiveTau_eq (p : Online.AutoParams) (activeTaus : Array Online.VKey) (t : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey) (toKBVKey t) =
      (if !(p.d == 1 && p.pruneD1) then true else activeTaus.any (· == t)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau toKBAutoParams
  dsimp only; split_ifs
  · rfl
  · rw [Bool.eq_iff_iff]; simp [toKBVKey_inj.eq_iff]

theorem tauAllOf_eq (p : Online.AutoParams) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf (toKBAutoParams p) =
      (if p.d == 1 && p.pruneD1 then
          let loK := p.degDMin
          let hiK := if p.degDMax > 0 then p.degDMax else min p.K p.degCap
          ((List.range (hiK - loK + 1)).foldl (init := Online.FastSet.empty 16) fun acc dt =>
            acc.add (Online.mkV1 Online.tD (min (loK + dt) p.degCap))).toSorted Online.cmpVKey
       else Online.buildTauBnd p ++ Online.buildTauInt p).map toKBVKey := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tauAllOf
  rw [activeTausOf_eq, buildTauBnd_eq, buildTauInt_eq]
  change (if (p.d == 1 && p.pruneD1) = true then _ else _) = _
  by_cases h : (p.d == 1 && p.pruneD1) = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h, Array.map_append]

theorem sooFanStd_eq (sv : Online.VKey) (sig : Online.DPState) (gbP gbN : Nat)
    (ekL ekR : Online.EKey) (inFn : Online.VKey → Online.EKey)
    (inFnKB : VKey → EKey) (hin : ∀ v, inFnKB (toKBVKey v) = toKBEKey (inFn v)) :
    let r := Online.sooFanStd sv sig gbP gbN ekL ekR inFn
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd (toKBVKey sv) (toKBDPState sig) gbP gbN (toKBEKey ekL) (toKBEKey ekR) inFnKB =
      (r.1.map toKBFKey, r.2.map toKBBBase) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd Online.sooFanStd
  dsimp only [toKBDPState]
  by_cases hg : sig.g = 0
  · simp [hg]
  · simp only [hg, beq_iff_eq, ↓reduceIte, oSharedStd_eq]
    have hseq :
        (#[toKBVKey (Online.oSharedStd gbP (min sig.g 2))] ++
          (List.range (sig.g - 1)).toArray.map (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std sig.g)).push
          (toKBVKey (Online.oSharedStd (min sig.g 2) gbN)) =
        ((#[Online.oSharedStd gbP (min sig.g 2)] ++
          (List.range (sig.g - 1)).toArray.map (Online.o3Std sig.g)).push
          (Online.oSharedStd (min sig.g 2) gbN)).map toKBVKey := by
      have h3 : (List.range (sig.g - 1)).toArray.map (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std sig.g) =
          ((List.range (sig.g - 1)).toArray.map (Online.o3Std sig.g)).map toKBVKey := by
        rw [Array.map_map]; congr 1; funext pos; exact o3Std_eq sig.g pos
      rw [h3, Array.map_push, Array.map_append]; simp [Array.map_map]
    rw [hseq]
    have hdefV : toKBVKey default = default := rfl
    refine Prod.ext ?_ ?_
    · apply Array.ext; · simp
      intro i _ _
      simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_map_def toKBVKey hdefV, ← array_getD_eq_getBang]
      have hka : (if i = 0 then toKBEKey ekL else inFnKB (toKBVKey ((#[Online.oSharedStd gbP (min sig.g 2)] ++
          (List.range (sig.g - 1)).toArray.map (Online.o3Std sig.g)).push (Online.oSharedStd (min sig.g 2) gbN) |>.getD i default))) =
          toKBEKey (if i = 0 then ekL else inFn ((#[Online.oSharedStd gbP (min sig.g 2)] ++
          (List.range (sig.g - 1)).toArray.map (Online.o3Std sig.g)).push (Online.oSharedStd (min sig.g 2) gbN) |>.getD i default)) := by
        by_cases h0 : i = 0 <;> simp [h0, hin]
      have hkb : (if i + 1 = sig.g then toKBEKey ekR else inFnKB (toKBVKey ((#[Online.oSharedStd gbP (min sig.g 2)] ++
          (List.range (sig.g - 1)).toArray.map (Online.o3Std sig.g)).push (Online.oSharedStd (min sig.g 2) gbN) |>.getD (i + 1) default))) =
          toKBEKey (if i + 1 = sig.g then ekR else inFn ((#[Online.oSharedStd gbP (min sig.g 2)] ++
          (List.range (sig.g - 1)).toArray.map (Online.o3Std sig.g)).push (Online.oSharedStd (min sig.g 2) gbN) |>.getD (i + 1) default)) := by
        by_cases h1 : i + 1 = sig.g <;> simp [h1, hin]
      rw [hka, hkb, mkOO_eq]
      exact canonFKey_eq _ ⟨_, some _, _⟩ ⟨_, some _, _⟩ ⟨_, some _, _⟩
    · apply Array.ext; · simp
      intro i _ _
      simp only [Array.getElem_ofFn, Array.getElem_map, array_getD_map_def toKBVKey hdefV, ← array_getD_eq_getBang]; rfl

theorem sooFanLp_eq (sig : Online.DPState) (gbP gbN : Nat) :
    let r := Online.sooFanLp sig gbP gbN
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp (toKBDPState sig) gbP gbN =
      (r.1.map toKBFKey, r.2.1.map toKBBBase, r.2.2.1.map toKBBBase, r.2.2.2.map toKBBBase) := by
  have hdefV : toKBVKey default = default := rfl
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp Online.sooFanLp
  rw [dpState_sv_eq]
  cases hlp : sig.isLp with
  | false =>
    simp only [toKBDPState, Bool.not_false, ↓reduceIte, hlp]
    by_cases hg : sig.g = 0
    · simp [hg]
    · simp only [hg, beq_iff_eq, ↓reduceIte, oSharedLp_eq]
      set oSeq := (#[Online.oSharedLp gbP 1] ++ Array.replicate (sig.g - 1) (Online.mkV0 Online.tO3)).push (Online.oSharedLp 1 gbN)
      have hseq : (#[toKBVKey (Online.oSharedLp gbP 1)] ++ Array.replicate (sig.g - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push
          (toKBVKey (Online.oSharedLp 1 gbN)) = oSeq.map toKBVKey := by
        show _ = ((#[Online.oSharedLp gbP 1] ++ Array.replicate (sig.g - 1) (Online.mkV0 Online.tO3)).push (Online.oSharedLp 1 gbN)).map toKBVKey
        rw [Array.map_push, Array.map_append, Array.map_replicate,
            show toKBVKey (Online.mkV0 Online.tO3) = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3 from rfl,
            show (#[Online.oSharedLp gbP 1]).map toKBVKey = #[toKBVKey (Online.oSharedLp gbP 1)] by simp]
      rw [hseq]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by simp) (by simp)))
      · apply Array.ext; · simp
        intro i hi1 hi2
        have hgi0 : (oSeq.map toKBVKey).getD i default = toKBVKey (oSeq.getD i default) :=
          array_getD_map_def toKBVKey hdefV oSeq i
        have hgi1 : (oSeq.map toKBVKey).getD (i + 1) default = toKBVKey (oSeq.getD (i + 1) default) :=
          array_getD_map_def toKBVKey hdefV oSeq (i + 1)
        have hri0 : oSeq[i]! = oSeq.getD i default := (array_getD_eq_getBang oSeq i).symm
        have hri1 : oSeq[i + 1]! = oSeq.getD (i + 1) default := (array_getD_eq_getBang oSeq (i + 1)).symm
        dsimp only
        rw [Array.getElem_ofFn, Array.getElem_map, Array.getElem_ofFn]
        dsimp only
        rw [hgi0, hgi1, hri0, hri1, mkOO_eq]
        have hka : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i = 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx (toKBVKey (oSeq.getD i default))) =
            toKBEKey (Online.mkE1 (if i = 0 then Online.tSO_L else Online.tSO_in) (.vtx (oSeq.getD i default))) := by
          by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] <;> rfl
        have hkb : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i + 1 = sig.g then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx (toKBVKey (oSeq.getD (i + 1) default))) =
            toKBEKey (Online.mkE1 (if i + 1 = sig.g then Online.tSO_R else Online.tSO_in) (.vtx (oSeq.getD (i + 1) default))) := by
          by_cases h1 : i + 1 = sig.g <;> simp only [h1, ↓reduceIte] <;> rfl
        rw [hka, hkb]
        exact canonFKey_eq _ ⟨_, some _, _⟩ ⟨_, some _, _⟩ ⟨_, some _, _⟩
      · apply Array.ext; · simp
        intro i hi1 hi2
        have hgi0 : (oSeq.map toKBVKey).getD i default = toKBVKey (oSeq.getD i default) :=
          array_getD_map_def toKBVKey hdefV oSeq i
        have hgi1 : (oSeq.map toKBVKey).getD (i + 1) default = toKBVKey (oSeq.getD (i + 1) default) :=
          array_getD_map_def toKBVKey hdefV oSeq (i + 1)
        have hri0 : oSeq[i]! = oSeq.getD i default := (array_getD_eq_getBang oSeq i).symm
        have hri1 : oSeq[i + 1]! = oSeq.getD (i + 1) default := (array_getD_eq_getBang oSeq (i + 1)).symm
        dsimp only
        rw [Array.getElem_ofFn, Array.getElem_map, Array.getElem_ofFn]
        dsimp only
        rw [hgi0, hgi1, hri0, hri1, mkOO_eq]; rfl
  | true =>
    dsimp only [toKBDPState, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlp]
    have hoA : (if sig.gL == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp gbP 3 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LA) =
        toKBVKey (if sig.gL == 0 then Online.oSharedLp gbP 3 else Online.mkV0 Online.tO_LA) := by
      rw [oSharedLp_eq]; split_ifs <;> rfl
    have hoD : (if sig.gR == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp 3 gbN else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LD) =
        toKBVKey (if sig.gR == 0 then Online.oSharedLp 3 gbN else Online.mkV0 Online.tO_LD) := by
      rw [oSharedLp_eq]; split_ifs <;> rfl
    rw [hoA, hoD]
    have hL : ∀ gL (oA : Online.VKey),
        (if gL == 0 then ((#[] : Array FKey), (#[] : Array BBase)) else
          let oSeqL := (#[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp gbP 1] ++ Array.replicate (gL - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push (toKBVKey oA)
          (Array.ofFn fun i : Fin gL =>
            let oa := oSeqL.getD i.val default; let ob := oSeqL.getD (i.val + 1) default
            let eka := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i.val == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx oa)
            let ekb := if i.val + 1 == gL then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_LP_A (.vtx (toKBVKey oA)) else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (.vtx ob)
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO ⟨toKBVKey sig.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
           Array.ofFn fun i : Fin gL =>
            let oa := oSeqL.getD i.val default; let ob := oSeqL.getD (i.val + 1) default
            ⟨oa, ob, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob, true, 0⟩)) =
        (let r := if gL == 0 then ((#[] : Array Online.FKey), (#[] : Array Online.BBase)) else
          let oSeqL := (#[Online.oSharedLp gbP 1] ++ Array.replicate (gL - 1) (Online.mkV0 Online.tO3)).push oA
          (Array.ofFn fun i : Fin gL =>
            let oa := oSeqL[i.val]!; let ob := oSeqL[i.val + 1]!
            let eka := Online.mkE1 (if i.val == 0 then Online.tSO_L else Online.tSO_in) (.vtx oa)
            let ekb := if i.val + 1 == gL then Online.mkE1 Online.tSO_LP_A (.vtx oA) else Online.mkE1 Online.tSO_in (.vtx ob)
            Online.canonFKey Online.tSOO ⟨sig.sv, some (Online.mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
           Array.ofFn fun i : Fin gL =>
            let oa := oSeqL[i.val]!; let ob := oSeqL[i.val + 1]!
            ⟨oa, ob, Online.mkOO oa ob, true, 0⟩)
         (r.1.map toKBFKey, r.2.map toKBBBase)) := by
      intro gL oA; by_cases h0 : gL = 0
      · simp [h0]
      · simp only [h0, beq_iff_eq, ↓reduceIte, oSharedLp_eq]
        have hs : (#[toKBVKey (Online.oSharedLp gbP 1)] ++ Array.replicate (gL - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push (toKBVKey oA) =
            ((#[Online.oSharedLp gbP 1] ++ Array.replicate (gL - 1) (Online.mkV0 Online.tO3)).push oA).map toKBVKey := by
          rw [Array.map_push, Array.map_append, Array.map_replicate,
              show toKBVKey (Online.mkV0 Online.tO3) = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3 from rfl,
              show (#[Online.oSharedLp gbP 1]).map toKBVKey = #[toKBVKey (Online.oSharedLp gbP 1)] by simp]
        rw [hs]; refine Prod.ext ?_ ?_
        · apply Array.ext; · simp
          intro i _ _
          let oSeqL := (#[Online.oSharedLp gbP 1] ++ Array.replicate (gL - 1) (Online.mkV0 Online.tO3)).push oA
          have hgi0 : (oSeqL.map toKBVKey).getD i default = toKBVKey (oSeqL.getD i default) :=
            array_getD_map_def toKBVKey hdefV oSeqL i
          have hgi1 : (oSeqL.map toKBVKey).getD (i + 1) default = toKBVKey (oSeqL.getD (i + 1) default) :=
            array_getD_map_def toKBVKey hdefV oSeqL (i + 1)
          have hri0 : oSeqL[i]! = oSeqL.getD i default := (array_getD_eq_getBang oSeqL i).symm
          have hri1 : oSeqL[i + 1]! = oSeqL.getD (i + 1) default := (array_getD_eq_getBang oSeqL (i + 1)).symm
          dsimp only
          rw [Array.getElem_ofFn, Array.getElem_map, Array.getElem_ofFn]
          dsimp only
          rw [hgi0, hgi1, hri0, hri1, mkOO_eq]
          have h1 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i = 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx (toKBVKey (oSeqL.getD i default))) =
              toKBEKey (Online.mkE1 (if i = 0 then Online.tSO_L else Online.tSO_in) (.vtx (oSeqL.getD i default))) := by
            by_cases h0' : i = 0 <;> simp only [h0', ↓reduceIte] <;> rfl
          have h2 : (if i + 1 = gL then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_LP_A (.vtx (toKBVKey oA)) else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (.vtx (toKBVKey (oSeqL.getD (i + 1) default)))) =
              toKBEKey (if i + 1 = gL then Online.mkE1 Online.tSO_LP_A (.vtx oA) else Online.mkE1 Online.tSO_in (.vtx (oSeqL.getD (i + 1) default))) := by
            by_cases h1' : i + 1 = gL <;> simp only [h1', ↓reduceIte] <;> rfl
          rw [h1, h2]
          exact canonFKey_eq _ ⟨_, some _, _⟩ ⟨_, some _, _⟩ ⟨_, some _, _⟩
        · apply Array.ext; · simp
          intro i _ _
          let oSeqL := (#[Online.oSharedLp gbP 1] ++ Array.replicate (gL - 1) (Online.mkV0 Online.tO3)).push oA
          dsimp only
          rw [Array.getElem_ofFn, Array.getElem_map, Array.getElem_ofFn]
          dsimp only
          rw [array_getD_map_def toKBVKey hdefV oSeqL i, array_getD_map_def toKBVKey hdefV oSeqL (i + 1),
              (array_getD_eq_getBang oSeqL i).symm, (array_getD_eq_getBang oSeqL (i + 1)).symm, mkOO_eq]; rfl
    have hR : ∀ gR (oD : Online.VKey),
        (if gR == 0 then ((#[] : Array FKey), (#[] : Array BBase)) else
          let oSeqR := (#[toKBVKey oD] ++ Array.replicate (gR - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp 1 gbN)
          (Array.ofFn fun i : Fin gR =>
            let oa := oSeqR.getD i.val default; let ob := oSeqR.getD (i.val + 1) default
            let eka := if i.val == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_LP_D (.vtx (toKBVKey oD)) else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (.vtx oa)
            let ekb := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i.val + 1 == gR then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx ob)
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSOO ⟨toKBVKey sig.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
           Array.ofFn fun i : Fin gR =>
            let oa := oSeqR.getD i.val default; let ob := oSeqR.getD (i.val + 1) default
            ⟨oa, ob, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkOO oa ob, true, 0⟩)) =
        (let r := if gR == 0 then ((#[] : Array Online.FKey), (#[] : Array Online.BBase)) else
          let oSeqR := (#[oD] ++ Array.replicate (gR - 1) (Online.mkV0 Online.tO3)).push (Online.oSharedLp 1 gbN)
          (Array.ofFn fun i : Fin gR =>
            let oa := oSeqR[i.val]!; let ob := oSeqR[i.val + 1]!
            let eka := if i.val == 0 then Online.mkE1 Online.tSO_LP_D (.vtx oD) else Online.mkE1 Online.tSO_in (.vtx oa)
            let ekb := Online.mkE1 (if i.val + 1 == gR then Online.tSO_R else Online.tSO_in) (.vtx ob)
            Online.canonFKey Online.tSOO ⟨sig.sv, some (Online.mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩,
           Array.ofFn fun i : Fin gR =>
            let oa := oSeqR[i.val]!; let ob := oSeqR[i.val + 1]!
            ⟨oa, ob, Online.mkOO oa ob, true, 0⟩)
         (r.1.map toKBFKey, r.2.map toKBBBase)) := by
      intro gR oD; by_cases h0 : gR = 0
      · simp [h0]
      · simp only [h0, beq_iff_eq, ↓reduceIte, oSharedLp_eq]
        have hs : (#[toKBVKey oD] ++ Array.replicate (gR - 1) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3)).push (toKBVKey (Online.oSharedLp 1 gbN)) =
            ((#[oD] ++ Array.replicate (gR - 1) (Online.mkV0 Online.tO3)).push (Online.oSharedLp 1 gbN)).map toKBVKey := by
          rw [Array.map_push, Array.map_append, Array.map_replicate,
              show toKBVKey (Online.mkV0 Online.tO3) = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3 from rfl,
              show (#[oD]).map toKBVKey = #[toKBVKey oD] by simp]
        rw [hs]; refine Prod.ext ?_ ?_
        · apply Array.ext; · simp
          intro i _ _
          let oSeqR := (#[oD] ++ Array.replicate (gR - 1) (Online.mkV0 Online.tO3)).push (Online.oSharedLp 1 gbN)
          have hgi0 : (oSeqR.map toKBVKey).getD i default = toKBVKey (oSeqR.getD i default) :=
            array_getD_map_def toKBVKey hdefV oSeqR i
          have hgi1 : (oSeqR.map toKBVKey).getD (i + 1) default = toKBVKey (oSeqR.getD (i + 1) default) :=
            array_getD_map_def toKBVKey hdefV oSeqR (i + 1)
          have hri0 : oSeqR[i]! = oSeqR.getD i default := (array_getD_eq_getBang oSeqR i).symm
          have hri1 : oSeqR[i + 1]! = oSeqR.getD (i + 1) default := (array_getD_eq_getBang oSeqR (i + 1)).symm
          dsimp only
          rw [Array.getElem_ofFn, Array.getElem_map, Array.getElem_ofFn]
          dsimp only
          rw [hgi0, hgi1, hri0, hri1, mkOO_eq]
          have h1 : (if i = 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_LP_D (.vtx (toKBVKey oD)) else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (.vtx (toKBVKey (oSeqR.getD i default)))) =
              toKBEKey (if i = 0 then Online.mkE1 Online.tSO_LP_D (.vtx oD) else Online.mkE1 Online.tSO_in (.vtx (oSeqR.getD i default))) := by
            by_cases h0' : i = 0 <;> simp only [h0', ↓reduceIte] <;> rfl
          have h2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if i + 1 = gR then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in) (.vtx (toKBVKey (oSeqR.getD (i + 1) default))) =
              toKBEKey (Online.mkE1 (if i + 1 = gR then Online.tSO_R else Online.tSO_in) (.vtx (oSeqR.getD (i + 1) default))) := by
            by_cases h1' : i + 1 = gR <;> simp only [h1', ↓reduceIte] <;> rfl
          rw [h1, h2]
          exact canonFKey_eq _ ⟨_, some _, _⟩ ⟨_, some _, _⟩ ⟨_, some _, _⟩
        · apply Array.ext; · simp
          intro i _ _
          let oSeqR := (#[oD] ++ Array.replicate (gR - 1) (Online.mkV0 Online.tO3)).push (Online.oSharedLp 1 gbN)
          dsimp only
          rw [Array.getElem_ofFn, Array.getElem_map, Array.getElem_ofFn]
          dsimp only
          rw [array_getD_map_def toKBVKey hdefV oSeqR i, array_getD_map_def toKBVKey hdefV oSeqR (i + 1),
              (array_getD_eq_getBang oSeqR i).symm, (array_getD_eq_getBang oSeqR (i + 1)).symm, mkOO_eq]; rfl
    have hL' := hL sig.gL (if sig.gL == 0 then Online.oSharedLp gbP 3 else Online.mkV0 Online.tO_LA)
    have hR' := hR sig.gR (if sig.gR == 0 then Online.oSharedLp 3 gbN else Online.mkV0 Online.tO_LD)
    clear hL hR
    have hL'' : (if sig.gL == 0 then ((#[] : Array FKey), (#[] : Array BBase)) else _) = _ := hL'
    have hR'' : (if sig.gR == 0 then ((#[] : Array FKey), (#[] : Array BBase)) else _) = _ := hR'
    dsimp only at hL'' hR'' ⊢
    simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hL'', hR'']
    simp only [Array.map_append, Array.map_push]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    by_cases hgl : (sig.gL == 0 && sig.gR == 0) = true <;> simp [toKBBBase] <;> split_ifs <;> rfl

theorem mkSDDFace_eq (p : Online.AutoParams) (sig : Online.DPState)
    (tL tR : Online.VKey) (tagL tagR : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) (toKBDPState sig) (toKBVKey tL) (toKBVKey tR) tagL tagR =
      toKBFKey (Online.mkSDDFace p sig tL tR tagL tagR) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace Online.mkSDDFace toKBAutoParams
  have hfc : ∀ (v : Online.VKey) (e : Option Online.EKey) (s : Int),
      ({ v := toKBVKey v, e := e.map toKBEKey, sgn := s } : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) = toKBFCorner ⟨v, e, s⟩ :=
    fun _ _ _ => rfl
  simp only [cmpVKey_eq, beq_of_inj toKBVKey_inj, dpState_sv_eq, dpState_svStd_eq, sdKeyLp_eq, sdKeyStd_eq]
  by_cases ha : (p.a == 1) = true
  · simp only [ha, ↓reduceIte]
    rw [← canonFKey_eq]; congr 1; dsimp only [toKBFCorner]; split_ifs <;> rfl
  · have haf := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.false_eq_true, ↓reduceIte]
    rw [← canonFKey_eq]; congr 1

theorem mkSSOFace_eq (p : Online.AutoParams) (s1 s2 : Online.DPState) (gb1R gb2L : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSSOFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) gb1R gb2L =
      toKBFKey (Online.mkSSOFace p s1 s2 gb1R gb2L) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSSOFace Online.mkSSOFace toKBAutoParams
  simp only [oSharedLp_eq, oSharedStd_eq, ssKeyLp_eq, ssKeyStd_eq, dpState_sv_eq, dpState_svStd_eq,
    soKeyLp_eq, soKeyStd_eq]
  have hg1 : (toKBDPState s1).g = s1.g := rfl
  have hg2 : (toKBDPState s2).g = s2.g := rfl
  simp only [hg1, hg2]
  by_cases ha : (p.a == 1) = true
  · simp only [ha, ↓reduceIte]
    rw [← canonFKey_eq]; rfl
  · have haf := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.false_eq_true, ↓reduceIte]
    rw [← canonFKey_eq]; congr 1

theorem mkDSSFace_eq (p : Online.AutoParams) (s1 s2 : Online.DPState)
    (tau : Online.VKey) (ekSS : Online.EKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2)
      (toKBVKey tau) (toKBEKey ekSS) =
      toKBFKey (Online.mkDSSFace p s1 s2 tau ekSS) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace Online.mkDSSFace toKBAutoParams
  have hfc : ∀ (v : Online.VKey) (e : Option Online.EKey) (s : Int),
      ({ v := toKBVKey v, e := e.map toKBEKey, sgn := s } : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) = toKBFCorner ⟨v, e, s⟩ :=
    fun _ _ _ => rfl
  simp only [dpState_sv_eq, dpState_svStd_eq, sdKeyLp_eq, sdKeyStd_eq]
  by_cases ha : (p.a == 1) = true <;>
    (simp only [ha, ↓reduceIte, Bool.false_eq_true,
      show ∀ (x : Online.EKey), some (toKBEKey x) = (some x).map toKBEKey from fun _ => rfl, hfc];
     exact canonFKey_eq _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩)

def nkMkDDDFace (a : Nat) (t0 t1 t2 : Online.VKey) : Online.FKey :=
  if a == 1 then
    let mkDD (x y : Online.VKey) : Option Online.EKey × Int :=
      let lo := if Online.cmpVKey x y == .gt then y else x
      let hi := if Online.cmpVKey x y == .gt then x else y
      (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)),
        if x == y then 0 else if Online.cmpVKey x y == .lt then 1 else -1)
    let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
    Online.canonFKey Online.tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
  else Online.canonFKey Online.tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩

theorem mkDDDFace_eq (a : Nat) (t0 t1 t2 : Online.VKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace a (toKBVKey t0) (toKBVKey t1) (toKBVKey t2) =
      toKBFKey (nkMkDDDFace a t0 t1 t2) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace nkMkDDDFace
  by_cases ha : (a == 1) = true
  · simp only [ha, ↓reduceIte, cmpVKey_eq, beq_of_inj toKBVKey_inj]
    rw [← canonFKey_eq]; congr 1 <;> (dsimp only [toKBFCorner]; split_ifs <;> rfl)
  · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]
    exact canonFKey_eq _ ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩

theorem buildEar1StdShape_eq (p : Online.AutoParams) (s1 s2 : Online.DPState) (gT : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) gT =
      toKBEar1Shape (Online.buildEar1StdShape p s1 s2 gT) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape Online.buildEar1StdShape toKBAutoParams
  dsimp only
  have hg1 : (toKBDPState s1).g = s1.g := rfl
  have hg2 : (toKBDPState s2).g = s2.g := rfl
  have hx1 : (toKBDPState s1).xb = s1.xb := rfl
  have hx2 : (toKBDPState s2).xb = s2.xb := rfl
  have hgb1 : (toKBDPState s1).gbStd = s1.gbStd := rfl
  have hgb2 : (toKBDPState s2).gbStd = s2.gbStd := rfl
  simp only [hgb1, hgb2, hg1, hg2, hx1, hx2]
  have hsvT : (if (p.etp == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tS_EAR gT else (⟨false, 0, gT, 0, 0⟩ : DPState).svStd) =
      toKBVKey (if (p.etp == 1) = true then Online.mkV1 Online.tS_EAR gT else (⟨false, 0, gT, 0, 0⟩ : Online.DPState).svStd) := by
    by_cases h : (p.etp == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl
  have hekL : (if (p.ees == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR_L (.int gT) (.int (min s1.xb 1))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd (toKBDPState s1) ⟨false, 0, gT, 0, 0⟩) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 Online.tSS_EAR_L (.int gT) (.int (min s1.xb 1))
        else Online.ssKeyStd s1 ⟨false, 0, gT, 0, 0⟩) := by
    by_cases h : (p.ees == 1) = true
    · simp only [h, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact ssKeyStd_eq s1 ⟨false, 0, gT, 0, 0⟩
  have hekR : (if (p.ees == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR_R (.int gT) (.int (min s2.xb 1))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd ⟨false, 0, gT, 0, 0⟩ (toKBDPState s2)) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 Online.tSS_EAR_R (.int gT) (.int (min s2.xb 1))
        else Online.ssKeyStd ⟨false, 0, gT, 0, 0⟩ s2) := by
    by_cases h : (p.ees == 1) = true
    · simp only [h, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact ssKeyStd_eq ⟨false, 0, gT, 0, 0⟩ s2
  have heTL : (if (p.ees == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TL (.int gT) (.vtx (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s1.gbStd (min gT 2)))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if gT == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) gT (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s1.gbStd (min gT 2))) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 Online.tSO_EAR_TL (.int gT) (.vtx (Online.oSharedStd s1.gbStd (min gT 2)))
        else Online.soKeyStd (if gT == 0 then Online.tSO_ss else Online.tSO_L) gT (Online.oSharedStd s1.gbStd (min gT 2))) := by
    by_cases h : (p.ees == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true, oSharedStd_eq, soKeyStd_eq] <;> rfl
  have heTR : (if (p.ees == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 (if gT == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TL else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_TR) (.int gT) (.vtx (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (min gT 2) s2.gbStd))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if gT == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) gT (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (min gT 2) s2.gbStd)) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 (if gT == 0 then Online.tSO_EAR_TL else Online.tSO_EAR_TR) (.int gT) (.vtx (Online.oSharedStd (min gT 2) s2.gbStd))
        else Online.soKeyStd (if gT == 0 then Online.tSO_ss else Online.tSO_R) gT (Online.oSharedStd (min gT 2) s2.gbStd)) := by
    by_cases h : (p.ees == 1) = true <;> by_cases hg : (gT == 0) = true <;> simp only [h, hg, ↓reduceIte, Bool.false_eq_true, oSharedStd_eq, soKeyStd_eq] <;> rfl
  have hin : ∀ v, (if (p.ees == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR_IN (.int gT) (.vtx (toKBVKey v))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in gT (toKBVKey v)) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE2 Online.tSO_EAR_IN (.int gT) (.vtx v)
        else Online.soKeyStd Online.tSO_in gT v) := fun _ => by
    by_cases h : (p.ees == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl
  have hekSS : (if (p.ees == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR_ROOT (.int gT) (.int (min s1.xb 1)) (.int (min s2.xb 1))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd (toKBDPState s1) (toKBDPState s2)) =
      toKBEKey (if (p.ees == 1) = true then Online.mkE3 Online.tSS_EAR_ROOT (.int gT) (.int (min s1.xb 1)) (.int (min s2.xb 1))
        else Online.ssKeyStd s1 s2) := by
    by_cases h : (p.ees == 1) = true
    · simp only [h, ↓reduceIte]; rfl
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, ssKeyStd_eq]
  rw [hsvT, hekSS, hekL, hekR, heTL, heTR]
  simp only [dpState_svStd_eq, oSharedStd_eq, soKeyStd_eq]
  rw [show (⟨false, 0, gT, 0, 0⟩ : DPState) = toKBDPState ⟨false, 0, gT, 0, 0⟩ from rfl]
  rw [sooFanStd_eq _ ⟨false, 0, gT, 0, 0⟩ s1.gbStd s2.gbStd _ _ _ _ hin]
  unfold toKBEar1Shape
  rw [Array.map_append]
  congr 1
  rw [show ∀ (a b c : Online.FKey), (#[a, b, c]).map toKBFKey = #[toKBFKey a, toKBFKey b, toKBFKey c] by
    intro a b c; simp]
  simp only [show ∀ (x : Online.EKey), some (toKBEKey x) = (some x).map toKBEKey from fun _ => rfl]
  rw [← canonFKey_eq, ← canonFKey_eq, ← canonFKey_eq]
  rfl

theorem buildEar2Shape_eq (p : Online.AutoParams) (s1 s2 : Online.DPState) (kindTag gT gM : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) kindTag gT gM =
      toKBEar2Shape (Online.buildEar2Shape p s1 s2 kindTag gT gM) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape Online.buildEar2Shape toKBAutoParams
  dsimp only
  have hx1 : (toKBDPState s1).xb = s1.xb := rfl
  have hx2 : (toKBDPState s2).xb = s2.xb := rfl
  have hsT : ({ isLp := false, xb := 0, g := gT, gL := 0, gR := 0 } : DPState) = toKBDPState ⟨false, 0, gT, 0, 0⟩ := rfl
  have hsM : ({ isLp := false, xb := 0, g := gM, gL := 0, gR := 0 } : DPState) = toKBDPState ⟨false, 0, gM, 0, 0⟩ := rfl
  simp only [hsT, hsM, dpState_svStd_eq, dpState_gbStd_eq, oSharedStd_eq, ssKeyStd_eq, hx1, hx2]
  have hsvT : (if (p.e2tp == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tS_EAR2_T gT else toKBVKey (⟨false, 0, gT, 0, 0⟩ : Online.DPState).svStd) =
      toKBVKey (if (p.e2tp == 1) = true then Online.mkV1 Online.tS_EAR2_T gT else (⟨false, 0, gT, 0, 0⟩ : Online.DPState).svStd) := by
    by_cases h : (p.e2tp == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]; rfl
  have hsvM : (if (p.e2tp == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tS_EAR2_M gM else toKBVKey (⟨false, 0, gM, 0, 0⟩ : Online.DPState).svStd) =
      toKBVKey (if (p.e2tp == 1) = true then Online.mkV1 Online.tS_EAR2_M gM else (⟨false, 0, gM, 0, 0⟩ : Online.DPState).svStd) := by
    by_cases h : (p.e2tp == 1) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]; rfl
  have hekRoot : (if (p.e2es == 0) = true then toKBEKey (Online.ssKeyStd s1 s2)
      else if (p.e2es == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_ROOT
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE5 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_ROOT (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat)) (.int (min s2.xb 1 : Nat))) =
      toKBEKey (if (p.e2es == 0) = true then Online.ssKeyStd s1 s2
        else if (p.e2es == 1) = true then Online.mkE0 Online.tSS_EAR2_ROOT
        else Online.mkE5 Online.tSS_EAR2_ROOT (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat)) (.int (min s2.xb 1 : Nat))) := by
    by_cases h0 : (p.e2es == 0) = true <;> by_cases h1 : (p.e2es == 1) = true <;> simp only [h0, h1, ↓reduceIte, Bool.false_eq_true] <;> rfl
  have hekMid : (if (p.e2es == 0) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_p2 (.tag kindTag)
      else if (p.e2es == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_MID
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_MID (.int gT) (.int gM) (.tag kindTag)) =
      toKBEKey (if (p.e2es == 0) = true then Online.mkE1 Online.tSS_p2 (.tag kindTag)
        else if (p.e2es == 1) = true then Online.mkE0 Online.tSS_EAR2_MID
        else Online.mkE3 Online.tSS_EAR2_MID (.int gT) (.int gM) (.tag kindTag)) := by
    by_cases h0 : (p.e2es == 0) = true <;> by_cases h1 : (p.e2es == 1) = true <;> simp only [h0, h1, ↓reduceIte, Bool.false_eq_true] <;> rfl
  rw [hsvT, hsvM, hekRoot, hekMid]
  have hTL : ∀ o, (if p.e2es == 0 then toKBEKey (Online.soKeyStd Online.tSO_L gT o)
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TL (.vtx (toKBVKey o))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if p.e2es == 0 then Online.soKeyStd Online.tSO_L gT o
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TL (.vtx o)
        else Online.mkE4 Online.tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx o)) := fun _ => by split_ifs <;> rfl
  have hTR : ∀ o, (if p.e2es == 0 then toKBEKey (Online.soKeyStd Online.tSO_R gT o)
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TR (.vtx (toKBVKey o))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if p.e2es == 0 then Online.soKeyStd Online.tSO_R gT o
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TR (.vtx o)
        else Online.mkE4 Online.tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx o)) := fun _ => by split_ifs <;> rfl
  have hML : ∀ o, (if p.e2es == 0 then toKBEKey (Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_L) gM o)
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_M0 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_ML) (.vtx (toKBVKey o))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_M0 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if p.e2es == 0 then Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_L) gM o
        else if p.e2es == 1 then Online.mkE1 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (.vtx o)
        else Online.mkE4 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx o)) := fun _ => by split_ifs <;> rfl
  have hMR : ∀ o, (if p.e2es == 0 then toKBEKey (Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_R) gM o)
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 (if gM == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_M0 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MR) (.vtx (toKBVKey o))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 (if gM == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_M0 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if p.e2es == 0 then Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_R) gM o
        else if p.e2es == 1 then Online.mkE1 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (.vtx o)
        else Online.mkE4 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx o)) := fun _ => by split_ifs <;> rfl
  have hinT : ∀ v, (if p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in gT (toKBVKey v)
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TIN (.vtx (toKBVKey v))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey v))) =
      toKBEKey (if p.e2es == 0 then Online.soKeyStd Online.tSO_in gT v
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TIN (.vtx v)
        else Online.mkE4 Online.tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx v)) := fun _ => by split_ifs <;> rfl
  have hinM : ∀ v, (if p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in gM (toKBVKey v)
      else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MIN (.vtx (toKBVKey v))
      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey v))) =
      toKBEKey (if p.e2es == 0 then Online.soKeyStd Online.tSO_in gM v
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_MIN (.vtx v)
        else Online.mkE4 Online.tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx v)) := fun _ => by split_ifs <;> rfl
  by_cases hk : (kindTag == Online.t2L) = true
  · simp only [hk, show (kindTag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2L) = true from hk, ↓reduceIte]
    have h1 : (if p.e2es == 0 then toKBEKey (Online.ssKeyStd s1 ⟨false, 0, gT, 0, 0⟩)
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_TW (.int (min s1.xb 1 : Nat))
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_1T (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat))) =
        toKBEKey (if p.e2es == 0 then Online.ssKeyStd s1 ⟨false, 0, gT, 0, 0⟩
          else if p.e2es == 1 then Online.mkE1 Online.tSS_EAR2_TW (.int (min s1.xb 1 : Nat))
          else Online.mkE4 Online.tSS_EAR2_1T (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat))) := by split_ifs <;> rfl
    have h2 : (if p.e2es == 0 then toKBEKey (Online.ssKeyStd ⟨false, 0, gT, 0, 0⟩ ⟨false, 0, gM, 0, 0⟩)
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_TM
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_TM (.int gT) (.int gM) (.tag kindTag)) =
        toKBEKey (if p.e2es == 0 then Online.ssKeyStd ⟨false, 0, gT, 0, 0⟩ ⟨false, 0, gM, 0, 0⟩
          else if p.e2es == 1 then Online.mkE0 Online.tSS_EAR2_TM
          else Online.mkE3 Online.tSS_EAR2_TM (.int gT) (.int gM) (.tag kindTag)) := by split_ifs <;> rfl
    have h3 : (if p.e2es == 0 then toKBEKey (Online.ssKeyStd ⟨false, 0, gM, 0, 0⟩ s2)
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_MW (.int (min s2.xb 1 : Nat))
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_M2 (.int gT) (.int gM) (.tag kindTag) (.int (min s2.xb 1 : Nat))) =
        toKBEKey (if p.e2es == 0 then Online.ssKeyStd ⟨false, 0, gM, 0, 0⟩ s2
          else if p.e2es == 1 then Online.mkE1 Online.tSS_EAR2_MW (.int (min s2.xb 1 : Nat))
          else Online.mkE4 Online.tSS_EAR2_M2 (.int gT) (.int gM) (.tag kindTag) (.int (min s2.xb 1 : Nat))) := by split_ifs <;> rfl
    have hfk : ∀ (tg : Nat) (v0 v1 v2 : Online.VKey) (e0 e1 e2 : Online.EKey) (s0 s1 s2 : Int),
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tg ⟨toKBVKey v0, some (toKBEKey e0), s0⟩
          ⟨toKBVKey v1, some (toKBEKey e1), s1⟩ ⟨toKBVKey v2, some (toKBEKey e2), s2⟩ =
        toKBFKey (Online.canonFKey tg ⟨v0, some e0, s0⟩ ⟨v1, some e1, s1⟩ ⟨v2, some e2, s2⟩) :=
      fun tg v0 v1 v2 e0 e1 e2 s0 s1 s2 => canonFKey_eq tg ⟨v0, some e0, s0⟩ ⟨v1, some e1, s1⟩ ⟨v2, some e2, s2⟩
    have hE := fun (tg : Nat) (g : Nat) (tg1 : Nat) (o : Online.VKey) =>
      show (if (p.e2es == 0) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd tg g (toKBVKey o)
        else if (p.e2es == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tg1 (.vtx (toKBVKey o))
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tg1 (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if (p.e2es == 0) = true then Online.soKeyStd tg g o
        else if (p.e2es == 1) = true then Online.mkE1 tg1 (.vtx o)
        else Online.mkE4 tg1 (.int gT) (.int gM) (.tag kindTag) (.vtx o)) from by
        by_cases h0 : (p.e2es == 0) = true
        · simp only [h0, ↓reduceIte, soKeyStd_eq]
        · have h0f := Bool.eq_false_iff.mpr h0
          by_cases h1' : (p.e2es == 1) = true
          · simp only [h0f, h1', Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [h0f, Bool.eq_false_iff.mpr h1', Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h1, h2, h3,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TL = Online.tSO_EAR2_TL from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TR = Online.tSO_EAR2_TR from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_M0 = Online.tSO_EAR2_M0 from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_ML = Online.tSO_EAR2_ML from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MR = Online.tSO_EAR2_MR from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L = Online.tSO_L from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R = Online.tSO_R from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss = Online.tSO_ss from rfl]
    rw [hE Online.tSO_L gT Online.tSO_EAR2_TL (Online.oSharedStd s1.gbStd (min gT 2)),
        hE Online.tSO_R gT Online.tSO_EAR2_TR (Online.oSharedStd (min gT 2) (min gM 2)),
        hE (if gM == 0 then Online.tSO_ss else Online.tSO_L) gM (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (Online.oSharedStd (min gT 2) (min gM 2)),
        hE (if gM == 0 then Online.tSO_ss else Online.tSO_R) gM (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (Online.oSharedStd (min gM 2) s2.gbStd)]
    have hT := sooFanStd_eq
      (if p.e2tp == 1 then Online.mkV1 Online.tS_EAR2_T gT else (⟨false, 0, gT, 0, 0⟩ : Online.DPState).svStd)
      ⟨false, 0, gT, 0, 0⟩ s1.gbStd (min gM 2)
      (if p.e2es == 0 then Online.soKeyStd Online.tSO_L gT (Online.oSharedStd s1.gbStd (min gT 2))
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TL (.vtx (Online.oSharedStd s1.gbStd (min gT 2)))
        else Online.mkE4 Online.tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx (Online.oSharedStd s1.gbStd (min gT 2))))
      (if p.e2es == 0 then Online.soKeyStd Online.tSO_R gT (Online.oSharedStd (min gT 2) (min gM 2))
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TR (.vtx (Online.oSharedStd (min gT 2) (min gM 2)))
        else Online.mkE4 Online.tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx (Online.oSharedStd (min gT 2) (min gM 2))))
      (fun o => if p.e2es == 0 then Online.soKeyStd Online.tSO_in gT o
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TIN (.vtx o)
        else Online.mkE4 Online.tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx o))
      (fun o => if p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in gT o
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TIN (.vtx o)
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx o))
      (fun o => by
        by_cases h0 : (p.e2es == 0) = true
        · simp only [h0, ↓reduceIte, soKeyStd_eq]; rfl
        · have h0f := Bool.eq_false_iff.mpr h0
          by_cases h1' : (p.e2es == 1) = true
          · simp only [h0f, h1', Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [h0f, Bool.eq_false_iff.mpr h1', Bool.false_eq_true, ↓reduceIte]; rfl)
    have hM := sooFanStd_eq
      (if p.e2tp == 1 then Online.mkV1 Online.tS_EAR2_M gM else (⟨false, 0, gM, 0, 0⟩ : Online.DPState).svStd)
      ⟨false, 0, gM, 0, 0⟩ (min gT 2) s2.gbStd
      (if p.e2es == 0 then Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_L) gM (Online.oSharedStd (min gT 2) (min gM 2))
        else if p.e2es == 1 then Online.mkE1 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (.vtx (Online.oSharedStd (min gT 2) (min gM 2)))
        else Online.mkE4 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx (Online.oSharedStd (min gT 2) (min gM 2))))
      (if p.e2es == 0 then Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_R) gM (Online.oSharedStd (min gM 2) s2.gbStd)
        else if p.e2es == 1 then Online.mkE1 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (.vtx (Online.oSharedStd (min gM 2) s2.gbStd))
        else Online.mkE4 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx (Online.oSharedStd (min gM 2) s2.gbStd)))
      (fun o => if p.e2es == 0 then Online.soKeyStd Online.tSO_in gM o
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_MIN (.vtx o)
        else Online.mkE4 Online.tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx o))
      (fun o => if p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in gM o
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MIN (.vtx o)
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx o))
      (fun o => by
        by_cases h0 : (p.e2es == 0) = true
        · simp only [h0, ↓reduceIte, soKeyStd_eq]; rfl
        · have h0f := Bool.eq_false_iff.mpr h0
          by_cases h1' : (p.e2es == 1) = true
          · simp only [h0f, h1', Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [h0f, Bool.eq_false_iff.mpr h1', Bool.false_eq_true, ↓reduceIte]; rfl)
    rw [hT, hM]
    unfold toKBEar2Shape
    simp only [Array.map_append, List.map_toArray, List.map_cons, List.map_nil,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS = Online.tSSS from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO = Online.tSSO from rfl, hfk, soKeyStd_eq]
    congr 1
  · have hkf := Bool.eq_false_iff.mpr hk
    simp only [hkf, show (kindTag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2L) = false from hkf, Bool.false_eq_true, ↓reduceIte]
    have h1 : (if p.e2es == 0 then toKBEKey (Online.ssKeyStd s1 ⟨false, 0, gM, 0, 0⟩)
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_MW (.int (min s1.xb 1 : Nat))
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_1M (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat))) =
        toKBEKey (if p.e2es == 0 then Online.ssKeyStd s1 ⟨false, 0, gM, 0, 0⟩
          else if p.e2es == 1 then Online.mkE1 Online.tSS_EAR2_MW (.int (min s1.xb 1 : Nat))
          else Online.mkE4 Online.tSS_EAR2_1M (.int gT) (.int gM) (.tag kindTag) (.int (min s1.xb 1 : Nat))) := by split_ifs <;> rfl
    have h2 : (if p.e2es == 0 then toKBEKey (Online.ssKeyStd ⟨false, 0, gM, 0, 0⟩ ⟨false, 0, gT, 0, 0⟩)
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_TM
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE3 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_MT (.int gT) (.int gM) (.tag kindTag)) =
        toKBEKey (if p.e2es == 0 then Online.ssKeyStd ⟨false, 0, gM, 0, 0⟩ ⟨false, 0, gT, 0, 0⟩
          else if p.e2es == 1 then Online.mkE0 Online.tSS_EAR2_TM
          else Online.mkE3 Online.tSS_EAR2_MT (.int gT) (.int gM) (.tag kindTag)) := by split_ifs <;> rfl
    have h3 : (if p.e2es == 0 then toKBEKey (Online.ssKeyStd ⟨false, 0, gT, 0, 0⟩ s2)
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_TW (.int (min s2.xb 1 : Nat))
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSS_EAR2_T2 (.int gT) (.int gM) (.tag kindTag) (.int (min s2.xb 1 : Nat))) =
        toKBEKey (if p.e2es == 0 then Online.ssKeyStd ⟨false, 0, gT, 0, 0⟩ s2
          else if p.e2es == 1 then Online.mkE1 Online.tSS_EAR2_TW (.int (min s2.xb 1 : Nat))
          else Online.mkE4 Online.tSS_EAR2_T2 (.int gT) (.int gM) (.tag kindTag) (.int (min s2.xb 1 : Nat))) := by split_ifs <;> rfl
    have hfk : ∀ (tg : Nat) (v0 v1 v2 : Online.VKey) (e0 e1 e2 : Online.EKey) (s0 s1 s2 : Int),
        DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tg ⟨toKBVKey v0, some (toKBEKey e0), s0⟩
          ⟨toKBVKey v1, some (toKBEKey e1), s1⟩ ⟨toKBVKey v2, some (toKBEKey e2), s2⟩ =
        toKBFKey (Online.canonFKey tg ⟨v0, some e0, s0⟩ ⟨v1, some e1, s1⟩ ⟨v2, some e2, s2⟩) :=
      fun tg v0 v1 v2 e0 e1 e2 s0 s1 s2 => canonFKey_eq tg ⟨v0, some e0, s0⟩ ⟨v1, some e1, s1⟩ ⟨v2, some e2, s2⟩
    have hE := fun (tg : Nat) (g : Nat) (tg1 : Nat) (o : Online.VKey) =>
      show (if (p.e2es == 0) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd tg g (toKBVKey o)
        else if (p.e2es == 1) = true then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 tg1 (.vtx (toKBVKey o))
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 tg1 (.int gT) (.int gM) (.tag kindTag) (.vtx (toKBVKey o))) =
      toKBEKey (if (p.e2es == 0) = true then Online.soKeyStd tg g o
        else if (p.e2es == 1) = true then Online.mkE1 tg1 (.vtx o)
        else Online.mkE4 tg1 (.int gT) (.int gM) (.tag kindTag) (.vtx o)) from by
        by_cases h0 : (p.e2es == 0) = true
        · simp only [h0, ↓reduceIte, soKeyStd_eq]
        · have h0f := Bool.eq_false_iff.mpr h0
          by_cases h1' : (p.e2es == 1) = true
          · simp only [h0f, h1', Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [h0f, Bool.eq_false_iff.mpr h1', Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h1, h2, h3,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_M0 = Online.tSO_EAR2_M0 from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_ML = Online.tSO_EAR2_ML from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MR = Online.tSO_EAR2_MR from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TL = Online.tSO_EAR2_TL from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TR = Online.tSO_EAR2_TR from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L = Online.tSO_L from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R = Online.tSO_R from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss = Online.tSO_ss from rfl]
    rw [hE (if gM == 0 then Online.tSO_ss else Online.tSO_L) gM (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (Online.oSharedStd s1.gbStd (min gM 2)),
        hE (if gM == 0 then Online.tSO_ss else Online.tSO_R) gM (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (Online.oSharedStd (min gM 2) (min gT 2)),
        hE Online.tSO_L gT Online.tSO_EAR2_TL (Online.oSharedStd (min gM 2) (min gT 2)),
        hE Online.tSO_R gT Online.tSO_EAR2_TR (Online.oSharedStd (min gT 2) s2.gbStd)]
    have hM := sooFanStd_eq
      (if p.e2tp == 1 then Online.mkV1 Online.tS_EAR2_M gM else (⟨false, 0, gM, 0, 0⟩ : Online.DPState).svStd)
      ⟨false, 0, gM, 0, 0⟩ s1.gbStd (min gT 2)
      (if p.e2es == 0 then Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_L) gM (Online.oSharedStd s1.gbStd (min gM 2))
        else if p.e2es == 1 then Online.mkE1 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (.vtx (Online.oSharedStd s1.gbStd (min gM 2)))
        else Online.mkE4 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx (Online.oSharedStd s1.gbStd (min gM 2))))
      (if p.e2es == 0 then Online.soKeyStd (if gM == 0 then Online.tSO_ss else Online.tSO_R) gM (Online.oSharedStd (min gM 2) (min gT 2))
        else if p.e2es == 1 then Online.mkE1 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (.vtx (Online.oSharedStd (min gM 2) (min gT 2)))
        else Online.mkE4 (if gM == 0 then Online.tSO_EAR2_M0 else Online.tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx (Online.oSharedStd (min gM 2) (min gT 2))))
      (fun o => if p.e2es == 0 then Online.soKeyStd Online.tSO_in gM o
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_MIN (.vtx o)
        else Online.mkE4 Online.tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx o))
      (fun o => if p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in gM o
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MIN (.vtx o)
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx o))
      (fun o => by
        by_cases h0 : (p.e2es == 0) = true
        · simp only [h0, ↓reduceIte, soKeyStd_eq]; rfl
        · have h0f := Bool.eq_false_iff.mpr h0
          by_cases h1' : (p.e2es == 1) = true
          · simp only [h0f, h1', Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [h0f, Bool.eq_false_iff.mpr h1', Bool.false_eq_true, ↓reduceIte]; rfl)
    have hT := sooFanStd_eq
      (if p.e2tp == 1 then Online.mkV1 Online.tS_EAR2_T gT else (⟨false, 0, gT, 0, 0⟩ : Online.DPState).svStd)
      ⟨false, 0, gT, 0, 0⟩ (min gM 2) s2.gbStd
      (if p.e2es == 0 then Online.soKeyStd Online.tSO_L gT (Online.oSharedStd (min gM 2) (min gT 2))
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TL (.vtx (Online.oSharedStd (min gM 2) (min gT 2)))
        else Online.mkE4 Online.tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx (Online.oSharedStd (min gM 2) (min gT 2))))
      (if p.e2es == 0 then Online.soKeyStd Online.tSO_R gT (Online.oSharedStd (min gT 2) s2.gbStd)
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TR (.vtx (Online.oSharedStd (min gT 2) s2.gbStd))
        else Online.mkE4 Online.tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx (Online.oSharedStd (min gT 2) s2.gbStd)))
      (fun o => if p.e2es == 0 then Online.soKeyStd Online.tSO_in gT o
        else if p.e2es == 1 then Online.mkE1 Online.tSO_EAR2_TIN (.vtx o)
        else Online.mkE4 Online.tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx o))
      (fun o => if p.e2es == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in gT o
        else if p.e2es == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TIN (.vtx o)
        else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkE4 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx o))
      (fun o => by
        by_cases h0 : (p.e2es == 0) = true
        · simp only [h0, ↓reduceIte, soKeyStd_eq]; rfl
        · have h0f := Bool.eq_false_iff.mpr h0
          by_cases h1' : (p.e2es == 1) = true
          · simp only [h0f, h1', Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [h0f, Bool.eq_false_iff.mpr h1', Bool.false_eq_true, ↓reduceIte]; rfl)
    rw [hM, hT]
    unfold toKBEar2Shape
    simp only [Array.map_append, List.map_toArray, List.map_cons, List.map_nil,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS = Online.tSSS from rfl,
      show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO = Online.tSSO from rfl, hfk, soKeyStd_eq]
    congr 1

private theorem cmpNatArrAux_eq (a b : Array Nat) (i : Nat) (ha : i ≤ a.size) (hb : i ≤ b.size) :
    DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux a b i = Online.cmpNatArrAux a b i := by
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux Online.cmpNatArrAux
  by_cases h1 : i < a.size
  · by_cases h2 : i < b.size
    · simp only [h1, h2, ↓reduceDIte]; unfold Online.cmpThen Online.cmpNat
      split_ifs
      · rfl
      · rfl
      · exact cmpNatArrAux_eq a b (i + 1) (by omega) (by omega)
    · simp only [h1, h2, ↓reduceDIte]; unfold Online.cmpNat; split_ifs <;> first | rfl | omega
  · simp only [h1, ↓reduceDIte]; unfold Online.cmpNat; by_cases h2 : i < b.size <;> simp only [h2] <;> split_ifs <;> first | rfl | omega
termination_by a.size - i

private theorem canonAutVec_eq (auts : Array (Array Nat)) (v : Array Nat) :
    DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.canonAutVec auts v = Online.canonAutVec auts v := by
  unfold DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.canonAutVec Online.canonAutVec
  congr 1; funext best p
  change (if DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.cmpNatArrAux _ _ 0 == .lt then _ else _) =
    (if Online.cmpNatArrAux _ _ 0 == .lt then _ else _)
  rw [cmpNatArrAux_eq _ _ 0 (Nat.zero_le _) (Nat.zero_le _)]

private theorem compositions_eq (n k : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.compositions n k = Online.compositions n k := by
  induction k generalizing n with
  | zero => unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.compositions Online.compositions; rfl
  | succ k' ih =>
    cases k' with
    | zero => unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.compositions Online.compositions; rfl
    | succ k'' =>
      rw [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.compositions, Online.compositions]
      congr 1; funext acc x; rw [ih (n - x)]
      all_goals exact Nat.succ_ne_zero k''

private theorem opCatalog_to_opCoreCatalog (d : Nat) :
    (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog d).size = (Online.opCatalog d).size ∧
    ∀ i < (Online.opCatalog d).size,
      let g1 := (DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog d).getD i default
      let g2 := (Online.opCatalog d)[i]!
      g1.d = g2.d ∧ g1.bVec = g2.bVec ∧ g1.jVec = g2.jVec ∧
      g1.ddd = g2.ddd ∧ g1.adj = g2.adj ∧ g1.auts = g2.auts := by
  match d with
  | 2 => refine ⟨rfl, fun i hi => by have hi' : i < 1 := hi; interval_cases i; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | 3 => refine ⟨rfl, fun i hi => by have hi' : i < 2 := hi; interval_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | 4 => refine ⟨rfl, fun i hi => by have hi' : i < 4 := hi; interval_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | 0 | 1 | _ + 5 => exact ⟨rfl, fun _ h => by cases h⟩

theorem enumerateIC_eq (p : Online.AutoParams) (fv kCore : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.enumerateIC (toKBAutoParams p) fv kCore =
      (Online.enumerateIC p fv kCore).map toKBICRow := by
  obtain ⟨hcatSz, hcatPt⟩ := opCatalog_to_opCoreCatalog p.d
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.enumerateIC Online.enumerateIC toKBAutoParams
  dsimp only; rw [hcatSz]
  have hdefV : toKBVKey default = default := rfl
  have hd4 : ∀ xs : Array Nat,
      (xs.foldl (fun (c : Int) m => if m == 4 then c + 1 else c) 0) =
      Int.ofNat (xs.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) 0) := by
    intro xs; rw [← Array.foldl_toList, ← Array.foldl_toList]
    have aux : ∀ (l : List Nat) (n : Nat),
        l.foldl (fun (c : Int) m => if m == 4 then c + 1 else c) (Int.ofNat n) =
        Int.ofNat (l.foldl (fun (c : Nat) m => if m == 4 then c + 1 else c) n) := by
      intro l; induction l with
      | nil => intro n; rfl
      | cons x rest ih => intro n; simp only [List.foldl_cons]; split_ifs <;> [exact ih (n + 1); exact ih n]
    exact aux xs.toList 0
  have hinner : ∀ (fv gIdx : Nat) (baseV minT : Array Nat) (deltas : Array (Array Nat))
      (g1 : DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.OPCoreGraph) (g2 : Online.OPGraph) (init : Array Online.ICRow),
      g1.bVec = g2.bVec → g1.ddd = g2.ddd → g1.adj = g2.adj → g1.auts = g2.auts →
      (deltas.foldl (init := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty (deltas.size + 4) (K := Array Nat), init.map toKBICRow))
        fun (seen, acc) delta =>
          let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
          let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
          let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
          let d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
          let okD4 := p.maxD4 < 0 || (d4Cnt : Int) ≤ p.maxD4
          let okAdj := p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
            allIdx p.d fun i =>
              if mRaw.getD i 0 ≥ 8 then (g1.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4 else true
          if !(okMax && okD4 && okAdj) then (seen, acc)
          else
            let canon := DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.canonAutVec g1.auts tVec
            if seen.map.contains canon then (seen, acc)
            else
              let seen' := seen.add canon
              if p.exclCore.any (fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', acc)
              else
                let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                let taus := mVec.map fun mv => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min mv p.degCap)
                let dddFs := g1.ddd.map fun (u, v, w) =>
                  DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDDD ⟨taus.getD u default, none, 0⟩
                    ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                (seen', acc.push ⟨fv, gIdx, canon, g1.bVec, mVec, taus, dddFs⟩)).2 =
      ((deltas.foldl (init := (Online.FastSet.empty (deltas.size + 4) (K := Array Nat), init))
        fun (seen, acc) delta =>
          let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
          let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
          let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
          let d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
          let okD4 := p.maxD4 < 0 || Int.ofNat d4Cnt ≤ p.maxD4
          let okAdj := p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
            IntStream.allIdx p.d fun i =>
              if mRaw.getD i 0 ≥ 8 then (g2.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4 else true
          if !(okMax && okD4 && okAdj) then (seen, acc)
          else
            let canon := Online.canonAutVec g2.auts tVec
            if seen.map.contains canon then (seen, acc)
            else
              let seen' := seen.add canon
              if p.exclCore.any (fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) then (seen', acc)
              else
                let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                let taus := mVec.map fun mv => Online.mkV1 Online.tD (min mv p.degCap)
                let dddFs := g2.ddd.map fun (u, v, w) =>
                  Online.canonFKey Online.tDDD ⟨taus.getD u default, none, 0⟩
                    ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                (seen', acc.push ⟨fv, gIdx, canon, g2.bVec, mVec, taus, dddFs⟩)).2).map toKBICRow := by
    intro fv gIdx baseV minT deltas g1 g2 init hbV hddd hadj hauts
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    refine (list_foldl_rel
      (fun (x : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet (Array Nat) × Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow)
           (y : Online.FastSet (Array Nat) × Array Online.ICRow) =>
        FastSetRel id y.1 x.1 ∧ x.2 = y.2.map toKBICRow)
      _ _ (fun ⟨s1, a1⟩ ⟨s2, a2⟩ delta ⟨hs, ha⟩ => ?_)
      deltas.toList _ _ ⟨fastSetRel_empty id _, rfl⟩).2
    dsimp only at hs ha; subst ha; dsimp only
    rw [hadj, hauts, hddd, hbV, allIdx_eq, canonAutVec_eq, hd4]
    have hlt2 : ∀ n : Nat, decide (Int.ofNat n < 2) = decide (n < 2) := fun n => by
      by_cases h : n < 2 <;> simp [h] <;> omega
    have hcont : s1.map.contains (Online.canonAutVec g2.auts (Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0)) =
        s2.map.contains (Online.canonAutVec g2.auts (Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0)) := by
      rw [fastSet_contains_iff s1 hs.wf2, nkFastSet_contains_iff s2 hs.wf1, hs.items_eq]
      simp
    rw [hlt2]
    set tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
    set mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
    set okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
    set d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
    set okD4 := decide (p.maxD4 < 0) || decide (Int.ofNat d4Cnt ≤ p.maxD4)
    set okAdj := p.twoD4AdjGe8 == 0 || decide (d4Cnt < 2) ||
      allIdx p.d fun i =>
        if mRaw.getD i 0 ≥ 8 then (g2.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4 else true
    set canon := Online.canonAutVec g2.auts tVec
    by_cases hok : (!(okMax && okD4 && okAdj)) = true
    · simp only [hok, ↓reduceIte]; exact ⟨hs, trivial⟩
    · have hokf : (!(okMax && okD4 && okAdj)) = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte]
      by_cases hmem : s2.map.contains canon = true
      · simp only [hmem, hcont.trans hmem, ↓reduceIte]; exact ⟨hs, trivial⟩
      · have hmemf : s2.map.contains canon = false := Bool.eq_false_iff.mpr hmem
        simp only [hmemf, hcont.trans hmemf, Bool.false_eq_true, ↓reduceIte]
        have hs' : FastSetRel id (s2.add canon) (s1.add canon) := fastSetRel_add Function.injective_id hs canon
        by_cases hex : (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) = true
        · simp only [hex, ↓reduceIte]; exact ⟨hs', trivial⟩
        · have hexf : (p.exclCore.any fun e => e.size == 1 + p.d && e.getD 0 999 == gIdx && e.extract 1 e.size == canon) = false := Bool.eq_false_iff.mpr hex
          simp only [hexf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hs', ?_⟩
          rw [Array.map_push]; congr 1
          unfold toKBICRow
          have ht : (Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0).map
                (fun mv => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD (min mv p.degCap)) =
              ((Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0).map
                (fun mv => Online.mkV1 Online.tD (min mv p.degCap))).map toKBVKey := by
            rw [Array.map_map]; rfl
          rw [ht]; congr 1
          apply Array.ext; · simp
          intro j _ _
          rw [Array.getElem_map, Array.getElem_map, Array.getElem_map,
              array_getD_map_def toKBVKey hdefV,
              array_getD_map_def toKBVKey hdefV,
              array_getD_map_def toKBVKey hdefV]
          exact canonFKey_eq _ ⟨_, none, 0⟩ ⟨_, none, 0⟩ ⟨_, none, 0⟩
  have h0 : (#[] : Array DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ICRow) = (#[] : Array Online.ICRow).map toKBICRow := by simp
  rw [h0]
  generalize hlEq : List.range (Online.opCatalog p.d).size = l
  have hl : ∀ gIdx ∈ l, gIdx < (Online.opCatalog p.d).size := fun _ h => List.mem_range.mp (hlEq ▸ h)
  clear hlEq
  generalize (#[] : Array Online.ICRow) = init
  induction l generalizing init with
  | nil => rfl
  | cons gIdx rest ih =>
    simp only [List.foldl_cons]
    have hgi := hl gIdx (List.mem_cons_self ..)
    obtain ⟨_, hbV, hjV, hddd, hadj, hauts⟩ := hcatPt gIdx hgi
    have hsz : ((DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog p.d).getD gIdx default).ddd.size =
        (Online.opCatalog p.d)[gIdx]!.ddd.size := by rw [hddd]
    have hbV' : (Array.ofFn fun i : Fin p.d => 2 * ((DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog p.d).getD gIdx default).bVec.getD i.val 0 +
        ((DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec.opCoreCatalog p.d).getD gIdx default).jVec.getD i.val 0) =
      (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 +
        (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0) := by rw [hbV, hjV]
    rw [hsz, hbV', compositions_eq]
    by_cases h1 : ((Online.opCatalog p.d)[gIdx]!.ddd.size != fv) = true
    · simp only [h1, ↓reduceIte]; exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) init
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ((p.degDMax > 0 && (List.range p.d).any fun i =>
          (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 +
            (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0).getD i 0 > p.degDMax) ||
          kCore < (Array.ofFn fun i : Fin p.d => p.degDMin -
            (Array.ofFn fun i : Fin p.d => 2 * (Online.opCatalog p.d)[gIdx]!.bVec.getD i.val 0 +
              (Online.opCatalog p.d)[gIdx]!.jVec.getD i.val 0).getD i.val 0).foldl (· + ·) 0) = true
      · simp only [h2, ↓reduceIte]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) init
      · have h2f := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte]
        rw [hinner fv gIdx _ _ _ _ _ init hbV hddd hadj hauts]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _

theorem legalTbrTuples_eq (d K degCap fHi : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples d K degCap fHi =
      (Online.legalTbrTuples d K degCap fHi).map (fun t => (toKBVKey t.1, t.2.1, t.2.2.1, t.2.2.2)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.legalTbrTuples Online.legalTbrTuples
  let f := fun (t : Online.VKey × Nat × Nat × Nat) => (toKBVKey t.1, t.2.1, t.2.2.1, t.2.2.2)
  have h0 : (if fHi ≥ 4 then
      (List.range (if 4 < min d (fHi + 1) then min d (fHi + 1) - 4 else 0)).foldl
        (init := (#[] : Array (VKey × Nat × Nat × Nat))) fun acc dr => acc.push (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tDi (4 + dr), 0, 0, 4 + dr)
    else (#[] : Array (VKey × Nat × Nat × Nat))) =
    (if fHi ≥ 4 then
      (List.range (if 4 < min d (fHi + 1) then min d (fHi + 1) - 4 else 0)).foldl
        (init := (#[] : Array (Online.VKey × Nat × Nat × Nat))) fun acc dr => acc.push (Online.mkV1 Online.tDi (4 + dr), 0, 0, 4 + dr)
    else (#[] : Array (Online.VKey × Nat × Nat × Nat))).map f := by
    by_cases h4 : fHi ≥ 4
    · rw [ite_eq_left h4, ite_eq_left h4]
      exact list_foldl_rel (fun (a : Array (VKey × Nat × Nat × Nat)) (b : Array (Online.VKey × Nat × Nat × Nat)) => a = b.map f) _ _ (fun a b dr hab => by
        subst hab; rw [Array.map_push]; rfl) _ _ _ (by simp)
    · rw [ite_eq_right h4, ite_eq_right h4]; simp
  rw [h0]
  refine list_foldl_rel (fun (a : Array (VKey × Nat × Nat × Nat)) (b : Array (Online.VKey × Nat × Nat × Nat)) => a = b.map f) _ _ (fun a b db hab => ?_) _ _ _ rfl
  subst hab
  refine list_foldl_rel (fun (a : Array (VKey × Nat × Nat × Nat)) (b : Array (Online.VKey × Nat × Nat × Nat)) => a = b.map f) _ _ (fun a b r hab => ?_) _ _ _ rfl
  subst hab
  exact list_foldl_rel (fun (a : Array (VKey × Nat × Nat × Nat)) (b : Array (Online.VKey × Nat × Nat × Nat)) => a = b.map f) _ _ (fun a b t hab => by
    subst hab
    by_cases hcond : t + 2 * (1 + db) + r < 4
    · rw [ite_eq_left hcond, ite_eq_left hcond]
    · rw [ite_eq_right hcond, ite_eq_right hcond, Array.map_push]; rfl) _ _ _ rfl

/-! ### `buildVEOSets`, `buildDonorMaps`, `collectUsedSets`, `collectShardK2Keys` Parity -/

private abbrev NKVEOSets := Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey
private abbrev KBVEOSets := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey

private structure VEOSetsRel (y : NKVEOSets) (x : KBVEOSets) : Prop where
  v : FastSetRel toKBVKey y.1 x.1
  e : FastSetRel toKBEKey y.2.1 x.2.1
  o : FastSetRel toKBVKey y.2.2 x.2.2

private theorem VEOSetsRel.addV {y : NKVEOSets} {x : KBVEOSets} (h : VEOSetsRel y x) (v : Online.VKey) :
    VEOSetsRel (y.1.add v, y.2.1, y.2.2) (x.1.add (toKBVKey v), x.2.1, x.2.2) :=
  ⟨fastSetRel_add toKBVKey_inj h.v v, h.e, h.o⟩

private theorem touchFaceSets_rel {fk : Online.FKey} {y : NKVEOSets} {x : KBVEOSets}
    (hr : VEOSetsRel y x) (updO : Bool) :
    VEOSetsRel (Online.touchFaceSets fk y.1 y.2.1 y.2.2 updO)
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (toKBFKey fk) x.1 x.2.1 x.2.2 updO) := by
  have hstep : ∀ (c : Online.FCorner) (y0 : NKVEOSets) (x0 : KBVEOSets), VEOSetsRel y0 x0 →
      let vs1 := y0.1.add c.v
      let os1 := if updO && Online.isOVertTag c.v.tag then y0.2.2.add c.v else y0.2.2
      let es1 := match c.e with | some ek => if c.sgn != 0 then y0.2.1.add ek else y0.2.1 | none => y0.2.1
      let vs2 := x0.1.add (toKBFCorner c).v
      let os2 := if updO && DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isOVertTag (toKBFCorner c).v.tag then x0.2.2.add (toKBFCorner c).v else x0.2.2
      let es2 := match (toKBFCorner c).e with | some ek => if (toKBFCorner c).sgn != 0 then x0.2.1.add ek else x0.2.1 | none => x0.2.1
      VEOSetsRel (vs1, es1, os1) (vs2, es2, os2) := by
    intro c y0 x0 h0
    refine ⟨fastSetRel_add toKBVKey_inj h0.v c.v, ?_, ?_⟩
    · cases hc : c.e with
      | none => simp only [toKBFCorner, hc, Option.map_none]; exact h0.e
      | some ek =>
        simp only [toKBFCorner, hc, Option.map_some]
        by_cases hs : (c.sgn != 0) = true
        · rw [ite_eq_left hs, ite_eq_left hs]; exact fastSetRel_add toKBEKey_inj h0.e ek
        · rw [ite_eq_right hs, ite_eq_right hs]; exact h0.e
    · dsimp only [toKBFCorner]
      have ht : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isOVertTag (toKBVKey c.v).tag = Online.isOVertTag c.v.tag := rfl
      simp only [ht]
      by_cases hu : (updO && Online.isOVertTag c.v.tag) = true
      · rw [ite_eq_left hu, ite_eq_left hu]; exact fastSetRel_add toKBVKey_inj h0.o c.v
      · rw [ite_eq_right hu, ite_eq_right hu]; exact h0.o
  have h1 := hstep fk.c0 y x hr
  have h2 := hstep fk.c1 _ _ h1
  have h3 := hstep fk.c2 _ _ h2
  exact h3

private theorem touchFaceArr_rel {fs : Array Online.FKey} {y : NKVEOSets} {x : KBVEOSets}
    (hr : VEOSetsRel y x) (updO : Bool) :
    VEOSetsRel (Online.touchFaceArr fs y.1 y.2.1 y.2.2 updO)
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr (fs.map toKBFKey) x.1 x.2.1 x.2.2 updO) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr Online.touchFaceArr
  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_rel VEOSetsRel
    (fun st f => Online.touchFaceSets f st.1 st.2.1 st.2.2 updO)
    (fun st f => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (toKBFKey f) st.1 st.2.1 st.2.2 updO)
    (fun _ _ _ h => touchFaceSets_rel h updO) fs.toList y x hr

private theorem touchBBase_rel {bb : Online.BBase} {y : NKVEOSets} {x : KBVEOSets}
    (hr : VEOSetsRel y x) (updO : Bool) :
    VEOSetsRel (Online.touchBBase bb y.1 y.2.1 y.2.2 updO)
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase (toKBBBase bb) x.1 x.2.1 x.2.2 updO) := by
  dsimp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase, Online.touchBBase, toKBBBase]
  refine ⟨fastSetRel_add toKBVKey_inj (fastSetRel_add toKBVKey_inj hr.v bb.ou) bb.ov,
    fastSetRel_add toKBEKey_inj hr.e bb.ek, ?_⟩
  by_cases hu : updO = true
  · rw [ite_eq_left hu, ite_eq_left hu]
    exact fastSetRel_add toKBVKey_inj (fastSetRel_add toKBVKey_inj hr.o bb.ou) bb.ov
  · rw [ite_eq_right hu, ite_eq_right hu]
    exact hr.o

private theorem touchBBaseArr_rel {bs : Array Online.BBase} {y : NKVEOSets} {x : KBVEOSets}
    (hr : VEOSetsRel y x) (updO : Bool) :
    VEOSetsRel
      (bs.foldl (init := y) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 updO)
      ((bs.map toKBBBase).foldl (init := x) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 updO) := by
  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_rel VEOSetsRel
    (fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 updO)
    (fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase (toKBBBase b) a.1 a.2.1 a.2.2 updO)
    (fun _ _ _ h => touchBBase_rel h updO) bs.toList y x hr

private theorem touchSpecOO_rel {bb : Online.BBase} {ck : Nat} {ci cj : Int} {ooMode : Nat}
    {y : NKVEOSets} {x : KBVEOSets} (hr : VEOSetsRel y x) (updO : Bool) :
    VEOSetsRel
      (Online.touchBBase { bb with ek := Online.newOOEk bb.ek ck ooMode ci cj } y.1 y.2.1 y.2.2 updO)
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase { toKBBBase bb with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk (toKBEKey bb.ek) ck ooMode ci cj } x.1 x.2.1 x.2.2 updO) := by
  rw [newOOEk_eq]
  exact touchBBase_rel (bb := { bb with ek := Online.newOOEk bb.ek ck ooMode ci cj }) hr updO

private theorem addF_rel {fs : Online.FastSet Online.FKey} {fsK : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet FKey}
    (hr : FastSetRel toKBFKey fs fsK) (arr : Array Online.FKey) :
    FastSetRel toKBFKey
      (arr.foldl (init := fs) (·.add ·))
      ((arr.map toKBFKey).foldl (init := fsK) (·.add ·)) := by
  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ fk h => fastSetRel_add toKBFKey_inj h fk)
    arr.toList _ _ hr

private theorem addSpecPat_rel (ooCutSep : Nat) (bs : Array Online.BBase) (pat : Online.CutPat)
    {b1 : Online.FastSet Online.BSpec} {b2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet BSpec}
    (hr : FastSetRel toKBBSpec b1 b2) :
    FastSetRel toKBBSpec
      ((List.range bs.size).foldl (init := b1) fun st idx =>
        let (ck, ci, cj) := pat.specs[idx]!
        let oldB := bs[idx]!
        let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
        st.add ⟨{ oldB with ek := nek }, ck, ci, cj⟩)
      ((List.range bs.size).foldl (init := b2) fun st idx =>
        let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
        let oldB := (bs.map toKBBBase).getD idx default
        let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
        st.add ⟨{ oldB with ek := nek }, ck, ci, cj⟩) := by
  have hdefB : toKBBBase default = default := rfl
  exact list_foldl_rel (FastSetRel toKBBSpec) _ _ (fun _ _ idx h => by
    rw [array_getD_map_def toKBBBase hdefB, ← array_getD_eq_getBang, ← array_getD_eq_getBang]
    let sp0 := pat.specs.getD idx (0, 0, 0)
    let ob0 := bs.getD idx default
    change FastSetRel toKBBSpec
      (Online.FastSet.add _ ⟨{ ob0 with ek := Online.newOOEk ob0.ek sp0.1 ooCutSep sp0.2.1 sp0.2.2 }, sp0.1, sp0.2.1, sp0.2.2⟩)
      (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.add _ ⟨{ toKBBBase ob0 with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk (toKBEKey ob0.ek) sp0.1 ooCutSep sp0.2.1 sp0.2.2 }, sp0.1, sp0.2.1, sp0.2.2⟩)
    rw [newOOEk_eq]
    exact fastSetRel_add toKBBSpec_inj h ⟨{ ob0 with ek := Online.newOOEk ob0.ek sp0.1 ooCutSep sp0.2.1 sp0.2.2 }, sp0.1, sp0.2.1, sp0.2.2⟩) _ _ _ hr

theorem renameOO_arr_rel (ooCutSep off : Nat) (fs : Array Online.FKey)
    (bs : Array Online.BBase) (pat : Online.CutPat) :
    ((List.range bs.size).foldl (init := fs.map toKBFKey) fun (arr : Array FKey) idx =>
      let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
      let oldB := (bs.map toKBBBase).getD idx default
      let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
      if nek != oldB.ek then
        arr.set! (off + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (arr.getD (off + idx) default) oldB.ek nek)
      else arr) =
    ((List.range bs.size).foldl (init := fs) fun (arr : Array Online.FKey) idx =>
      let (ck, ci, cj) := pat.specs[idx]!
      let oldB := bs[idx]!
      let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
      if nek != oldB.ek then
        arr.set! (off + idx) (Online.renameOOInSOO arr[off + idx]! oldB.ek nek)
      else arr).map toKBFKey := by
  have hdefB : toKBBBase default = default := rfl
  have hdefF : toKBFKey default = default := rfl
  exact list_foldl_rel (fun (a : Array FKey) (b : Array Online.FKey) => a = b.map toKBFKey) _ _ (fun a b idx h => by
    subst h
    dsimp only [toKBCutPat, toKBBBase]
    rw [array_getD_map_def toKBBBase hdefB, array_getD_map_def toKBFKey hdefF,
      ← array_getD_eq_getBang, ← array_getD_eq_getBang, ← array_getD_eq_getBang]
    change (if (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk (toKBEKey (bs.getD idx default).ek) (pat.specs.getD idx (0, 0, 0)).1 ooCutSep
        (pat.specs.getD idx (0, 0, 0)).2.1 (pat.specs.getD idx (0, 0, 0)).2.2 != toKBEKey (bs.getD idx default).ek) = true then _ else _) =
      Array.map toKBFKey (if (Online.newOOEk (bs.getD idx default).ek (pat.specs.getD idx (0, 0, 0)).1 ooCutSep
        (pat.specs.getD idx (0, 0, 0)).2.1 (pat.specs.getD idx (0, 0, 0)).2.2 != (bs.getD idx default).ek) = true then _ else _)
    simp only [show (if h : idx < pat.specs.size then pat.specs.getInternal idx h else (0, 0, 0)) = pat.specs.getD idx (0, 0, 0) from rfl, newOOEk_eq]
    by_cases hne : (Online.newOOEk (bs.getD idx default).ek (pat.specs.getD idx (0, 0, 0)).1 ooCutSep
        (pat.specs.getD idx (0, 0, 0)).2.1 (pat.specs.getD idx (0, 0, 0)).2.2 != (bs.getD idx default).ek) = true
    · have hne' : (toKBEKey (Online.newOOEk (bs.getD idx default).ek (pat.specs.getD idx (0, 0, 0)).1 ooCutSep
          (pat.specs.getD idx (0, 0, 0)).2.1 (pat.specs.getD idx (0, 0, 0)).2.2) != toKBEKey (bs.getD idx default).ek) = true := by
        simp [bne_iff_ne, toKBEKey_inj.eq_iff] at hne ⊢; exact hne
      rw [ite_eq_left hne', ite_eq_left hne]
      dsimp only [toKBBBase]
      rw [newOOEk_eq, renameOOInSOO_eq, array_set!_map]
      rfl
    · have hnef := Bool.eq_false_iff.mpr hne
      have hnef' : (toKBEKey (Online.newOOEk (bs.getD idx default).ek (pat.specs.getD idx (0, 0, 0)).1 ooCutSep
          (pat.specs.getD idx (0, 0, 0)).2.1 (pat.specs.getD idx (0, 0, 0)).2.2) != toKBEKey (bs.getD idx default).ek) = false := by
        rw [Bool.eq_false_iff]; intro ht; simp [bne_iff_ne, toKBEKey_inj.eq_iff] at ht hnef; exact ht hnef
      simp only [hnef', hnef, Bool.false_eq_true, ↓reduceIte]) _ _ _ rfl

private theorem rel_pair_ite {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop}
    {c : Bool} {a : α} {b : β} {u : γ} {v : δ} {f : α → α} {g : β → β}
    (hf : R1 a b → R1 (f a) (g b)) (hp : R1 a b ∧ R2 u v) :
    R1 (if c = true then a else f a) (if c = true then b else g b) ∧ R2 u v := by
  cases c with
  | true => exact hp
  | false => exact ⟨hf hp.1, hp.2⟩

private theorem rel_pair_post {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop}
    {a : α} {b : β} {c : γ} {d : δ} {f : α → α} {g : β → β}
    (hf : R1 a b → R1 (f a) (g b)) (hp : R1 a b ∧ R2 c d) :
    R1 (f a) (g b) ∧ R2 c d := ⟨hf hp.1, hp.2⟩

private theorem rel_ite_self_rev {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c]
    {a : α} {b : β} {f : α → α} {g : β → β}
    (hstep : R a b → R (f a) (g b)) (hab : R a b) :
    R (if c then f a else a) (if c then g b else b) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact hstep hab
  · exact hab

private theorem rel_ite_self' {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c]
    {a : α} {b : β} {f : α → α} {g : β → β}
    (hstep : R a b → R (f a) (g b)) (hab : R a b) :
    R (if c then a else f a) (if c then b else g b) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact hab
  · exact hstep hab

private theorem buildVEOSets_A3_2_if (p : Online.AutoParams) (isD1Prune : Bool) (effMp : Nat)
    (sigs : Array Online.DPState) (tauBnd activeTaus : Array Online.VKey)
    (activeTau : Online.VKey → Bool)
    (hactPt : ∀ t, (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == toKBVKey t)) = activeTau t)
    {y x} (hst4 : VEOSetsRel y x) :
    VEOSetsRel
      (if (p.maxC2 == 0) = true then y
       else sigs.foldl (init := y) fun st1 s1 =>
         if isD1Prune && s1.xb != 0 then st1
         else sigs.foldl (init := st1) fun st2 s2 =>
           if isD1Prune && s2.xb != 0 then st2
           else #[Online.t2L, Online.t2R].foldl (init := st2) fun st3 kindTag =>
             (List.range p.gMax).foldl (init := st3) fun st4 dgT =>
               let gT := 1 + dgT
               let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
               (List.range (gMHi + 1)).foldl (init := st4) fun st5 gM =>
                 if !(gT ≤ effMp) then st5
                 else
                   let sh := Online.buildEar2Shape p s1 s2 kindTag gT gM
                   let sa1 := ((st5.1.add sh.svT).add sh.svM, st5.2.1, st5.2.2)
                   let sa2 := Online.touchFaceArr sh.fsBase sa1.1 sa1.2.1 sa1.2.2 isD1Prune
                   let sa3 :=
                     if p.ooCutSep == 0 then
                       sh.bsBase.foldl (init := sa2) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
                     else
                       let pats := Online.expandNormPats sh.bsBase.size p.e1 p.e2 0
                       pats.foldl (init := sa2) fun a pat =>
                         (List.range sh.bsBase.size).foldl (init := a) fun aa idx =>
                           let (ck, ci, cj) := pat.specs[idx]!
                           Online.touchBBase { sh.bsBase[idx]! with ek := Online.newOOEk sh.bsBase[idx]!.ek ck p.ooCutSep ci cj } aa.1 aa.2.1 aa.2.2 isD1Prune
                   tauBnd.foldl (init := sa3) fun sb tau =>
                     if !activeTau tau then sb
                     else Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau sh.ekRoot) sb.1 sb.2.1 sb.2.2 isD1Prune)
      (if (p.maxC2 == 0) = true then x
       else (sigs.map toKBDPState).foldl (init := x) fun st1 s1 =>
         if isD1Prune && s1.xb != 0 then st1
         else (sigs.map toKBDPState).foldl (init := st1) fun st2 s2 =>
           if isD1Prune && s2.xb != 0 then st2
           else #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2R].foldl (init := st2) fun st3 kindTag =>
             (List.range p.gMax).foldl (init := st3) fun st4 dgT =>
               let gT := 1 + dgT
               let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
               (List.range (gMHi + 1)).foldl (init := st4) fun st5 gM =>
                 if !(gT ≤ effMp) then st5
                 else
                   let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape (toKBAutoParams p) s1 s2 kindTag gT gM
                   let sa1 := ((st5.1.add sh.svT).add sh.svM, st5.2.1, st5.2.2)
                   let sa2 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr sh.fsBase sa1.1 sa1.2.1 sa1.2.2 isD1Prune
                   let sa3 :=
                     if p.ooCutSep == 0 then
                       sh.bsBase.foldl (init := sa2) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
                     else
                       let pats := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats sh.bsBase.size p.e1 p.e2 0
                       pats.foldl (init := sa2) fun a pat =>
                         (List.range sh.bsBase.size).foldl (init := a) fun aa idx =>
                           let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                           DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase { (sh.bsBase.getD idx default) with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk (sh.bsBase.getD idx default).ek ck p.ooCutSep ci cj } aa.1 aa.2.1 aa.2.2 isD1Prune
                   (tauBnd.map toKBVKey).foldl (init := sa3) fun sb tau =>
                     if !(if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then sb
                     else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau sh.ekRoot) sb.1 sb.2.1 sb.2.2 isD1Prune) := by
  have hdefB : toKBBBase default = default := rfl
  by_cases hmc : (p.maxC2 == 0) = true
  · simp only [hmc, ↓reduceIte]; exact hst4
  · simp only [Bool.eq_false_iff.mpr hmc, Bool.false_eq_true, ↓reduceIte]
    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s1 ha => ?_) sigs.toList _ _ hst4
    rw [show (toKBDPState s1).xb = s1.xb from rfl]
    by_cases hs1 : (isD1Prune && s1.xb != 0) = true
    · simp only [hs1, ↓reduceIte]; exact ha
    · simp only [Bool.eq_false_iff.mpr hs1, Bool.false_eq_true, ↓reduceIte]
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s2 hb => ?_) sigs.toList _ _ ha
      rw [show (toKBDPState s2).xb = s2.xb from rfl]
      by_cases hs2 : (isD1Prune && s2.xb != 0) = true
      · simp only [hs2, ↓reduceIte]; exact hb
      · simp only [Bool.eq_false_iff.mpr hs2, Bool.false_eq_true, ↓reduceIte]
        rw [← Array.foldl_toList, ← Array.foldl_toList]
        refine list_foldl_rel VEOSetsRel _ _ (fun _ _ kindTag hc => ?_) [Online.t2L, Online.t2R] _ _ hb
        refine list_foldl_rel VEOSetsRel _ _ (fun _ _ dgT hd => ?_) (List.range p.gMax) _ _ hc
        refine list_foldl_rel VEOSetsRel _ _ (fun y2 x2 gM he => ?_) (List.range (min p.gMax (if 1 + dgT ≤ effMp then effMp - (1 + dgT) else 0) + 1)) _ _ hd
        by_cases hg : (!(decide (1 + dgT ≤ effMp))) = true
        · simp only [hg, ↓reduceIte]; exact he
        · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte]
          rw [buildEar2Shape_eq]; dsimp only [toKBEar2Shape]
          have hsv1 := fastSetRel_add toKBVKey_inj he.v (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).svT
          have hsv2 := fastSetRel_add toKBVKey_inj hsv1 (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).svM
          have ha1 := touchFaceArr_rel (fs := (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).fsBase)
            (y := ((y2.1.add (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).svT).add (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).svM, y2.2.1, y2.2.2))
            (x := ((x2.1.add (toKBVKey (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).svT)).add (toKBVKey (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).svM), x2.2.1, x2.2.2))
            ⟨hsv2, he.e, he.o⟩ isD1Prune
          have htauStep : ∀ {a b}, VEOSetsRel a b → VEOSetsRel
              (tauBnd.foldl (init := a) fun sb tau =>
                if !activeTau tau then sb
                else Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).ekRoot) sb.1 sb.2.1 sb.2.2 isD1Prune)
              ((tauBnd.map toKBVKey).foldl (init := b) fun sb tau =>
                if !(if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then sb
                else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) tau (toKBEKey (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).ekRoot)) sb.1 sb.2.1 sb.2.2 isD1Prune) := by
            intro a b hab
            rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
            exact list_foldl_rel VEOSetsRel _ _ (fun _ _ tau hf => by
              rw [hactPt]; by_cases ht : (!activeTau tau) = true
              · simp only [ht, ↓reduceIte]; exact hf
              · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte, mkDSSFace_eq]; exact touchFaceSets_rel hf isD1Prune)
              tauBnd.toList _ _ hab
          apply htauStep
          by_cases hoo : (p.ooCutSep == 0) = true
          · simp only [hoo, ↓reduceIte]; exact touchBBaseArr_rel ha1 isD1Prune
          · simp only [Bool.eq_false_iff.mpr hoo, Bool.false_eq_true, ↓reduceIte, Array.size_map]
            rw [expandNormPats_eq, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
            refine list_foldl_rel VEOSetsRel _ _ (fun _ _ pat hf => ?_) _ _ _ ha1
            exact list_foldl_rel VEOSetsRel _ _ (fun _ _ idx hg => by
              dsimp only [toKBCutPat]
              rw [array_getD_map_def toKBBBase hdefB, ← array_getD_eq_getBang, ← array_getD_eq_getBang]
              exact touchSpecOO_rel hg isD1Prune) _ _ _ hf

private theorem ear1_lp_fs_eq (s1 s2 sT : Online.DPState) :
    let ekSS := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp (toKBDPState s1) (toKBDPState s2)
    let oL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp (toKBDPState s1).gbR (toKBDPState sT).gbL
    let oR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp (toKBDPState sT).gbR (toKBDPState s2).gbL
    let ekL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp (toKBDPState s1) (toKBDPState sT)
    let ekR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp (toKBDPState sT) (toKBDPState s2)
    let fSSS := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS ⟨(toKBDPState s1).sv, some ekR, 1⟩ ⟨(toKBDPState sT).sv, some ekSS, -1⟩ ⟨(toKBDPState s2).sv, some ekL, 1⟩
    let fL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨(toKBDPState s1).sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp (toKBDPState sT) false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨(toKBDPState sT).sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp (toKBDPState s1) true oL), 1⟩
    let fR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨(toKBDPState sT).sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp (toKBDPState s2) false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨(toKBDPState s2).sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp (toKBDPState sT) true oR), 1⟩
    (#[fSSS, fL, fR] ++ (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp (toKBDPState sT) (toKBDPState s1).gbR (toKBDPState s2).gbL).1) =
    (#[Online.canonFKey Online.tSSS ⟨s1.sv, some (Online.ssKeyLp sT s2), 1⟩ ⟨sT.sv, some (Online.ssKeyLp s1 s2), -1⟩ ⟨s2.sv, some (Online.ssKeyLp s1 sT), 1⟩,
       Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false (Online.oSharedLp s1.gbR sT.gbL)), -1⟩ ⟨Online.oSharedLp s1.gbR sT.gbL, some (Online.ssKeyLp s1 sT), -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true (Online.oSharedLp s1.gbR sT.gbL)), 1⟩,
       Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false (Online.oSharedLp sT.gbR s2.gbL)), -1⟩ ⟨Online.oSharedLp sT.gbR s2.gbL, some (Online.ssKeyLp sT s2), -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true (Online.oSharedLp sT.gbR s2.gbL)), 1⟩] ++
     (Online.sooFanLp sT s1.gbR s2.gbL).1).map toKBFKey := by
  dsimp only
  simp only [dpState_sv_eq, dpState_gbL_eq, dpState_gbR_eq, oSharedLp_eq, ssKeyLp_eq, soKeyLp_eq, sooFanLp_eq]
  rw [Array.map_append]
  congr 1
  simp only [List.map_toArray, List.map_cons, List.map_nil]
  have h1 := canonFKey_eq Online.tSSS ⟨s1.sv, some (Online.ssKeyLp sT s2), 1⟩ ⟨sT.sv, some (Online.ssKeyLp s1 s2), -1⟩ ⟨s2.sv, some (Online.ssKeyLp s1 sT), 1⟩
  have h2 := canonFKey_eq Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false (Online.oSharedLp s1.gbR sT.gbL)), -1⟩ ⟨Online.oSharedLp s1.gbR sT.gbL, some (Online.ssKeyLp s1 sT), -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true (Online.oSharedLp s1.gbR sT.gbL)), 1⟩
  have h3 := canonFKey_eq Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false (Online.oSharedLp sT.gbR s2.gbL)), -1⟩ ⟨Online.oSharedLp sT.gbR s2.gbL, some (Online.ssKeyLp sT s2), -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true (Online.oSharedLp sT.gbR s2.gbL)), 1⟩
  exact congrArg List.toArray (by
    dsimp only [toKBFCorner] at h1 h2 h3
    simp only [Option.map_some] at h1 h2 h3
    simp only [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS = Online.tSSS from rfl, show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO = Online.tSSO from rfl]
    simp only [h1, h2, h3])

private theorem touchPat_rel (ooCutSep off : Nat) (isD1Prune : Bool)
    (fs : Array Online.FKey) (bs : Array Online.BBase) (pat : Online.CutPat)
    {y : NKVEOSets} {x : KBVEOSets} (hd : VEOSetsRel y x) :
    VEOSetsRel
      (let (a', fsMut) := (List.range bs.size).foldl (init := (y, fs)) fun (aa, ff) idx =>
        let (ck, ci, cj) := pat.specs[idx]!
        let oldB := bs[idx]!
        let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
        let ff' := if nek != oldB.ek then ff.set! (off + idx) (Online.renameOOInSOO ff[off + idx]! oldB.ek nek) else ff
        (Online.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune, ff')
      Online.touchFaceArr fsMut a'.1 a'.2.1 a'.2.2 isD1Prune)
      (let (a', fsMut) := (List.range bs.size).foldl (init := (x, fs.map toKBFKey)) fun (aa, ff) idx =>
        let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
        let oldB := (bs.map toKBBBase).getD idx default
        let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
        let ff' := if nek != oldB.ek then ff.set! (off + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (ff.getD (off + idx) default) oldB.ek nek) else ff
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune, ff')
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fsMut a'.1 a'.2.1 a'.2.2 isD1Prune) := by
  have hdefB : toKBBBase default = default := rfl
  have hdefF : toKBFKey default = default := rfl
  have hdefT : (default : Nat × Int × Int) = (0, 0, 0) := rfl
  have hbeq : ∀ a b : Online.EKey, (toKBEKey a != toKBEKey b) = (a != b) := fun a b => by
    simp [bne, beq_of_inj toKBEKey_inj]
  let step1 : NKVEOSets × Array Online.FKey → Nat → NKVEOSets × Array Online.FKey := fun (aa, ff) idx =>
    let (ck, ci, cj) := pat.specs[idx]!
    let oldB := bs[idx]!
    let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
    let ff' := if nek != oldB.ek then ff.set! (off + idx) (Online.renameOOInSOO ff[off + idx]! oldB.ek nek) else ff
    (Online.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune, ff')
  let step2 : KBVEOSets × Array FKey → Nat → KBVEOSets × Array FKey := fun (aa, ff) idx =>
    let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
    let oldB := (bs.map toKBBBase).getD idx default
    let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
    let ff' := if nek != oldB.ek then ff.set! (off + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (ff.getD (off + idx) default) oldB.ek nek) else ff
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune, ff')
  have hmut := list_foldl_rel (fun (a : NKVEOSets × Array Online.FKey) (b : KBVEOSets × Array FKey) =>
      VEOSetsRel a.1 b.1 ∧ b.2 = a.2.map toKBFKey)
    step1 step2
    (fun a b idx ⟨hy, hyf⟩ => by
      dsimp only [step1, step2, toKBCutPat]
      rw [hyf, array_getD_map_def toKBBBase hdefB, array_getD_map_def toKBFKey hdefF,
        ← array_getD_eq_getBang, ← array_getD_eq_getBang, ← array_getD_eq_getBang]
      dsimp only [toKBBBase]
      simp only [newOOEk_eq]
      refine ⟨touchBBase_rel (bb := { ou := (bs.getD idx default).ou, ov := (bs.getD idx default).ov, ek := Online.newOOEk (bs.getD idx default).ek (pat.specs.getD idx default).1 ooCutSep (pat.specs.getD idx default).2.1 (pat.specs.getD idx default).2.2, hasLeaf := (bs.getD idx default).hasLeaf, isLeaf := (bs.getD idx default).isLeaf }) hy isD1Prune, ?_⟩
      simp only [hbeq, hdefT]
      split_ifs <;> first | (rw [renameOOInSOO_eq, array_set!_map]) | rfl)
    (List.range bs.size) (y, fs) (x, fs.map toKBFKey) ⟨hd, rfl⟩
  dsimp only
  have ht := touchFaceArr_rel (fs := ((List.range bs.size).foldl step1 (y, fs)).2) hmut.1 isD1Prune
  rwa [← hmut.2] at ht

private theorem buildVEOSets_A3_ear_if (p : Online.AutoParams) (isD1Prune : Bool)
    (sigs : Array Online.DPState) (tauBnd activeTaus : Array Online.VKey)
    (activeTau : Online.VKey → Bool)
    (hactPt : ∀ t, (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == toKBVKey t)) = activeTau t)
    (hactAny : (tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) = tauBnd.any activeTau)
    {y x} (hst3 : VEOSetsRel y x) :
    VEOSetsRel
      (if (p.allowS1 == 0) = true then y
       else sigs.foldl (init := y) fun st1 s1 =>
         if isD1Prune && s1.xb != 0 then st1
         else sigs.foldl (init := st1) fun st2 s2 =>
           if isD1Prune && s2.xb != 0 then st2
           else if p.a == 1 && s1.isLp && s2.isLp then st2
           else if p.a == 1 then
             let ekSS := Online.ssKeyLp s1 s2
             let st3 := (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
               let sT : Online.DPState := ⟨false, 0, gT, 0, 0⟩
               let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
               let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
               let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
               let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
               let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
               let (fFan, bFan, _, _) := Online.sooFanLp sT s1.gbR s2.gbL
               let sb := Online.touchFaceArr (#[fSSS, fL, fR] ++ fFan) sa.1 sa.2.1 sa.2.2 isD1Prune
               let sc := bFan.foldl (init := sb) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
               let sd := (sc.1.add sT.sv, sc.2.1, sc.2.2)
               tauBnd.foldl (init := sd) fun se tau =>
                 if !activeTau tau then se
                 else Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau ekSS) se.1 se.2.1 se.2.2 isD1Prune
             if s1.isLp || s2.isLp then st3
             else
               (List.range (p.gLpMax + 1)).foldl (init := st3) fun sa gL =>
                 (List.range (p.gLpMax + 1 - gL)).foldl (init := sa) fun sb gR =>
                   if 1 + gL + gR > p.s1gMax + 1 && p.e1 == 0 && p.e2 == 0 then sb
                   else
                     let sT : Online.DPState := ⟨true, 0, 0, gL, gR⟩
                     let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
                     let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
                     let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                     let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
                     let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
                     let (fsLf, bsL, padOpt, bsR) := Online.sooFanLp sT s1.gbR s2.gbL
                     let sc := Online.touchFaceArr (#[fSSS, fL, fR] ++ fsLf) sb.1 sb.2.1 sb.2.2 isD1Prune
                     let sd := bsL.foldl (init := sc) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
                     let se := match padOpt with | some bp => Online.touchBBase bp sd.1 sd.2.1 sd.2.2 isD1Prune | none => sd
                     let sf := bsR.foldl (init := se) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
                     let sg := (sf.1.add sT.sv, sf.2.1, sf.2.2)
                     tauBnd.foldl (init := sg) fun sh tau =>
                       if !activeTau tau then sh
                       else Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau ekSS) sh.1 sh.2.1 sh.2.2 isD1Prune
           else
             (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
               if p.reg == 0 && gT < 1 then sa
               else
                 let sh := Online.buildEar1StdShape p s1 s2 gT
                 let sa1 := (sa.1.add sh.svT, sa.2.1, sa.2.2)
                 let hasTau := tauBnd.any activeTau
                 if !hasTau then sa1
                 else
                   let dss0 := Online.mkDSSFace p s1 s2 (tauBnd.find? activeTau |>.getD (Online.mkV1 Online.tD 4)) sh.ekSS
                   let fs0 := #[dss0] ++ sh.fsBase
                   let sa2 :=
                     if p.ooCutSep == 0 && !isD1Prune then
                       let s1' := Online.touchFaceArr fs0 sa1.1 sa1.2.1 sa1.2.2 isD1Prune
                       sh.bsBase.foldl (init := s1') fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
                     else
                       let pats := Online.expandNormPats sh.bsBase.size p.e1 p.e2 p.a
                       pats.foldl (init := sa1) fun a pat =>
                         let (a', fsMut) := (List.range sh.bsBase.size).foldl (init := (a, fs0)) fun (aa, ff) idx =>
                           let (ck, ci, cj) := pat.specs[idx]!
                           let oldB := sh.bsBase[idx]!
                           let nek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj
                           let ff' := if nek != oldB.ek then ff.set! (4 + idx) (Online.renameOOInSOO ff[4 + idx]! oldB.ek nek) else ff
                           (Online.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune, ff')
                         Online.touchFaceArr fsMut a'.1 a'.2.1 a'.2.2 isD1Prune
                   tauBnd.foldl (init := sa2) fun sb tau =>
                     if !activeTau tau then sb
                     else Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau sh.ekSS) sb.1 sb.2.1 sb.2.2 isD1Prune)
      (if (p.allowS1 == 0) = true then x
       else (sigs.map toKBDPState).foldl (init := x) fun st1 s1 =>
         if isD1Prune && s1.xb != 0 then st1
         else (sigs.map toKBDPState).foldl (init := st1) fun st2 s2 =>
           if isD1Prune && s2.xb != 0 then st2
           else if p.a == 1 && s1.isLp && s2.isLp then st2
           else if p.a == 1 then
             let ekSS := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 s2
             let st3 := (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
               let sT : DPState := ⟨false, 0, gT, 0, 0⟩
               let oL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp s1.gbR sT.gbL; let oR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp sT.gbR s2.gbL
               let ekL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 sT; let ekR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp sT s2
               let fSSS := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
               let fL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨s1.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s1 true oL), 1⟩
               let fR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨sT.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp sT true oR), 1⟩
               let (fFan, bFan, _, _) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp sT s1.gbR s2.gbL
               let sb := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr (#[fSSS, fL, fR] ++ fFan) sa.1 sa.2.1 sa.2.2 isD1Prune
               let sc := bFan.foldl (init := sb) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
               let sd := (sc.1.add sT.sv, sc.2.1, sc.2.2)
               (tauBnd.map toKBVKey).foldl (init := sd) fun se tau =>
                 if !(if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then se
                 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau ekSS) se.1 se.2.1 se.2.2 isD1Prune
             if s1.isLp || s2.isLp then st3
             else
               (List.range (p.gLpMax + 1)).foldl (init := st3) fun sa gL =>
                 (List.range (p.gLpMax + 1 - gL)).foldl (init := sa) fun sb gR =>
                   if 1 + gL + gR > p.s1gMax + 1 && p.e1 == 0 && p.e2 == 0 then sb
                   else
                     let sT : DPState := ⟨true, 0, 0, gL, gR⟩
                     let oL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp s1.gbR sT.gbL; let oR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp sT.gbR s2.gbL
                     let ekL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 sT; let ekR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp sT s2
                     let fSSS := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                     let fL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨s1.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s1 true oL), 1⟩
                     let fR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨sT.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp sT true oR), 1⟩
                     let (fsLf, bsL, padOpt, bsR) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp sT s1.gbR s2.gbL
                     let sc := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr (#[fSSS, fL, fR] ++ fsLf) sb.1 sb.2.1 sb.2.2 isD1Prune
                     let sd := bsL.foldl (init := sc) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
                     let se := match padOpt with | some bp => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase bp sd.1 sd.2.1 sd.2.2 isD1Prune | none => sd
                     let sf := bsR.foldl (init := se) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
                     let sg := (sf.1.add sT.sv, sf.2.1, sf.2.2)
                     (tauBnd.map toKBVKey).foldl (init := sg) fun sh tau =>
                       if !(if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then sh
                       else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau ekSS) sh.1 sh.2.1 sh.2.2 isD1Prune
           else
             (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
               if p.reg == 0 && gT < 1 then sa
               else
                 let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape (toKBAutoParams p) s1 s2 gT
                 let sa1 := (sa.1.add sh.svT, sa.2.1, sa.2.2)
                 let hasTau := (tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t))
                 if !hasTau then sa1
                 else
                   let dss0 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 ((tauBnd.map toKBVKey).find? (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) |>.getD (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD 4)) sh.ekSS
                   let fs0 := #[dss0] ++ sh.fsBase
                   let sa2 :=
                     if p.ooCutSep == 0 && !isD1Prune then
                       let s1' := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fs0 sa1.1 sa1.2.1 sa1.2.2 isD1Prune
                       sh.bsBase.foldl (init := s1') fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
                     else
                       let pats := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats sh.bsBase.size p.e1 p.e2 p.a
                       pats.foldl (init := sa1) fun a pat =>
                         let (a', fsMut) := (List.range sh.bsBase.size).foldl (init := (a, fs0)) fun (aa, ff) idx =>
                           let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                           let oldB := sh.bsBase.getD idx default
                           let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj
                           let ff' := if nek != oldB.ek then ff.set! (4 + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (ff.getD (4 + idx) default) oldB.ek nek) else ff
                           (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune, ff')
                         DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fsMut a'.1 a'.2.1 a'.2.2 isD1Prune
                   (tauBnd.map toKBVKey).foldl (init := sa2) fun sb tau =>
                     if !(if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then sb
                     else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau sh.ekSS) sb.1 sb.2.1 sb.2.2 isD1Prune) := by
  have hdefB : toKBBBase default = default := rfl
  have hdefF : toKBFKey default = default := rfl
  by_cases ha0 : (p.allowS1 == 0) = true
  · simp only [ha0, ↓reduceIte]; exact hst3
  · simp only [Bool.eq_false_iff.mpr ha0, Bool.false_eq_true, ↓reduceIte]
    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s1 ha => ?_) sigs.toList _ _ hst3
    rw [show (toKBDPState s1).xb = s1.xb from rfl]
    by_cases hs1 : (isD1Prune && s1.xb != 0) = true
    · simp only [hs1, ↓reduceIte]; exact ha
    · simp only [Bool.eq_false_iff.mpr hs1, Bool.false_eq_true, ↓reduceIte]
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s2 hb => ?_) sigs.toList _ _ ha
      rw [show (toKBDPState s2).xb = s2.xb from rfl]
      by_cases hs2 : (isD1Prune && s2.xb != 0) = true
      · simp only [hs2, ↓reduceIte]; exact hb
      · simp only [Bool.eq_false_iff.mpr hs2, Bool.false_eq_true, ↓reduceIte]
        rw [show (toKBDPState s1).isLp = s1.isLp from rfl, show (toKBDPState s2).isLp = s2.isLp from rfl]
        by_cases hlp : (p.a == 1 && s1.isLp && s2.isLp) = true
        · simp only [hlp, ↓reduceIte]; exact hb
        · simp only [Bool.eq_false_iff.mpr hlp, Bool.false_eq_true, ↓reduceIte]
          by_cases ha1 : (p.a == 1) = true
          · simp only [ha1, ↓reduceIte]
            by_cases hl : (s1.isLp || s2.isLp) = true
            · simp only [hl, ↓reduceIte]
              refine list_foldl_rel VEOSetsRel _ _ ?_ (List.range (min p.gMax p.s1gMax + 1)) _ _ hb
              intro y1 x1 gT hc
              have hArr := ear1_lp_fs_eq s1 s2 ⟨false, 0, gT, 0, 0⟩
              dsimp only at hArr
              rw [show ({ isLp := false, xb := 0, g := gT, gL := 0, gR := 0 } : DPState) = toKBDPState ⟨false, 0, gT, 0, 0⟩ from rfl, hArr]
              simp only [dpState_sv_eq, dpState_gbL_eq, dpState_gbR_eq, sooFanLp_eq]
              rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd), ← Array.foldl_toList (xs := tauBnd)]
              refine list_foldl_rel VEOSetsRel _ _ ?_ tauBnd.toList _ _ ?_
              · intro _ _ tau he
                rw [hactPt]; by_cases ht : (!activeTau tau) = true
                · simp only [ht, ↓reduceIte]; exact he
                · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte, ssKeyLp_eq, mkDSSFace_eq]
                  exact touchFaceSets_rel he isD1Prune
              · exact (touchBBaseArr_rel (touchFaceArr_rel hc isD1Prune) isD1Prune).addV _
            · simp only [Bool.eq_false_iff.mpr hl, Bool.false_eq_true, ↓reduceIte]
              refine list_foldl_rel VEOSetsRel _ _ ?_ (List.range (p.gLpMax + 1)) _ _ ?_
              · intro _ _ gL hc
                refine list_foldl_rel VEOSetsRel _ _ ?_ (List.range (p.gLpMax + 1 - gL)) _ _ hc
                intro _ _ gR hd
                by_cases hlim : (decide (1 + gL + gR > p.s1gMax + 1) && p.e1 == 0 && p.e2 == 0) = true
                · simp only [hlim, ↓reduceIte]; exact hd
                · simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte]
                  have hArr := ear1_lp_fs_eq s1 s2 ⟨true, 0, 0, gL, gR⟩
                  dsimp only at hArr
                  rw [show ({ isLp := true, xb := 0, g := 0, gL := gL, gR := gR } : DPState) = toKBDPState ⟨true, 0, 0, gL, gR⟩ from rfl, hArr]
                  simp only [dpState_sv_eq, dpState_gbL_eq, dpState_gbR_eq, sooFanLp_eq]
                  rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd), ← Array.foldl_toList (xs := tauBnd)]
                  refine list_foldl_rel VEOSetsRel _ _ ?_ tauBnd.toList _ _ ?_
                  · intro _ _ tau he
                    rw [hactPt]; by_cases ht : (!activeTau tau) = true
                    · simp only [ht, ↓reduceIte]; exact he
                    · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte, ssKeyLp_eq, mkDSSFace_eq]
                      exact touchFaceSets_rel he isD1Prune
                  · cases (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.2.1 with
                    | none =>
                      exact (touchBBaseArr_rel (touchBBaseArr_rel (touchFaceArr_rel hd isD1Prune) isD1Prune) isD1Prune).addV _
                    | some bp =>
                      dsimp only [Option.map_some]
                      exact (touchBBaseArr_rel (touchBBase_rel (touchBBaseArr_rel (touchFaceArr_rel hd isD1Prune) isD1Prune) isD1Prune) isD1Prune).addV _
              · refine list_foldl_rel VEOSetsRel _ _ ?_ (List.range (min p.gMax p.s1gMax + 1)) _ _ hb
                intro y1 x1 gT hc
                have hArr := ear1_lp_fs_eq s1 s2 ⟨false, 0, gT, 0, 0⟩
                dsimp only at hArr
                rw [show ({ isLp := false, xb := 0, g := gT, gL := 0, gR := 0 } : DPState) = toKBDPState ⟨false, 0, gT, 0, 0⟩ from rfl, hArr]
                simp only [dpState_sv_eq, dpState_gbL_eq, dpState_gbR_eq, sooFanLp_eq]
                rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd), ← Array.foldl_toList (xs := tauBnd)]
                refine list_foldl_rel VEOSetsRel _ _ ?_ tauBnd.toList _ _ ?_
                · intro _ _ tau he
                  rw [hactPt]; by_cases ht : (!activeTau tau) = true
                  · simp only [ht, ↓reduceIte]; exact he
                  · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte, ssKeyLp_eq, mkDSSFace_eq]
                    exact touchFaceSets_rel he isD1Prune
                · exact (touchBBaseArr_rel (touchFaceArr_rel hc isD1Prune) isD1Prune).addV _
          · simp only [Bool.eq_false_iff.mpr ha1, Bool.false_eq_true, ↓reduceIte]
            refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gT hc => ?_) (List.range (min p.gMax p.s1gMax + 1)) _ _ hb
            by_cases hreg : (p.reg == 0 && decide (gT < 1)) = true
            · simp only [hreg, ↓reduceIte]; exact hc
            · simp only [Bool.eq_false_iff.mpr hreg, Bool.false_eq_true, ↓reduceIte]
              rw [buildEar1StdShape_eq]; dsimp only [toKBEar1Shape]
              have ha1' := hc.addV (Online.buildEar1StdShape p s1 s2 gT).svT
              rw [hactAny]
              by_cases hht : (!tauBnd.any activeTau) = true
              · simp only [hht, ↓reduceIte]; exact ha1'
              · simp only [Bool.eq_false_iff.mpr hht, Bool.false_eq_true, ↓reduceIte]
                have hfind : ((tauBnd.map toKBVKey).find? (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t))).getD
                    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV1 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tD 4) =
                  toKBVKey ((tauBnd.find? activeTau).getD (Online.mkV1 Online.tD 4)) := by
                  rw [Array.find?_map]
                  have hfEq : ((fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) ∘ toKBVKey) = activeTau :=
                    funext fun t => hactPt t
                  rw [hfEq]; cases tauBnd.find? activeTau <;> rfl
                rw [hfind, mkDSSFace_eq]
                have hfs : (#[toKBFKey (Online.mkDSSFace p s1 s2 ((tauBnd.find? activeTau).getD (Online.mkV1 Online.tD 4)) (Online.buildEar1StdShape p s1 s2 gT).ekSS)] ++
                    (Online.buildEar1StdShape p s1 s2 gT).fsBase.map toKBFKey) =
                  (#[Online.mkDSSFace p s1 s2 ((tauBnd.find? activeTau).getD (Online.mkV1 Online.tD 4)) (Online.buildEar1StdShape p s1 s2 gT).ekSS] ++
                    (Online.buildEar1StdShape p s1 s2 gT).fsBase).map toKBFKey := by
                  simp [Array.map_append]
                rw [hfs]
                have htauS : ∀ {a b}, VEOSetsRel a b → VEOSetsRel
                    (tauBnd.foldl (init := a) fun sb tau =>
                      if !activeTau tau then sb
                      else Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau (Online.buildEar1StdShape p s1 s2 gT).ekSS) sb.1 sb.2.1 sb.2.2 isD1Prune)
                    ((tauBnd.map toKBVKey).foldl (init := b) fun sb tau =>
                      if !(if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then sb
                      else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) tau (toKBEKey (Online.buildEar1StdShape p s1 s2 gT).ekSS)) sb.1 sb.2.1 sb.2.2 isD1Prune) := by
                  intro a b hab
                  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                  exact list_foldl_rel VEOSetsRel _ _ (fun _ _ tau he => by
                    rw [hactPt]; by_cases ht : (!activeTau tau) = true
                    · simp only [ht, ↓reduceIte]; exact he
                    · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte, mkDSSFace_eq]; exact touchFaceSets_rel he isD1Prune)
                    tauBnd.toList _ _ hab
                apply htauS
                by_cases hee : (p.ooCutSep == 0 && !isD1Prune) = true
                · simp only [hee, ↓reduceIte]; exact touchBBaseArr_rel (touchFaceArr_rel ha1' isD1Prune) isD1Prune
                · simp only [Bool.eq_false_iff.mpr hee, Bool.false_eq_true, ↓reduceIte, Array.size_map]
                  rw [expandNormPats_eq, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
                  refine list_foldl_rel VEOSetsRel _ _ (fun y1 x1 pat hd => ?_) _ _ _ ha1'
                  exact touchPat_rel p.ooCutSep 4 isD1Prune
                    (#[Online.mkDSSFace p s1 s2 ((tauBnd.find? activeTau).getD (Online.mkV1 Online.tD 4)) (Online.buildEar1StdShape p s1 s2 gT).ekSS] ++ (Online.buildEar1StdShape p s1 s2 gT).fsBase)
                    (Online.buildEar1StdShape p s1 s2 gT).bsBase pat hd

private theorem buildVEOSets_A3_if (p : Online.AutoParams) (isD1Prune : Bool)
    (sigs : Array Online.DPState) (tauBnd activeTaus : Array Online.VKey)
    (activeTau : Online.VKey → Bool)
    (hactPt : ∀ t, (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == toKBVKey t)) = activeTau t)
    (hactAny : (tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) = tauBnd.any activeTau)
    {y x} (hst2 : VEOSetsRel y x) :
    VEOSetsRel
      (sigs.foldl (init := y) fun st1 s1 =>
        if isD1Prune && s1.xb != 0 then st1
        else sigs.foldl (init := st1) fun st2 s2 =>
          if isD1Prune && s2.xb != 0 then st2
          else if p.a == 1 && s1.isLp && s2.isLp then st2
          else
            let ekSS := if p.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2
            let fSSO := Online.mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)
            let hasTau := tauBnd.any activeTau
            let st3 := if hasTau then Online.touchFaceSets fSSO st2.1 st2.2.1 st2.2.2 isD1Prune else st2
            tauBnd.foldl (init := st3) fun st4 tau =>
              if !activeTau tau then st4
              else if p.no00 == 1 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then st4
              else Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau ekSS) st4.1 st4.2.1 st4.2.2 isD1Prune)
      ((sigs.map toKBDPState).foldl (init := x) fun st1 s1 =>
        if isD1Prune && s1.xb != 0 then st1
        else (sigs.map toKBDPState).foldl (init := st1) fun st2 s2 =>
          if isD1Prune && s2.xb != 0 then st2
          else if p.a == 1 && s1.isLp && s2.isLp then st2
          else
            let ekSS := if p.a == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 s2 else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd s1 s2
            let fSSO := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSSOFace (toKBAutoParams p) s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)
            let hasTau := (tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t))
            let st3 := if hasTau then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets fSSO st2.1 st2.2.1 st2.2.2 isD1Prune else st2
            (tauBnd.map toKBVKey).foldl (init := st3) fun st4 tau =>
              if !(if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then st4
              else if p.no00 == 1 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then st4
              else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau ekSS) st4.1 st4.2.1 st4.2.2 isD1Prune) := by
  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
  refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s1 ha => ?_) sigs.toList _ _ hst2
  rw [show (toKBDPState s1).xb = s1.xb from rfl]
  by_cases hs1 : (isD1Prune && s1.xb != 0) = true
  · simp only [hs1, ↓reduceIte]; exact ha
  · simp only [Bool.eq_false_iff.mpr hs1, Bool.false_eq_true, ↓reduceIte]
    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel VEOSetsRel _ _ (fun y2 x2 s2 hb => ?_) sigs.toList _ _ ha
    rw [show (toKBDPState s2).xb = s2.xb from rfl,
        show (toKBDPState s1).isLp = s1.isLp from rfl,
        show (toKBDPState s2).isLp = s2.isLp from rfl]
    by_cases hs2 : (isD1Prune && s2.xb != 0) = true
    · simp only [hs2, ↓reduceIte]; exact hb
    · simp only [Bool.eq_false_iff.mpr hs2, Bool.false_eq_true, ↓reduceIte]
      by_cases hlp : (p.a == 1 && s1.isLp && s2.isLp) = true
      · simp only [hlp, ↓reduceIte]; exact hb
      · simp only [Bool.eq_false_iff.mpr hlp, Bool.false_eq_true, ↓reduceIte]
        have hek : (if p.a == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp (toKBDPState s1) (toKBDPState s2) else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd (toKBDPState s1) (toKBDPState s2)) =
            toKBEKey (if p.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2) := by
          rw [ssKeyLp_eq, ssKeyStd_eq]; split_ifs <;> rfl
        have hst3 : VEOSetsRel
            (if tauBnd.any activeTau = true then Online.touchFaceSets (Online.mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)) y2.1 y2.2.1 y2.2.2 isD1Prune else y2)
            (if ((tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t))) = true then
              DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSSOFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) (if p.a == 1 then (toKBDPState s1).gbR else (toKBDPState s1).gbStd) (if p.a == 1 then (toKBDPState s2).gbL else (toKBDPState s2).gbStd)) x2.1 x2.2.1 x2.2.2 isD1Prune
             else x2) := by
          rw [hactAny, dpState_gbR_eq, dpState_gbL_eq, dpState_gbStd_eq, dpState_gbStd_eq]
          by_cases hht : tauBnd.any activeTau = true
          · simp only [hht, ↓reduceIte]
            by_cases ha : (p.a == 1) = true
            · simp only [ha, ↓reduceIte, mkSSOFace_eq]; exact touchFaceSets_rel hb isD1Prune
            · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte, mkSSOFace_eq]; exact touchFaceSets_rel hb isD1Prune
          · simp only [Bool.eq_false_iff.mpr hht, Bool.false_eq_true, ↓reduceIte]; exact hb
        rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
        refine list_foldl_rel VEOSetsRel _ _ (fun _ _ tau hc => ?_) tauBnd.toList _ _ hst3
        rw [hactPt, hek, show (toKBDPState s1).g = s1.g from rfl, show (toKBDPState s2).g = s2.g from rfl]
        by_cases ht : (!activeTau tau) = true
        · simp only [ht, ↓reduceIte]; exact hc
        · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte]
          by_cases hn0 : (p.no00 == 1 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0) = true
          · simp only [hn0, ↓reduceIte]; exact hc
          · simp only [Bool.eq_false_iff.mpr hn0, Bool.false_eq_true, ↓reduceIte, mkDSSFace_eq]
            exact touchFaceSets_rel hc isD1Prune

private theorem buildVEOSets_A2_if (p : Online.AutoParams) (isD1Prune : Bool)
    (sigs : Array Online.DPState) (tauBnd : Array Online.VKey)
    {y x} (hst1 : VEOSetsRel y x) :
    VEOSetsRel
      (if isD1Prune = true then y
       else sigs.foldl (init := y) fun st1 s =>
         if s.xb == 0 then st1
         else tauBnd.foldl (init := st1) fun st2 tL =>
           tauBnd.foldl (init := st2) fun st3 tR =>
             if s.xb == 1 then
               Online.touchFaceSets (Online.mkSDDFace p s tL tR Online.tSD_L Online.tSD_R) st3.1 st3.2.1 st3.2.2 isD1Prune
             else
               let st4 := Online.touchFaceSets (Online.mkSDDFace p s tL tR Online.tSD_L Online.tSD_M) st3.1 st3.2.1 st3.2.2 isD1Prune
               let st5 := Online.touchFaceSets (Online.mkSDDFace p s tL tR Online.tSD_M Online.tSD_M) st4.1 st4.2.1 st4.2.2 isD1Prune
               Online.touchFaceSets (Online.mkSDDFace p s tL tR Online.tSD_M Online.tSD_R) st5.1 st5.2.1 st5.2.2 isD1Prune)
      (if isD1Prune = true then x
       else (sigs.map toKBDPState).foldl (init := x) fun st1 s =>
         if s.xb == 0 then st1
         else (tauBnd.map toKBVKey).foldl (init := st1) fun st2 tL =>
           (tauBnd.map toKBVKey).foldl (init := st2) fun st3 tR =>
             if s.xb == 1 then
               DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) s tL tR DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R) st3.1 st3.2.1 st3.2.2 isD1Prune
             else
               let st4 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) s tL tR DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_L DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M) st3.1 st3.2.1 st3.2.2 isD1Prune
               let st5 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) s tL tR DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M) st4.1 st4.2.1 st4.2.2 isD1Prune
               DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkSDDFace (toKBAutoParams p) s tL tR DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_M DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSD_R) st5.1 st5.2.1 st5.2.2 isD1Prune) := by
  by_cases hd : isD1Prune = true
  · simp only [hd, ↓reduceIte]; exact hst1
  · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte]
    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s ha => ?_) sigs.toList _ _ hst1
    rw [show (toKBDPState s).xb = s.xb from rfl]
    by_cases hxb0 : (s.xb == 0) = true
    · simp only [hxb0, ↓reduceIte]; exact ha
    · simp only [Bool.eq_false_iff.mpr hxb0, Bool.false_eq_true, ↓reduceIte]
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel VEOSetsRel _ _ (fun _ _ tL hb => ?_) tauBnd.toList _ _ ha
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel VEOSetsRel _ _ (fun _ _ tR hc => ?_) tauBnd.toList _ _ hb
      by_cases hxb1 : (s.xb == 1) = true
      · simp only [hxb1, ↓reduceIte, mkSDDFace_eq]; exact touchFaceSets_rel hc false
      · simp only [Bool.eq_false_iff.mpr hxb1, Bool.false_eq_true, ↓reduceIte, mkSDDFace_eq]
        exact touchFaceSets_rel (touchFaceSets_rel (touchFaceSets_rel hc false) false) false

private theorem touchLp_rel (fs : Array Online.FKey) (bsL : Array Online.BBase)
    (padOpt : Option Online.BBase) (bsR : Array Online.BBase) (sv : Online.VKey)
    {x : Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey}
    {y : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey}
    (hc : VEOSetsRel x y) (updO : Bool) :
    let st4 := Online.touchFaceArr fs x.1 x.2.1 x.2.2 updO
    let st5 := bsL.foldl (init := st4) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 updO
    let st6 := match padOpt with | some bp => Online.touchBBase bp st5.1 st5.2.1 st5.2.2 updO | none => st5
    let st7 := bsR.foldl (init := st6) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 updO
    let yt4 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr (fs.map toKBFKey) y.1 y.2.1 y.2.2 updO
    let yt5 := (bsL.map toKBBBase).foldl (init := yt4) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 updO
    let yt6 := match padOpt.map toKBBBase with | some bp => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase bp yt5.1 yt5.2.1 yt5.2.2 updO | none => yt5
    let yt7 := (bsR.map toKBBBase).foldl (init := yt6) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 updO
    VEOSetsRel (st7.1.add sv, st7.2.1, st7.2.2) (yt7.1.add (toKBVKey sv), yt7.2.1, yt7.2.2) := by
  intro st4 st5 st6 st7 yt4 yt5 yt6 yt7
  have h4 : VEOSetsRel st4 yt4 := touchFaceArr_rel (fs := fs) hc updO
  have h5 : VEOSetsRel st5 yt5 := touchBBaseArr_rel (bs := bsL) h4 updO
  have h6 : VEOSetsRel st6 yt6 := by
    cases padOpt with
    | none => exact h5
    | some bp => exact touchBBase_rel (bb := bp) h5 updO
  have h7 : VEOSetsRel st7 yt7 := touchBBaseArr_rel (bs := bsR) h6 updO
  exact ⟨fastSetRel_add toKBVKey_inj h7.v sv, h7.e, h7.o⟩

private theorem touchStd_rel (fsStd : Array Online.FKey) (bsStd : Array Online.BBase)
    (svStd : Online.VKey) (ooCutSep e1 e2 a d : Nat) (pruneD1 : Bool)
    {x : Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey}
    {y : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey}
    (hc : VEOSetsRel x y) :
    let isD1Prune := d == 1 && pruneD1
    let st4 :=
      if (ooCutSep == 0 && !(d == 1 && pruneD1)) = true then
        bsStd.foldl (init := Online.touchFaceArr fsStd x.1 x.2.1 x.2.2 isD1Prune) fun a b =>
          Online.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
      else
        (Online.expandNormPats bsStd.size e1 e2 a).foldl (init := x) fun st pat =>
          let (st', fsMut) := (List.range bsStd.size).foldl (init := (st, fsStd)) fun (aa, ff) idx =>
            let (ck, ci, cj) := pat.specs[idx]!
            let oldB := bsStd[idx]!
            let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
            let ff' := if nek != oldB.ek then ff.set! (0 + idx) (Online.renameOOInSOO ff[0 + idx]! oldB.ek nek) else ff
            let st'' := Online.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune
            (st'', ff')
          Online.touchFaceArr fsMut st'.1 st'.2.1 st'.2.2 isD1Prune
    let yt4 :=
      if (ooCutSep == 0 && !(d == 1 && pruneD1)) = true then
        (bsStd.map toKBBBase).foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr (fsStd.map toKBFKey) y.1 y.2.1 y.2.2 isD1Prune) fun a b =>
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
      else
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats (bsStd.map toKBBBase).size e1 e2 a).foldl (init := y) fun st pat =>
          let (st', fsMut) := (List.range (bsStd.map toKBBBase).size).foldl (init := (st, fsStd.map toKBFKey)) fun (aa, ff) idx =>
            let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
            let oldB := (bsStd.map toKBBBase).getD idx default
            let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
            let ff' := if nek != oldB.ek then ff.set! (0 + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (ff.getD (0 + idx) default) oldB.ek nek) else ff
            let st'' := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune
            (st'', ff')
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fsMut st'.1 st'.2.1 st'.2.2 isD1Prune
    VEOSetsRel (st4.1.add svStd, st4.2.1, st4.2.2) (yt4.1.add (toKBVKey svStd), yt4.2.1, yt4.2.2) := by
  intro isD1Prune st4 yt4
  have h4 : VEOSetsRel st4 yt4 := by
    dsimp only [st4, yt4]
    by_cases hoo : (ooCutSep == 0 && !(d == 1 && pruneD1)) = true
    · rw [ite_eq_left hoo, ite_eq_left hoo]
      exact touchBBaseArr_rel (bs := bsStd) (touchFaceArr_rel (fs := fsStd) hc isD1Prune) isD1Prune
    · rw [ite_eq_right hoo, ite_eq_right hoo,
        show (bsStd.map toKBBBase).size = bsStd.size from Array.size_map,
        expandNormPats_eq]
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      exact list_foldl_rel VEOSetsRel _ _ (fun _ _ pat hd =>
        touchPat_rel ooCutSep 0 isD1Prune fsStd bsStd pat hd) _ _ _ hc
  exact ⟨fastSetRel_add toKBVKey_inj h4.v svStd, h4.e, h4.o⟩

private theorem touchStd_eq_rel (p : Online.AutoParams) (s : Online.DPState) (gbP gbN : Nat)
    {x : Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey}
    {y : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey}
    (hc : VEOSetsRel x y) :
    let isD1Prune := p.d == 1 && p.pruneD1
    let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
    let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
    let (fs, bs) := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
    let st4 :=
      if (p.ooCutSep == 0 && !(p.d == 1 && p.pruneD1)) = true then
        bs.foldl (init := Online.touchFaceArr fs x.1 x.2.1 x.2.2 isD1Prune) fun a b =>
          Online.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
      else
        (Online.expandNormPats bs.size p.e1 p.e2 p.a).foldl (init := x) fun st pat =>
          let (st', fsMut) := (List.range bs.size).foldl (init := (st, fs)) fun (aa, ff) idx =>
            let (ck, ci, cj) := pat.specs[idx]!
            let oldB := bs[idx]!
            let nek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj
            let ff' := if nek != oldB.ek then ff.set! (0 + idx) (Online.renameOOInSOO ff[0 + idx]! oldB.ek nek) else ff
            let st'' := Online.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune
            (st'', ff')
          Online.touchFaceArr fsMut st'.1 st'.2.1 st'.2.2 isD1Prune
    let eLK := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if (toKBDPState s).g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) (toKBDPState s).g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd gbP (toKBDPState s).gbStd)
    let eRK := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if (toKBDPState s).g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) (toKBDPState s).g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (toKBDPState s).gbStd gbN)
    let (fsK, bsK) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd (toKBDPState s).svStd (toKBDPState s) gbP gbN eLK eRK (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (toKBDPState s).g)
    let yt4 :=
      if (p.ooCutSep == 0 && !(p.d == 1 && p.pruneD1)) = true then
        bsK.foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fsK y.1 y.2.1 y.2.2 isD1Prune) fun a b =>
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 isD1Prune
      else
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats bsK.size p.e1 p.e2 p.a).foldl (init := y) fun st pat =>
          let (st', fsMut) := (List.range bsK.size).foldl (init := (st, fsK)) fun (aa, ff) idx =>
            let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
            let oldB := bsK.getD idx default
            let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj
            let ff' := if nek != oldB.ek then ff.set! (0 + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (ff.getD (0 + idx) default) oldB.ek nek) else ff
            let st'' := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase { oldB with ek := nek } aa.1 aa.2.1 aa.2.2 isD1Prune
            (st'', ff')
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fsMut st'.1 st'.2.1 st'.2.2 isD1Prune
    VEOSetsRel (st4.1.add s.svStd, st4.2.1, st4.2.2) (yt4.1.add (toKBDPState s).svStd, yt4.2.1, yt4.2.2) := by
  intro isD1Prune eL eR
  dsimp only
  simp only [dpState_svStd_eq, dpState_gbStd_eq, oSharedStd_eq,
    show (toKBDPState s).g = s.g from rfl,
    show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss = Online.tSO_ss from rfl,
    show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L = Online.tSO_L from rfl,
    show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R = Online.tSO_R from rfl,
    show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in = Online.tSO_in from rfl, soKeyStd_eq]
  rw [sooFanStd_eq s.svStd s gbP gbN _ _ (Online.soKeyStd Online.tSO_in s.g) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd Online.tSO_in s.g) (fun o => soKeyStd_eq Online.tSO_in s.g o)]
  cases Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g) with
  | mk fsStd bsStd =>
    exact touchStd_rel fsStd bsStd s.svStd p.ooCutSep p.e1 p.e2 p.a p.d p.pruneD1 hc

private theorem buildVEOSets_A1_if (p : Online.AutoParams) (sigs : Array Online.DPState) (gbs : Array Nat)
    {x : Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey}
    {y : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey}
    (h0 : VEOSetsRel x y) :
    let isD1Prune := p.d == 1 && p.pruneD1
    let updO := isD1Prune
    let ooMode := p.ooCutSep
    let nkTouchSpecOO (spBs : Online.BBase) (ck : Nat) (ci cj : Int)
        (st : Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey) :=
      let ek := Online.newOOEk spBs.ek ck ooMode ci cj
      Online.touchBBase { spBs with ek } st.1 st.2.1 st.2.2 updO
    let nkTouchFan (fs : Array Online.FKey) (bs : Array Online.BBase) (isEar1 : Bool)
        (st : Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey) :=
      if ooMode == 0 && !(isD1Prune) then
        let st1 := Online.touchFaceArr fs st.1 st.2.1 st.2.2 updO
        bs.foldl (init := st1) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 updO
      else
        let pats := Online.expandNormPats bs.size p.e1 p.e2 p.a
        let off := if isEar1 then 4 else 0
        pats.foldl (init := st) fun a pat =>
          let (a', fsMut) := (List.range bs.size).foldl (init := (a, fs)) fun (aa, ff) idx =>
            let (ck, ci, cj) := pat.specs[idx]!
            let oldB := bs[idx]!
            let nek := Online.newOOEk oldB.ek ck ooMode ci cj
            let ff' := if nek != oldB.ek then ff.set! (off + idx) (Online.renameOOInSOO ff[off + idx]! oldB.ek nek) else ff
            (nkTouchSpecOO oldB ck ci cj aa, ff')
          Online.touchFaceArr fsMut a'.1 a'.2.1 a'.2.2 updO
    let kbTouchSpecOO (spBs : BBase) (ck : Nat) (ci cj : Int)
        (st : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey) :=
      let ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk spBs.ek ck ooMode ci cj
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase { spBs with ek } st.1 st.2.1 st.2.2 updO
    let kbTouchFan (fs : Array FKey) (bs : Array BBase) (isEar1 : Bool)
        (st : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey) :=
      if ooMode == 0 && !isD1Prune then
        let st1 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fs st.1 st.2.1 st.2.2 updO
        bs.foldl (init := st1) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 updO
      else
        let pats := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats bs.size p.e1 p.e2 p.a
        let off := if isEar1 then 4 else 0
        pats.foldl (init := st) fun a pat =>
          let (a', fsMut) := (List.range bs.size).foldl (init := (a, fs)) fun (aa, ff) idx =>
            let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
            let oldB := bs.getD idx default
            let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooMode ci cj
            let ff' := if nek != oldB.ek then ff.set! (off + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (ff.getD (off + idx) default) oldB.ek nek) else ff
            (kbTouchSpecOO oldB ck ci cj aa, ff')
          DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fsMut a'.1 a'.2.1 a'.2.2 updO
    VEOSetsRel
      (sigs.foldl (init := x) fun st1 s =>
        if isD1Prune && s.xb != 0 then st1
        else if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then st1
        else gbs.foldl (init := st1) fun st2 gbP =>
          if p.a == 1 && s.isLp && gbP == 3 then st2
          else gbs.foldl (init := st2) fun st3 gbN =>
            if p.a == 1 && s.isLp && gbN == 3 then st3
            else if p.a == 1 then
              let fl := Online.sooFanLp s gbP gbN
              let st4 := Online.touchFaceArr fl.1 st3.1 st3.2.1 st3.2.2 updO
              let st5 := fl.2.1.foldl (init := st4) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 updO
              let st6 := match fl.2.2.1 with | some bp => Online.touchBBase bp st5.1 st5.2.1 st5.2.2 updO | none => st5
              let st7 := fl.2.2.2.foldl (init := st6) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 updO
              (st7.1.add s.sv, st7.2.1, st7.2.2)
            else
              let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
              let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
              let fb := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
              let st4 := nkTouchFan fb.1 fb.2 false st3
              (st4.1.add s.svStd, st4.2.1, st4.2.2))
      ((sigs.map toKBDPState).foldl (init := y) fun st1 s =>
        if isD1Prune && s.xb != 0 then st1
        else if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then st1
        else gbs.foldl (init := st1) fun st2 gbP =>
          if p.a == 1 && s.isLp && gbP == 3 then st2
          else gbs.foldl (init := st2) fun st3 gbN =>
            if p.a == 1 && s.isLp && gbN == 3 then st3
            else if p.a == 1 then
              let fl := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp s gbP gbN
              let st4 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fl.1 st3.1 st3.2.1 st3.2.2 updO
              let st5 := fl.2.1.foldl (init := st4) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 updO
              let st6 := match fl.2.2.1 with | some bp => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase bp st5.1 st5.2.1 st5.2.2 updO | none => st5
              let st7 := fl.2.2.2.foldl (init := st6) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 updO
              (st7.1.add s.sv, st7.2.1, st7.2.2)
            else
              let eL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) s.g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd gbP s.gbStd)
              let eR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) s.g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s.gbStd gbN)
              let fb := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd s.svStd s gbP gbN eL eR (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in s.g)
              let st4 := kbTouchFan fb.1 fb.2 false st3
              (st4.1.add s.svStd, st4.2.1, st4.2.2)) := by
  intro isD1Prune updO ooMode nkTouchSpecOO nkTouchFan kbTouchSpecOO kbTouchFan
  dsimp only [nkTouchFan, nkTouchSpecOO, kbTouchFan, kbTouchSpecOO, updO, ooMode]
  rw [array_foldl_map, ← Array.foldl_toList (xs := sigs)]
  conv_rhs => rw [← Array.foldl_toList (xs := sigs)]
  refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s ha => ?_) sigs.toList _ _ h0
  dsimp only [toKBDPState, isD1Prune]
  by_cases hs1 : (p.d == 1 && p.pruneD1 && s.xb != 0) = true
  · simp only [hs1, ↓reduceIte]; exact ha
  · have hs1' : (p.d == 1 && p.pruneD1 && s.xb != 0) = false := Bool.eq_false_iff.mpr hs1
    simp only [hs1', Bool.false_eq_true, ↓reduceIte]
    by_cases hr : (p.reg == 0) = true
    · simp only [hr, Bool.true_and]
      by_cases ha1 : (p.a == 1) = true
      · simp only [ha1, ↓reduceIte]
        by_cases hlt : s.xb < 1
        · simp only [hlt, decide_true, ↓reduceIte]; exact ha
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [← Array.foldl_toList (xs := gbs)]
          conv_rhs => rw [← Array.foldl_toList (xs := gbs)]
          refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gbP hb => ?_) gbs.toList _ _ ha
          by_cases hgp : (s.isLp && gbP == 3) = true
          · simp only [hgp, Bool.true_and, ↓reduceIte]; exact hb
          · have hgp' : (s.isLp && gbP == 3) = false := Bool.eq_false_iff.mpr hgp
            simp only [hgp', Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            rw [← Array.foldl_toList (xs := gbs)]
            conv_rhs => rw [← Array.foldl_toList (xs := gbs)]
            refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gbN hc => ?_) gbs.toList _ _ hb
            by_cases hgn : (s.isLp && gbN == 3) = true
            · simp only [hgn, ↓reduceIte]; exact hc
            · have hgn' : (s.isLp && gbN == 3) = false := Bool.eq_false_iff.mpr hgn
              simp only [hgn', Bool.false_eq_true, ↓reduceIte]
              rw [show ({ isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR } : DPState) = toKBDPState s from rfl,
                sooFanLp_eq, dpState_sv_eq]
              cases Online.sooFanLp s gbP gbN with
              | mk fsLp rest =>
                rcases rest with ⟨bsLp, bpOpt, bsTail⟩
                exact touchLp_rel fsLp bsLp bpOpt bsTail s.sv hc (p.d == 1 && p.pruneD1)
      · have ha1' : (p.a == 1) = false := Bool.eq_false_iff.mpr ha1
        simp only [ha1', Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : s.g < 1
        · simp only [hlt, decide_true, ↓reduceIte]; exact ha
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [← Array.foldl_toList (xs := gbs)]
          conv_rhs => rw [← Array.foldl_toList (xs := gbs)]
          refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gbP hb => ?_) gbs.toList _ _ ha
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [← Array.foldl_toList (xs := gbs)]
          conv_rhs => rw [← Array.foldl_toList (xs := gbs)]
          refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gbN hc => ?_) gbs.toList _ _ hb
          rw [show ({ isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR } : DPState) = toKBDPState s from rfl]
          exact touchStd_eq_rel p s gbP gbN hc
    · have hr' : (p.reg == 0) = false := Bool.eq_false_iff.mpr hr
      simp only [hr', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList (xs := gbs)]
      conv_rhs => rw [← Array.foldl_toList (xs := gbs)]
      refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gbP hb => ?_) gbs.toList _ _ ha
      by_cases hgp : (p.a == 1 && s.isLp && gbP == 3) = true
      · simp only [hgp, ↓reduceIte]; exact hb
      · have hgp' : (p.a == 1 && s.isLp && gbP == 3) = false := Bool.eq_false_iff.mpr hgp
        simp only [hgp', Bool.false_eq_true, ↓reduceIte]
        rw [← Array.foldl_toList (xs := gbs)]
        conv_rhs => rw [← Array.foldl_toList (xs := gbs)]
        refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gbN hc => ?_) gbs.toList _ _ hb
        by_cases hgn : (p.a == 1 && s.isLp && gbN == 3) = true
        · simp only [hgn, ↓reduceIte]; exact hc
        · have hgn' : (p.a == 1 && s.isLp && gbN == 3) = false := Bool.eq_false_iff.mpr hgn
          simp only [hgn', Bool.false_eq_true, ↓reduceIte]
          by_cases ha1 : (p.a == 1) = true
          · simp only [ha1, ↓reduceIte]
            rw [show ({ isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR } : DPState) = toKBDPState s from rfl,
              sooFanLp_eq, dpState_sv_eq]
            cases Online.sooFanLp s gbP gbN with
            | mk fsLp rest =>
              rcases rest with ⟨bsLp, bpOpt, bsTail⟩
              exact touchLp_rel fsLp bsLp bpOpt bsTail s.sv hc (p.d == 1 && p.pruneD1)
          · have ha1' : (p.a == 1) = false := Bool.eq_false_iff.mpr ha1
            simp only [ha1', Bool.false_eq_true, ↓reduceIte]
            rw [show ({ isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR } : DPState) = toKBDPState s from rfl]
            exact touchStd_eq_rel p s gbP gbN hc

private theorem buildVEOSets_dead_if (p : Online.AutoParams) (sigs : Array Online.DPState)
    (gbs : Array Nat) (tauBnd : Array Online.VKey)
    {y : Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey}
    {x : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey}
    (hst6 : VEOSetsRel y x) :
    VEOSetsRel
      (if (!(p.d == 1 && p.pruneD1) && p.ooCutSep == 0 && p.a == 0 && (p.reg == 0 || p.allowS1 == 0)) = true then
        let st1 := sigs.foldl (init := y) fun sA s => gbs.foldl (init := sA) fun sB gbP => gbs.foldl (init := sB) fun sC gbN =>
          let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
          let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
          let (fs, bs) := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
          let sD := Online.touchFaceArr fs sC.1 sC.2.1 sC.2.2 false
          bs.foldl (init := sD) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 false
        let d2 := fun st => sigs.foldl (init := st) fun sA s1 => sigs.foldl (init := sA) fun sB s2 =>
          (List.range (p.gMax + 1)).foldl (init := sB) fun sC gT =>
            let sh := Online.buildEar1StdShape { p with etp := 0, ees := 0 } s1 s2 gT
            let sD := Online.touchFaceArr sh.fsBase (sC.1.add sh.svT) sC.2.1 sC.2.2 false
            let sE := sh.bsBase.foldl (init := sD) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 false
            tauBnd.foldl (init := sE) fun sF tau => Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false
        if (p.allowS1 == 0 && p.e1 == 0 && p.e2 == 0) = true then d2 st1
        else if (p.allowS1 == 0 && p.e2 == 0) = true then d2 st1
        else if (p.allowS1 == 1 && p.e1 == 0 && p.e2 == 0 && p.s1gMax < p.gMax) = true then d2 st1
        else st1
      else y)
      (if (!(p.d == 1 && p.pruneD1) && p.ooCutSep == 0 && p.a == 0 && (p.reg == 0 || p.allowS1 == 0)) = true then
        let st1 := (sigs.map toKBDPState).foldl (init := x) fun sA s => gbs.foldl (init := sA) fun sB gbP => gbs.foldl (init := sB) fun sC gbN =>
          let eL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) s.g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd gbP s.gbStd)
          let eR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) s.g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s.gbStd gbN)
          let (fs, bs) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd s.svStd s gbP gbN eL eR (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in s.g)
          let sD := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fs sC.1 sC.2.1 sC.2.2 false
          bs.foldl (init := sD) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 false
        let d2 := fun st => (sigs.map toKBDPState).foldl (init := st) fun sA s1 => (sigs.map toKBDPState).foldl (init := sA) fun sB s2 =>
          (List.range (p.gMax + 1)).foldl (init := sB) fun sC gT =>
            let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape { toKBAutoParams p with etp := 0, ees := 0 } s1 s2 gT
            let sD := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr sh.fsBase (sC.1.add sh.svT) sC.2.1 sC.2.2 false
            let sE := sh.bsBase.foldl (init := sD) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 false
            (tauBnd.map toKBVKey).foldl (init := sE) fun sF tau => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false
        if ((p.allowS1 == 0 && p.e2 == 0) || (p.allowS1 == 1 && p.e1 == 0 && p.e2 == 0 && p.s1gMax < p.gMax)) = true then d2 st1
        else st1
      else x) := by
  have hdead2 : ∀ y' x', VEOSetsRel y' x' → VEOSetsRel
      (sigs.foldl (init := y') fun sA s1 => sigs.foldl (init := sA) fun sB s2 =>
        (List.range (p.gMax + 1)).foldl (init := sB) fun sC gT =>
          let sh := Online.buildEar1StdShape { p with etp := 0, ees := 0 } s1 s2 gT
          let sD := Online.touchFaceArr sh.fsBase (sC.1.add sh.svT) sC.2.1 sC.2.2 false
          let sE := sh.bsBase.foldl (init := sD) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 false
          tauBnd.foldl (init := sE) fun sF tau => Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false)
      ((sigs.map toKBDPState).foldl (init := x') fun sA s1 => (sigs.map toKBDPState).foldl (init := sA) fun sB s2 =>
        (List.range (p.gMax + 1)).foldl (init := sB) fun sC gT =>
          let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape { toKBAutoParams p with etp := 0, ees := 0 } s1 s2 gT
          let sD := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr sh.fsBase (sC.1.add sh.svT) sC.2.1 sC.2.2 false
          let sE := sh.bsBase.foldl (init := sD) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 false
          (tauBnd.map toKBVKey).foldl (init := sE) fun sF tau => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false) := by
    intro y' x' hxy
    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s1 ha => ?_) sigs.toList _ _ hxy
    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s2 hb => ?_) sigs.toList _ _ ha
    refine list_foldl_rel VEOSetsRel _ _ (fun sC xC gT hc => ?_) (List.range (p.gMax + 1)) _ _ hb
    have hsh := buildEar1StdShape_eq { p with etp := 0, ees := 0 } s1 s2 gT
    change DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape { toKBAutoParams p with etp := 0, ees := 0 } _ _ gT = _ at hsh
    rw [hsh]; dsimp only [toKBEar1Shape]
    let sh := Online.buildEar1StdShape { p with etp := 0, ees := 0 } s1 s2 gT
    have hd := touchFaceArr_rel (fs := sh.fsBase)
      (y := (sC.1.add sh.svT, sC.2.1, sC.2.2))
      (x := (xC.1.add (toKBVKey sh.svT), xC.2.1, xC.2.2))
      ⟨fastSetRel_add toKBVKey_inj hc.v sh.svT, hc.e, hc.o⟩ false
    have he := touchBBaseArr_rel (bs := sh.bsBase) hd false
    rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd), ← Array.foldl_toList (xs := tauBnd)]
    exact list_foldl_rel VEOSetsRel
      (fun sF tau => Online.touchFaceSets (Online.mkDSSFace p s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false)
      (fun sF tau => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) (toKBVKey tau) (toKBEKey sh.ekSS)) sF.1 sF.2.1 sF.2.2 false)
      (fun _ _ tau hf => by rw [mkDSSFace_eq]; exact touchFaceSets_rel hf false)
      tauBnd.toList _ _ he
  have hbool : ((p.allowS1 == 0 && p.e2 == 0) || (p.allowS1 == 1 && p.e1 == 0 && p.e2 == 0 && p.s1gMax < p.gMax)) = true ↔
      (p.allowS1 == 0 && p.e1 == 0 && p.e2 == 0) = true ∨
      (p.allowS1 == 0 && p.e2 == 0) = true ∨
      (p.allowS1 == 1 && p.e1 == 0 && p.e2 == 0 && p.s1gMax < p.gMax) = true := by
    cases p.allowS1 == 0 <;> cases p.e1 == 0 <;> cases p.e2 == 0 <;>
      cases p.allowS1 == 1 <;> cases decide (p.s1gMax < p.gMax) <;> simp
  by_cases houter : (!(p.d == 1 && p.pruneD1) && p.ooCutSep == 0 && p.a == 0 && (p.reg == 0 || p.allowS1 == 0)) = true
  · simp only [houter, ↓reduceIte]
    have hd1 : VEOSetsRel
        (sigs.foldl (init := y) fun sA s => gbs.foldl (init := sA) fun sB gbP => gbs.foldl (init := sB) fun sC gbN =>
          let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
          let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
          let (fs, bs) := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
          let sD := Online.touchFaceArr fs sC.1 sC.2.1 sC.2.2 false
          bs.foldl (init := sD) fun a b => Online.touchBBase b a.1 a.2.1 a.2.2 false)
        ((sigs.map toKBDPState).foldl (init := x) fun sA s => gbs.foldl (init := sA) fun sB gbP => gbs.foldl (init := sB) fun sC gbN =>
          let eL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) s.g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd gbP s.gbStd)
          let eR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if s.g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) s.g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd s.gbStd gbN)
          let (fs, bs) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd s.svStd s gbP gbN eL eR (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in s.g)
          let sD := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceArr fs sC.1 sC.2.1 sC.2.2 false
          bs.foldl (init := sD) fun a b => DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchBBase b a.1 a.2.1 a.2.2 false) := by
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel VEOSetsRel _ _ (fun _ _ s ha => ?_) sigs.toList _ _ hst6
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gbP hb => ?_) gbs.toList _ _ ha
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel VEOSetsRel _ _ (fun _ _ gbN hc => ?_) gbs.toList _ _ hb
      simp only [dpState_svStd_eq, dpState_gbStd_eq, oSharedStd_eq, soKeyStd_eq]
      rw [sooFanStd_eq s.svStd s gbP gbN _ _ (Online.soKeyStd Online.tSO_in s.g) _ (fun _ => rfl)]
      exact touchBBaseArr_rel (touchFaceArr_rel hc false) false
    by_cases hL1 : (p.allowS1 == 0 && p.e1 == 0 && p.e2 == 0) = true
    · simp only [hL1, hbool.mpr (Or.inl hL1), ↓reduceIte]; exact hdead2 _ _ hd1
    · simp only [Bool.eq_false_iff.mpr hL1, Bool.false_eq_true, ↓reduceIte]
      by_cases hL2 : (p.allowS1 == 0 && p.e2 == 0) = true
      · simp only [hL2, ↓reduceIte]; exact hdead2 _ _ hd1
      · simp only [Bool.eq_false_iff.mpr hL2, Bool.false_eq_true, ↓reduceIte]
        by_cases hL3 : (p.allowS1 == 1 && p.e1 == 0 && p.e2 == 0 && p.s1gMax < p.gMax) = true
        · simp only [hL3, ↓reduceIte]; exact hdead2 _ _ hd1
        · simp only [Bool.eq_false_iff.mpr hL3, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact hd1
  · simp only [Bool.eq_false_iff.mpr houter, Bool.false_eq_true, ↓reduceIte]
    exact hst6

private theorem buildVEOSets_condB_if (p : Online.AutoParams) (tauAll : Array Online.VKey)
    (isD1Prune : Bool)
    {y : Online.FastSet Online.VKey × Online.FastSet Online.EKey × Online.FastSet Online.VKey}
    {x : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet EKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey}
    (hst5 : VEOSetsRel y x) :
    VEOSetsRel
      (if (decide (p.fHi < 1) || p.d == 1 && p.pruneD1) = true then y
       else (List.range tauAll.size).foldl (init := y) fun st1 i0 =>
         (List.range (tauAll.size - i0)).foldl (init := st1) fun st2 di1 =>
           (List.range (tauAll.size - (i0 + di1))).foldl (init := st2) fun st3 di2 =>
             let t0 := tauAll[i0]!; let t1 := tauAll[i0 + di1]!; let t2 := tauAll[i0 + di1 + di2]!
             let f := if p.a == 1 then
               let mkDD (a b : Online.VKey) : Option Online.EKey × Int :=
                 let lo := if Online.cmpVKey a b == .gt then b else a
                 let hi := if Online.cmpVKey a b == .gt then a else b
                 (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if Online.cmpVKey a b == .lt then 1 else -1)
               let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
               Online.canonFKey Online.tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
             else Online.canonFKey Online.tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
             Online.touchFaceSets f st3.1 st3.2.1 st3.2.2 isD1Prune)
      (if (decide (p.fHi < 1) || p.d == 1 && p.pruneD1) = true then x
       else (List.range (tauAll.map toKBVKey).size).foldl (init := x) fun st1 i0 =>
         (List.range ((tauAll.map toKBVKey).size - i0)).foldl (init := st1) fun st2 di1 =>
           (List.range ((tauAll.map toKBVKey).size - (i0 + di1))).foldl (init := st2) fun st3 di2 =>
             DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace p.a ((tauAll.map toKBVKey).getD i0 default) ((tauAll.map toKBVKey).getD (i0 + di1) default) ((tauAll.map toKBVKey).getD (i0 + di1 + di2) default)) st3.1 st3.2.1 st3.2.2 isD1Prune) := by
  have hdefV : toKBVKey default = default := rfl
  by_cases hcb : (decide (p.fHi < 1) || p.d == 1 && p.pruneD1) = true
  · simp only [hcb, ↓reduceIte]; exact hst5
  · simp only [Bool.eq_false_iff.mpr hcb, Bool.false_eq_true, ↓reduceIte, Array.size_map]
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ i0 ha => ?_) (List.range tauAll.size) _ _ hst5
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ di1 hb => ?_) (List.range (tauAll.size - i0)) _ _ ha
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ di2 hc => ?_) (List.range (tauAll.size - (i0 + di1))) _ _ hb
    simp only [array_getD_map_def toKBVKey hdefV, ← array_getD_eq_getBang, mkDDDFace_eq]
    exact touchFaceSets_rel hc isD1Prune

private theorem buildVEOSets_rel (p : Online.AutoParams) :
    VEOSetsRel (Online.buildVEOSets p) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildVEOSets (toKBAutoParams p)) := by
  have hdefV : toKBVKey default = default := rfl
  have hdefB : toKBBBase default = default := rfl
  have hdefF : toKBFKey default = default := rfl
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildVEOSets Online.buildVEOSets
  simp (config := { zeta := false, zetaDelta := false }) only [buildTauBnd_eq, buildTauInt_eq, buildSigmas_eq, buildGbs_eq, activeTausOf_eq]
  have hp : (toKBAutoParams p).d = p.d ∧ (toKBAutoParams p).pruneD1 = p.pruneD1 ∧
      (toKBAutoParams p).a = p.a ∧ (toKBAutoParams p).ooCutSep = p.ooCutSep ∧
      (toKBAutoParams p).gMax = p.gMax ∧ (toKBAutoParams p).gLpMax = p.gLpMax ∧
      (toKBAutoParams p).s1gMax = p.s1gMax ∧ (toKBAutoParams p).maxMp = p.maxMp ∧
      (toKBAutoParams p).e1 = p.e1 ∧ (toKBAutoParams p).e2 = p.e2 ∧
      (toKBAutoParams p).reg = p.reg ∧ (toKBAutoParams p).allowS1 = p.allowS1 ∧
      (toKBAutoParams p).maxC2 = p.maxC2 ∧ (toKBAutoParams p).fHi = p.fHi ∧
      (toKBAutoParams p).no00 = p.no00 ∧ (toKBAutoParams p).degDMin = p.degDMin ∧
      (toKBAutoParams p).degDMax = p.degDMax ∧ (toKBAutoParams p).K = p.K ∧
      (toKBAutoParams p).degCap = p.degCap :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp (config := { zeta := false, zetaDelta := false }) only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  set tauBnd := Online.buildTauBnd p
  set tauAll := tauBnd ++ Online.buildTauInt p
  set sigs := Online.buildSigmas p
  set gbs := Online.buildGbs p
  let isD1Prune := p.d == 1 && p.pruneD1
  let activeTaus :=
    if !isD1Prune then tauBnd
    else ((List.range ((if p.degDMax > 0 then p.degDMax else min p.K p.degCap) - p.degDMin + 1)).foldl
      (init := Online.FastSet.empty 16) fun acc dt =>
        acc.add (Online.mkV1 Online.tD (min (p.degDMin + dt) p.degCap))).toSorted Online.cmpVKey
  let activeTau : Online.VKey → Bool := fun t => if !isD1Prune then true else activeTaus.any (· == t)
  set effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
  have hactAny : ∀ (isD1 : Bool) (ts : Array Online.VKey),
      (tauBnd.map toKBVKey).any (fun t => if (!isD1) = true then true else (ts.map toKBVKey).any (· == t)) =
      tauBnd.any (fun t => if (!isD1) = true then true else ts.any (· == t)) := by
    intro isD1 ts; cases isD1
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.any_map]
      exact congrArg (fun p => tauBnd.any p) (funext fun t =>
        congrArg (fun q => ts.any q) (funext fun x => beq_of_inj toKBVKey_inj x t))
  have hactPt : ∀ (isD1 : Bool) (ts : Array Online.VKey) (t : Online.VKey),
      (if (!isD1) = true then true else (ts.map toKBVKey).any (· == toKBVKey t)) =
      (if (!isD1) = true then true else ts.any (· == t)) := by
    intro isD1 ts t; cases isD1
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.any_map]
      exact congrArg (fun q => ts.any q) (funext fun x => beq_of_inj toKBVKey_inj x t)
  have haddVArr : ∀ (xs : Array Online.VKey) {a : Online.FastSet Online.VKey} {b : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet VKey},
      FastSetRel toKBVKey a b → FastSetRel toKBVKey (xs.foldl (init := a) (·.add ·)) ((xs.map toKBVKey).foldl (init := b) (·.add ·)) := by
    intro xs a b h; rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    exact list_foldl_rel (FastSetRel toKBVKey) _ _ (fun _ _ x hx => fastSetRel_add toKBVKey_inj hx x) xs.toList _ _ h
  have hv0_0 := haddVArr tauAll (fastSetRel_empty toKBVKey 128)
  have ho0_0 : FastSetRel toKBVKey
      (if p.a == 1 then
        #[Online.mkV0 Online.tO_LA, Online.mkV0 Online.tO_LD, Online.mkV0 Online.tO5, Online.mkV0 Online.tO4, Online.mkV0 Online.tO3].foldl (init := Online.FastSet.empty 16) (·.add ·)
       else
        (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
          (init := #[Online.mkV0 Online.tO5, Online.mkV2 Online.tO4 0 0, Online.mkV2 Online.tO4 0 1, Online.mkV2 Online.tO4 1 0, Online.mkV2 Online.tO4 1 1].foldl (init := Online.FastSet.empty 32) (·.add ·))
          fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (Online.o3Std (2 + dg) pos))
      (if p.a == 1 then
        #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LA, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LD, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) (·.add ·)
       else
        (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
          (init := #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 1].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 32) (·.add ·))
          fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std (2 + dg) pos)) := by
    by_cases ha : (p.a == 1) = true
    · simp only [ha, ↓reduceIte]
      have h0 : FastSetRel toKBVKey (Online.FastSet.empty 16) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) :=
        fastSetRel_empty toKBVKey 16
      have h1 := fastSetRel_add toKBVKey_inj h0 (Online.mkV0 Online.tO_LA)
      have h2 := fastSetRel_add toKBVKey_inj h1 (Online.mkV0 Online.tO_LD)
      have h3 := fastSetRel_add toKBVKey_inj h2 (Online.mkV0 Online.tO5)
      have h4 := fastSetRel_add toKBVKey_inj h3 (Online.mkV0 Online.tO4)
      exact fastSetRel_add toKBVKey_inj h4 (Online.mkV0 Online.tO3)
    · have haf := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte]
      have h0 : FastSetRel toKBVKey (Online.FastSet.empty 32) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 32) :=
        fastSetRel_empty toKBVKey 32
      have h1 := fastSetRel_add toKBVKey_inj h0 (Online.mkV0 Online.tO5)
      have h2 := fastSetRel_add toKBVKey_inj h1 (Online.mkV2 Online.tO4 0 0)
      have h3 := fastSetRel_add toKBVKey_inj h2 (Online.mkV2 Online.tO4 0 1)
      have h4 := fastSetRel_add toKBVKey_inj h3 (Online.mkV2 Online.tO4 1 0)
      have h5 := fastSetRel_add toKBVKey_inj h4 (Online.mkV2 Online.tO4 1 1)
      refine list_foldl_rel (FastSetRel toKBVKey) _ _ (fun _ _ dg h => ?_) _ _ _ h5
      exact list_foldl_rel (FastSetRel toKBVKey) _ _ (fun _ _ pos h2 => by rw [o3Std_eq]; exact fastSetRel_add toKBVKey_inj h2 _) _ _ _ h
  have hv0_1' : FastSetRel toKBVKey
      ((if p.a == 1 then
        #[Online.mkV0 Online.tO_LA, Online.mkV0 Online.tO_LD, Online.mkV0 Online.tO5, Online.mkV0 Online.tO4, Online.mkV0 Online.tO3].foldl (init := Online.FastSet.empty 16) (·.add ·)
       else
        (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
          (init := #[Online.mkV0 Online.tO5, Online.mkV2 Online.tO4 0 0, Online.mkV2 Online.tO4 0 1, Online.mkV2 Online.tO4 1 0, Online.mkV2 Online.tO4 1 1].foldl (init := Online.FastSet.empty 32) (·.add ·))
          fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (Online.o3Std (2 + dg) pos)).items.foldl
        (init := tauAll.foldl (init := Online.FastSet.empty 128) (·.add ·)) (·.add ·))
      ((if p.a == 1 then
        #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LA, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LD, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) (·.add ·)
       else
        (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
          (init := #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 1].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 32) (·.add ·))
          fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std (2 + dg) pos)).items.foldl
        (init := (tauAll.map toKBVKey).foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 128) (·.add ·)) (·.add ·)) := by
    rw [ho0_0.items_eq]; exact haddVArr _ hv0_0
  -- st0_v / st0_o (explicit, placeholder-free)
  have hst0_o : FastSetRel toKBVKey
      (if isD1Prune then Online.FastSet.empty 16
       else if p.a == 1 then
         #[Online.mkV0 Online.tO_LA, Online.mkV0 Online.tO_LD, Online.mkV0 Online.tO5, Online.mkV0 Online.tO4, Online.mkV0 Online.tO3].foldl (init := Online.FastSet.empty 16) (·.add ·)
       else
         (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
           (init := #[Online.mkV0 Online.tO5, Online.mkV2 Online.tO4 0 0, Online.mkV2 Online.tO4 0 1, Online.mkV2 Online.tO4 1 0, Online.mkV2 Online.tO4 1 1].foldl (init := Online.FastSet.empty 32) (·.add ·))
           fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (Online.o3Std (2 + dg) pos))
      (if isD1Prune then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16
       else if p.a == 1 then
         #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LA, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LD, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) (·.add ·)
       else
         (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
           (init := #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 1].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 32) (·.add ·))
           fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std (2 + dg) pos)) := by
    by_cases hd : isD1Prune = true <;> simp only [hd, Bool.false_eq_true, ↓reduceIte]
    · exact fastSetRel_empty toKBVKey 16
    · exact ho0_0
  have hst0_v : FastSetRel toKBVKey
      (if isD1Prune then (tauAll.filter activeTau).foldl (init := Online.FastSet.empty 64) (·.add ·)
       else if p.ooCutSep > 0 then
         (if isD1Prune then Online.FastSet.empty 16
          else if p.a == 1 then
           #[Online.mkV0 Online.tO_LA, Online.mkV0 Online.tO_LD, Online.mkV0 Online.tO5, Online.mkV0 Online.tO4, Online.mkV0 Online.tO3].foldl (init := Online.FastSet.empty 16) (·.add ·)
          else
           (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
             (init := #[Online.mkV0 Online.tO5, Online.mkV2 Online.tO4 0 0, Online.mkV2 Online.tO4 0 1, Online.mkV2 Online.tO4 1 0, Online.mkV2 Online.tO4 1 1].foldl (init := Online.FastSet.empty 32) (·.add ·))
             fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (Online.o3Std (2 + dg) pos)).items.foldl
           (init := tauAll.foldl (init := Online.FastSet.empty 64) (·.add ·)) (·.add ·)
       else
         sigs.foldl (init := (if p.a == 1 then
           #[Online.mkV0 Online.tO_LA, Online.mkV0 Online.tO_LD, Online.mkV0 Online.tO5, Online.mkV0 Online.tO4, Online.mkV0 Online.tO3].foldl (init := Online.FastSet.empty 16) (·.add ·)
          else
           (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
             (init := #[Online.mkV0 Online.tO5, Online.mkV2 Online.tO4 0 0, Online.mkV2 Online.tO4 0 1, Online.mkV2 Online.tO4 1 0, Online.mkV2 Online.tO4 1 1].foldl (init := Online.FastSet.empty 32) (·.add ·))
             fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (Online.o3Std (2 + dg) pos)).items.foldl
           (init := tauAll.foldl (init := Online.FastSet.empty 128) (·.add ·)) (·.add ·))
           fun st s => st.add (if p.a == 1 then s.sv else s.svStd))
      (if isD1Prune then ((tauAll.map toKBVKey).filter (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t))).foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 64) (·.add ·)
       else if p.ooCutSep > 0 then
         (if isD1Prune then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16
          else if p.a == 1 then
           #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LA, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LD, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) (·.add ·)
          else
           (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
             (init := #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 1].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 32) (·.add ·))
             fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std (2 + dg) pos)).items.foldl
           (init := (tauAll.map toKBVKey).foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 64) (·.add ·)) (·.add ·)
       else
         (sigs.map toKBDPState).foldl (init := (if p.a == 1 then
           #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LA, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO_LD, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO3].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16) (·.add ·)
          else
           (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl
             (init := #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV0 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO5, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 0 1, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 0, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkV2 DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tO4 1 1].foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 32) (·.add ·))
             fun st dg => (List.range (2 + dg - 1)).foldl (init := st) fun st2 pos => st2.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.o3Std (2 + dg) pos)).items.foldl
           (init := (tauAll.map toKBVKey).foldl (init := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 128) (·.add ·)) (·.add ·))
           fun st s => st.add (if p.a == 1 then s.sv else s.svStd)) := by
    by_cases hd : isD1Prune = true
    · simp only [hd, ↓reduceIte]
      have hf : (tauAll.map toKBVKey).filter (fun t => if (!true) = true then true else (activeTaus.map toKBVKey).any (· == t)) =
          (tauAll.filter activeTau).map toKBVKey := by
        rw [Array.filter_map]; congr 1; congr 1; funext t
        rw [Bool.eq_iff_iff]; simp [activeTau, hd, toKBVKey_inj.eq_iff]
      rw [hf]; exact haddVArr _ (fastSetRel_empty toKBVKey 64)
    · have hdf := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      by_cases hoo : p.ooCutSep > 0
      · simp only [hoo, ↓reduceIte]; rw [ho0_0.items_eq]
        exact haddVArr _ (haddVArr tauAll (fastSetRel_empty toKBVKey 64))
      · simp only [hoo, ↓reduceIte]
        have hs := list_foldl_rel (FastSetRel toKBVKey)
          (fun st s => st.add (if p.a == 1 then s.sv else s.svStd))
          (fun st s => st.add (if p.a == 1 then (toKBDPState s).sv else (toKBDPState s).svStd))
          (fun _ _ s h => by simp only [dpState_sv_eq, dpState_svStd_eq]; split_ifs <;> exact fastSetRel_add toKBVKey_inj h _)
          sigs.toList _ _ hv0_1'
        rw [← Array.foldl_toList (xs := sigs), array_foldl_map, ← Array.foldl_toList (xs := sigs)]
        rw [ho0_0.items_eq] at hs ⊢
        exact hs
  refine buildVEOSets_dead_if p sigs gbs tauBnd ?_
  have hcb_fn : ∀ {y x}, VEOSetsRel y x → VEOSetsRel
      ((List.range tauAll.size).foldl (init := y) fun st1 i0 =>
        (List.range (tauAll.size - i0)).foldl (init := st1) fun st2 di1 =>
          (List.range (tauAll.size - (i0 + di1))).foldl (init := st2) fun st3 di2 =>
            let t0 := tauAll[i0]!; let t1 := tauAll[i0 + di1]!; let t2 := tauAll[i0 + di1 + di2]!
            let f := if p.a == 1 then
              let mkDD (a b : Online.VKey) : Option Online.EKey × Int :=
                let lo := if Online.cmpVKey a b == .gt then b else a
                let hi := if Online.cmpVKey a b == .gt then a else b
                (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if Online.cmpVKey a b == .lt then 1 else -1)
              let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
              Online.canonFKey Online.tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
            else Online.canonFKey Online.tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
            Online.touchFaceSets f st3.1 st3.2.1 st3.2.2 isD1Prune)
      ((List.range (tauAll.map toKBVKey).size).foldl (init := x) fun st1 i0 =>
        (List.range ((tauAll.map toKBVKey).size - i0)).foldl (init := st1) fun st2 di1 =>
          (List.range ((tauAll.map toKBVKey).size - (i0 + di1))).foldl (init := st2) fun st3 di2 =>
            DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.touchFaceSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace p.a ((tauAll.map toKBVKey).getD i0 default) ((tauAll.map toKBVKey).getD (i0 + di1) default) ((tauAll.map toKBVKey).getD (i0 + di1 + di2) default)) st3.1 st3.2.1 st3.2.2 isD1Prune) := by
    intro y x hst5; rw [Array.size_map]
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ i0 ha => ?_) (List.range tauAll.size) _ _ hst5
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ di1 hb => ?_) (List.range (tauAll.size - i0)) _ _ ha
    refine list_foldl_rel VEOSetsRel _ _ (fun _ _ di2 hc => ?_) (List.range (tauAll.size - (i0 + di1))) _ _ hb
    simp only [array_getD_map_def toKBVKey hdefV, ← array_getD_eq_getBang, mkDDDFace_eq]
    exact touchFaceSets_rel hc isD1Prune
  rw [← Array.map_append]
  by_cases hcb : (decide (p.fHi < 1) || p.d == 1 && p.pruneD1) = true
  · rw [ite_eq_left hcb, ite_eq_left hcb]
    refine buildVEOSets_A3_2_if p isD1Prune effMp sigs tauBnd activeTaus activeTau (hactPt isD1Prune activeTaus) ?_
    refine buildVEOSets_A3_ear_if p isD1Prune sigs tauBnd activeTaus activeTau (hactPt isD1Prune activeTaus) (hactAny isD1Prune activeTaus) ?_
    refine buildVEOSets_A3_if p isD1Prune sigs tauBnd activeTaus activeTau (hactPt isD1Prune activeTaus) (hactAny isD1Prune activeTaus) ?_
    refine buildVEOSets_A2_if p isD1Prune sigs tauBnd ?_
    refine buildVEOSets_A1_if p sigs gbs ?_
    exact ⟨hst0_v, fastSetRel_empty toKBEKey 256, hst0_o⟩
  · rw [ite_eq_right hcb, ite_eq_right hcb]
    refine hcb_fn ?_
    refine buildVEOSets_A3_2_if p isD1Prune effMp sigs tauBnd activeTaus activeTau (hactPt isD1Prune activeTaus) ?_
    refine buildVEOSets_A3_ear_if p isD1Prune sigs tauBnd activeTaus activeTau (hactPt isD1Prune activeTaus) (hactAny isD1Prune activeTaus) ?_
    refine buildVEOSets_A3_if p isD1Prune sigs tauBnd activeTaus activeTau (hactPt isD1Prune activeTaus) (hactAny isD1Prune activeTaus) ?_
    refine buildVEOSets_A2_if p isD1Prune sigs tauBnd ?_
    refine buildVEOSets_A1_if p sigs gbs ?_
    exact ⟨hst0_v, fastSetRel_empty toKBEKey 256, hst0_o⟩

theorem buildDonorMaps_of_diag {ds : Online.K4DonorSpec} {nkDm : Online.DonorMaps}
    (h : Online.buildDonorMapsDiag ds = .ok nkDm) :
    ∃ kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps (toKBDonorSpec ds) = some kbDm ∧
      kbDm.L = nkDm.L ∧ kbDm.cp = nkDm.cp ∧ kbDm.ptMode = nkDm.ptMode ∧
      (∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v) ∧
      (∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e) ∧
      (∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e) ∧
      (∀ v, kbDm.p1Map.getOpt (toKBVKey v) = nkDm.p1Map.getOpt v) ∧
      (∀ v, kbDm.p2Map.getOpt (toKBVKey v) = nkDm.p2Map.getOpt v) := by
  let pNK : Online.AutoParams := {
    B := ds.B, K := ds.K, d := ds.d, e1 := ds.e1, a := ds.a, e2 := ds.e2,
    gMax := ds.gMax, gLpMax := ds.gLpMax, s1gMax := ds.s1gMax, degCap := ds.degCap,
    reg := 1, allowS1 := ds.allowS1, fLo := 0, fHi := ds.fHi,
    degDMin := ds.degDMin, degDMax := ds.degDMax, maxD4 := ds.maxD4,
    twoD4AdjGe8 := ds.twoD4AdjGe8, maxC2 := ds.maxC2, maxMp := ds.maxMp,
    etp := ds.etp, ees := ds.ees, e2tp := ds.e2tp, e2es := ds.e2es,
    useIc := ds.useIc, kOff := ds.kOff, icLe := ds.icLe, ooCutSep := ds.ooCutSep,
    no00 := ds.no00, mTauMode := ds.mTauMode, gThrPrice := ds.gThrPrice,
    factoredC6 := ds.factoredC6, exclCore := #[], pruneD1 := (ds.ptMode != 4) }
  have hrel := buildVEOSets_rel pNK
  have hvS := fastSetRel_toSorted cmpVKey_eq hrel.v
  have heS := fastSetRel_toSorted cmpEKey_eq hrel.e
  have hoS := fastSetRel_toSorted cmpVKey_eq hrel.o
  unfold toKBAutoParams at hvS heS hoS
  dsimp only [pNK] at hvS heS hoS
  unfold Online.buildDonorMapsDiag at h
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, toKBDonorSpec] at h ⊢
  change (let p := pNK; _) = Except.ok nkDm at h
  dsimp only at h ⊢
  cases hm1 : Online.buildSortedMap ((Online.buildVEOSets pNK).1.toSorted Online.cmpVKey) ds.pArr with
  | none => rw [hm1] at h; cases h
  | some pMap =>
    rw [hm1] at h
    cases hm2 : Online.buildSortedMap ((Online.buildVEOSets pNK).2.1.toSorted Online.cmpEKey) ds.lxArr with
    | none => rw [hm2] at h; cases h
    | some lxMap =>
      rw [hm2] at h
      cases hm3 : Online.buildSortedMap ((Online.buildVEOSets pNK).2.1.toSorted Online.cmpEKey) ds.leArr with
      | none => rw [hm3] at h; cases h
      | some leMap =>
        rw [hm3] at h
        cases hm4 : Online.buildSortedMap ((Online.buildVEOSets pNK).2.2.toSorted Online.cmpVKey) ds.p1Arr with
        | none => rw [hm4] at h; cases h
        | some p1Map =>
          rw [hm4] at h
          cases hm5 : Online.buildSortedMap ((Online.buildVEOSets pNK).2.2.toSorted Online.cmpVKey) ds.p2Arr with
          | none => rw [hm5] at h; cases h
          | some p2Map =>
            rw [hm5] at h; cases h
            obtain ⟨kp, hkp, _, _, hpEq⟩ := buildSortedMap_transport toKBVKey_inj hm1
            obtain ⟨klx, hklx, _, _, hlxEq⟩ := buildSortedMap_transport toKBEKey_inj hm2
            obtain ⟨kle, hkle, _, _, hleEq⟩ := buildSortedMap_transport toKBEKey_inj hm3
            obtain ⟨kp1, hkp1, _, _, hp1Eq⟩ := buildSortedMap_transport toKBVKey_inj hm4
            obtain ⟨kp2, hkp2, _, _, hp2Eq⟩ := buildSortedMap_transport toKBVKey_inj hm5
            rw [← hvS, ← heS, ← hoS, hkp, hklx, hkle, hkp1, hkp2]
            exact ⟨⟨ds.L, ds.cp, ds.ptMode, kp, klx, kle, kp1, kp2⟩, rfl, rfl, rfl, rfl,
              hpEq, hlxEq, hleEq, hp1Eq, hp2Eq⟩

private theorem collectUsedSets_A3_2_if (p : Online.AutoParams) (isD1Prune : Bool) (effMp : Nat)
    (sigs : Array Online.DPState) (tauBnd activeTaus : Array Online.VKey)
    (activeTau : Online.VKey → Bool)
    (hactPt : ∀ t, (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == toKBVKey t)) = activeTau t)
    (hactAny : (tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) = tauBnd.any activeTau)
    {y : Online.FastSet Online.FKey × Online.FastSet Online.BSpec}
    {x : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet FKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet BSpec}
    (h4 : FastSetRel toKBFKey y.1 x.1 ∧ FastSetRel toKBBSpec y.2 x.2) :
    let R2 := fun (a : Online.FastSet Online.FKey × Online.FastSet Online.BSpec) (b : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet FKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet BSpec) =>
      FastSetRel toKBFKey a.1 b.1 ∧ FastSetRel toKBBSpec a.2 b.2
    R2
      (if (p.maxC2 == 0) = true then y
       else sigs.foldl (init := y) fun st1 s1 =>
         if isD1Prune && s1.xb != 0 then st1
         else sigs.foldl (init := st1) fun st2 s2 =>
           if isD1Prune && s2.xb != 0 then st2
           else if !tauBnd.any activeTau then st2
           else #[Online.t2L, Online.t2R].foldl (init := st2) fun st3 kindTag =>
             (List.range p.gMax).foldl (init := st3) fun st4 dgT =>
               let gT := 1 + dgT
               let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
               (List.range (gMHi + 1)).foldl (init := st4) fun st5 gM =>
                 let sh := Online.buildEar2Shape p s1 s2 kindTag gT gM
                 let fs1 := tauBnd.foldl (init := st5.1) fun fS tau =>
                   if activeTau tau then fS.add (Online.mkDSSFace p s1 s2 tau sh.ekRoot) else fS
                 if p.factoredC6 == 1 then
                   let fs2 := sh.fsBase.foldl (init := fs1) (·.add ·)
                   let bs1 := sh.bsBase.foldl (init := st5.2) fun bS b =>
                     if p.e1 == 0 && p.e2 == 0 then bS.add ⟨b, 0, 0, 0⟩
                     else #[0, 1, 2].foldl (init := bS) fun bS1 kd =>
                       if (kd == 1 && p.e1 == 0) || (kd == 2 && p.e2 == 0) then bS1
                       else
                         let be : Int := if kd > 0 then 1 else 0
                         #[0, 1].foldl (init := bS1) fun bS2 bp =>
                           if (p.e1 + p.e2 == 1) && be == 1 && bp == 1 then bS2
                           else #[0, 1].foldl (init := bS2) fun bS3 bn =>
                             if (p.e1 + p.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then bS3
                             else bS3.add ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩
                   (fs2, bs1)
                 else
                   let pats := Online.expandNormPats sh.bsBase.size p.e1 p.e2 0
                   pats.foldl (init := (fs1, st5.2)) fun (fS, bS) pat =>
                     let fsM := (List.range sh.bsBase.size).foldl (init := sh.fsBase) fun arr idx =>
                       let (ck, ci, cj) := pat.specs[idx]!
                       let nek := Online.newOOEk sh.bsBase[idx]!.ek ck p.ooCutSep ci cj
                       if nek != sh.bsBase[idx]!.ek then arr.set! (5 + idx) (Online.renameOOInSOO arr[5 + idx]! sh.bsBase[idx]!.ek nek)
                       else arr
                     (fsM.foldl (init := fS) (·.add ·),
                      (List.range sh.bsBase.size).foldl (init := bS) fun st idx =>
                        let (ck, ci, cj) := pat.specs[idx]!
                        let oldB := sh.bsBase[idx]!
                        st.add ⟨{ oldB with ek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩))
      (if (p.maxC2 == 0) = true then x
       else (sigs.map toKBDPState).foldl (init := x) fun st1 s1 =>
         if isD1Prune && s1.xb != 0 then st1
         else (sigs.map toKBDPState).foldl (init := st1) fun st2 s2 =>
           if isD1Prune && s2.xb != 0 then st2
           else if !(tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) then st2
           else #[DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2L, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.t2R].foldl (init := st2) fun st3 kindTag =>
             (List.range p.gMax).foldl (init := st3) fun st4 dgT =>
               let gT := 1 + dgT
               let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
               (List.range (gMHi + 1)).foldl (init := st4) fun st5 gM =>
                 let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar2Shape (toKBAutoParams p) s1 s2 kindTag gT gM
                 let fs1 := (tauBnd.map toKBVKey).foldl (init := st5.1) fun fS tau =>
                   if (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then fS.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau sh.ekRoot) else fS
                 if p.factoredC6 == 1 then
                   let fs2 := sh.fsBase.foldl (init := fs1) (·.add ·)
                   let bs1 := sh.bsBase.foldl (init := st5.2) fun bS b =>
                     if p.e1 == 0 && p.e2 == 0 then bS.add ⟨b, 0, 0, 0⟩
                     else #[0, 1, 2].foldl (init := bS) fun bS1 kd =>
                       if (kd == 1 && p.e1 == 0) || (kd == 2 && p.e2 == 0) then bS1
                       else
                         let be : Int := if kd > 0 then 1 else 0
                         #[0, 1].foldl (init := bS1) fun bS2 bp =>
                           if (p.e1 + p.e2 == 1) && be == 1 && bp == 1 then bS2
                           else #[0, 1].foldl (init := bS2) fun bS3 bn =>
                             if (p.e1 + p.e2 == 1) && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then bS3
                             else bS3.add ⟨b, kd, be - (bp : Int), be - (bn : Int)⟩
                   (fs2, bs1)
                 else
                   let pats := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats sh.bsBase.size p.e1 p.e2 0
                   pats.foldl (init := (fs1, st5.2)) fun (fS, bS) pat =>
                     let fsM := (List.range sh.bsBase.size).foldl (init := sh.fsBase) fun arr idx =>
                       let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                       let oldB := sh.bsBase.getD idx default
                       let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj
                       if nek != oldB.ek then arr.set! (5 + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (arr.getD (5 + idx) default) oldB.ek nek)
                       else arr
                     (fsM.foldl (init := fS) (·.add ·),
                      (List.range sh.bsBase.size).foldl (init := bS) fun st idx =>
                        let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                        let oldB := sh.bsBase.getD idx default
                        st.add ⟨{ oldB with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩)) := by
  intro R2
  by_cases hmc : (p.maxC2 == 0) = true
  · simp only [hmc, ↓reduceIte]; exact h4
  · simp only [Bool.eq_false_iff.mpr hmc, Bool.false_eq_true, ↓reduceIte]
    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel R2 _ _ (fun _ _ s1 ha => ?_) sigs.toList _ _ h4
    rw [show (toKBDPState s1).xb = s1.xb from rfl]
    by_cases hs1 : (isD1Prune && s1.xb != 0) = true
    · simp only [hs1, ↓reduceIte]; exact ha
    · simp only [Bool.eq_false_iff.mpr hs1, Bool.false_eq_true, ↓reduceIte]
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel R2 _ _ (fun _ _ s2 hb => ?_) sigs.toList _ _ ha
      rw [show (toKBDPState s2).xb = s2.xb from rfl, hactAny]
      by_cases hs2 : (isD1Prune && s2.xb != 0) = true
      · simp only [hs2, ↓reduceIte]; exact hb
      · simp only [Bool.eq_false_iff.mpr hs2, Bool.false_eq_true, ↓reduceIte]
        by_cases hta : (!(tauBnd.any activeTau)) = true
        · simp only [hta, ↓reduceIte]; exact hb
        · simp only [Bool.eq_false_iff.mpr hta, Bool.false_eq_true, ↓reduceIte]
          rw [← Array.foldl_toList, ← Array.foldl_toList]
          refine list_foldl_rel R2 _ _ (fun _ _ kindTag hc => ?_) [Online.t2L, Online.t2R] _ _ hb
          refine list_foldl_rel R2 _ _ (fun _ _ dgT hd => ?_) (List.range p.gMax) _ _ hc
          refine list_foldl_rel R2 _ _ (fun he_y he_x gM he => ?_) (List.range (min p.gMax (if 1 + dgT ≤ effMp then effMp - (1 + dgT) else 0) + 1)) _ _ hd
          rw [buildEar2Shape_eq]; dsimp only [toKBEar2Shape]
          have hfs1 : FastSetRel toKBFKey
              (tauBnd.foldl (init := he_y.1) fun fS tau =>
                if activeTau tau then fS.add (Online.mkDSSFace p s1 s2 tau (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).ekRoot) else fS)
              ((tauBnd.map toKBVKey).foldl (init := he_x.1) fun fS tau =>
                if (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then
                  fS.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) tau (toKBEKey (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).ekRoot))
                else fS) := by
            rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
            exact list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ tau hf => by
              rw [hactPt]; by_cases ht : activeTau tau = true
              · simp only [ht, ↓reduceIte, mkDSSFace_eq]; exact fastSetRel_add toKBFKey_inj hf _
              · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte]; exact hf)
              tauBnd.toList _ _ he.1
          by_cases hfc : (p.factoredC6 == 1) = true
          · simp only [hfc, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · rw [array_foldl_map,
                ← Array.foldl_toList (xs := (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).fsBase),
                ← Array.foldl_toList (xs := (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).fsBase)]
              exact list_foldl_rel (FastSetRel toKBFKey)
                (fun fS f => fS.add f) (fun fS f => fS.add (toKBFKey f))
                (fun _ _ f hf => fastSetRel_add toKBFKey_inj hf f)
                (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).fsBase.toList _ _ hfs1
            · dsimp only
              rw [array_foldl_map,
                ← Array.foldl_toList (xs := (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).bsBase),
                ← Array.foldl_toList (xs := (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).bsBase)]
              refine list_foldl_rel (FastSetRel toKBBSpec) _ _ (fun _ _ bb hf => ?_) _ _ _ he.2
              by_cases hee : (p.e1 == 0 && p.e2 == 0) = true
              · simp only [hee, ↓reduceIte]; exact fastSetRel_add toKBBSpec_inj hf _
              · simp only [Bool.eq_false_iff.mpr hee, Bool.false_eq_true, ↓reduceIte]
                rw [← Array.foldl_toList, ← Array.foldl_toList]
                refine list_foldl_rel (FastSetRel toKBBSpec) _ _ (fun _ _ kd hg => ?_) #[0, 1, 2].toList _ _ hf
                by_cases hkd0 : ((kd == 1 && p.e1 == 0) || (kd == 2 && p.e2 == 0)) = true
                · simp only [hkd0, ↓reduceIte]; exact hg
                · simp only [Bool.eq_false_iff.mpr hkd0, Bool.false_eq_true, ↓reduceIte]
                  have hbeLoop : ∀ (be : Int) (y2 : Online.FastSet Online.BSpec) (x2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet BSpec),
                      FastSetRel toKBBSpec y2 x2 →
                      FastSetRel toKBBSpec
                        (#[0, 1].foldl (init := y2) fun bS2 bp =>
                          if (p.e1 + p.e2 == 1 && be == 1 && bp == 1) = true then bS2
                          else #[0, 1].foldl (init := bS2) fun bS3 bn =>
                            if (p.e1 + p.e2 == 1 && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) = true then bS3
                            else bS3.add ⟨bb, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩)
                        (#[0, 1].foldl (init := x2) fun bS2 bp =>
                          if (p.e1 + p.e2 == 1 && be == 1 && bp == 1) = true then bS2
                          else #[0, 1].foldl (init := bS2) fun bS3 bn =>
                            if (p.e1 + p.e2 == 1 && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) = true then bS3
                            else bS3.add ⟨toKBBBase bb, kd, be - (bp : Int), be - (bn : Int)⟩) := by
                    intro be y2 x2 hh0
                    rw [← Array.foldl_toList, ← Array.foldl_toList]
                    simp only [Int.ofNat_eq_natCast]
                    exact list_foldl_rel (FastSetRel toKBBSpec)
                      (fun bS2 bp =>
                        if (p.e1 + p.e2 == 1 && be == 1 && bp == 1) = true then bS2
                        else #[0, 1].foldl (init := bS2) fun bS3 bn =>
                          if (p.e1 + p.e2 == 1 && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) = true then bS3
                          else bS3.add ⟨bb, kd, be - (bp : Int), be - (bn : Int)⟩)
                      (fun bS2 bp =>
                        if (p.e1 + p.e2 == 1 && be == 1 && bp == 1) = true then bS2
                        else #[0, 1].foldl (init := bS2) fun bS3 bn =>
                          if (p.e1 + p.e2 == 1 && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) = true then bS3
                          else bS3.add ⟨toKBBBase bb, kd, be - (bp : Int), be - (bn : Int)⟩)
                      (fun _ _ bp hh => by
                        by_cases hbp : (p.e1 + p.e2 == 1 && be == 1 && bp == 1) = true
                        · simp only [hbp, ↓reduceIte]; exact hh
                        · simp only [Bool.eq_false_iff.mpr hbp, Bool.false_eq_true, ↓reduceIte]
                          rw [← Array.foldl_toList, ← Array.foldl_toList]
                          exact list_foldl_rel (FastSetRel toKBBSpec)
                            (fun bS3 bn =>
                              if (p.e1 + p.e2 == 1 && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) = true then bS3
                              else bS3.add ⟨bb, kd, be - (bp : Int), be - (bn : Int)⟩)
                            (fun bS3 bn =>
                              if (p.e1 + p.e2 == 1 && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) = true then bS3
                              else bS3.add ⟨toKBBBase bb, kd, be - (bp : Int), be - (bn : Int)⟩)
                            (fun _ _ bn hi => by
                              by_cases hbn : (p.e1 + p.e2 == 1 && ((be == 1 && bn == 1) || (bp == 1 && bn == 1))) = true
                              · simp only [hbn, ↓reduceIte]; exact hi
                              · simp only [Bool.eq_false_iff.mpr hbn, Bool.false_eq_true, ↓reduceIte]
                                exact fastSetRel_add toKBBSpec_inj hi _)
                            [0, 1] _ _ hh)
                      [0, 1] _ _ hh0
                  exact hbeLoop _ _ _ hg
          · simp only [Bool.eq_false_iff.mpr hfc, Bool.false_eq_true, ↓reduceIte, Array.size_map]
            rw [expandNormPats_eq,
              ← Array.foldl_toList (xs := Online.expandNormPats (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).bsBase.size p.e1 p.e2 0),
              ← Array.foldl_toList (xs := (Online.expandNormPats (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).bsBase.size p.e1 p.e2 0).map toKBCutPat),
              Array.toList_map, List.foldl_map]
            have hpatStep : ∀ (fsB : Array Online.FKey) (bsB : Array Online.BBase) (pat : Online.CutPat)
                (yp : Online.FastSet Online.FKey × Online.FastSet Online.BSpec)
                (xp : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet FKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet BSpec),
                R2 yp xp →
                R2
                  (let fsM := (List.range bsB.size).foldl (init := fsB) fun arr idx =>
                    let (ck, ci, cj) := pat.specs[idx]!
                    let nek := Online.newOOEk bsB[idx]!.ek ck p.ooCutSep ci cj
                    if nek != bsB[idx]!.ek then arr.set! (5 + idx) (Online.renameOOInSOO arr[5 + idx]! bsB[idx]!.ek nek) else arr
                  (fsM.foldl (init := yp.1) (·.add ·),
                   (List.range bsB.size).foldl (init := yp.2) fun st idx =>
                     let (ck, ci, cj) := pat.specs[idx]!
                     let oldB := bsB[idx]!
                     st.add ⟨{ oldB with ek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩))
                  (let fsM := (List.range bsB.size).foldl (init := fsB.map toKBFKey) fun arr idx =>
                    let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
                    let oldB := (bsB.map toKBBBase).getD idx default
                    let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj
                    if nek != oldB.ek then arr.set! (5 + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (arr.getD (5 + idx) default) oldB.ek nek) else arr
                  (fsM.foldl (init := xp.1) (·.add ·),
                   (List.range bsB.size).foldl (init := xp.2) fun st idx =>
                     let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
                     let oldB := (bsB.map toKBBBase).getD idx default
                     st.add ⟨{ oldB with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩)) := by
              intro fsB bsB pat yp xp hxy
              refine ⟨by
                dsimp only
                rw [renameOO_arr_rel p.ooCutSep 5 fsB bsB pat, array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                exact list_foldl_rel (FastSetRel toKBFKey) (fun fS f => fS.add f) (fun fS f => fS.add (toKBFKey f))
                  (fun _ _ f hf => fastSetRel_add toKBFKey_inj hf f) _ _ _ hxy.1,
                addSpecPat_rel p.ooCutSep bsB pat hxy.2⟩
            have hfs1' := hfs1
            simp only [Array.size_map] at hfs1'
            refine list_foldl_rel R2 _ _ (fun yp xp pat hf => ?_)
              (Online.expandNormPats (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).bsBase.size p.e1 p.e2 0).toList
              _ _ ⟨hfs1', he.2⟩
            exact hpatStep (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).fsBase
              (Online.buildEar2Shape p s1 s2 kindTag (1 + dgT) gM).bsBase pat yp xp hf

private theorem collectUsedSets_A3_ear_if (p : Online.AutoParams) (isD1Prune : Bool)
    (sigs : Array Online.DPState) (tauBnd activeTaus : Array Online.VKey)
    (activeTau : Online.VKey → Bool)
    (hactPt : ∀ t, (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == toKBVKey t)) = activeTau t)
    (hactAny : (tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) = tauBnd.any activeTau)
    {y : Online.FastSet Online.FKey × Online.FastSet Online.BSpec}
    {x : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet FKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet BSpec}
    (h31 : FastSetRel toKBFKey y.1 x.1 ∧ FastSetRel toKBBSpec y.2 x.2) :
    let R2 := fun (a : Online.FastSet Online.FKey × Online.FastSet Online.BSpec) (b : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet FKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet BSpec) =>
      FastSetRel toKBFKey a.1 b.1 ∧ FastSetRel toKBBSpec a.2 b.2
    R2
      (if (p.allowS1 == 0) = true then y
       else sigs.foldl (init := y) fun st1 s1 =>
         if isD1Prune && s1.xb != 0 then st1
         else sigs.foldl (init := st1) fun st2 s2 =>
           if isD1Prune && s2.xb != 0 then st2
           else if p.a == 1 && s1.isLp && s2.isLp then st2
           else if !tauBnd.any activeTau then st2
           else if p.a == 1 then
             let ekSS := Online.ssKeyLp s1 s2
             let st3 := (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
               let sT : Online.DPState := ⟨false, 0, gT, 0, 0⟩
               let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
               let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
               let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
               let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
               let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
               let (fFan, bFan, _, _) := Online.sooFanLp sT s1.gbR s2.gbL
               let pats := Online.expandNormPats bFan.size p.e1 p.e2 1
               let fs1 := (#[fSSS, fL, fR] ++ fFan).foldl (init := sa.1) (·.add ·)
               let fs2 := tauBnd.foldl (init := fs1) fun fS tau =>
                 if activeTau tau then fS.add (Online.mkDSSFace p s1 s2 tau ekSS) else fS
               let bs1 := pats.foldl (init := sa.2) fun bS pat =>
                 (List.range bFan.size).foldl (init := bS) fun st idx =>
                   let (ck, ci, cj) := pat.specs[idx]!
                   let oldB := bFan[idx]!
                   st.add ⟨{ oldB with ek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩
               (fs2, bs1)
             if s1.isLp || s2.isLp then st3
             else (List.range (p.gLpMax + 1)).foldl (init := st3) fun sa gL =>
               (List.range (p.gLpMax + 1 - gL)).foldl (init := sa) fun sb gR =>
                 if 1 + gL + gR > p.s1gMax + 1 && p.e1 == 0 && p.e2 == 0 then sb
                 else
                   let sT : Online.DPState := ⟨true, 0, 0, gL, gR⟩
                   let oL := Online.oSharedLp s1.gbR sT.gbL; let oR := Online.oSharedLp sT.gbR s2.gbL
                   let ekL := Online.ssKeyLp s1 sT; let ekR := Online.ssKeyLp sT s2
                   let fSSS := Online.canonFKey Online.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                   let fL := Online.canonFKey Online.tSSO ⟨s1.sv, some (Online.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (Online.soKeyLp s1 true oL), 1⟩
                   let fR := Online.canonFKey Online.tSSO ⟨sT.sv, some (Online.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (Online.soKeyLp sT true oR), 1⟩
                   let (fsLf, bsL, padOpt, bsR) := Online.sooFanLp sT s1.gbR s2.gbL
                   let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                   let pats := Online.expandLpPats bsL.size bsR.size p.e1 p.e2
                   let fs1 := (#[fSSS, fL, fR] ++ fsLf).foldl (init := sb.1) (·.add ·)
                   let fs2 := tauBnd.foldl (init := fs1) fun fS tau =>
                     if activeTau tau then fS.add (Online.mkDSSFace p s1 s2 tau ekSS) else fS
                   let bs1 := pats.foldl (init := sb.2) fun bS pat =>
                     (List.range allBs.size).foldl (init := bS) fun st idx =>
                       let (ck, ci, cj) := pat.specs[idx]!
                       let oldB := allBs[idx]!
                       st.add ⟨{ oldB with ek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩
                   (fs2, bs1)
           else (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
             if p.reg == 0 && gT < 1 then sa
             else
               let sh := Online.buildEar1StdShape p s1 s2 gT
               let pats := Online.expandNormPats sh.bsBase.size p.e1 p.e2 0
               let fs1 := tauBnd.foldl (init := sa.1) fun fS tau =>
                 if activeTau tau then fS.add (Online.mkDSSFace p s1 s2 tau sh.ekSS) else fS
               pats.foldl (init := (fs1, sa.2)) fun (fS, bS) pat =>
                 let fsM := (List.range sh.bsBase.size).foldl (init := sh.fsBase) fun arr idx =>
                   let (ck, ci, cj) := pat.specs[idx]!
                   let nek := Online.newOOEk sh.bsBase[idx]!.ek ck p.ooCutSep ci cj
                   if nek != sh.bsBase[idx]!.ek then arr.set! (3 + idx) (Online.renameOOInSOO arr[3 + idx]! sh.bsBase[idx]!.ek nek)
                   else arr
                 (fsM.foldl (init := fS) (·.add ·),
                  (List.range sh.bsBase.size).foldl (init := bS) fun st idx =>
                    let (ck, ci, cj) := pat.specs[idx]!
                    let oldB := sh.bsBase[idx]!
                    st.add ⟨{ oldB with ek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩))
      (if (p.allowS1 == 0) = true then x
       else (sigs.map toKBDPState).foldl (init := x) fun st1 s1 =>
         if isD1Prune && s1.xb != 0 then st1
         else (sigs.map toKBDPState).foldl (init := st1) fun st2 s2 =>
           if isD1Prune && s2.xb != 0 then st2
           else if p.a == 1 && s1.isLp && s2.isLp then st2
           else if !(tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t)) then st2
           else if p.a == 1 then
             let ekSS := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 s2
             let st3 := (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
               let sT : DPState := ⟨false, 0, gT, 0, 0⟩
               let oL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp s1.gbR sT.gbL; let oR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp sT.gbR s2.gbL
               let ekL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 sT; let ekR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp sT s2
               let fSSS := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
               let fL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨s1.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s1 true oL), 1⟩
               let fR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨sT.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp sT true oR), 1⟩
               let (fFan, bFan, _, _) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp sT s1.gbR s2.gbL
               let pats := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats bFan.size p.e1 p.e2 1
               let fs1 := (#[fSSS, fL, fR] ++ fFan).foldl (init := sa.1) (·.add ·)
               let fs2 := (tauBnd.map toKBVKey).foldl (init := fs1) fun fS tau =>
                 if (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then fS.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau ekSS) else fS
               let bs1 := pats.foldl (init := sa.2) fun bS pat =>
                 (List.range bFan.size).foldl (init := bS) fun st idx =>
                   let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                   let oldB := bFan.getD idx default
                   st.add ⟨{ oldB with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩
               (fs2, bs1)
             if s1.isLp || s2.isLp then st3
             else (List.range (p.gLpMax + 1)).foldl (init := st3) fun sa gL =>
               (List.range (p.gLpMax + 1 - gL)).foldl (init := sa) fun sb gR =>
                 if 1 + gL + gR > p.s1gMax + 1 && p.e1 == 0 && p.e2 == 0 then sb
                 else
                   let sT : DPState := ⟨true, 0, 0, gL, gR⟩
                   let oL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp s1.gbR sT.gbL; let oR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedLp sT.gbR s2.gbL
                   let ekL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp s1 sT; let ekR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp sT s2
                   let fSSS := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                   let fL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨s1.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s1 true oL), 1⟩
                   let fR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSSO ⟨sT.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyLp sT true oR), 1⟩
                   let (fsLf, bsL, padOpt, bsR) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp sT s1.gbR s2.gbL
                   let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                   let pats := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats bsL.size bsR.size p.e1 p.e2
                   let fs1 := (#[fSSS, fL, fR] ++ fsLf).foldl (init := sb.1) (·.add ·)
                   let fs2 := (tauBnd.map toKBVKey).foldl (init := fs1) fun fS tau =>
                     if (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then fS.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau ekSS) else fS
                   let bs1 := pats.foldl (init := sb.2) fun bS pat =>
                     (List.range allBs.size).foldl (init := bS) fun st idx =>
                       let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                       let oldB := allBs.getD idx default
                       st.add ⟨{ oldB with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩
                   (fs2, bs1)
           else (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
             if p.reg == 0 && gT < 1 then sa
             else
               let sh := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildEar1StdShape (toKBAutoParams p) s1 s2 gT
               let pats := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats sh.bsBase.size p.e1 p.e2 0
               let fs1 := (tauBnd.map toKBVKey).foldl (init := sa.1) fun fS tau =>
                 if (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then fS.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) s1 s2 tau sh.ekSS) else fS
               pats.foldl (init := (fs1, sa.2)) fun (fS, bS) pat =>
                 let fsM := (List.range sh.bsBase.size).foldl (init := sh.fsBase) fun arr idx =>
                   let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                   let oldB := sh.bsBase.getD idx default
                   let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj
                   if nek != oldB.ek then arr.set! (3 + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (arr.getD (3 + idx) default) oldB.ek nek)
                   else arr
                 (fsM.foldl (init := fS) (·.add ·),
                  (List.range sh.bsBase.size).foldl (init := bS) fun st idx =>
                    let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                    let oldB := sh.bsBase.getD idx default
                    st.add ⟨{ oldB with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj }, ck, ci, cj⟩)) := by
  intro R2
  by_cases ha0 : (p.allowS1 == 0) = true
  · simp only [ha0, ↓reduceIte]; exact h31
  · simp only [Bool.eq_false_iff.mpr ha0, Bool.false_eq_true, ↓reduceIte]
    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    refine list_foldl_rel R2 _ _ (fun _ _ s1 ha => ?_) sigs.toList _ _ h31
    rw [show (toKBDPState s1).xb = s1.xb from rfl]
    by_cases hs1 : (isD1Prune && s1.xb != 0) = true
    · simp only [hs1, ↓reduceIte]; exact ha
    · simp only [Bool.eq_false_iff.mpr hs1, Bool.false_eq_true, ↓reduceIte]
      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel R2 _ _ (fun _ _ s2 hb => ?_) sigs.toList _ _ ha
      rw [show (toKBDPState s2).xb = s2.xb from rfl,
          show (toKBDPState s1).isLp = s1.isLp from rfl,
          show (toKBDPState s2).isLp = s2.isLp from rfl, hactAny]
      by_cases hs2 : (isD1Prune && s2.xb != 0) = true
      · simp only [hs2, ↓reduceIte]; exact hb
      · simp only [Bool.eq_false_iff.mpr hs2, Bool.false_eq_true, ↓reduceIte]
        by_cases hlp : (p.a == 1 && s1.isLp && s2.isLp) = true
        · simp only [hlp, ↓reduceIte]; exact hb
        · simp only [Bool.eq_false_iff.mpr hlp, Bool.false_eq_true, ↓reduceIte]
          by_cases hta : (!tauBnd.any activeTau) = true
          · simp only [hta, ↓reduceIte]; exact hb
          · simp only [Bool.eq_false_iff.mpr hta, Bool.false_eq_true, ↓reduceIte]
            by_cases ha1 : (p.a == 1) = true
            · simp only [ha1, ↓reduceIte]
              by_cases hl : (s1.isLp || s2.isLp) = true
              · simp only [hl, ↓reduceIte]
                refine list_foldl_rel R2 _ _ ?_ (List.range (min p.gMax p.s1gMax + 1)) _ _ hb
                intro y1 x1 gT hc
                have hArr := ear1_lp_fs_eq s1 s2 ⟨false, 0, gT, 0, 0⟩
                dsimp only at hArr
                rw [show ({ isLp := false, xb := 0, g := gT, gL := 0, gR := 0 } : DPState) = toKBDPState ⟨false, 0, gT, 0, 0⟩ from rfl, hArr]
                simp only [dpState_gbL_eq, dpState_gbR_eq, sooFanLp_eq, expandNormPats_eq]
                refine ⟨?_, ?_⟩
                · dsimp only
                  rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd), ← Array.foldl_toList (xs := tauBnd)]
                  refine list_foldl_rel (FastSetRel toKBFKey) _ _ ?_ tauBnd.toList _ _ (addF_rel hc.1 _)
                  intro _ _ tau hd
                  rw [hactPt]; by_cases ht : activeTau tau = true
                  · simp only [ht, ↓reduceIte, ssKeyLp_eq, mkDSSFace_eq]; exact fastSetRel_add toKBFKey_inj hd _
                  · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte]; exact hd
                · dsimp only
                  rw [show ((Online.sooFanLp ⟨false, 0, gT, 0, 0⟩ s1.gbR s2.gbL).2.1.map toKBBBase).size =
                        (Online.sooFanLp ⟨false, 0, gT, 0, 0⟩ s1.gbR s2.gbL).2.1.size from Array.size_map]
                  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                  exact list_foldl_rel (FastSetRel toKBBSpec) _ _ (fun _ _ pat hd => addSpecPat_rel p.ooCutSep _ pat hd) _ _ _ hc.2
              · simp only [Bool.eq_false_iff.mpr hl, Bool.false_eq_true, ↓reduceIte]
                refine list_foldl_rel R2 _ _ ?_ (List.range (p.gLpMax + 1)) _ _ ?_
                · intro _ _ gL hc
                  refine list_foldl_rel R2 _ _ ?_ (List.range (p.gLpMax + 1 - gL)) _ _ hc
                  intro _ _ gR hd
                  by_cases hlim : (decide (1 + gL + gR > p.s1gMax + 1) && p.e1 == 0 && p.e2 == 0) = true
                  · simp only [hlim, ↓reduceIte]; exact hd
                  · simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte]
                    have hArr := ear1_lp_fs_eq s1 s2 ⟨true, 0, 0, gL, gR⟩
                    dsimp only at hArr
                    rw [show ({ isLp := true, xb := 0, g := 0, gL := gL, gR := gR } : DPState) = toKBDPState ⟨true, 0, 0, gL, gR⟩ from rfl, hArr]
                    simp only [dpState_gbL_eq, dpState_gbR_eq, sooFanLp_eq, expandLpPats_eq]
                    have hall : (match (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.2.1.map toKBBBase with
                        | some bp => ((Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.1.map toKBBBase).push bp ++ (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.2.2.map toKBBBase
                        | none => (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.1.map toKBBBase) =
                      (match (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.2.1 with
                        | some bp => (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.1.push bp ++ (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.2.2
                        | none => (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.1).map toKBBBase := by
                      cases (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.2.1 <;> simp [Array.map_append, Array.map_push]
                    rw [hall]
                    refine ⟨?_, ?_⟩
                    · dsimp only
                      rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd), ← Array.foldl_toList (xs := tauBnd)]
                      refine list_foldl_rel (FastSetRel toKBFKey) _ _ ?_ tauBnd.toList _ _ (addF_rel hd.1 _)
                      intro _ _ tau he
                      rw [hactPt]; by_cases ht : activeTau tau = true
                      · simp only [ht, ↓reduceIte, ssKeyLp_eq, mkDSSFace_eq]; exact fastSetRel_add toKBFKey_inj he _
                      · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte]; exact he
                    · dsimp only
                      rw [show ((Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.1.map toKBBBase).size =
                            (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.1.size from Array.size_map,
                          show ((Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.2.2.map toKBBBase).size =
                            (Online.sooFanLp ⟨true, 0, 0, gL, gR⟩ s1.gbR s2.gbL).2.2.2.size from Array.size_map]
                      rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                      refine list_foldl_rel (FastSetRel toKBBSpec) _ _ ?_ _ _ _ hd.2
                      intro _ _ pat he
                      rw [Array.size_map]
                      exact addSpecPat_rel p.ooCutSep _ pat he
                · refine list_foldl_rel R2 _ _ ?_ (List.range (min p.gMax p.s1gMax + 1)) _ _ hb
                  intro y1 x1 gT hc
                  have hArr := ear1_lp_fs_eq s1 s2 ⟨false, 0, gT, 0, 0⟩
                  dsimp only at hArr
                  rw [show ({ isLp := false, xb := 0, g := gT, gL := 0, gR := 0 } : DPState) = toKBDPState ⟨false, 0, gT, 0, 0⟩ from rfl, hArr]
                  simp only [dpState_gbL_eq, dpState_gbR_eq, sooFanLp_eq, expandNormPats_eq]
                  refine ⟨?_, ?_⟩
                  · dsimp only
                    rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd), ← Array.foldl_toList (xs := tauBnd)]
                    refine list_foldl_rel (FastSetRel toKBFKey) _ _ ?_ tauBnd.toList _ _ (addF_rel hc.1 _)
                    intro _ _ tau hd
                    rw [hactPt]; by_cases ht : activeTau tau = true
                    · simp only [ht, ↓reduceIte, ssKeyLp_eq, mkDSSFace_eq]; exact fastSetRel_add toKBFKey_inj hd _
                    · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte]; exact hd
                  · dsimp only
                    rw [show ((Online.sooFanLp ⟨false, 0, gT, 0, 0⟩ s1.gbR s2.gbL).2.1.map toKBBBase).size =
                          (Online.sooFanLp ⟨false, 0, gT, 0, 0⟩ s1.gbR s2.gbL).2.1.size from Array.size_map]
                    rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                    exact list_foldl_rel (FastSetRel toKBBSpec) _ _ (fun _ _ pat hd => addSpecPat_rel p.ooCutSep _ pat hd) _ _ _ hc.2
            · simp only [Bool.eq_false_iff.mpr ha1, Bool.false_eq_true, ↓reduceIte]
              refine list_foldl_rel R2 _ _ (fun y1 x1 gT hc => ?_) (List.range (min p.gMax p.s1gMax + 1)) _ _ hb
              by_cases hreg : (p.reg == 0 && decide (gT < 1)) = true
              · simp only [hreg, ↓reduceIte]; exact hc
              · simp only [Bool.eq_false_iff.mpr hreg, Bool.false_eq_true, ↓reduceIte]
                rw [buildEar1StdShape_eq]; dsimp only [toKBEar1Shape]
                rw [show ((Online.buildEar1StdShape p s1 s2 gT).bsBase.map toKBBBase).size =
                      (Online.buildEar1StdShape p s1 s2 gT).bsBase.size from Array.size_map,
                    expandNormPats_eq]
                have hfs1 : FastSetRel toKBFKey
                    (tauBnd.foldl (init := y1.1) fun fS tau =>
                      if activeTau tau then fS.add (Online.mkDSSFace p s1 s2 tau (Online.buildEar1StdShape p s1 s2 gT).ekSS) else fS)
                    ((tauBnd.map toKBVKey).foldl (init := x1.1) fun fS tau =>
                      if (if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == tau)) then
                        fS.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDSSFace (toKBAutoParams p) (toKBDPState s1) (toKBDPState s2) tau (toKBEKey (Online.buildEar1StdShape p s1 s2 gT).ekSS))
                      else fS) := by
                  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                  exact list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ tau hd => by
                    rw [hactPt]; by_cases ht : activeTau tau = true
                    · simp only [ht, ↓reduceIte, mkDSSFace_eq]; exact fastSetRel_add toKBFKey_inj hd _
                    · simp only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ↓reduceIte]; exact hd)
                    tauBnd.toList _ _ hc.1
                rw [array_foldl_map,
                  ← Array.foldl_toList (xs := Online.expandNormPats (Online.buildEar1StdShape p s1 s2 gT).bsBase.size p.e1 p.e2 0),
                  ← Array.foldl_toList (xs := Online.expandNormPats (Online.buildEar1StdShape p s1 s2 gT).bsBase.size p.e1 p.e2 0)]
                refine list_foldl_rel R2 _ _ (fun _ _ pat hd => ?_) _ _ _ ⟨hfs1, hc.2⟩
                refine ⟨?_, addSpecPat_rel p.ooCutSep _ pat hd.2⟩
                dsimp only
                have hfs := addF_rel hd.1 (List.foldl
                  (fun arr idx =>
                    let (ck, ci, cj) := pat.specs[idx]!
                    let oldB := (Online.buildEar1StdShape p s1 s2 gT).bsBase[idx]!
                    let nek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj
                    if nek != oldB.ek then arr.set! (3 + idx) (Online.renameOOInSOO arr[3 + idx]! oldB.ek nek) else arr)
                  (Online.buildEar1StdShape p s1 s2 gT).fsBase
                  (List.range (Online.buildEar1StdShape p s1 s2 gT).bsBase.size))
                rw [← renameOO_arr_rel p.ooCutSep 3 (Online.buildEar1StdShape p s1 s2 gT).fsBase (Online.buildEar1StdShape p s1 s2 gT).bsBase pat] at hfs
                exact hfs

theorem collectUsedSets_rel (p : Online.AutoParams) :
    let r1 := Online.collectUsedSets p
    let r2 := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets (toKBAutoParams p)
    FastSetRel toKBFKey r1.1 r2.1 ∧ FastSetRel toKBBSpec r1.2 r2.2 := by
  let R2 (y : Online.FastSet Online.FKey × Online.FastSet Online.BSpec)
         (x : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet FKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet BSpec) : Prop :=
    FastSetRel toKBFKey y.1 x.1 ∧ FastSetRel toKBBSpec y.2 x.2
  have hdefV : toKBVKey default = default := rfl
  have hdefB : toKBBBase default = default := rfl
  have hdefF : toKBFKey default = default := rfl
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets Online.collectUsedSets
  simp only [buildTauBnd_eq, buildTauInt_eq, buildSigmas_eq, buildGbs_eq, activeTausOf_eq,
    ← Array.map_append]
  have hp : (toKBAutoParams p).d = p.d ∧ (toKBAutoParams p).pruneD1 = p.pruneD1 ∧
      (toKBAutoParams p).a = p.a ∧ (toKBAutoParams p).ooCutSep = p.ooCutSep ∧
      (toKBAutoParams p).gMax = p.gMax ∧ (toKBAutoParams p).gLpMax = p.gLpMax ∧
      (toKBAutoParams p).s1gMax = p.s1gMax ∧ (toKBAutoParams p).maxMp = p.maxMp ∧
      (toKBAutoParams p).e1 = p.e1 ∧ (toKBAutoParams p).e2 = p.e2 ∧
      (toKBAutoParams p).reg = p.reg ∧ (toKBAutoParams p).allowS1 = p.allowS1 ∧
      (toKBAutoParams p).maxC2 = p.maxC2 ∧ (toKBAutoParams p).fLo = p.fLo ∧
      (toKBAutoParams p).fHi = p.fHi ∧ (toKBAutoParams p).no00 = p.no00 ∧
      (toKBAutoParams p).useIc = p.useIc ∧ (toKBAutoParams p).kOff = p.kOff ∧
      (toKBAutoParams p).icLe = p.icLe ∧ (toKBAutoParams p).factoredC6 = p.factoredC6 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  set tauBnd := Online.buildTauBnd p
  set tauAll := tauBnd ++ Online.buildTauInt p
  set sigs := Online.buildSigmas p
  set gbs := Online.buildGbs p
  let isD1Prune := p.d == 1 && p.pruneD1
  let activeTaus :=
    if !isD1Prune then tauBnd
    else ((List.range ((if p.degDMax > 0 then p.degDMax else min p.K p.degCap) - p.degDMin + 1)).foldl
      (init := Online.FastSet.empty 16) fun acc dt =>
        acc.add (Online.mkV1 Online.tD (min (p.degDMin + dt) p.degCap))).toSorted Online.cmpVKey
  let activeTau : Online.VKey → Bool := fun t => if !isD1Prune then true else activeTaus.any (· == t)
  set effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
  have hactAny : ∀ (isD1 : Bool) (ts : Array Online.VKey),
      (tauBnd.map toKBVKey).any (fun t => if (!isD1) = true then true else (ts.map toKBVKey).any (· == t)) =
      tauBnd.any (fun t => if (!isD1) = true then true else ts.any (· == t)) := by
    intro isD1 ts; cases isD1
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.any_map]
      exact congrArg (fun p => tauBnd.any p) (funext fun t =>
        congrArg (fun q => ts.any q) (funext fun x => beq_of_inj toKBVKey_inj x t))
  have hactPt : ∀ (isD1 : Bool) (ts : Array Online.VKey) (t : Online.VKey),
      (if (!isD1) = true then true else (ts.map toKBVKey).any (· == toKBVKey t)) =
      (if (!isD1) = true then true else ts.any (· == t)) := by
    intro isD1 ts t; cases isD1
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.any_map]
      exact congrArg (fun q => ts.any q) (funext fun x => beq_of_inj toKBVKey_inj x t)
  have h0 : R2 (Online.FastSet.empty 1024, Online.FastSet.empty 64) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 1024, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 64) :=
    ⟨fastSetRel_empty toKBFKey 1024, fastSetRel_empty toKBBSpec 64⟩
  -- int_core_by_f (f7 from f6, b5 unchanged) and condB (f6 from f5, b5 unchanged)
  have hf7_if : ∀ {y x}, FastSetRel toKBFKey y x → FastSetRel toKBFKey
      (if (p.useIc == 0) = true then y
       else (List.range (p.fHi - p.fLo + 1)).foldl (init := y) fun fs1 df =>
         (if p.icLe == 1 then (List.range ((Int.ofNat p.K - p.kOff).toNat + 1)).toArray else #[(Int.ofNat p.K - p.kOff).toNat]).foldl (init := fs1) fun fs2 kv =>
           (Online.enumerateIC p (p.fLo + df) kv).foldl (init := fs2) fun fs3 r => r.dddFs.foldl (init := fs3) (·.add ·))
      (if (p.useIc == 0) = true then x
       else (List.range (p.fHi - p.fLo + 1)).foldl (init := x) fun fs1 df =>
         (if p.icLe == 1 then (List.range (((p.K : Int) - p.kOff).toNat + 1)).toArray else #[((p.K : Int) - p.kOff).toNat]).foldl (init := fs1) fun fs2 kv =>
           (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.enumerateIC (toKBAutoParams p) (p.fLo + df) kv).foldl (init := fs2) fun fs3 r => r.dddFs.foldl (init := fs3) (·.add ·)) := by
    intro y x ha0
    by_cases hIc : (p.useIc == 0) = true
    · simp only [hIc, ↓reduceIte]; exact ha0
    · simp only [Bool.eq_false_iff.mpr hIc, Bool.false_eq_true, ↓reduceIte]
      refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ df ha => ?_) (List.range (p.fHi - p.fLo + 1)) _ _ ha0
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ kv hb => ?_) _ _ _ ha
      rw [enumerateIC_eq, array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
      exact list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ r hc => addF_rel hc r.dddFs) _ _ _ hb
  have hf6_if : ∀ {y x}, FastSetRel toKBFKey y x → FastSetRel toKBFKey
      (if (p.a == 1 && decide (p.fHi < 1) || isD1Prune) = true then y
       else (List.range tauAll.size).foldl (init := y) fun fs1 i0 =>
         (List.range (tauAll.size - i0)).foldl (init := fs1) fun fs2 di1 =>
           (List.range (tauAll.size - (i0 + di1))).foldl (init := fs2) fun fs3 di2 =>
             let t0 := tauAll[i0]!; let t1 := tauAll[i0 + di1]!; let t2 := tauAll[i0 + di1 + di2]!
             let f := if p.a == 1 then
               let mkDD (a b : Online.VKey) : Option Online.EKey × Int :=
                 let lo := if Online.cmpVKey a b == .gt then b else a
                 let hi := if Online.cmpVKey a b == .gt then a else b
                 (some (Online.mkE2 Online.tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if Online.cmpVKey a b == .lt then 1 else -1)
               let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
               Online.canonFKey Online.tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
             else Online.canonFKey Online.tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
             fs3.add f)
      (if (p.a == 1 && decide (p.fHi < 1) || isD1Prune) = true then x
       else (List.range (tauAll.map toKBVKey).size).foldl (init := x) fun fs1 i0 =>
         (List.range ((tauAll.map toKBVKey).size - i0)).foldl (init := fs1) fun fs2 di1 =>
           (List.range ((tauAll.map toKBVKey).size - (i0 + di1))).foldl (init := fs2) fun fs3 di2 =>
             fs3.add (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace p.a ((tauAll.map toKBVKey).getD i0 default) ((tauAll.map toKBVKey).getD (i0 + di1) default) ((tauAll.map toKBVKey).getD (i0 + di1 + di2) default))) := by
    intro y x ha0
    by_cases hcb : (p.a == 1 && decide (p.fHi < 1) || isD1Prune) = true
    · simp only [hcb, ↓reduceIte]; exact ha0
    · simp only [Bool.eq_false_iff.mpr hcb, Bool.false_eq_true, ↓reduceIte, Array.size_map]
      refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ i0 ha => ?_) (List.range tauAll.size) _ _ ha0
      refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ di1 hb => ?_) (List.range (tauAll.size - i0)) _ _ ha
      refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ di2 hc => ?_) (List.range (tauAll.size - (i0 + di1))) _ _ hb
      simp only [array_getD_map_def toKBVKey hdefV, ← array_getD_eq_getBang, mkDDDFace_eq]
      exact fastSetRel_add toKBFKey_inj hc _
  refine (fun (h : R2 _ _) => ⟨hf7_if (hf6_if h.1), h.2⟩) ?_
  have hif_eta : ∀ {α β : Type} (c : Bool) (a b : α × β),
      ((if c = true then a else b).1, (if c = true then a else b).2) = if c = true then a else b :=
    fun c a b => by cases c <;> rfl
  change R2 _ _
  simp only [hif_eta]
  apply collectUsedSets_A3_2_if p isD1Prune effMp sigs tauBnd activeTaus activeTau (hactPt isD1Prune activeTaus) (hactAny isD1Prune activeTaus)
  apply collectUsedSets_A3_ear_if p isD1Prune sigs tauBnd activeTaus activeTau (hactPt isD1Prune activeTaus) (hactAny isD1Prune activeTaus)
  -- A3 (f3 from f2, b1 unchanged)
  apply And.imp_left
  · intro ha0
    rw [array_foldl_map, ← Array.foldl_toList (xs := sigs)]
    conv_rhs => rw [← Array.foldl_toList (xs := sigs)]
    refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ s1 ha => ?_) sigs.toList _ _ ha0
    dsimp only [toKBDPState]
    by_cases hs1 : (p.d == 1 && p.pruneD1 && s1.xb != 0) = true
    · simp only [hs1, ↓reduceIte]; exact ha
    · simp only [Bool.eq_false_iff.mpr hs1, Bool.false_eq_true, ↓reduceIte]
      rw [array_foldl_map, ← Array.foldl_toList (xs := sigs)]
      conv_rhs => rw [← Array.foldl_toList (xs := sigs)]
      refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ s2 hb => ?_) sigs.toList _ _ ha
      dsimp only [toKBDPState]
      by_cases hs2 : (p.d == 1 && p.pruneD1 && s2.xb != 0) = true
      · simp only [hs2, ↓reduceIte]; exact hb
      · simp only [Bool.eq_false_iff.mpr hs2, Bool.false_eq_true, ↓reduceIte]
        by_cases hlp : (p.a == 1 && s1.isLp && s2.isLp) = true
        · simp only [hlp, ↓reduceIte]; exact hb
        · simp only [Bool.eq_false_iff.mpr hlp, Bool.false_eq_true, ↓reduceIte]
          by_cases hno : (p.no00 == 1 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0) = true
          · simp only [hno, ↓reduceIte]; exact hb
          · simp only [Bool.eq_false_iff.mpr hno, Bool.false_eq_true, ↓reduceIte]
            have hek : (if p.a == 1 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyLp (toKBDPState s1) (toKBDPState s2) else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.ssKeyStd (toKBDPState s1) (toKBDPState s2)) =
                toKBEKey (if p.a == 1 then Online.ssKeyLp s1 s2 else Online.ssKeyStd s1 s2) := by
              rw [ssKeyLp_eq, ssKeyStd_eq]; split_ifs <;> rfl
            rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd)]
            conv_rhs => rw [← Array.foldl_toList (xs := tauBnd)]
            refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ tau hc => ?_) tauBnd.toList _ _ hb
            rw [show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau (toKBAutoParams p) (activeTaus.map toKBVKey) (toKBVKey tau) =
                  (if (!(p.d == 1 && p.pruneD1)) = true then true else activeTaus.any (· == tau)) from by
                  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.isActiveTau; exact hactPt isD1Prune activeTaus tau,
              show ({ isLp := s1.isLp, xb := s1.xb, g := s1.g, gL := s1.gL, gR := s1.gR } : DPState) = toKBDPState s1 from rfl,
              show ({ isLp := s2.isLp, xb := s2.xb, g := s2.g, gL := s2.gL, gR := s2.gR } : DPState) = toKBDPState s2 from rfl,
              hek, mkSSOFace_eq]
            dsimp only [activeTaus, isD1Prune]
            by_cases ht : (!(if (!(p.d == 1 && p.pruneD1)) = true then true else
                (if (!(p.d == 1 && p.pruneD1)) = true then tauBnd
                  else ((List.range ((if p.degDMax > 0 then p.degDMax else min p.K p.degCap) - p.degDMin + 1)).foldl
                    (init := Online.FastSet.empty 16) fun acc dt =>
                      acc.add (Online.mkV1 Online.tD (min (p.degDMin + dt) p.degCap))).toSorted Online.cmpVKey).any (· == tau))) = true
            · rw [ite_eq_left ht, ite_eq_left ht]; exact hc
            · rw [ite_eq_right ht, ite_eq_right ht, mkDSSFace_eq]
              exact fastSetRel_add toKBFKey_inj (fastSetRel_add toKBFKey_inj hc _) _
  -- A2 (f2 from f1, b1 unchanged)
  apply And.imp_left
  · intro ha0
    by_cases hd : (p.d == 1 && p.pruneD1) = true
    · rw [ite_eq_left hd, ite_eq_left hd]; exact ha0
    · rw [ite_eq_right hd, ite_eq_right hd]
      rw [array_foldl_map, ← Array.foldl_toList (xs := sigs)]
      conv_rhs => rw [← Array.foldl_toList (xs := sigs)]
      refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ s ha => ?_) sigs.toList _ _ ha0
      dsimp only [toKBDPState]
      by_cases hxb0 : (s.xb == 0) = true
      · simp only [hxb0, ↓reduceIte]; exact ha
      · simp only [Bool.eq_false_iff.mpr hxb0, Bool.false_eq_true, ↓reduceIte]
        rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd)]
        conv_rhs => rw [← Array.foldl_toList (xs := tauBnd)]
        refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ tL hb => ?_) tauBnd.toList _ _ ha
        rw [array_foldl_map, ← Array.foldl_toList (xs := tauBnd)]
        conv_rhs => rw [← Array.foldl_toList (xs := tauBnd)]
        refine list_foldl_rel (FastSetRel toKBFKey) _ _ (fun _ _ tR hc => ?_) tauBnd.toList _ _ hb
        rw [show ({ isLp := s.isLp, xb := s.xb, g := s.g, gL := s.gL, gR := s.gR } : DPState) = toKBDPState s from rfl]
        simp only [mkSDDFace_eq]
        by_cases hxb1 : (s.xb == 1) = true
        · simp only [hxb1, ↓reduceIte]; exact fastSetRel_add toKBFKey_inj hc _
        · simp only [Bool.eq_false_iff.mpr hxb1, Bool.false_eq_true, ↓reduceIte]
          exact fastSetRel_add toKBFKey_inj (fastSetRel_add toKBFKey_inj (fastSetRel_add toKBFKey_inj hc _) _) _
  -- A1 ((f1, b1) from h0)
  change R2 _ _
  rw [array_foldl_map, ← Array.foldl_toList (xs := sigs)]
  conv_rhs => rw [← Array.foldl_toList (xs := sigs)]
  refine list_foldl_rel R2 _ _ (fun _ _ s ha => ?_) sigs.toList _ _ h0
  by_cases hs1 : (p.d == 1 && p.pruneD1 && s.xb != 0) = true
  · rw [ite_eq_left hs1, ite_eq_left (show (p.d == 1 && p.pruneD1 && (toKBDPState s).xb != 0) = true from hs1)]; exact ha
  · have hs1' : (p.d == 1 && p.pruneD1 && s.xb != 0) = false := Bool.eq_false_iff.mpr hs1
    rw [ite_eq_right hs1, ite_eq_right (show ¬(p.d == 1 && p.pruneD1 && (toKBDPState s).xb != 0) = true from hs1)]
    have hinner : ∀ {x y} (ha' : R2 x y), R2
        (gbs.foldl (init := x) fun st2 gbP =>
          if (p.a == 1 && s.isLp && gbP == 3) = true then st2
          else gbs.foldl (init := st2) fun st3 gbN =>
            if (p.a == 1 && s.isLp && gbN == 3) = true then st3
            else if (!tauBnd.any activeTau) = true then st3
            else if (p.a == 1) = true then
              let (fs, bsL, padOpt, bsR) := Online.sooFanLp s gbP gbN
              let (allBs, pats) := match padOpt with
                | some bp => ((bsL.push bp) ++ bsR, Online.expandLpPats bsL.size bsR.size p.e1 p.e2)
                | none => (bsL, Online.expandNormPats bsL.size p.e1 p.e2 1)
              (fs.foldl (init := st3.1) (·.add ·), pats.foldl (init := st3.2) fun bS pat =>
                (List.range allBs.size).foldl (init := bS) fun bS' idx =>
                  let (ck, ci, cj) := pat.specs[idx]!
                  let oldB := allBs[idx]!
                  let nek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj
                  bS'.add ⟨{ oldB with ek := nek }, ck, ci, cj⟩)
            else
              let eL := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd)
              let eR := Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN)
              let (fs, bs) := Online.sooFanStd s.svStd s gbP gbN eL eR (Online.soKeyStd Online.tSO_in s.g)
              (Online.expandNormPats bs.size p.e1 p.e2 0).foldl (init := st3) fun (fS, bS) pat =>
                let (fS1, fsM) := (List.range bs.size).foldl (init := (fS, fs)) fun (ff, arr) idx =>
                  let (ck, ci, cj) := pat.specs[idx]!
                  let nek := Online.newOOEk bs[idx]!.ek ck p.ooCutSep ci cj
                  (ff, if nek != bs[idx]!.ek then arr.set! idx (Online.renameOOInSOO arr[idx]! bs[idx]!.ek nek) else arr)
                (fsM.foldl (init := fS1) (·.add ·), (List.range bs.size).foldl (init := bS) fun bS' idx =>
                  let (ck, ci, cj) := pat.specs[idx]!
                  let oldB := bs[idx]!
                  let nek := Online.newOOEk oldB.ek ck p.ooCutSep ci cj
                  bS'.add ⟨{ oldB with ek := nek }, ck, ci, cj⟩))
        (gbs.foldl (init := y) fun st2 gbP =>
          if (p.a == 1 && (toKBDPState s).isLp && gbP == 3) = true then st2
          else gbs.foldl (init := st2) fun st3 gbN =>
            if (p.a == 1 && (toKBDPState s).isLp && gbN == 3) = true then st3
            else if (!(tauBnd.map toKBVKey).any (fun t => if (!isD1Prune) = true then true else (activeTaus.map toKBVKey).any (· == t))) = true then st3
            else if (p.a == 1) = true then
              let (fs, bsL, padOpt, bsR) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanLp (toKBDPState s) gbP gbN
              let (allBs, pats) := match padOpt with
                | some bp => ((bsL.push bp) ++ bsR, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandLpPats bsL.size bsR.size p.e1 p.e2)
                | none => (bsL, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats bsL.size p.e1 p.e2 1)
              (fs.foldl (init := st3.1) (·.add ·), pats.foldl (init := st3.2) fun bS pat =>
                (List.range allBs.size).foldl (init := bS) fun bS' idx =>
                  let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                  let oldB := allBs.getD idx default
                  let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj
                  bS'.add ⟨{ oldB with ek := nek }, ck, ci, cj⟩)
            else
              let eL := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if (toKBDPState s).g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L) (toKBDPState s).g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd gbP (toKBDPState s).gbStd)
              let eR := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd (if (toKBDPState s).g == 0 then DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss else DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R) (toKBDPState s).g (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.oSharedStd (toKBDPState s).gbStd gbN)
              let (fs, bs) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sooFanStd (toKBDPState s).svStd (toKBDPState s) gbP gbN eL eR (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in (toKBDPState s).g)
              (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandNormPats bs.size p.e1 p.e2 0).foldl (init := st3) fun (fS, bS) pat =>
                let fsM := (List.range bs.size).foldl (init := fs) fun arr idx =>
                  let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                  let oldB := bs.getD idx default
                  let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj
                  if nek != oldB.ek then arr.set! idx (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (arr.getD idx default) oldB.ek nek) else arr
                (fsM.foldl (init := fS) (·.add ·), (List.range bs.size).foldl (init := bS) fun bS' idx =>
                  let (ck, ci, cj) := pat.specs.getD idx (0, 0, 0)
                  let oldB := bs.getD idx default
                  let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck p.ooCutSep ci cj
                  bS'.add ⟨{ oldB with ek := nek }, ck, ci, cj⟩)) := by
      intro x y ha'
      rw [← Array.foldl_toList (xs := gbs)]
      conv_rhs => rw [← Array.foldl_toList (xs := gbs)]
      refine list_foldl_rel R2 _ _ (fun _ _ gbP hb => ?_) gbs.toList _ _ ha'
      by_cases hgp : (p.a == 1 && s.isLp && gbP == 3) = true
      · rw [ite_eq_left hgp, ite_eq_left (show (p.a == 1 && (toKBDPState s).isLp && gbP == 3) = true from hgp)]; exact hb
      · rw [ite_eq_right hgp, ite_eq_right (show ¬(p.a == 1 && (toKBDPState s).isLp && gbP == 3) = true from hgp)]
        rw [← Array.foldl_toList (xs := gbs)]
        conv_rhs => rw [← Array.foldl_toList (xs := gbs)]
        refine list_foldl_rel R2 _ _ (fun _ _ gbN hc => ?_) gbs.toList _ _ hb
        by_cases hgn : (p.a == 1 && s.isLp && gbN == 3) = true
        · rw [ite_eq_left hgn, ite_eq_left (show (p.a == 1 && (toKBDPState s).isLp && gbN == 3) = true from hgn)]; exact hc
        · rw [ite_eq_right hgn, ite_eq_right (show ¬(p.a == 1 && (toKBDPState s).isLp && gbN == 3) = true from hgn)]
          rw [hactAny]
          dsimp only [activeTau]
          by_cases hnoT : (!(tauBnd.any fun t => if (!isD1Prune) = true then true else activeTaus.any (· == t))) = true
          · rw [ite_eq_left hnoT, ite_eq_left hnoT]; exact hc
          · rw [ite_eq_right hnoT, ite_eq_right hnoT]
            by_cases ha1 : (p.a == 1) = true
            · simp only [ha1, ↓reduceIte, sooFanLp_eq]
              cases Online.sooFanLp s gbP gbN with
              | mk fsLp rest =>
                rcases rest with ⟨bsLp, bpOpt, bsTail⟩
                dsimp only
                have hfs := addF_rel hc.1 fsLp
                cases bpOpt with
                | none =>
                  dsimp only [Option.map_none]
                  rw [show (bsLp.map toKBBBase).size = bsLp.size from Array.size_map, expandNormPats_eq]
                  dsimp only [R2]
                  refine ⟨hfs, ?_⟩
                  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                  exact list_foldl_rel (FastSetRel toKBBSpec) _ _ (fun _ _ pat hd => addSpecPat_rel p.ooCutSep bsLp pat hd) _ _ _ hc.2
                | some bp =>
                  dsimp only [Option.map_some]
                  have hcomb : (bsLp.map toKBBBase).push (toKBBBase bp) ++ bsTail.map toKBBBase =
                      (bsLp.push bp ++ bsTail).map toKBBBase := by
                    simp only [← Array.map_push, ← Array.map_append]
                  rw [hcomb,
                      show (bsLp.map toKBBBase).size = bsLp.size from Array.size_map,
                      show (bsTail.map toKBBBase).size = bsTail.size from Array.size_map,
                      expandLpPats_eq]
                  dsimp only [R2]
                  refine ⟨hfs, ?_⟩
                  rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                  rw [show ((bsLp.push bp ++ bsTail).map toKBBBase).size = (bsLp.push bp ++ bsTail).size from Array.size_map]
                  exact list_foldl_rel (FastSetRel toKBBSpec) _ _ (fun _ _ pat hd => addSpecPat_rel p.ooCutSep (bsLp.push bp ++ bsTail) pat hd) _ _ _ hc.2
            · have ha1' : (p.a == 1) = false := Bool.eq_false_iff.mpr ha1
              simp only [ha1', Bool.false_eq_true, ↓reduceIte, dpState_svStd_eq, dpState_gbStd_eq,
                show (toKBDPState s).g = s.g from rfl, oSharedStd_eq,
                show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_ss = Online.tSO_ss from rfl,
                show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_L = Online.tSO_L from rfl,
                show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_R = Online.tSO_R from rfl,
                show DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tSO_in = Online.tSO_in from rfl, soKeyStd_eq]
              rw [sooFanStd_eq s.svStd s gbP gbN _ _ (Online.soKeyStd Online.tSO_in s.g) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.soKeyStd Online.tSO_in s.g) (fun o => soKeyStd_eq Online.tSO_in s.g o)]
              cases Online.sooFanStd s.svStd s gbP gbN
                  (Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_L) s.g (Online.oSharedStd gbP s.gbStd))
                  (Online.soKeyStd (if s.g == 0 then Online.tSO_ss else Online.tSO_R) s.g (Online.oSharedStd s.gbStd gbN))
                  (Online.soKeyStd Online.tSO_in s.g) with
              | mk fsStd bsStd =>
                dsimp only
                rw [show (bsStd.map toKBBBase).size = bsStd.size from Array.size_map, expandNormPats_eq]
                rw [array_foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
                refine list_foldl_rel R2 _ _ (fun _ _ pat hd => ?_) _ _ _ hc
                have hpair : ∀ (l : List Nat) (fS : Online.FastSet Online.FKey) (arr0 : Array Online.FKey),
                    l.foldl (init := (fS, arr0)) (fun (ff, arr) idx =>
                      let (ck, ci, cj) := pat.specs[idx]!
                      let nek := Online.newOOEk bsStd[idx]!.ek ck p.ooCutSep ci cj
                      (ff, if nek != bsStd[idx]!.ek then arr.set! idx (Online.renameOOInSOO arr[idx]! bsStd[idx]!.ek nek) else arr)) =
                    (fS, l.foldl (init := arr0) (fun arr idx =>
                      let (ck, ci, cj) := pat.specs[idx]!
                      let nek := Online.newOOEk bsStd[idx]!.ek ck p.ooCutSep ci cj
                      if nek != bsStd[idx]!.ek then arr.set! idx (Online.renameOOInSOO arr[idx]! bsStd[idx]!.ek nek) else arr)) := by
                  intro l fS arr0
                  induction l generalizing arr0 with
                  | nil => rfl
                  | cons i r ih => exact ih _
                refine ⟨?_, addSpecPat_rel p.ooCutSep bsStd pat hd.2⟩
                have hrn := renameOO_arr_rel p.ooCutSep 0 fsStd bsStd pat
                simp only [Nat.zero_add] at hrn
                rw [hpair, hrn]; exact addF_rel hd.1 _
    by_cases hr : (p.reg == 0) = true
    · by_cases ha1 : (p.a == 1) = true
      · by_cases hlt : s.xb < 1
        · have hL : (p.reg == 0 && if (p.a == 1) = true then decide (s.xb < 1) else decide (s.g < 1)) = true := by
            simp [hr, ha1, hlt]
          have hR : (p.reg == 0 && if (p.a == 1) = true then decide ((toKBDPState s).xb < 1) else decide ((toKBDPState s).g < 1)) = true := hL
          rw [ite_eq_left hL, ite_eq_left hR]; exact ha
        · have hL : ¬(p.reg == 0 && if (p.a == 1) = true then decide (s.xb < 1) else decide (s.g < 1)) = true := by
            simp [hr, ha1, hlt]
          have hR : ¬(p.reg == 0 && if (p.a == 1) = true then decide ((toKBDPState s).xb < 1) else decide ((toKBDPState s).g < 1)) = true := hL
          rw [ite_eq_right hL, ite_eq_right hR]; exact hinner ha
      · by_cases hlt : s.g < 1
        · have hL : (p.reg == 0 && if (p.a == 1) = true then decide (s.xb < 1) else decide (s.g < 1)) = true := by
            simp [hr, ha1, hlt]
          have hR : (p.reg == 0 && if (p.a == 1) = true then decide ((toKBDPState s).xb < 1) else decide ((toKBDPState s).g < 1)) = true := hL
          rw [ite_eq_left hL, ite_eq_left hR]; exact ha
        · have hL : ¬(p.reg == 0 && if (p.a == 1) = true then decide (s.xb < 1) else decide (s.g < 1)) = true := by
            simp [hr, ha1, hlt]
          have hR : ¬(p.reg == 0 && if (p.a == 1) = true then decide ((toKBDPState s).xb < 1) else decide ((toKBDPState s).g < 1)) = true := hL
          rw [ite_eq_right hL, ite_eq_right hR]; exact hinner ha
    · have hL : ¬(p.reg == 0 && if (p.a == 1) = true then decide (s.xb < 1) else decide (s.g < 1)) = true := by
        simp [hr]
      have hR : ¬(p.reg == 0 && if (p.a == 1) = true then decide ((toKBDPState s).xb < 1) else decide ((toKBDPState s).g < 1)) = true := hL
      rw [ite_eq_right hL, ite_eq_right hR]; exact hinner ha

private theorem cornerLM_eq {nkDm : Online.DonorMaps} {kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps}
    (hLx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hLe : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (c : Online.FCorner) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM kbDm (toKBFCorner c) =
      match c.e with
      | none => some (0, 0)
      | some ek => if c.sgn == 0 then some (0, 0) else (do
          let lx ← nkDm.lxMap.getOpt ek
          let le ← nkDm.leMap.getOpt ek
          some (c.sgn * lx, c.sgn * le)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM; dsimp only [toKBFCorner]
  cases c.e with
  | none => rfl
  | some ek =>
    simp only [Option.map_some]
    by_cases hs : (c.sgn == 0) = true
    · simp only [hs, ↓reduceIte]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, hLx, hLe]

theorem mkK2FaceKey_eq {nkDm : Online.DonorMaps} {kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps}
    (hP : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hLx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hLe : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (den : Int) (fk : Online.FKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey kbDm den (toKBFKey fk) =
      (Online.mkK2FaceKey nkDm den fk).map (fun p => (p.1, toKBFaceKey p.2)) := by
  have hcl2 : ∀ (c : Online.FCorner),
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM kbDm (toKBFCorner c) =
      match c.e with
      | none => some (0, 0)
      | some ek => if c.sgn == 0 then some (0, 0)
        else nkDm.lxMap.getOpt ek >>= fun lx => nkDm.leMap.getOpt ek >>= fun le => some (c.sgn * lx, c.sgn * le) := by
    intro c; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM
    cases hc : c.e with
    | none => simp [toKBFCorner, hc]
    | some ek =>
      simp only [toKBFCorner, hc, Option.map_some]
      by_cases hs : (c.sgn == 0) = true <;> simp [hs, hLx, hLe]
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey Online.mkK2FaceKey
  have h0 : (toKBFCorner fk.c0).v = toKBVKey fk.c0.v := rfl
  have h1 : (toKBFCorner fk.c1).v = toKBVKey fk.c1.v := rfl
  have h2 : (toKBFCorner fk.c2).v = toKBVKey fk.c2.v := rfl
  dsimp only [toKBFKey]
  rw [h0, h1, h2, hP, hP, hP, hcl2, hcl2, hcl2]
  have hbc : ∀ {α β : Type} (x : Option α) (f g : α → Option β), (∀ a, f a = g a) → x.bind f = x.bind g :=
    fun x _ _ h => by cases x <;> simp [h]
  simp only [Bind.bind, Option.map_bind, Function.comp_apply]
  apply hbc; intro a0
  apply hbc; intro a1
  apply hbc; intro a2
  apply hbc; rintro ⟨l0, m0⟩
  apply hbc; rintro ⟨l1, m1⟩
  apply hbc; rintro ⟨l2, m2⟩
  rfl

theorem mkK2PadKey_eq {nkDm : Online.DonorMaps} {kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps}
    (hP : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hLx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hLe : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (den : Int) (fk : Online.FKey) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2PadKey kbDm den (toKBFKey fk) =
      (Online.mkK2PadKey nkDm den fk).map toKBPadKey := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2PadKey Online.mkK2PadKey
  have hcl : ∀ (c : Online.FCorner),
      (match (toKBFCorner c).e with
        | none => some (0, 0)
        | some ek => if (toKBFCorner c).sgn == 0 then some (0, 0)
          else kbDm.lxMap.getOpt ek >>= fun lx => kbDm.leMap.getOpt ek >>= fun le =>
            some ((toKBFCorner c).sgn * lx, (toKBFCorner c).sgn * le)) =
      (match c.e with
        | none => some (0, 0)
        | some ek => if c.sgn == 0 then some (0, 0)
          else nkDm.lxMap.getOpt ek >>= fun lx => nkDm.leMap.getOpt ek >>= fun le =>
            some (c.sgn * lx, c.sgn * le)) := fun c => by
    cases hc : c.e with
    | none => simp [toKBFCorner, hc]
    | some ek =>
      simp only [toKBFCorner, hc, Option.map_some]
      by_cases hs : (c.sgn == 0) = true <;> simp [hs, hLx, hLe]
  dsimp only [toKBFKey]
  have h0 : (toKBFCorner fk.c0).v = toKBVKey fk.c0.v := rfl
  have h1 : (toKBFCorner fk.c1).v = toKBVKey fk.c1.v := rfl
  have h2 : (toKBFCorner fk.c2).v = toKBVKey fk.c2.v := rfl
  have hcl2 : ∀ (c : Online.FCorner),
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM kbDm (toKBFCorner c) =
      match c.e with
      | none => some (0, 0)
      | some ek => if c.sgn == 0 then some (0, 0)
        else nkDm.lxMap.getOpt ek >>= fun lx => nkDm.leMap.getOpt ek >>= fun le => some (c.sgn * lx, c.sgn * le) := by
    intro c; unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.cornerLM; exact hcl c
  rw [h0, h1, h2, hP, hP, hP, hcl2, hcl2, hcl2]
  have hbc : ∀ {α β : Type} (x : Option α) (f g : α → Option β), (∀ a, f a = g a) → x.bind f = x.bind g :=
    fun x _ _ h => by cases x <;> simp [h]
  simp only [Bind.bind, Option.map_bind, Function.comp_apply]
  apply hbc; intro a0
  apply hbc; intro a1
  apply hbc; intro a2
  apply hbc; rintro ⟨l0, m0⟩
  apply hbc; rintro ⟨l1, m1⟩
  apply hbc; rintro ⟨l2, m2⟩
  rfl

theorem mkK2BndKey_eq {bun : Online.K4RawBundle}
    {nkDm : Online.DonorMaps} {kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps}
    (hL : kbDm.L = nkDm.L) (hCp : kbDm.cp = nkDm.cp) (hPt : kbDm.ptMode = nkDm.ptMode)
    (hP : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hLx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hLe : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (hP1 : ∀ v, kbDm.p1Map.getOpt (toKBVKey v) = nkDm.p1Map.getOpt v)
    (hP2 : ∀ v, kbDm.p2Map.getOpt (toKBVKey v) = nkDm.p2Map.getOpt v)
    (sp : Online.BSpec) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2BndKey (toKBRawBundle bun) kbDm (toKBBSpec sp) =
      (Online.mkK2BndKey bun nkDm sp).map (fun p => (p.1, toKBBndKey p.2)) := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2BndKey Online.mkK2BndKey
  simp only [toKBBSpec, toKBBBase, toKBRawBundle, hL, hCp, hP, hLx, hLe, hP1, hP2,
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.bndFlagOf, hPt]
  cases nkDm.pMap.getOpt sp.bs.ou <;> simp [Option.bind, Option.map]
  cases nkDm.pMap.getOpt sp.bs.ov <;> simp
  cases nkDm.lxMap.getOpt sp.bs.ek <;> simp
  cases nkDm.leMap.getOpt sp.bs.ek <;> simp
  cases nkDm.p1Map.getOpt sp.bs.ou <;> simp
  cases nkDm.p1Map.getOpt sp.bs.ov <;> simp
  cases nkDm.p2Map.getOpt sp.bs.ou <;> simp
  cases nkDm.p2Map.getOpt sp.bs.ov <;> simp
  split_ifs <;> rfl

private abbrev NKKeySets := Online.FastSet Online.K2FaceKey × Online.FastSet Online.K2PadKey × Online.FastSet Online.K2BndKey
private abbrev KBKeySets := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K2FaceKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K2PadKey × DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K2BndKey

private structure KeySetsRel (y : NKKeySets) (x : KBKeySets) : Prop where
  f : FastSetRel toKBFaceKey y.1 x.1
  p : FastSetRel toKBPadKey y.2.1 x.2.1
  b : FastSetRel toKBBndKey y.2.2 x.2.2

private theorem collectShardK2Keys_eq {buns : Array Online.K4RawBundle}
    {fKeys : Array Online.K2FaceKey} {pKeys : Array Online.K2PadKey} {bKeys : Array Online.K2BndKey}
    (hcol : Online.collectShardK2Keys buns = .ok (fKeys, pKeys, bKeys)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectShardK2Keys (buns.map toKBRawBundle) =
      some (fKeys.map toKBFaceKey, pKeys.map toKBPadKey, bKeys.map toKBBndKey) := by
  unfold Online.collectShardK2Keys at hcol
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectShardK2Keys
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Option.bind] at hcol ⊢
  have houter : ∀ (l : List Online.K4RawBundle) (y0 y1 : NKKeySets) (x0 : KBKeySets),
      KeySetsRel y0 x0 →
      forIn (m := Except String) l y0 (fun bun sets => do
        let dms ← bun.donors.mapM Online.buildDonorMapsDiag
        let sets' ← forIn (m := Except String) bun.slices sets (fun sl x =>
          if h : sl.pid < dms.size then do
            let dm := dms[sl.pid]
            let (fRawSet, bRawSet) := Online.collectUsedSets (Online.sliceAutoParams bun sl)
            let fp' ← forIn (m := Except String) fRawSet.items (x.1, x.2.1) (fun fk fp =>
              if fk.tag == Online.tPAD then
                match Online.mkK2PadKey dm bun.den fk with
                | some kp => pure (ForInStep.yield (fp.1, fp.2.add kp))
                | none => throw "pad_key_shard"
              else
                match Online.mkK2FaceKey dm bun.den fk with
                | some (_, kf) => pure (ForInStep.yield (fp.1.add kf, fp.2))
                | none => throw "face_key_shard")
            let bs' ← forIn (m := Except String) bRawSet.items x.2.2 (fun bk ba =>
              match Online.mkK2BndKey bun dm bk with
              | some (_, kb) => pure (ForInStep.yield (ba.add kb))
              | none => throw "bnd_key_shard")
            pure (ForInStep.yield (fp'.1, fp'.2, bs'))
          else throw "bad_pid_shard")
        pure (ForInStep.yield (sets'.1, sets'.2.1, sets'.2.2))) = .ok y1 →
      ∃ x1 : KBKeySets,
        KeySetsRel y1 x1 ∧
        (l.map toKBRawBundle).foldlM (init := x0) (fun sets bun => do
          let dms ← bun.donors.mapM DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps
          bun.slices.foldlM (init := sets) fun (fs, ps, bs) sl => do
            if h : sl.pid < dms.size then
              let dm := dms[sl.pid]
              let (fRawSet, bRawSet) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams bun sl)
              let (fs', ps') ← fRawSet.items.foldlM (init := (fs, ps)) fun (fa, pa) fk =>
                if fk.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD then do
                  let kp ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2PadKey dm bun.den fk; some (fa, pa.add kp)
                else do
                  let (_, kf) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey dm bun.den fk; some (fa.add kf, pa)
              let bs' ← bRawSet.items.foldlM (init := bs) fun ba bk => do
                let (_, kb) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2BndKey bun dm bk; some (ba.add kb)
              some (fs', ps', bs')
            else none) = some x1 := by
    intro l
    induction l with
    | nil =>
      intro y0 y1 x0 hr hok
      simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hok
      subst hok; exact ⟨x0, hr, rfl⟩
    | cons bun rest ih =>
      intro y0 y1 x0 hr hok
      simp only [List.forIn_cons, Bind.bind, Except.bind] at hok
      cases hdms : bun.donors.mapM Online.buildDonorMapsDiag with
      | error _ => rw [hdms] at hok; cases hok
      | ok nkDms =>
        rw [hdms] at hok; dsimp only at hok
        have hdmMap : ∀ (as : List Online.K4DonorSpec) (bs : List Online.DonorMaps),
            as.mapM Online.buildDonorMapsDiag = .ok bs →
            ∃ (ks : List DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps) (hlen : ks.length = bs.length),
              (as.map toKBDonorSpec).mapM DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps = some ks ∧
              ∀ i (hi : i < bs.length),
                let kbDm := ks[i]'(by omega); let nkDm := bs[i]'hi
                kbDm.L = nkDm.L ∧ kbDm.cp = nkDm.cp ∧ kbDm.ptMode = nkDm.ptMode ∧
                (∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v) ∧
                (∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e) ∧
                (∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e) ∧
                (∀ v, kbDm.p1Map.getOpt (toKBVKey v) = nkDm.p1Map.getOpt v) ∧
                (∀ v, kbDm.p2Map.getOpt (toKBVKey v) = nkDm.p2Map.getOpt v) := by
          intro as; induction as with
          | nil =>
            intro bs hbs; simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hbs
            subst hbs; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
          | cons d ds ihd =>
            intro bs hbs
            simp only [List.mapM_cons, Bind.bind, Except.bind] at hbs
            cases h1 : Online.buildDonorMapsDiag d with
            | error _ => rw [h1] at hbs; cases hbs
            | ok dm1 =>
              rw [h1] at hbs
              cases h2 : ds.mapM Online.buildDonorMapsDiag with
              | error _ => rw [h2] at hbs; cases hbs
              | ok dms2 =>
                rw [h2] at hbs; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hbs; subst hbs
                obtain ⟨kd, hkd, hprop⟩ := buildDonorMaps_of_diag h1
                obtain ⟨ks2, hlen2, hks2, hpt2⟩ := ihd dms2 h2
                refine ⟨kd :: ks2, by simp [hlen2], by simp [List.mapM_cons, hkd, hks2], fun i hi => ?_⟩
                cases i with
                | zero => exact hprop
                | succ j => exact hpt2 j (by simpa using hi)
        have hdmsL : bun.donors.toList.mapM Online.buildDonorMapsDiag = .ok nkDms.toList := by
          rw [Array.mapM_eq_mapM_toList] at hdms
          cases hm : bun.donors.toList.mapM Online.buildDonorMapsDiag with
          | error _ => simp [hm] at hdms
          | ok l' => simp only [hm, Functor.map, Except.map, Except.ok.injEq] at hdms; subst hdms; simp
        obtain ⟨kbDmsL, hkbLen, hkbDmsL, hkbPt⟩ := hdmMap bun.donors.toList nkDms.toList hdmsL
        have hkbDms : (toKBRawBundle bun).donors.mapM DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildDonorMaps = some kbDmsL.toArray := by
          dsimp only [toKBRawBundle]
          rw [Array.mapM_eq_mapM_toList, Array.toList_map, hkbDmsL]; rfl
        have hkbSz : kbDmsL.toArray.size = nkDms.size := by
          rw [List.size_toArray, hkbLen, Array.length_toList]
        cases hssl : forIn (m := Except String) bun.slices y0 _ with
        | error _ => rw [hssl] at hok; cases hok
        | ok yMid =>
          rw [hssl] at hok; dsimp only at hok
          rw [← Array.forIn_toList] at hssl
          have hslInd : ∀ (sls : List Online.K4RawSlice) (ya yb : NKKeySets) (xa : KBKeySets),
              KeySetsRel ya xa →
              forIn (m := Except String) sls ya (fun sl x =>
                if h : sl.pid < nkDms.size then do
                  let dm := nkDms[sl.pid]
                  let (fRawSet, bRawSet) := Online.collectUsedSets (Online.sliceAutoParams bun sl)
                  let fp' ← forIn (m := Except String) fRawSet.items (x.1, x.2.1) (fun fk fp =>
                    if fk.tag == Online.tPAD then
                      match Online.mkK2PadKey dm bun.den fk with
                      | some kp => pure (ForInStep.yield (fp.1, fp.2.add kp))
                      | none => throw "pad_key_shard"
                    else
                      match Online.mkK2FaceKey dm bun.den fk with
                      | some (_, kf) => pure (ForInStep.yield (fp.1.add kf, fp.2))
                      | none => throw "face_key_shard")
                  let bs' ← forIn (m := Except String) bRawSet.items x.2.2 (fun bk ba =>
                    match Online.mkK2BndKey bun dm bk with
                    | some (_, kb) => pure (ForInStep.yield (ba.add kb))
                    | none => throw "bnd_key_shard")
                  pure (ForInStep.yield (fp'.1, fp'.2, bs'))
                else throw "bad_pid_shard") = .ok yb →
              ∃ xb : KBKeySets, KeySetsRel yb xb ∧
                (sls.map toKBRawSlice).foldlM (init := xa) (fun (fs, ps, bs) sl => do
                  if h : sl.pid < kbDmsL.toArray.size then
                    let dm := kbDmsL.toArray[sl.pid]
                    let (fRawSet, bRawSet) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams (toKBRawBundle bun) sl)
                    let (fs', ps') ← fRawSet.items.foldlM (init := (fs, ps)) fun (fa, pa) fk =>
                      if fk.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD then do
                        let kp ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2PadKey dm bun.den fk; some (fa, pa.add kp)
                      else do
                        let (_, kf) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey dm bun.den fk; some (fa.add kf, pa)
                    let bs' ← bRawSet.items.foldlM (init := bs) fun ba bk => do
                      let (_, kb) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2BndKey (toKBRawBundle bun) dm bk; some (ba.add kb)
                    some (fs', ps', bs')
                  else none) = some xb := by
            intro sls; induction sls with
            | nil =>
              intro ya yb xa hya hokS
              simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hokS
              subst hokS; exact ⟨xa, hya, rfl⟩
            | cons sl srest ihs =>
              intro ya yb xa hya hokS
              simp only [List.forIn_cons, Bind.bind, Except.bind] at hokS
              by_cases hpid : sl.pid < nkDms.size
              · have hpidK : sl.pid < kbDmsL.toArray.size := hkbSz ▸ hpid
                have hdmP := hkbPt sl.pid (by simpa using hpid)
                simp only [hpid, ↓reduceDIte] at hokS
                have hcu := collectUsedSets_rel (Online.sliceAutoParams bun sl)
                set fRaw := (Online.collectUsedSets (Online.sliceAutoParams bun sl)).1
                set bRaw := (Online.collectUsedSets (Online.sliceAutoParams bun sl)).2
                set fRawK := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams (toKBRawBundle bun) (toKBRawSlice sl))).1
                set bRawK := (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.collectUsedSets (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.sliceAutoParams (toKBRawBundle bun) (toKBRawSlice sl))).2
                have hfItems : fRawK.items = fRaw.items.map toKBFKey := hcu.1.items_eq
                have hbItems : bRawK.items = bRaw.items.map toKBBSpec := hcu.2.items_eq
                cases hfp : forIn (m := Except String) fRaw.items (ya.1, ya.2.1) _ with
                | error _ => rw [hfp] at hokS; cases hokS
                | ok fp' =>
                  rw [hfp] at hokS; dsimp only at hokS
                  cases hbp : forIn (m := Except String) bRaw.items ya.2.2 _ with
                  | error _ => rw [hbp] at hokS; cases hokS
                  | ok b' =>
                    rw [hbp] at hokS; dsimp only at hokS
                    have hfStep : ∀ (fl : List Online.FKey)
                        (fa0 fa1 : Online.FastSet Online.K2FaceKey) (pa0 pa1 : Online.FastSet Online.K2PadKey)
                        (fk0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K2FaceKey) (pk0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K2PadKey),
                        FastSetRel toKBFaceKey fa0 fk0 → FastSetRel toKBPadKey pa0 pk0 →
                        forIn (m := Except String) fl (fa0, pa0) (fun fk (fa, pa) =>
                          if fk.tag == Online.tPAD then
                            match Online.mkK2PadKey nkDms[sl.pid] bun.den fk with
                            | some kp => pure (ForInStep.yield (fa, pa.add kp))
                            | none => throw "pad_key_shard"
                          else
                            match Online.mkK2FaceKey nkDms[sl.pid] bun.den fk with
                            | some (_, kf) => pure (ForInStep.yield (fa.add kf, pa))
                            | none => throw "face_key_shard") = .ok (fa1, pa1) →
                        ∃ fk1 pk1, FastSetRel toKBFaceKey fa1 fk1 ∧ FastSetRel toKBPadKey pa1 pk1 ∧
                          (fl.map toKBFKey).foldlM (init := (fk0, pk0)) (fun (fa, pa) fk =>
                            if fk.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD then do
                              let kp ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2PadKey kbDmsL.toArray[sl.pid] bun.den fk; some (fa, pa.add kp)
                            else do
                              let (_, kf) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2FaceKey kbDmsL.toArray[sl.pid] bun.den fk; some (fa.add kf, pa)) =
                          some (fk1, pk1) := by
                      intro fl; induction fl with
                      | nil =>
                        intro fa0 fa1 pa0 pa1 fk0 pk0 hf0 hp0 hokF
                        simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hokF
                        exact ⟨fk0, pk0, hokF.1 ▸ hf0, hokF.2 ▸ hp0, rfl⟩
                      | cons fk frest ihf =>
                        intro fa0 fa1 pa0 pa1 fk0 pk0 hf0 hp0 hokF
                        simp only [List.forIn_cons, Bind.bind, Except.bind, List.map_cons, List.foldlM_cons] at hokF ⊢
                        by_cases hpd : (fk.tag == Online.tPAD) = true
                        · simp only [hpd, show ((toKBFKey fk).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = true from hpd, ↓reduceIte] at hokF ⊢
                          rw [mkK2PadKey_eq (kbDm := kbDmsL.toArray[sl.pid]) (den := bun.den) (fk := fk)
                            hdmP.2.2.2.1 hdmP.2.2.2.2.1 hdmP.2.2.2.2.2.1]
                          cases hkp : Online.mkK2PadKey nkDms[sl.pid] bun.den fk with
                          | none => rw [hkp] at hokF; cases hokF
                          | some kp =>
                            simp only [Array.getElem_toList, hkp, Option.map_some] at hokF ⊢
                            dsimp only [Bind.bind, Option.bind] at hokF ⊢
                            exact ihf fa0 fa1 (pa0.add kp) pa1 fk0 (pk0.add (toKBPadKey kp)) hf0 (fastSetRel_add toKBPadKey_inj hp0 kp) hokF
                        · have hpdf := Bool.eq_false_iff.mpr hpd
                          simp only [hpdf, show ((toKBFKey fk).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = false from hpdf, Bool.false_eq_true, ↓reduceIte] at hokF ⊢
                          rw [mkK2FaceKey_eq (kbDm := kbDmsL.toArray[sl.pid]) (den := bun.den) (fk := fk)
                            hdmP.2.2.2.1 hdmP.2.2.2.2.1 hdmP.2.2.2.2.2.1]
                          cases hkf : Online.mkK2FaceKey nkDms[sl.pid] bun.den fk with
                          | none => rw [hkf] at hokF; cases hokF
                          | some pr =>
                            simp only [Array.getElem_toList, hkf, Option.map_some] at hokF ⊢
                            dsimp only [Bind.bind, Option.bind] at hokF ⊢
                            exact ihf (fa0.add pr.2) fa1 pa0 pa1 (fk0.add (toKBFaceKey pr.2)) pk0 (fastSetRel_add toKBFaceKey_inj hf0 pr.2) hp0 hokF
                    have hbStep : ∀ (bl : List Online.BSpec)
                        (ba0 ba1 : Online.FastSet Online.K2BndKey) (bk0 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet K2BndKey),
                        FastSetRel toKBBndKey ba0 bk0 →
                        forIn (m := Except String) bl ba0 (fun bk ba =>
                          match Online.mkK2BndKey bun nkDms[sl.pid] bk with
                          | some (_, kb) => pure (ForInStep.yield (ba.add kb))
                          | none => throw "bnd_key_shard") = .ok ba1 →
                        ∃ bk1, FastSetRel toKBBndKey ba1 bk1 ∧
                          (bl.map toKBBSpec).foldlM (init := bk0) (fun ba bk => do
                            let (_, kb) ← DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkK2BndKey (toKBRawBundle bun) kbDmsL.toArray[sl.pid] bk; some (ba.add kb)) =
                          some bk1 := by
                      intro bl; induction bl with
                      | nil =>
                        intro ba0 ba1 bk0 hb0 hokB
                        simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hokB
                        exact ⟨bk0, hokB ▸ hb0, rfl⟩
                      | cons bk brest ihb =>
                        intro ba0 ba1 bk0 hb0 hokB
                        simp only [List.forIn_cons, Bind.bind, Except.bind, List.map_cons, List.foldlM_cons] at hokB ⊢
                        rw [mkK2BndKey_eq (bun := bun) (kbDm := kbDmsL.toArray[sl.pid]) (sp := bk)
                          hdmP.1 hdmP.2.1 hdmP.2.2.1 hdmP.2.2.2.1 hdmP.2.2.2.2.1
                          hdmP.2.2.2.2.2.1 hdmP.2.2.2.2.2.2.1 hdmP.2.2.2.2.2.2.2]
                        cases hkb : Online.mkK2BndKey bun nkDms[sl.pid] bk with
                        | none => rw [hkb] at hokB; cases hokB
                        | some pr =>
                          simp only [Array.getElem_toList, hkb, Option.map_some] at hokB ⊢
                          dsimp only [Bind.bind, Option.bind] at hokB ⊢
                          exact ihb (ba0.add pr.2) ba1 (bk0.add (toKBBndKey pr.2)) (fastSetRel_add toKBBndKey_inj hb0 pr.2) hokB
                    rw [← Array.forIn_toList] at hfp hbp
                    obtain ⟨fk1, pk1, hf1, hp1, hfFold⟩ := hfStep fRaw.items.toList ya.1 fp'.1 ya.2.1 fp'.2 xa.1 xa.2.1 hya.f hya.p hfp
                    obtain ⟨bk1, hb1, hbFold⟩ := hbStep bRaw.items.toList ya.2.2 b' xa.2.2 hya.b hbp
                    obtain ⟨xb, hxb, hrestF⟩ := ihs (fp'.1, fp'.2, b') yb (fk1, pk1, bk1) ⟨hf1, hp1, hb1⟩ hokS
                    refine ⟨xb, hxb, ?_⟩
                    simp only [List.map_cons, List.foldlM_cons, show (toKBRawSlice sl).pid = sl.pid from rfl, hpidK, ↓reduceDIte]
                    rw [show fRawK.items = fRaw.items.map toKBFKey from hfItems,
                        show bRawK.items = bRaw.items.map toKBBSpec from hbItems,
                        ← Array.foldlM_toList (xs := fRaw.items.map toKBFKey),
                        ← Array.foldlM_toList (xs := bRaw.items.map toKBBSpec),
                        Array.toList_map, Array.toList_map, hfFold, hbFold]
                    exact hrestF
              · simp only [hpid, ↓reduceDIte] at hokS; cases hokS
          obtain ⟨xMid, hxMid, hxsl⟩ := hslInd bun.slices.toList y0 yMid x0 hr (by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] using hssl)
          obtain ⟨x1, hx1, hrest⟩ := ih yMid y1 xMid hxMid hok
          refine ⟨x1, hx1, ?_⟩
          simp only [List.map_cons, List.foldlM_cons, hkbDms, Bind.bind, Option.bind]
          dsimp only [toKBRawBundle]
          rw [← Array.foldlM_toList (xs := bun.slices.map toKBRawSlice), Array.toList_map]
          have hoptBind : ∀ {α β : Type} (x : Option α) (f : α → Option β),
              (match x, f with | none, _ => none | some a, g => g a) = x.bind f := fun x f => by cases x <;> rfl
          simp only [Bind.bind, Option.bind] at hxsl ⊢
          rw [show (bun.slices.toList.map toKBRawSlice).foldlM (init := x0) _ = some xMid from by convert hxsl using 1; rfl]
          exact hrest
  cases hfor : forIn (m := Except String) buns _ _ with
  | error _ => rw [hfor] at hcol; cases hcol
  | ok out =>
    rw [hfor] at hcol; simp only [Except.ok.injEq, Prod.mk.injEq] at hcol
    rw [← Array.forIn_toList] at hfor
    have hinit : KeySetsRel (Online.FastSet.empty 16384, Online.FastSet.empty 128, Online.FastSet.empty 2048)
        (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 16384, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 128, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastSet.empty 2048) :=
      ⟨fastSetRel_empty toKBFaceKey 16384, fastSetRel_empty toKBPadKey 128, fastSetRel_empty toKBBndKey 2048⟩
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at houter hfor
    obtain ⟨xOut, hxOut, hxFold⟩ := houter buns.toList _ out _ hinit (by
      convert hfor using 1; congr 1; funext bun sets
      rcases sets with ⟨s1, s2, s3⟩
      cases hdm : Array.mapM Online.buildDonorMapsDiag bun.donors with
      | error e => simp only
      | ok dms =>
        simp only
        congr 1; congr 1; funext sl ⟨a, b, c⟩
        by_cases hpid : sl.pid < dms.size <;> simp only [hpid, ↓reduceDIte]
        congr 1
        · congr 1; funext fk ⟨fp1, fp2⟩
          by_cases hpad : (fk.tag == Online.tPAD) = true
          · simp only [hpad, ↓reduceIte]; cases Online.mkK2PadKey _ _ _ <;> rfl
          · simp only [Bool.eq_false_iff.mpr hpad, Bool.false_eq_true, ↓reduceIte]; cases Online.mkK2FaceKey _ _ _ <;> rfl
        · funext v0
          congr 1; congr 1; funext bk ba
          cases Online.mkK2BndKey bun dms[sl.pid] bk <;> rfl)
    rw [← Array.foldlM_toList (xs := buns.map toKBRawBundle), Array.toList_map]
    dsimp only [Bind.bind, Option.bind] at hxFold ⊢
    rw [hxFold]
    simp only
    have hfS := fastSetRel_toSorted cmpK2FaceKey_eq hxOut.f
    have hpS := fastSetRel_toSorted cmpK2PadKey_eq hxOut.p
    have hbS := fastSetRel_toSorted cmpK2BndKey_eq hxOut.b
    rw [← hcol.1, ← hcol.2.1, ← hcol.2.2, hfS, hpS, hbS]

theorem verifyShardK2Hints_eq (hK2 : VoronoiK2FastSound)
    {buns : Array Online.K4RawBundle} {hints : Online.K2HintTable} {nkCache : Online.K2VerifiedCache}
    (hver : Online.verifyShardK2Hints buns hints = .ok nkCache) :
    ∃ kbCache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache,
      DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.verifyShardK2Hints (nkK2Evaluator hK2) (buns.map toKBRawBundle) (toKBHintTable hints) = some kbCache ∧
      nkCache.tamperDelta = 0 ∧
      (∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k) ∧
      (∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k) ∧
      (∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k) := by
  unfold Online.verifyShardK2Hints at hver
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hver
  by_cases hsh : hints.shift > 48
  · simp only [hsh, ↓reduceIte] at hver; cases hver
  · simp only [hsh, ↓reduceIte] at hver
    cases hcol : Online.collectShardK2Keys buns with
    | error _ => rw [hcol] at hver; cases hver
    | ok keys =>
      rcases keys with ⟨fKeys, pKeys, bKeys⟩
      rw [hcol] at hver; dsimp only at hver
      have hcolKB := collectShardK2Keys_eq hcol
      by_cases hsz : (fKeys.size != hints.faceHints.size || pKeys.size != hints.padHints.size || bKeys.size != hints.bndHints.size) = true
      · simp only [hsz, ↓reduceIte] at hver; cases hver
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hver
        set mult : Int := (1 : Int) <<< hints.shift
        have hmultEq : Int.ofNat (Nat.shiftLeft 1 hints.shift) = mult := by
          change Int.ofNat (1 <<< hints.shift) = (1 : Int) <<< hints.shift
          rw [Int.shiftLeft_eq, Nat.shiftLeft_eq]; simp
        split at hver; · cases hver
        rename_i fPair hFL
        split at hver; · cases hver
        rename_i pPair hPL
        split at hver; · cases hver
        rename_i bPair hBL
        cases hmF : Online.buildSortedMap fKeys fPair.1 with
        | none => rw [hmF] at hver; cases hver
        | some faceMap =>
          cases hmP : Online.buildSortedMap pKeys pPair.1 with
          | none => rw [hmF, hmP] at hver; cases hver
          | some padMap =>
            cases hmB : Online.buildSortedMap bKeys bPair.1 with
            | none => rw [hmF, hmP, hmB] at hver; cases hver
            | some bndMap =>
              rw [hmF, hmP, hmB] at hver; dsimp only at hver; cases hver
              have hFL' := forIn_range_zero_push_aux_except (g := fun i => hints.faceHints[i]! * mult)
                (P := fun i => i < fKeys.size →
                  (nkK2Evaluator hK2).evalFace (toFaceSpec (toKBFaceKey (fKeys.getD i default))) (hints.faceHints[i]! * mult) = true)
                (by simp) (fun i hi st _ => by
                  simp only [hi, ↓reduceDIte]
                  have hgi : fKeys.getD i default = fKeys[i] := by simp [Array.getD, hi]
                  by_cases h1 : VoronoiK2.autoCheckFace (Online.toFaceSpec fKeys[i]) (hints.faceHints[i]! * mult) 60 = true
                  · simp only [h1, ↓reduceIte]; exact ⟨trivial, fun _ => by rw [hgi]; simp [nkK2Evaluator, toFaceSpec_eq, h1]⟩
                  · simp only [h1]
                    by_cases h2 : VoronoiK2.autoCheckFaceBudget (Online.toFaceSpec fKeys[i]) (hints.faceHints[i]! * mult) 120 262144 = true
                    · simp only [h2, ↓reduceIte]; exact ⟨rfl, fun _ => by rw [hgi]; simp [nkK2Evaluator, toFaceSpec_eq, h2]⟩
                    · simp only [h2]; trivial) hFL
              have hPL' := forIn_range_zero_push_aux_except (g := fun i => hints.padHints[i]! * mult)
                (P := fun i => i < pKeys.size →
                  (nkK2Evaluator hK2).evalPad (toPadSpec (toKBPadKey (pKeys.getD i default)) true) (hints.padHints[i]! * mult) = true ∧
                  (nkK2Evaluator hK2).evalPad (toPadSpec (toKBPadKey (pKeys.getD i default)) false) (hints.padHints[i]! * mult) = true)
                (by simp) (fun i hi st _ => by
                  simp only [hi, ↓reduceDIte]
                  have hgi : pKeys.getD i default = pKeys[i] := by simp [Array.getD, hi]
                  by_cases h1 : (VoronoiK2.autoCheckPad (Online.toPadSpec pKeys[i] true) (hints.padHints[i]! * mult) 60 &&
                      VoronoiK2.autoCheckPad (Online.toPadSpec pKeys[i] false) (hints.padHints[i]! * mult) 60) = true
                  · simp only [h1, ↓reduceIte]
                    rw [Bool.and_eq_true] at h1
                    exact ⟨trivial, fun _ => by rw [hgi]; simp [nkK2Evaluator, toPadSpec_eq, h1.1, h1.2]⟩
                  · simp only [h1]
                    by_cases h2 : (VoronoiK2.autoCheckPadBudget (Online.toPadSpec pKeys[i] true) (hints.padHints[i]! * mult) 96 65536 &&
                        VoronoiK2.autoCheckPadBudget (Online.toPadSpec pKeys[i] false) (hints.padHints[i]! * mult) 96 65536) = true
                    · simp only [h2, ↓reduceIte]
                      rw [Bool.and_eq_true] at h2
                      exact ⟨rfl, fun _ => by rw [hgi]; simp [nkK2Evaluator, toPadSpec_eq, h2.1, h2.2]⟩
                    · simp only [h2]; trivial) hPL
              have hBL' := forIn_range_zero_push_aux_except (g := fun i => hints.bndHints[i]! * mult)
                (P := fun i => i < bKeys.size →
                  (nkK2Evaluator hK2).evalBnd (toBoundarySpec (toKBBndKey (bKeys.getD i default))) (hints.bndHints[i]! * mult) = true)
                (by simp) (fun i hi st _ => by
                  simp only [hi, ↓reduceDIte]
                  have hgi : bKeys.getD i default = bKeys[i] := by simp [Array.getD, hi]
                  by_cases h1 : VoronoiK2.autoCheckBoundary (Online.toBoundarySpec bKeys[i]) (hints.bndHints[i]! * mult) 60 = true
                  · simp only [h1, ↓reduceIte]; exact ⟨trivial, fun _ => by rw [hgi]; simp [nkK2Evaluator, toBoundarySpec_eq, h1]⟩
                  · simp only [h1]
                    by_cases h2 : VoronoiK2.autoCheckBoundaryBudget (Online.toBoundarySpec bKeys[i]) (hints.bndHints[i]! * mult) 96 65536 = true
                    · simp only [h2, ↓reduceIte]; exact ⟨rfl, fun _ => by rw [hgi]; simp [nkK2Evaluator, toBoundarySpec_eq, h2]⟩
                    · simp only [h2]; trivial) hBL
              rw [hFL'.1] at hmF; rw [hPL'.1] at hmP; rw [hBL'.1] at hmB
              obtain ⟨kbF, hkbF, _, hfCap, hFEq⟩ := buildSortedMap_transport toKBFaceKey_inj hmF
              obtain ⟨kbP, hkbP, _, hpCap, hPEq⟩ := buildSortedMap_transport toKBPadKey_inj hmP
              obtain ⟨kbB, hkbB, _, hbCap, hBEq⟩ := buildSortedMap_transport toKBBndKey_inj hmB
              have hfEqArr : (Array.ofFn fun i : Fin (fKeys.map toKBFaceKey).size =>
                  (toKBHintTable hints).faceHints.getD i.val 0 * Int.ofNat (Nat.shiftLeft 1 hints.shift)) =
                Array.ofFn (fun i : Fin fKeys.size => hints.faceHints[i.val]! * mult) := by
                apply Array.ext; · simp
                intro i _ _; simp only [Array.getElem_ofFn, toKBHintTable, hmultEq]
                rfl
              have hpEqArr : (Array.ofFn fun i : Fin (pKeys.map toKBPadKey).size =>
                  (toKBHintTable hints).padHints.getD i.val 0 * Int.ofNat (Nat.shiftLeft 1 hints.shift)) =
                Array.ofFn (fun i : Fin pKeys.size => hints.padHints[i.val]! * mult) := by
                apply Array.ext; · simp
                intro i _ _; simp only [Array.getElem_ofFn, toKBHintTable, hmultEq]
                rfl
              have hbEqArr : (Array.ofFn fun i : Fin (bKeys.map toKBBndKey).size =>
                  (toKBHintTable hints).bndHints.getD i.val 0 * Int.ofNat (Nat.shiftLeft 1 hints.shift)) =
                Array.ofFn (fun i : Fin bKeys.size => hints.bndHints[i.val]! * mult) := by
                apply Array.ext; · simp
                intro i _ _; simp only [Array.getElem_ofFn, toKBHintTable, hmultEq]
                rfl
              have hfOk : allIdx fKeys.size (fun i => (nkK2Evaluator hK2).evalFace
                  (toFaceSpec ((fKeys.map toKBFaceKey).getD i default))
                  ((Array.ofFn fun i : Fin fKeys.size => hints.faceHints[i.val]! * mult).getD i 0)) = true := by
                rw [allIdx_iff]; intro i hi
                rw [array_getD_map_def toKBFaceKey rfl, show (Array.ofFn fun i : Fin fKeys.size => hints.faceHints[i.val]! * mult).getD i 0 = hints.faceHints[i]! * mult by simp [Array.getD, hi]]
                exact hFL'.2 i hi hi
              have hpOk : allIdx pKeys.size (fun i =>
                  let kp := (pKeys.map toKBPadKey).getD i default
                  let raw := (Array.ofFn fun i : Fin pKeys.size => hints.padHints[i.val]! * mult).getD i 0
                  (nkK2Evaluator hK2).evalPad (toPadSpec kp true) raw &&
                  (nkK2Evaluator hK2).evalPad (toPadSpec kp false) raw) = true := by
                rw [allIdx_iff]; intro i hi
                dsimp only
                rw [array_getD_map_def toKBPadKey rfl, show (Array.ofFn fun i : Fin pKeys.size => hints.padHints[i.val]! * mult).getD i 0 = hints.padHints[i]! * mult by simp [Array.getD, hi]]
                have hp := hPL'.2 i hi hi
                simp only [Array.getD_eq_getD_getElem?] at hp
                simp [hp.1, hp.2]
              have hbOk : allIdx bKeys.size (fun i => (nkK2Evaluator hK2).evalBnd
                  (toBoundarySpec ((bKeys.map toKBBndKey).getD i default))
                  ((Array.ofFn fun i : Fin bKeys.size => hints.bndHints[i.val]! * mult).getD i 0)) = true := by
                rw [allIdx_iff]; intro i hi
                rw [array_getD_map_def toKBBndKey rfl, show (Array.ofFn fun i : Fin bKeys.size => hints.bndHints[i.val]! * mult).getD i 0 = hints.bndHints[i]! * mult by simp [Array.getD, hi]]
                exact hBL'.2 i hi hi
              refine ⟨⟨kbF, kbP, kbB, hints.shift⟩, ?_, rfl, hFEq, hPEq, hBEq⟩
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.verifyShardK2Hints
              rw [hcolKB]
              dsimp only [Option.bind_eq_bind, Option.bind]
              simp only [Array.size_map, hfCap, hpCap, hbCap, decide_true, Bool.and_self, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte]
              unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.verifyK2HintsArr
              have hszF : (fKeys.size != hints.faceHints.size) = false ∧
                  (pKeys.size != hints.padHints.size) = false ∧
                  (bKeys.size != hints.bndHints.size) = false := by
                have hsz' := Bool.eq_false_iff.mpr hsz
                simp only [Bool.or_eq_false_iff] at hsz'; exact ⟨hsz'.1.1, hsz'.1.2, hsz'.2⟩
              dsimp only [toKBHintTable]
              simp only [Array.size_map, hszF.1, hszF.2.1, hszF.2.2, Bool.or_false]
              have hbadF : (decide (48 < hints.shift) || (hints.shift != hints.shift)) = false := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_self_eq_false, and_true]
                exact hsh
              change (if (decide (48 < hints.shift) || (hints.shift != hints.shift)) = true then none else _) = _
              simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
              dsimp only [toKBHintTable] at hfEqArr hpEqArr hbEqArr
              rw [hfEqArr, hpEqArr, hbEqArr, hfOk, hpOk, hbOk]
              simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkbF, hkbP, hkbB]


end DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity
