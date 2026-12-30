module

public import DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity.SetsAndKeys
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

/-! ## Section 3: Lookup, `Psi`, `Pi02`, Guard & `initSliceEnv` Parity -/

theorem except_bind_ok' {α β : Type} {x : Except String α}
    {f : α → Except String β} {y : β} (h : (x >>= f) = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ite_bind_ok_branch {α β : Type} {c : Bool} {a b : Except String α}
    {f : α → Except String β} {y : β}
    (h : (if c = true then match a with | Except.error e => Except.error e | Except.ok x => f x
          else match b with | Except.error e => Except.error e | Except.ok x => f x) = Except.ok y) :
    ∃ x, (if c = true then a else b) = Except.ok x ∧ f x = Except.ok y := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h ⊢
    cases a with | error _ => cases h | ok x => exact ⟨x, rfl, h⟩
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases b with | error _ => cases h | ok x => exact ⟨x, rfl, h⟩

private theorem except_match_ok' {α β : Type} {x : Except String α}
    {f : α → Except String β} {y : β}
    (h : (match x with | Except.error e => Except.error e | Except.ok a => f a) = Except.ok y) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem peel_core_branch {α β γ : Type} {c cb : Bool}
    {a : Except String α} {b : Except String PUnit} {ic : Except String β}
    {st0 : β} {f : β → Except String γ} {y : γ}
    (h : (if c = true then
            if cb = true then
              Except.bind a (fun _ => Except.bind b (fun _ => f st0))
            else
              Except.bind b (fun _ => f st0)
          else
            Except.bind ic (fun st1 => f st1)) = Except.ok y) :
    ∃ st1,
      (if c = true then
        (cb = true → ∃ u, a = Except.ok u) ∧ b = Except.ok PUnit.unit
       else ic = Except.ok st1) ∧
      f st1 = Except.ok y := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h ⊢
    by_cases hcb : cb = true
    · simp only [hcb, ↓reduceIte] at h ⊢
      cases a with
      | error e => cases h
      | ok u =>
        cases b with
        | error e => cases h
        | ok v => cases v; exact ⟨st0, ⟨fun _ => ⟨u, rfl⟩, rfl⟩, h⟩
    · simp only [Bool.eq_false_iff.mpr hcb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases b with
      | error e => cases h
      | ok v => cases v; exact ⟨st0, ⟨fun ht => ht.elim, rfl⟩, h⟩
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases ic with
    | error e => cases h
    | ok st1 => exact ⟨st1, rfl, h⟩

theorem peel_psi_no_opt {β γ δ : Type} {cond : Prop} [Decidable cond]
    {f1 : Except String β} {f2 : β → Except String γ} {d : γ}
    {k : γ → Except String δ} {y : δ}
    (h : (if cond then
            Except.bind f1 (fun b => Except.bind (f2 b) (fun c => k c))
          else k d) = Except.ok y) :
    ∃ r,
      (if cond then (f1 >>= f2) else Except.ok d) = Except.ok r ∧
      k r = Except.ok y := by
  by_cases hc : cond
  · simp only [hc, ↓reduceIte] at h ⊢
    cases h1 : f1 with
    | error e => rw [h1] at h; cases h
    | ok b =>
      rw [h1] at h; dsimp only [Except.bind] at h ⊢
      cases h2 : f2 b with
      | error e => rw [h2] at h; cases h
      | ok c => rw [h2] at h; exact ⟨c, by simp [Bind.bind, Except.bind, h2], h⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    exact ⟨d, rfl, h⟩

theorem peel_if_except {γ δ : Type} {cond : Prop} [Decidable cond]
    {f : Except String γ} {d : γ} {k : γ → Except String δ} {y : δ}
    (h : (if cond then
            Except.bind f (fun r => k r)
          else k d) = Except.ok y) :
    ∃ r, (if cond then f else Except.ok d) = Except.ok r ∧ k r = Except.ok y := by
  by_cases hc : cond
  · simp only [hc, ↓reduceIte] at h ⊢
    cases hf : f with
    | error e => rw [hf] at h; cases h
    | ok r => rw [hf] at h; exact ⟨r, rfl, h⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    exact ⟨d, rfl, h⟩

theorem peel_if_except_end {γ δ : Type} {cond : Prop} [Decidable cond]
    {bud : Bool} {msg : String} {f : Except String γ} {d : δ} {upd : γ → δ} {y : δ}
    (h : (if cond then
            Except.bind f (fun r => if bud = true then Except.error msg else Except.ok (upd r))
          else if bud = true then Except.error msg else Except.ok d) = Except.ok y) :
    (if cond then ∃ r, f = Except.ok r else True) ∧ bud = false := by
  by_cases hc : cond
  · simp only [hc, ↓reduceIte] at h ⊢
    cases hf : f with
    | error e => rw [hf] at h; cases h
    | ok r =>
      rw [hf] at h; dsimp only [Except.bind] at h
      cases bud with
      | true => cases h
      | false => exact ⟨⟨r, rfl⟩, rfl⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    cases bud with
    | true => cases h
    | false => exact ⟨trivial, rfl⟩

private theorem ite_throw_ok' {α : Type} {c : Bool} {msg : String} {k : Except String α} {y : α}
    (h : (if c = true then (throw msg : Except String α) else k) = .ok y) :
    c = false ∧ k = .ok y := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw] at h
  | false => exact ⟨rfl, h⟩

private theorem ite_throw_bind_ok' {α β : Type} [Inhabited α] {c : Bool} {msg : String}
    {k : PUnit → Except String β} {y : β}
    (h : ((if c = true then (throw msg : Except String α) else pure default) >>= fun _ => k PUnit.unit) = .ok y) :
    c = false ∧ k PUnit.unit = .ok y := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  | false => exact ⟨rfl, h⟩

theorem upperPiRat_parity (num den : Int) :
    VoronoiK2.upperPiRat num den = DiskCovering.N30.Lower.Energy.FlowDuality.upperPiRat num den :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.upperPiRat_eq num den

theorem scaleFla_eq (v denF : Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.scaleFla v denF = Online.scaleFla v denF := rfl

theorem checkHeaderGuards_eq (c : Online.SliceCtx) (icLe : Bool) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkHeaderGuards (toKBSliceCtx c icLe) = Online.checkHeaderGuards c := rfl

theorem checkBudget_eq (c : Online.SliceCtx) (icLe : Bool) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget (toKBSliceCtx c icLe) = Online.checkBudget c := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkBudget Online.checkBudget toKBSliceCtx
  dsimp only; simp only [allIdx_eq]
  congr 1; funext df
  rw [upperPiRat_parity]
  simp only [Int.ofNat_eq_natCast]

theorem lookupFaceVerified_eq {nkCache : Online.K2VerifiedCache}
    {kbCache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache}
    (htamp : nkCache.tamperDelta = 0)
    (hF : ∀ k, kbCache.faceMap.getOpt (toKBFaceKey k) = nkCache.faceMap.getOpt k)
    (hP : ∀ k, kbCache.padMap.getOpt (toKBPadKey k) = nkCache.padMap.getOpt k)
    {nkDm : Online.DonorMaps} {kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps}
    (hDmP : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hDmLx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hDmLe : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    {den : Int} {fk : Online.FKey} {v : Int}
    (h : Online.lookupFaceVerified nkCache nkDm den fk = .ok v) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified kbCache kbDm den (toKBFKey fk) = some v := by
  unfold Online.lookupFaceVerified at h
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupFaceVerified
  by_cases hpad : (fk.tag == Online.tPAD) = true
  · simp only [hpad, show ((toKBFKey fk).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = true from hpad, ↓reduceIte] at h ⊢
    rw [mkK2PadKey_eq hDmP hDmLx hDmLe]
    cases hkp : Online.mkK2PadKey nkDm den fk with
    | none => rw [hkp] at h; cases h
    | some kp =>
      rw [hkp] at h; simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hP] at h ⊢
      cases hg : nkCache.padMap.getOpt kp with
      | none => rw [hg] at h; cases h
      | some raw =>
        rw [hg] at h; simp only [htamp, Int.add_zero, Pure.pure, Except.pure, Except.ok.injEq] at h
        exact congrArg some h
  · have hpf := Bool.eq_false_iff.mpr hpad
    simp only [hpf, show ((toKBFKey fk).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = false from hpf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [mkK2FaceKey_eq hDmP hDmLx hDmLe]
    cases hkf : Online.mkK2FaceKey nkDm den fk with
    | none => rw [hkf] at h; cases h
    | some pr =>
      rw [hkf] at h; simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hF] at h ⊢
      cases hg : nkCache.faceMap.getOpt pr.2 with
      | none => rw [hg] at h; cases h
      | some raw =>
        rw [hg] at h; simp only [htamp, Int.add_zero, Pure.pure, Except.pure, Except.ok.injEq] at h
        exact congrArg some (by rw [← h, upperPiRat_parity])

theorem lookupBndVerified_eq {nkCache : Online.K2VerifiedCache}
    {kbCache : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.K2VerifiedCache}
    (htamp : nkCache.tamperDelta = 0)
    (hB : ∀ k, kbCache.bndMap.getOpt (toKBBndKey k) = nkCache.bndMap.getOpt k)
    {bun : Online.K4RawBundle}
    {nkDm : Online.DonorMaps} {kbDm : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.DonorMaps}
    (hL : kbDm.L = nkDm.L) (hCp : kbDm.cp = nkDm.cp) (hPt : kbDm.ptMode = nkDm.ptMode)
    (hDmP : ∀ v, kbDm.pMap.getOpt (toKBVKey v) = nkDm.pMap.getOpt v)
    (hDmLx : ∀ e, kbDm.lxMap.getOpt (toKBEKey e) = nkDm.lxMap.getOpt e)
    (hDmLe : ∀ e, kbDm.leMap.getOpt (toKBEKey e) = nkDm.leMap.getOpt e)
    (hDmP1 : ∀ v, kbDm.p1Map.getOpt (toKBVKey v) = nkDm.p1Map.getOpt v)
    (hDmP2 : ∀ v, kbDm.p2Map.getOpt (toKBVKey v) = nkDm.p2Map.getOpt v)
    {sp : Online.BSpec} {v : Int}
    (h : Online.lookupBndVerified nkCache bun nkDm sp = .ok v) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified kbCache (toKBRawBundle bun) kbDm (toKBBSpec sp) = some v := by
  unfold Online.lookupBndVerified at h
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.lookupBndVerified
  rw [mkK2BndKey_eq hL hCp hPt hDmP hDmLx hDmLe hDmP1 hDmP2]
  cases hkb : Online.mkK2BndKey bun nkDm sp with
  | none => rw [hkb] at h; cases h
  | some pr =>
    rw [hkb] at h; simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hB] at h ⊢
    cases hg : nkCache.bndMap.getOpt pr.2 with
    | none => rw [hg] at h; cases h
    | some raw =>
      rw [hg] at h; simp only [htamp, Int.add_zero, Pure.pure, Except.pure, Except.ok.injEq] at h
      exact congrArg some (by rw [← h, upperPiRat_parity]; rfl)

private theorem scalePi02Aux_eq (pi02 : Array Int) (gScale : Int) (nPB nQ pb q : Nat)
    (pi0 pi2 : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.scalePi02Aux pi02 gScale nPB nQ pb q pi0 pi2 =
      VoronoiK4.scalePi02Aux pi02 gScale nPB nQ pb q pi0 pi2 := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.scalePi02Aux VoronoiK4.scalePi02Aux
  split_ifs
  · exact scalePi02Aux_eq pi02 gScale nPB nQ pb (q + 1) _ _
  · exact scalePi02Aux_eq pi02 gScale nPB nQ (pb + 1) 0 _ _
  · rfl
termination_by (nPB - pb, nQ - q)

theorem expandK4Pi02_eq (s : VoronoiK4.K4PotSlice) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 (toKBPotSlice s) = VoronoiK4.expandK4Pi02 s := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.expandK4Pi02 VoronoiK4.expandK4Pi02 toKBPotSlice
  dsimp only
  by_cases hbad : (s.pi02.size != s.nPB * s.nQ * 2) = true
  · rw [ite_eq_left hbad, ite_eq_left hbad]
  · rw [ite_eq_right hbad, ite_eq_right hbad]
    exact congrArg some (scalePi02Aux_eq _ _ _ _ 0 0 _ _)

private theorem unpackPsiMRowAux_eq (nT : Nat) (negInf sent gScale : Int) (mnd : Array Int)
    (i j off : Nat) (row : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.unpackPsiMRowAux nT negInf sent gScale mnd i j off row =
      VoronoiK4.unpackPsiMRowAux nT negInf sent gScale mnd i j off row := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.unpackPsiMRowAux VoronoiK4.unpackPsiMRowAux
  split_ifs
  · exact unpackPsiMRowAux_eq nT negInf sent gScale mnd i (j + 1) off _
  · exact unpackPsiMRowAux_eq nT negInf sent gScale mnd i (j + 1) (off + 1) _
  · rfl
termination_by nT - j

private theorem unpackPsiMAux_eq (nT : Nat) (negInf sent gScale : Int) (mnd : Array Int)
    (i off : Nat) (mat : Array (Array Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.unpackPsiMAux nT negInf sent gScale mnd i off mat =
      VoronoiK4.unpackPsiMAux nT negInf sent gScale mnd i off mat := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.unpackPsiMAux VoronoiK4.unpackPsiMAux
  split_ifs
  · rw [unpackPsiMRowAux_eq]; exact unpackPsiMAux_eq nT negInf sent gScale mnd (i + 1) _ _
  · rfl
termination_by nT - i

private theorem buildPsiFMInnerAux_eq (nT : Nat) (halfNeg : Int) (rowM : Array Int)
    (w : Int) (v : Nat) (rowFM : Array Int) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiFMInnerAux nT halfNeg rowM w v rowFM =
      VoronoiK4.buildPsiFMInnerAux nT halfNeg rowM w v rowFM := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiFMInnerAux VoronoiK4.buildPsiFMInnerAux
  by_cases hv : v < nT
  · rw [ite_eq_left hv, ite_eq_left hv]
    exact buildPsiFMInnerAux_eq nT halfNeg rowM w (v + 1) _
  · rw [ite_eq_right hv, ite_eq_right hv]
termination_by nT - v

private theorem buildPsiFMAux_eq (nT : Nat) (halfNeg : Int) (matM : Array (Array Int))
    (fe : Array (Nat × Nat × Int)) (idx : Nat) (matFM : Array (Array Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiFMAux nT halfNeg matM fe idx matFM =
      VoronoiK4.buildPsiFMAux nT halfNeg matM fe idx matFM := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiFMAux VoronoiK4.buildPsiFMAux
  by_cases hi : idx < fe.size
  · rw [dite_eq_left hi, dite_eq_left hi]
    rcases fe[idx] with ⟨a, u, w⟩
    dsimp only
    by_cases hoob : (decide (nT ≤ a) || decide (nT ≤ u)) = true
    · rw [ite_eq_left hoob, ite_eq_left hoob]
    · rw [ite_eq_right hoob, ite_eq_right hoob, buildPsiFMInnerAux_eq]
      exact buildPsiFMAux_eq nT halfNeg matM fe (idx + 1) _
  · rw [dite_eq_right hi, dite_eq_right hi]
termination_by fe.size - idx

private theorem buildPsiDInnerAux_eq (nT : Nat) (halfNeg : Int) (v b : Nat) (w : Int)
    (a : Nat) (matFM matD : Array (Array Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiDInnerAux nT halfNeg v b w a matFM matD =
      VoronoiK4.buildPsiDInnerAux nT halfNeg v b w a matFM matD := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiDInnerAux VoronoiK4.buildPsiDInnerAux
  by_cases ha : a < nT
  · rw [ite_eq_left ha, ite_eq_left ha]
    exact buildPsiDInnerAux_eq nT halfNeg v b w (a + 1) matFM _
  · rw [ite_eq_right ha, ite_eq_right ha]
termination_by nT - a

private theorem buildPsiDAux_eq (nT : Nat) (halfNeg : Int) (matFM : Array (Array Int))
    (le : Array (Nat × Nat × Int)) (idx : Nat) (matD : Array (Array Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiDAux nT halfNeg matFM le idx matD =
      VoronoiK4.buildPsiDAux nT halfNeg matFM le idx matD := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildPsiDAux VoronoiK4.buildPsiDAux
  by_cases hi : idx < le.size
  · rw [dite_eq_left hi, dite_eq_left hi]
    rcases le[idx] with ⟨v, b, w⟩
    dsimp only
    by_cases hoob : (decide (nT ≤ v) || decide (nT ≤ b)) = true
    · rw [ite_eq_left hoob, ite_eq_left hoob]
    · rw [ite_eq_right hoob, ite_eq_right hoob, buildPsiDInnerAux_eq]
      exact buildPsiDAux_eq nT halfNeg matFM le (idx + 1) _
  · rw [dite_eq_right hi, dite_eq_right hi]
termination_by le.size - idx

theorem reconstructK4PsiBlock_eq (nT : Nat) (halfNeg sent gScale : Int)
    (mnd : Array Int) (off : Nat) (fe me le : Array (Nat × Nat × Int)) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.reconstructK4PsiBlock nT halfNeg sent gScale mnd off fe me le =
      (VoronoiK4.reconstructK4PsiBlock nT halfNeg sent gScale mnd off fe me le).map toFDPsiBlock := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.reconstructK4PsiBlock VoronoiK4.reconstructK4PsiBlock
  dsimp only
  by_cases hbad : (decide (halfNeg ≥ 0) || decide (off + (if nT > 1 then nT * (nT - 1) else 0) > mnd.size)) = true
  · rw [ite_eq_left hbad, ite_eq_left hbad]; rfl
  · rw [ite_eq_right hbad, ite_eq_right hbad, unpackPsiMAux_eq, buildPsiFMAux_eq]
    cases VoronoiK4.buildPsiFMAux nT halfNeg _ fe 0 _ with
    | none => rfl
    | some mf =>
      dsimp only
      rw [buildPsiDAux_eq]
      cases VoronoiK4.buildPsiDAux nT halfNeg mf le 0 _ with
      | none => rfl
      | some md => rfl

private theorem allArrayAux_eq {α : Type} (xs : Array α) (i : Nat) (p : α → Bool) :
    IntStream.allArrayAux xs i p = DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allArrayAux xs i p := by
  unfold IntStream.allArrayAux DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allArrayAux
  by_cases h1 : i < xs.size
  · rw [dite_eq_left h1, dite_eq_left h1]
    by_cases h2 : p xs[i] = true
    · rw [ite_eq_left h2, ite_eq_left h2]; exact allArrayAux_eq xs (i + 1) p
    · have h2f := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
  · rw [dite_eq_right h1, dite_eq_right h1]
termination_by xs.size - i

theorem checkK4PsiBlockFast_parity (blk : VoronoiK4.K4PsiBlock) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4PsiBlockFast (toFDPsiBlock blk) = VoronoiK4.checkK4PsiBlock blk := by
  have hmg : ∀ m i j d, DiskCovering.N30.Lower.Energy.FlowDuality.matGet m i j d = VoronoiK4.matGet m i j d := fun _ _ _ _ => by
    unfold DiskCovering.N30.Lower.Energy.FlowDuality.matGet VoronoiK4.matGet; rfl
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.checkK4PsiBlockFast VoronoiK4.checkK4PsiBlock VoronoiK4.isSquareMat toFDPsiBlock
  simp only [allIdx_eq, IntStream.allArray, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.allArray, allArrayAux_eq, hmg]

theorem decodeK4KindNat_of_header {c : Online.SliceCtx}
    (h : Online.checkHeaderGuards c = true) :
    ∃ knd, DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.decodeK4KindNat c.kind = some knd := by
  unfold Online.checkHeaderGuards at h
  simp only [Bool.and_eq_true] at h
  have hk := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  by_cases h1 : (c.kind == 101) = true
  · rw [beq_iff_eq.mp h1]; exact ⟨.v4f, rfl⟩
  · by_cases h2 : (c.kind == 102) = true
    · rw [beq_iff_eq.mp h2]; exact ⟨.v5Excl, rfl⟩
    · by_cases h3 : (c.kind == 103) = true
      · rw [beq_iff_eq.mp h3]; exact ⟨.v4fCm4, rfl⟩
      · simp [h1, h2, h3] at hk

theorem header_den_pos {c : Online.SliceCtx} (h : Online.checkHeaderGuards c = true) : 0 < c.den := by
  unfold Online.checkHeaderGuards at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem header_a1_mtau {c : Online.SliceCtx} (h : Online.checkHeaderGuards c = true) :
    c.a = 1 → c.mTau = false := by
  unfold Online.checkHeaderGuards at h
  simp only [Bool.and_eq_true] at h
  have hm := h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  intro ha1; cases hmt : c.mTau
  · rfl
  · rw [hmt] at hm; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hm
    omega

theorem header_ic_guards {c : Online.SliceCtx} (h : Online.checkHeaderGuards c = true) :
    c.useIc = true → c.fLo ≤ c.fHi ∧ c.fHi - c.fLo + 1 ≤ c.dCore.size := by
  unfold Online.checkHeaderGuards at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro hic
  have hfl : c.fLo ≤ c.fHi := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hdc := h.2
  rw [hic] at hdc; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hdc
  exact ⟨hfl, hdc.2⟩

theorem checkSliceNativeGuards_unpack' {bun : Online.K4RawBundle} {sl : Online.K4RawSlice}
    (hg : checkSliceNativeGuards bun sl = true) :
    let p := Online.sliceAutoParams bun sl
    let isD1Prune := sl.d == 1 && p.pruneD1
    let sigs := Online.buildSigmas p
    let psiSigs := if isD1Prune then #[] else sigs.filter (fun s => s.xb == 2)
    let svKeys := (psiSigs.foldl (init := Online.FastSet.empty 16) fun acc s =>
      acc.add (if sl.a == 1 then s.sv else s.svStd)).toSorted Online.cmpVKey
    checkU30Scale bun.uNum bun.uDen = true ∧
    (sl.a = 1 → sl.ooCutSep = 0) ∧
    (sl.maxC2 = 1 → sl.factoredC6 = 1 →
      (Online.getPairs sl.e1 sl.e2 sl.a).size ≤ (if sl.e1 + sl.e2 == 1 then 3 else 4)) ∧
    (∀ skMap, svKeys.size > 0 →
      Online.buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) = some skMap →
      isD1Prune = false ∧
      (∀ bi < svKeys.size, skMap.getOpt (svKeys.getD bi default) = some (Int.ofNat bi)) ∧
      (∀ s ∈ psiSigs.toList,
        let sk := if sl.a == 1 then s.sv else s.svStd
        ∃ bi < svKeys.size, skMap.getOpt sk = some (Int.ofNat bi) ∧ svKeys.getD bi default = sk)) := by
  unfold checkSliceNativeGuards at hg
  rcases (Bool.and_eq_true _ _).mp hg with ⟨h123, hbij⟩
  rcases (Bool.and_eq_true _ _).mp h123 with ⟨h12, hnp⟩
  rcases (Bool.and_eq_true _ _).mp h12 with ⟨hu30, hsep⟩
  refine ⟨hu30, fun ha => ?_, fun hc hf => ?_, fun skMap hpos hmap => ?_⟩
  · simp [ha] at hsep; exact hsep
  · simp [hc, hf] at hnp; simpa using hnp
  · unfold checkSliceSkMapBijection at hbij
    dsimp only at hbij
    have hne0 : ((((if (sl.d == 1 && (Online.sliceAutoParams bun sl).pruneD1) = true then #[]
        else (Online.buildSigmas (Online.sliceAutoParams bun sl)).filter fun s => s.xb == 2).foldl
        (init := Online.FastSet.empty 16) fun acc s =>
          acc.add (if sl.a == 1 then s.sv else s.svStd)).toSorted Online.cmpVKey).size == 0) = false :=
      beq_false_of_ne (Nat.ne_of_gt hpos)
    have hb := hbij
    rw [show (nkSliceAutoParams bun sl) = Online.sliceAutoParams bun sl from rfl] at hb
    rw [hne0] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hprF : (sl.d == 1 && (Online.sliceAutoParams bun sl).pruneD1) = false := by
      simp only [Bool.and_eq_true] at hb
      cases h1 : (sl.d == 1) <;> cases h2 : (Online.sliceAutoParams bun sl).pruneD1 <;>
        simp [h1, h2] at hb ⊢
    simp only [hprF, Bool.false_eq_true, ↓reduceIte] at hb hmap
    rw [hmap] at hb; dsimp only at hb
    simp only [Bool.and_eq_true] at hb
    refine ⟨hprF, fun bi hbi => ?_, fun s hs => ?_⟩
    · simp only [hprF, Bool.false_eq_true, ↓reduceIte] at hbi ⊢
      have hbiOk := (List.all_eq_true.mp hb.1) bi (List.mem_range.mpr hbi)
      simpa [Array.getD, hbi] using hbiOk
    · simp only [hprF, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have hmem := Array.all_eq_true.mp hb.2
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hs
      have hidxA : idx < (Array.filter (fun s => s.xb == 2) (Online.buildSigmas (Online.sliceAutoParams bun sl))).size := by
        rw [← Array.length_toList]; exact hidx
      have hok := hmem idx hidxA
      set s_i := (Array.filter (fun s => s.xb == 2) (Online.buildSigmas (Online.sliceAutoParams bun sl))).toList[idx]'hidx
      generalize hsk : (if (sl.a == 1) = true then s_i.sv else s_i.svStd) = sk at hok ⊢
      have hget : (Array.filter (fun s => s.xb == 2) (Online.buildSigmas (Online.sliceAutoParams bun sl)))[idx]'hidxA = s_i := rfl
      rw [hget, hsk] at hok
      cases hg : skMap.getOpt sk with
      | none => rw [hg] at hok; cases hok
      | some v =>
        rw [hg] at hok; dsimp only at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hnn, hlt⟩, heq⟩ := hok
        exact ⟨v.toNat, hlt, by simp only [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hnn], beq_iff_eq.mp heq⟩

/-- Filter a list of `(key, val)` indices maintaining exact `assocLookup` correspondence
for `faceIdxMap` and `padIdxMap` (derived from `Online.buildSortedMap fKeys fShifted = some hMap`). -/
theorem partition_fMap_parity
    {fKeys : Array Online.FKey} {fShifted : Array Int} {hMap : Online.FastMap Online.FKey}
    (hhMap : Online.buildSortedMap fKeys fShifted = some hMap) :
    let faceKeys := (fKeys.map toKBFKey).filter fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD
    let padKeys := (fKeys.map toKBFKey).filter fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD
    let faceIdxs := (List.range fKeys.size).filter fun i => (fKeys.getD i default).tag != Online.tPAD
    let padIdxs := (List.range fKeys.size).filter fun i => (fKeys.getD i default).tag == Online.tPAD
    fKeys.size = fShifted.size ∧
    faceKeys.size = faceIdxs.length ∧
    padKeys.size = padIdxs.length ∧
    (∀ k < faceKeys.size, faceKeys.getD k default = toKBFKey (fKeys.getD (faceIdxs.getD k 0) default)) ∧
    (∀ k < padKeys.size, padKeys.getD k default = toKBFKey (fKeys.getD (padIdxs.getD k 0) default)) ∧
    ∃ faceIdxMap padIdxMap,
      buildIndexMap faceKeys = some faceIdxMap ∧
      buildIndexMap padKeys = some padIdxMap ∧
      (∀ (fk : Online.FKey) (v : Int), fk.tag ≠ Online.tPAD → hMap.getOpt fk = some v →
        ∃ idx < faceIdxs.length,
          faceIdxMap.getOpt (toKBFKey fk) = some (Int.ofNat idx) ∧
          fShifted.getD (faceIdxs.getD idx 0) 0 = v) ∧
      (∀ (fk : Online.FKey) (v : Int), fk.tag = Online.tPAD → hMap.getOpt fk = some v →
        ∃ idx < padIdxs.length,
          padIdxMap.getOpt (toKBFKey fk) = some (Int.ofNat idx) ∧
          fShifted.getD (padIdxs.getD idx 0) 0 = v) := by
  obtain ⟨hsz, hcap, hspec⟩ := nk_buildSortedMap_spec hhMap
  have hfilt : ∀ (pred : Online.FKey → Bool) (predK : FKey → Bool)
      (_hp : ∀ fk, predK (toKBFKey fk) = pred fk),
      let ks := (fKeys.map toKBFKey).filter predK
      let is := (List.range fKeys.size).filter fun i => pred (fKeys.getD i default)
      ks.size = is.length ∧
      (∀ k < ks.size, ks.getD k default = toKBFKey (fKeys.getD (is.getD k 0) default)) ∧
      (ks.size < 2 ^ 65) ∧
      (∀ (fk : Online.FKey) (v : Int), pred fk = true → hMap.getOpt fk = some v →
        ∃ idx < is.length,
          assocLookup ks ((List.range ks.size).toArray.map Int.ofNat) (toKBFKey fk) = some (Int.ofNat idx) ∧
          fShifted.getD (is.getD idx 0) 0 = v) := by
    intro pred predK hp
    have hL : ((fKeys.map toKBFKey).filter predK).toList =
        ((List.range fKeys.size).filter fun i => pred (fKeys.getD i default)).map
          (fun i => toKBFKey (fKeys.getD i default)) := by
      rw [Array.toList_filter, Array.toList_map]
      have aux : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < fKeys.size),
          (l.map fun i => toKBFKey (fKeys.getD i default)).filter predK =
          (l.filter fun i => pred (fKeys.getD i default)).map fun i => toKBFKey (fKeys.getD i default) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons i rest ih =>
          intro hl
          rw [List.map_cons, List.filter_cons, List.filter_cons, hp]
          by_cases h1 : pred (fKeys.getD i default) = true
          · simp only [h1, ↓reduceIte, List.map_cons]
            exact congrArg _ (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))
          · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
            exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      have hrangeMap : fKeys.toList.map toKBFKey = (List.range fKeys.size).map (fun i => toKBFKey (fKeys.getD i default)) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp [Array.getD, show i < fKeys.size by simpa using h1]
      rw [hrangeMap]
      exact aux (List.range fKeys.size) (fun i hi => List.mem_range.mp hi)
    have hksSz : ((fKeys.map toKBFKey).filter predK).size =
        ((List.range fKeys.size).filter fun i => pred (fKeys.getD i default)).length := by
      rw [← Array.length_toList, hL, List.length_map]
    have hksGet : ∀ k < ((fKeys.map toKBFKey).filter predK).size,
        ((fKeys.map toKBFKey).filter predK).getD k default =
          toKBFKey (fKeys.getD (((List.range fKeys.size).filter fun i => pred (fKeys.getD i default)).getD k 0) default) := by
      intro k hk
      have hkL : k < ((List.range fKeys.size).filter fun i => pred (fKeys.getD i default)).length := by
        rw [← hksSz]; exact hk
      have hkf : k < ((fKeys.map toKBFKey).filter predK).toList.length := by
        rw [Array.length_toList]; exact hk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some,
        show (((fKeys.map toKBFKey).filter predK)[k]'hk) = (((fKeys.map toKBFKey).filter predK).toList[k]'hkf) from by rw [Array.getElem_toList],
        List.getElem_of_eq hL hkf, List.getElem_map]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some]
    have hksCap : ((fKeys.map toKBFKey).filter predK).size < 2 ^ 65 := by
      calc ((fKeys.map toKBFKey).filter predK).size ≤ (fKeys.map toKBFKey).size := Array.size_filter_le
        _ = fKeys.size := Array.size_map ..
        _ < 2 ^ 65 := hcap
    refine ⟨hksSz, hksGet, hksCap, fun fk v hpf hg => ?_⟩
    rw [hspec fk] at hg
    have hlast : ∀ n ≤ fKeys.size, ∀ w,
        assocLookupPrefix fKeys fShifted n fk = some w →
        ∃ i < n, fKeys.getD i default = fk ∧ fShifted.getD i 0 = w ∧
          ∀ j, i < j → j < n → fKeys.getD j default ≠ fk := by
      intro n; induction n with
      | zero => intro _ _ h; cases h
      | succ r ih =>
        intro hr w h
        rw [assocLookupPrefix_succ] at h
        by_cases heq : (fKeys.getD r default == fk) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at h
          exact ⟨r, by omega, eq_of_beq heq, h, fun _ h1 h2 => by omega⟩
        · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨i, hi, hfk, hfv, hmax⟩ := ih (by omega) w h
          refine ⟨i, by omega, hfk, hfv, fun j hj1 hj2 => ?_⟩
          by_cases hjr : j = r
          · subst hjr; intro hEq; exact heq (by simp [hEq])
          · exact hmax j hj1 (by omega)
    obtain ⟨i, hiLt, hfi, hfv, hmax⟩ := hlast fKeys.size (Nat.le_refl _) v hg
    set is := (List.range fKeys.size).filter fun j => pred (fKeys.getD j default)
    have hmemI : i ∈ is := List.mem_filter.mpr ⟨List.mem_range.mpr hiLt, by rwa [hfi]⟩
    have hsorted : is.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmemI
    have hgetD : is.getD idx 0 = i := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, hget]
    refine ⟨idx, by omega, ?_, by rw [hgetD]; exact hfv⟩
    set ks := (fKeys.map toKBFKey).filter predK
    set vals := (List.range ks.size).toArray.map Int.ofNat
    have hmatch : ∀ m ≤ ks.size, idx < m →
        assocLookupPrefix ks vals m (toKBFKey fk) = some (Int.ofNat idx) := by
      intro m; induction m with
      | zero => intro _ h; cases h
      | succ r ih =>
        intro hm hlt
        rw [assocLookupPrefix_succ]
        by_cases hri : r = idx
        · rw [hri]
          have hgk : ks.getD idx default = toKBFKey fk := by
            rw [hksGet idx (by omega), hgetD, hfi]
          have hgv : vals.getD idx 0 = Int.ofNat idx := by
            simp [vals, Array.getD, show idx < ks.size by omega]
          simp [hgk, hgv]
        · have hgt : idx < r := by omega
          have hltIs := (List.pairwise_iff_getElem.mp hsorted) idx r hidx (by omega) hgt
          have hgr : is.getD r 0 = is[r]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < is.length)]
          have hneR : fKeys.getD (is[r]'(by omega)) default ≠ fk :=
            hmax _ (by rw [← hget]; exact hltIs) (List.mem_range.mp (List.mem_filter.mp (List.getElem_mem (by omega : r < is.length))).1)
          have hgkNe : (ks.getD r default == toKBFKey fk) = false := by
            rw [hksGet r (by omega), hgr]
            exact beq_false_of_ne (fun h => hneR (toKBFKey_inj h))
          simp only [hgkNe, Bool.false_eq_true, ↓reduceIte]
          exact ih (by omega) hgt
    exact hmatch ks.size (Nat.le_refl _) (by omega)
  have hF := hfilt (fun fk => fk.tag != Online.tPAD) (fun fk => fk.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) (fun _ => rfl)
  have hP := hfilt (fun fk => fk.tag == Online.tPAD) (fun fk => fk.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) (fun _ => rfl)
  refine ⟨hsz, hF.1, hP.1, hF.2.1, hP.2.1, ?_⟩
  cases hmF : buildIndexMap ((fKeys.map toKBFKey).filter fun f => f.tag != DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) with
  | none =>
    unfold buildIndexMap at hmF
    rw [ite_eq_left hF.2.2.1] at hmF
    simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap, Array.size_map, List.size_toArray,
      List.length_range, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hmF
    cases hmF
  | some faceIdxMap =>
    cases hmP : buildIndexMap ((fKeys.map toKBFKey).filter fun f => f.tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) with
    | none =>
      unfold buildIndexMap at hmP
      rw [ite_eq_left hP.2.2.1] at hmP
      simp only [DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.buildSortedMap, Array.size_map, List.size_toArray,
        List.length_range, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hmP
      cases hmP
    | some padIdxMap =>
      refine ⟨faceIdxMap, padIdxMap, rfl, rfl, ?_, ?_⟩
      · intro fk v hne hg
        obtain ⟨idx, hidx, hlook, hval⟩ := hF.2.2.2 fk v (by simp [hne]) hg
        unfold buildIndexMap at hmF; simp only [hF.2.2.1, ↓reduceIte] at hmF
        exact ⟨idx, hidx, by rw [kb_buildSortedMap_getOpt_eq hF.2.2.1 hmF]; exact hlook, hval⟩
      · intro fk v heq hg
        obtain ⟨idx, hidx, hlook, hval⟩ := hP.2.2.2 fk v (by simp [heq]) hg
        unfold buildIndexMap at hmP; simp only [hP.2.2.1, ↓reduceIte] at hmP
        exact ⟨idx, hidx, by rw [kb_buildSortedMap_getOpt_eq hP.2.2.1 hmP]; exact hlook, hval⟩

theorem buildIndexMap_of_nk {α β : Type}
    [BEq α] [LawfulBEq α] [Hashable α] [Inhabited α]
    [BEq β] [LawfulBEq β] [Hashable β] [Inhabited β]
    {f : α → β} (hf : Function.Injective f)
    {keys : Array α} {mNK : Online.FastMap α}
    (hNK : Online.buildSortedMap keys ((List.range keys.size).toArray.map Int.ofNat) = some mNK) :
    ∃ mKB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap β,
      buildIndexMap (keys.map f) = some mKB ∧
      ∀ k : α, mKB.getOpt (f k) = mNK.getOpt k := by
  obtain ⟨mKB, hKB, _, hcap, heq⟩ := buildSortedMap_transport hf hNK
  refine ⟨mKB, ?_, heq⟩
  unfold buildIndexMap
  simp only [Array.size_map, hcap, ↓reduceIte]
  exact hKB

theorem buildIndexMap_of_qb {keptQBs : Array (Online.DPState × Online.VKey × Nat)}
    (hcap : keptQBs.size < 2 ^ 65) :
    let nkQB : Online.FastMap (Online.DPState × Online.VKey × Nat) :=
      (List.range keptQBs.size).foldl (init := Online.FastMap.empty keptQBs.size) fun m i =>
        m.insertRaw keptQBs[i]! (Int.ofNat i)
    Online.buildSortedMap keptQBs ((List.range keptQBs.size).toArray.map Int.ofNat) = some nkQB ∧
    ∃ kbQB : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FastMap (DPState × VKey × Nat),
      buildIndexMap (keptQBs.map toKBQBKey) = some kbQB ∧
      ∀ q, kbQB.getOpt (toKBQBKey q) = nkQB.getOpt q := by
  intro nkQB
  have hNK : Online.buildSortedMap keptQBs ((List.range keptQBs.size).toArray.map Int.ofNat) = some nkQB := by
    unfold Online.buildSortedMap
    have hbad : (keptQBs.size != ((List.range keptQBs.size).toArray.map Int.ofNat).size ||
        !decide (keptQBs.size < 2 ^ 65)) = false := by
      simp only [Array.size_map, List.size_toArray, List.length_range, bne_self_eq_false,
        decide_eq_true hcap, Bool.not_true, Bool.or_false]
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    have hstep : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < keptQBs.size) (m : Online.FastMap (Online.DPState × Online.VKey × Nat)),
        l.foldl (fun acc i => acc.insertRaw keptQBs[i]! (((List.range keptQBs.size).toArray.map Int.ofNat).getD i 0)) m =
        l.foldl (fun acc i => acc.insertRaw keptQBs[i]! (Int.ofNat i)) m := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons i rest ih =>
        intro hl m
        have hi : i < keptQBs.size := hl i (List.mem_cons_self ..)
        simp only [List.foldl_cons, show ((List.range keptQBs.size).toArray.map Int.ofNat).getD i 0 = Int.ofNat i by simp [Array.getD, hi]]
        exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _
    have hres := hstep (List.range keptQBs.size) (fun _ h => List.mem_range.mp h) (Online.FastMap.empty keptQBs.size)
    simpa only [array_getD_eq_getBang] using hres
  exact ⟨hNK, buildIndexMap_of_nk toKBQBKey_inj hNK⟩

theorem canonFKey_tag (tg : Nat) (c0 c1 c2 : Online.FCorner) :
    (Online.canonFKey tg c0 c1 c2).tag = tg := by
  unfold Online.canonFKey; split_ifs <;> rfl

theorem mkSDDFace_ne_pad (p : Online.AutoParams) (sig : Online.DPState)
    (tL tR : Online.VKey) (tagL tagR : Nat) :
    (Online.mkSDDFace p sig tL tR tagL tagR).tag ≠ Online.tPAD := by
  unfold Online.mkSDDFace; split_ifs <;> (rw [canonFKey_tag]; decide)

private theorem kb_canonFKey_tag (tg : Nat) (c0 c1 c2 : DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.FCorner) :
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey tg c0 c1 c2).tag = tg := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.canonFKey; split_ifs <;> rfl

theorem mkDDDFace_ne_pad (a : Nat) (t0 t1 t2 : Online.VKey) :
    (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace a (toKBVKey t0) (toKBVKey t1) (toKBVKey t2)).tag ≠ DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mkDDDFace; split_ifs <;> (rw [kb_canonFKey_tag]; decide)

private theorem sooFanStd_ne_pad (sv : Online.VKey) (sig : Online.DPState) (gbP gbN : Nat)
    (ekL ekR : Online.EKey) (inFn : Online.VKey → Online.EKey) :
    ∀ fk ∈ (Online.sooFanStd sv sig gbP gbN ekL ekR inFn).1.toList, fk.tag ≠ Online.tPAD := by
  intro fk hfk
  unfold Online.sooFanStd at hfk
  by_cases hg : (sig.g == 0) = true
  · simp [hg] at hfk
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, Array.mem_toList_iff, Array.mem_iff_getElem] at hfk
    obtain ⟨i, _, rfl⟩ := hfk
    simp only [Array.getElem_ofFn, canonFKey_tag]; decide

theorem buildEar2Shape_ne_pad (p : Online.AutoParams) (s1 s2 : Online.DPState) (kindTag gT gM : Nat) :
    ∀ fk ∈ (Online.buildEar2Shape p s1 s2 kindTag gT gM).fsBase.toList, fk.tag ≠ Online.tPAD := by
  intro fk hfk
  unfold Online.buildEar2Shape at hfk
  dsimp only at hfk
  by_cases hk : (kindTag == Online.t2L) = true <;> (
    simp only [hk, Bool.false_eq_true, ↓reduceIte, Array.mem_toList_iff, Array.mem_append] at hfk
    rcases hfk with (h1 | h2) | h3
    · simp only [Array.mem_iff_getElem] at h1
      obtain ⟨i, hi, rfl⟩ := h1
      have : i < 5 := by simpa using hi
      interval_cases i <;> (simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]; rw [canonFKey_tag]; decide)
    · exact sooFanStd_ne_pad _ _ _ _ _ _ _ fk (Array.mem_toList_iff.mpr h2)
    · exact sooFanStd_ne_pad _ _ _ _ _ _ _ fk (Array.mem_toList_iff.mpr h3))

theorem sumFArr_to_resolveFaceList
    {nkHMap : Online.FastMap Online.FKey} {env : SliceEnv}
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    {arr : Array Online.FKey} {tot : Int}
    (hsum : Online.sumFArr nkHMap arr = some tot) :
    ∃ fIdxs pIdxs,
      resolveFaceList env (arr.map toKBFKey).toList = some (fIdxs, pIdxs, tot) ∧
      ((∀ fk ∈ arr.toList, fk.tag ≠ Online.tPAD) → pIdxs = []) := by
  have hgo : ∀ (r : Nat) (i : Nat) (acc : Int), arr.size - i = r →
      Online.sumFArr.go nkHMap arr i acc = some tot →
      ∃ fIdxs pIdxs,
        resolveFaceList env ((arr.toList.drop i).map toKBFKey) = some (fIdxs, pIdxs, tot - acc) ∧
        ((∀ fk ∈ arr.toList.drop i, fk.tag ≠ Online.tPAD) → pIdxs = []) := by
    intro r; induction r with
    | zero =>
      intro i acc hr h
      have hge : ¬ i < arr.size := by omega
      unfold Online.sumFArr.go at h
      simp only [hge, ↓reduceDIte, Option.some.injEq] at h
      have hdrop : arr.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
      refine ⟨[], [], ?_, fun _ => rfl⟩
      rw [hdrop]; unfold resolveFaceList; simp [h]
    | succ r' ih =>
      intro i acc hr h
      have hlt : i < arr.size := by omega
      unfold Online.sumFArr.go at h
      simp only [hlt, ↓reduceDIte] at h
      cases hg : nkHMap.getOpt (arr[i]'hlt) with
      | none => rw [hg] at h; cases h
      | some v =>
        rw [hg] at h
        obtain ⟨fR, pR, hrec, hnoP⟩ := ih (i + 1) (acc + v) (by omega) h
        have hdrop : arr.toList.drop i = (arr[i]'hlt) :: arr.toList.drop (i + 1) := by
          rw [← List.getElem_cons_drop (by simpa using hlt)]; rfl
        rw [hdrop, List.map_cons]
        by_cases hpd : (arr[i]'hlt).tag = Online.tPAD
        · obtain ⟨idx, hslot⟩ := hPad (arr[i]'hlt) v hpd hg
          refine ⟨fR, idx :: pR, ?_, fun hall => absurd hpd (hall _ (List.mem_cons_self ..))⟩
          unfold resolveFaceList
          simp only [hrec, Option.bind_eq_bind, Option.bind_some,
            show ((toKBFKey (arr[i]'hlt)).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = true by
              change ((arr[i]'hlt).tag == Online.tPAD) = true; simp [hpd],
            ↓reduceIte, hslot, Option.some.injEq, Prod.mk.injEq, true_and]
          omega
        · obtain ⟨idx, hslot⟩ := hFace (arr[i]'hlt) v hpd hg
          refine ⟨idx :: fR, pR, ?_, fun hall => hnoP (fun fk hfk => hall fk (List.mem_cons_of_mem _ hfk))⟩
          unfold resolveFaceList
          simp only [hrec, Option.bind_eq_bind, Option.bind_some,
            show ((toKBFKey (arr[i]'hlt)).tag == DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.tPAD) = false by
              change ((arr[i]'hlt).tag == Online.tPAD) = false; exact beq_false_of_ne hpd,
            Bool.false_eq_true, ↓reduceIte, hslot, Option.some.injEq, Prod.mk.injEq, true_and]
          omega
  obtain ⟨fI, pI, hres, hnp⟩ := hgo arr.size 0 0 (by omega) hsum
  refine ⟨fI, pI, ?_, hnp⟩
  simpa [Array.toList_map] using hres

theorem sumFArrOO_to_resolveFaceList
    {nkHMap : Online.FastMap Online.FKey} {env : SliceEnv}
    (hFace : ∀ fk v, fk.tag ≠ Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.faceSlotOpt (toKBFKey fk) = some (idx, v))
    (hPad : ∀ fk v, fk.tag = Online.tPAD → nkHMap.getOpt fk = some v →
      ∃ idx, env.padSlotOpt (toKBFKey fk) = some (idx, v))
    {ooCutSep off : Nat} {fs : Array Online.FKey} {bs : Array Online.BBase}
    {pat : Online.CutPat} {tot : Int}
    (hsum : Online.sumFArrOO nkHMap ooCutSep off fs bs pat = some tot) :
    let (fksTail, _) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat ooCutSep off (fs.map toKBFKey) (bs.map toKBBBase) (toKBCutPat pat)
    ∃ fIdxs pIdxs,
      resolveFaceList env fksTail = some (fIdxs, pIdxs, tot) ∧
      ((∀ fk ∈ fs.toList, fk.tag ≠ Online.tPAD) → pIdxs = []) := by
  have hdefB : toKBBBase default = default := rfl
  have hdefF : toKBFKey default = default := rfl
  unfold Online.sumFArrOO at hsum
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat
  by_cases hoo : (ooCutSep == 0) = true
  · simp only [hoo, ↓reduceIte] at hsum ⊢
    exact sumFArr_to_resolveFaceList hFace hPad hsum
  · have hoof := Bool.eq_false_iff.mpr hoo
    simp only [hoof, Bool.false_eq_true, ↓reduceIte] at hsum ⊢
    -- Build the exact renamed array `fsM`
    let renameAt (i : Nat) : Online.FKey :=
      if off ≤ i && i - off < bs.size then
        let idx := i - off
        let (ck, ci, cj) := pat.specs[idx]!
        let oldB := bs[idx]!
        let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
        if nek != oldB.ek then Online.renameOOInSOO fs[i]! oldB.ek nek else fs[i]!
      else fs[i]!
    let fsM : Array Online.FKey := Array.ofFn fun i : Fin fs.size => renameAt i.val
    have hfsMEq :
        ((List.range (bs.map toKBBBase).size).foldl (init := fs.map toKBFKey) fun arr idx =>
          let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
          let oldB := (bs.map toKBBBase).getD idx default
          let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
          if nek != oldB.ek then
            arr.set! (off + idx) (DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.renameOOInSOO (arr.getD (off + idx) default) oldB.ek nek)
          else arr) = fsM.map toKBFKey := by
      rw [Array.size_map, renameOO_arr_rel ooCutSep off fs bs pat]
      congr 1
      have hfold : ∀ (n : Nat) (hn : n ≤ bs.size),
          ((List.range n).foldl (init := fs) fun arr idx =>
            let (ck, ci, cj) := pat.specs[idx]!
            let oldB := bs[idx]!
            let nek := Online.newOOEk oldB.ek ck ooCutSep ci cj
            if nek != oldB.ek then
              arr.set! (off + idx) (Online.renameOOInSOO arr[off + idx]! oldB.ek nek)
            else arr) =
          Array.ofFn (fun i : Fin fs.size =>
            if i.val < off + n then renameAt i.val else fs[i.val]!) := by
        intro n; induction n with
        | zero =>
          intro _
          simp only [List.range_zero, List.foldl_nil]
          apply Array.ext; · simp
          intro i hi _; simp only [Array.getElem_ofFn, renameAt, Nat.add_zero]
          by_cases h1 : i < off
          · have h1' : ¬ off ≤ i := by omega
            simp only [h1, ↓reduceIte, h1', decide_false, Bool.false_and, Bool.false_eq_true,
              Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
          · simp only [h1, ↓reduceIte, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem hi, Option.getD_some]
        | succ m ih =>
          intro hm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          apply Array.ext
          · by_cases hne : Online.newOOEk bs[m]!.ek pat.specs[m]!.1 ooCutSep pat.specs[m]!.2.1 pat.specs[m]!.2.2 = bs[m]!.ek <;>
              simp [hne, Array.size_setIfInBounds, Array.size_ofFn]
          · intro i hi1 hi2
            have hi : i < fs.size := by simpa only [Array.size_ofFn] using hi2
            have hi1' : i < (Array.ofFn fun i : Fin fs.size => if i.val < off + m then renameAt i.val else fs[i.val]!).size := by
              simpa only [Array.size_ofFn] using hi
            simp only [Array.getElem_ofFn, Array.set!_eq_setIfInBounds]
            by_cases hmi : off + m = i
            · subst hmi
              by_cases hne : (Online.newOOEk bs[m]!.ek pat.specs[m]!.1 ooCutSep pat.specs[m]!.2.1 pat.specs[m]!.2.2 != bs[m]!.ek) = true
              · simp only [hne, ↓reduceIte]
                rw [Array.getElem_setIfInBounds_self (by simpa only [Array.size_setIfInBounds] using hi1')]
                simp only [show off + m < off + (m + 1) by omega, ↓reduceIte, renameAt,
                  show off ≤ off + m by omega, show off + m - off = m by omega,
                  show m < bs.size by omega, decide_true, Bool.and_self,
                  Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?
                  ]
                rw [Array.getElem?_eq_getElem (by simpa only [Array.size_ofFn] using hi1'), Option.getD_some, Array.getElem_ofFn]
                simp only [show ¬ off + m < off + m by omega, ↓reduceIte]
                simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] at hne
                rw [ite_eq_left hne]
              · simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte,
                  show off + m < off + (m + 1) by omega, renameAt,
                  show off ≤ off + m by omega, show off + m - off = m by omega,
                  show m < bs.size by omega, decide_true, Bool.and_self,
                  Array.getElem_ofFn, show ¬ off + m < off + m by omega]
            · by_cases hne : (Online.newOOEk bs[m]!.ek pat.specs[m]!.1 ooCutSep pat.specs[m]!.2.1 pat.specs[m]!.2.2 != bs[m]!.ek) = true
              · simp only [hne, ↓reduceIte]
                rw [Array.getElem_setIfInBounds_ne (by simpa only [Array.size_setIfInBounds] using hi1') hmi, Array.getElem_ofFn]
                by_cases h1 : i < off + m
                · simp [h1, show i < off + (m + 1) by omega]
                · simp [h1, show ¬ i < off + (m + 1) by omega]
              · simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
                by_cases h1 : i < off + m
                · simp [h1, show i < off + (m + 1) by omega]
                · simp [h1, show ¬ i < off + (m + 1) by omega]
      have hf := hfold bs.size (Nat.le_refl _)
      rw [hf]
      apply Array.ext; · simp [fsM]
      intro i hi _; simp only [Array.getElem_ofFn, fsM]
      by_cases h1 : i < off + bs.size
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte, renameAt, show ¬ (off ≤ i && i - off < bs.size) = true by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega,
          Bool.false_eq_true, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simpa only [Array.size_ofFn] using hi), Option.getD_some]
    rw [hfsMEq]
    have hsumM : Online.sumFArr nkHMap fsM = some tot := by
      have hgo : ∀ (r : Nat) (i : Nat) (acc : Int), fs.size - i = r →
          Online.sumFArrOO.go nkHMap ooCutSep off fs bs pat i acc =
          Online.sumFArr.go nkHMap fsM i acc := by
        intro r; induction r with
        | zero =>
          intro i acc hr
          have hlt : ¬ i < fs.size := by omega
          have hltM : ¬ i < fsM.size := by simpa [fsM] using hlt
          unfold Online.sumFArrOO.go Online.sumFArr.go
          simp only [hlt, hltM, ↓reduceDIte]
        | succ r' ih =>
          intro i acc hr
          have hlt : i < fs.size := by omega
          have hltM : i < fsM.size := by simpa [fsM] using hlt
          unfold Online.sumFArrOO.go Online.sumFArr.go
          simp only [hlt, hltM, ↓reduceDIte]
          have hgi : fsM[i]'hltM = renameAt i := by simp [fsM]
          have hfi : fs[i]! = fs[i]'hlt := by simp [hlt]
          rw [hgi]
          have hren : (if (off ≤ i && i - off < bs.size) = true then
              let (ck, ci, cj) := pat.specs[i - off]!
              let nek := Online.newOOEk bs[i - off]!.ek ck ooCutSep ci cj
              if nek != bs[i - off]!.ek then Online.renameOOInSOO (fs[i]'hlt) bs[i - off]!.ek nek else fs[i]'hlt
            else fs[i]'hlt) = renameAt i := by
            dsimp only [renameAt]; rw [hfi]
          rw [hren]
          cases nkHMap.getOpt (renameAt i) with
          | none => rfl
          | some v => exact ih (i + 1) (acc + v) (by omega)
      exact (hgo fs.size 0 0 (by omega)).symm.trans hsum
    obtain ⟨fI, pI, hres, hnp⟩ := sumFArr_to_resolveFaceList hFace hPad hsumM
    refine ⟨fI, pI, hres, fun hall => hnp (fun fk hfk => ?_)⟩
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hfk
    obtain ⟨i, hi, rfl⟩ := hfk
    have hiF : i < fs.size := by simpa [fsM] using hi
    have htag : (fsM[i]'hi).tag ≠ Online.tPAD := by
      simp only [fsM, Array.getElem_ofFn, renameAt, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hiF, Option.getD_some]
      split_ifs
      · unfold Online.renameOOInSOO; rw [canonFKey_tag]; decide
      · exact hall _ (Array.mem_toList_iff.mpr (Array.getElem_mem hiF))
      · exact hall _ (Array.mem_toList_iff.mpr (Array.getElem_mem hiF))
    exact htag

theorem sumBPat_to_resolveBndList
    {nkCMap : Online.FastMap Online.BSpec} {env : SliceEnv}
    (hBnd : ∀ sp v, nkCMap.getOpt sp = some v →
      ∃ idx, env.bndSlotOpt (toKBBSpec sp) = some (idx, v))
    {ooCutSep off : Nat} {fs : Array FKey} {bs : Array Online.BBase}
    {pat : Online.CutPat} {tot : Int}
    (hsum : Online.sumBPat nkCMap ooCutSep bs pat = some tot) :
    let (_, bSpecs) := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat ooCutSep off fs (bs.map toKBBBase) (toKBCutPat pat)
    ∃ bIdxs, resolveBndList env bSpecs = some (bIdxs, tot) := by
  have hdefB : toKBBBase default = default := rfl
  have hgo : ∀ (r : Nat) (i : Nat) (acc : Int), bs.size - i = r →
      Online.sumBPat.go nkCMap ooCutSep bs pat i acc = some tot →
      ∃ bIdxs, resolveBndList env
        ((List.range' i (bs.size - i)).map fun idx =>
          let (ck, ci, cj) := (toKBCutPat pat).specs.getD idx (0, 0, 0)
          let oldB := (bs.map toKBBBase).getD idx default
          let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck ooCutSep ci cj
          (⟨{ oldB with ek := nek }, ck, ci, cj⟩ : BSpec)) = some (bIdxs, tot - acc) := by
    intro r; induction r with
    | zero =>
      intro i acc hr h
      have hge : ¬ i < bs.size := by omega
      unfold Online.sumBPat.go at h
      simp only [hge, ↓reduceDIte, Option.some.injEq] at h
      rw [hr]; exact ⟨[], by unfold resolveBndList; simp [h]⟩
    | succ r' ih =>
      intro i acc hr h
      have hlt : i < bs.size := by omega
      unfold Online.sumBPat.go at h
      simp only [hlt, ↓reduceDIte] at h
      set ck := pat.specs[i]!.1; set ci := pat.specs[i]!.2.1; set cj := pat.specs[i]!.2.2
      set spNK : Online.BSpec := ⟨{ bs[i]'hlt with ek := Online.newOOEk (bs[i]'hlt).ek ck ooCutSep ci cj }, ck, ci, cj⟩
      cases hg : nkCMap.getOpt spNK with
      | none => rw [hg] at h; cases h
      | some v =>
        rw [hg] at h
        obtain ⟨bR, hrec⟩ := ih (i + 1) (acc + v) (by omega) h
        obtain ⟨idx, hslot⟩ := hBnd spNK v hg
        have hsplit : bs.size - i = (bs.size - (i + 1)) + 1 := by omega
        rw [hsplit]; simp only [List.range'_succ, List.map_cons]
        have hhead : (let (ck', ci', cj') := (toKBCutPat pat).specs.getD i (0, 0, 0)
            let oldB := (bs.map toKBBBase).getD i default
            let nek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk oldB.ek ck' ooCutSep ci' cj'
            (⟨{ oldB with ek := nek }, ck', ci', cj'⟩ : BSpec)) = toKBBSpec spNK := by
          dsimp only [toKBCutPat, spNK, toKBBBase]
          rw [array_getD_map_def toKBBBase hdefB]
          change (⟨{ toKBBBase (bs.getD i default) with ek := DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.newOOEk (toKBEKey (bs.getD i default).ek) _ _ _ _ }, _, _, _⟩ : BSpec) = _
          rw [newOOEk_eq]
          simp only [
            ck, ci, cj, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
            toKBBSpec, toKBBBase]
          by_cases hs : i < pat.specs.size
          · simp [hs, hlt]
          · simp [hs, hlt]
            exact ⟨rfl, rfl, rfl, rfl⟩
        dsimp only at hhead ⊢
        rw [hhead]
        refine ⟨idx :: bR, ?_⟩
        unfold resolveBndList
        simp only [hrec, Option.bind_eq_bind, Option.bind_some, hslot, Option.some.injEq, Prod.mk.injEq, true_and]
        omega
  obtain ⟨bI, hres⟩ := hgo bs.size 0 0 (by omega) hsum
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.applyFanCutPat
  refine ⟨bI, ?_⟩
  simpa [Array.size_map, List.range'_eq_map_range] using hres

theorem mAlphaIndex_eq (p : Online.AutoParams) (tau : Online.VKey) (xb0 : Nat) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaIndex (toKBAutoParams p) (toKBVKey tau) xb0 =
      Online.mAlphaIndex p tau xb0 := rfl

theorem mAlphaAdmissible_eq (degCap ai : Nat) (r : Online.ICRow) :
    DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible degCap ai (toKBICRow r) =
      Online.mAlphaAdmissible degCap ai r := by
  unfold DiskCovering.N30.Lower.Residual.Bridges.FlowDualityOnline.mAlphaAdmissible Online.mAlphaAdmissible toKBICRow
  simp only [Array.size_map, array_getD_map_def toKBVKey rfl]
  rfl

theorem evalN23Term_eq (mu2Lo mu2Hi mu3Lo mu3Hi : Int) (t b : Nat) :
    DiskCovering.N30.Lower.Energy.FlowDuality.evalN23Term mu2Lo mu2Hi mu3Lo mu3Hi t b =
      DiskCovering.N30.Lower.NativeKernel.VoronoiK4.evalN23Term mu2Lo mu2Hi mu3Lo mu3Hi t b := rfl

private theorem array_ofFn_getD {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < n) :
    (Array.ofFn f).getD i default = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

private theorem list_range_to_array_all (n : Nat) (f : Nat → Bool) :
    allIdx n f = true ↔ ∀ i < n, f i = true :=
  allIdx_iff n f

theorem forIn_range0_state_push_eq {α : Type} {n : Nat}
    {f : Nat → α → Except String (ForInStep α)} {s0 s1 : α}
    (h : forIn (m := Except String) [0:n] s0 f = .ok s1) :
    ∀ (I : Nat → α → Prop), I 0 s0 →
      (∀ i < n, ∀ s, I i s →
        match f i s with
        | .ok (.yield s') => I (i + 1) s'
        | .ok (.done _) => False
        | .error _ => True) →
      I n s1 := by
  intro I h0 hst
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hr : List.range' ([0:n] : Std.Legacy.Range).start ([0:n] : Std.Legacy.Range).size
      ([0:n] : Std.Legacy.Range).step = List.range n := by
    simp [Std.Legacy.Range.size, List.range'_eq_map_range]
  rw [hr] at h
  have hgo : ∀ (k : Nat) (hk : k ≤ n) (s : α), I k s →
      forIn (m := Except String) (List.range' k (n - k)) s f = .ok s1 → I n s1 := by
    intro k; induction hrem : n - k generalizing k with
    | zero =>
      intro hk s hs hok
      have hkn : k = n := by omega
      subst hkn
      simp only [List.range'_zero, List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hok
      subst hok; exact hs
    | succ r ih =>
      intro hk s hs hok
      have hlt : k < n := by omega
      rw [List.range'_succ, List.forIn_cons] at hok
      change (Except.bind (f k s) _) = .ok s1 at hok
      rw [Except.bind.eq_def] at hok
      have hstep := hst k hlt s hs
      cases hfk : f k s with
      | error _ => rw [hfk] at hok; cases hok
      | ok st =>
        rw [hfk] at hstep hok
        cases st with
        | done _ => cases hstep
        | yield s' => exact ih (k + 1) (by omega) (by omega) s' hstep hok
  have h0' : forIn (m := Except String) (List.range' 0 (n - 0)) s0 f = .ok s1 := by
    simpa [List.range'_eq_map_range] using h
  exact hgo 0 (Nat.zero_le n) s0 h0 h0'

theorem forIn_list_except_step_inv {α σ : Type} {l : List α} {s0 s1 : σ}
    {f : α → σ → Except String (ForInStep σ)}
    (P : List α → σ → Prop) (h0 : P [] s0)
    (hstep : ∀ pre x post s, pre ++ x :: post = l → P pre s →
      match f x s with
      | .ok (.yield s') => P (pre ++ [x]) s'
      | .ok (.done _) => False
      | .error _ => True)
    (hok : forIn (m := Except String) l s0 f = .ok s1) :
    P l s1 := by
  have aux : ∀ (pre rest : List α) (s : σ), pre ++ rest = l → P pre s →
      forIn (m := Except String) rest s f = .ok s1 → P l s1 := by
    intro pre rest; induction rest generalizing pre with
    | nil =>
      intro s heq hp hok'
      simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hok'
      subst hok'; simp only [List.append_nil] at heq; rwa [← heq]
    | cons x xs ih =>
      intro s heq hp hok'
      simp only [List.forIn_cons, Bind.bind, Except.bind] at hok'
      have hs := hstep pre x xs s heq hp
      cases hfx : f x s with
      | error _ => rw [hfx] at hok'; cases hok'
      | ok st =>
        rw [hfx] at hs hok'
        cases st with
        | done _ => cases hs
        | yield s' => exact ih (pre ++ [x]) s' (by simp [heq]) hs hok'
  exact aux [] l s0 rfl h0 hok

theorem array_of_forIn_push_edges
    {nBlk nT : Nat} {cA : Nat} {svKeys : Array Online.VKey}
    {psiSigs : Array Online.DPState} {tauBnd : Array Online.VKey}
    {skMap : Online.FastMap Online.VKey}
    {getTau : Online.VKey → Option Nat} {getFace : Online.FKey → Option Int}
    {p : Online.AutoParams} {cCs : Int} {cY : Array Int}
    {fe0 me0 le0 fe1 me1 le1 : Array (Array (Nat × Nat × Int))}
    (hfe0 : fe0 = Array.replicate nBlk #[]) (hme0 : me0 = Array.replicate nBlk #[]) (hle0 : le0 = Array.replicate nBlk #[])
    (_hsz : svKeys.size = nBlk) (_hnT : tauBnd.size = nT)
    (hskInv : ∀ bi < nBlk, skMap.getOpt (svKeys.getD bi default) = some (Int.ofNat bi))
    (hskBij : ∀ s ∈ psiSigs.toList,
      let sk := if cA == 1 then s.sv else s.svStd
      ∃ bi < nBlk, skMap.getOpt sk = some (Int.ofNat bi) ∧ svKeys.getD bi default = sk)
    (hfor : forIn (m := Except String) psiSigs (fe0, me0, le0) (fun s (feA, meA, leA) => do
      let sk := if cA == 1 then s.sv else s.svStd
      let bi := (skMap.getOpt sk).getD 0 |>.toNat
      let (feA', meA', leA') ← forIn (m := Except String) #[(0, Online.tSD_L, Online.tSD_M), (1, Online.tSD_M, Online.tSD_M), (2, Online.tSD_M, Online.tSD_R)] (feA, meA, leA) fun (stg, tagL, tagR) (f0, m0, l0) => do
        let (f1, m1, l1) ← forIn (m := Except String) [0:nT] (f0, m0, l0) fun u (fu, mu, lu) => do
          let tL := tauBnd[u]!
          let some tiL := getTau tL | throw "psi_tiL"
          let (fv, mv, lv) ← forIn (m := Except String) [0:nT] (fu, mu, lu) fun v (fv, mv, lv) => do
            let tR := tauBnd[v]!
            let some tiR := getTau tR | throw "psi_tiR"
            let f := Online.mkSDDFace p s tL tR tagL tagR
            let some hv := getFace f | throw "psi_f"
            let w := hv - cCs - cY.getD tiL 0 - cY.getD tiR 0
            if stg == 0 then pure (ForInStep.yield (fv.set! bi (fv[bi]!.push (u, v, w)), mv, lv))
            else if stg == 1 then pure (ForInStep.yield (fv, mv.set! bi (mv[bi]!.push (u, v, w)), lv))
            else pure (ForInStep.yield (fv, mv, lv.set! bi (lv[bi]!.push (u, v, w))))
          pure (ForInStep.yield (fv, mv, lv))
        pure (ForInStep.yield (f1, m1, l1))
      pure (ForInStep.yield (feA', meA', leA'))) = .ok (fe1, me1, le1)) :
    fe1.size = nBlk ∧ me1.size = nBlk ∧ le1.size = nBlk ∧
    ∀ bi < nBlk,
      let sk := svKeys.getD bi default
      let matching := psiSigs.filter fun s => (if cA == 1 then s.sv else s.svStd) == sk
      (∀ (_acc : Array (Nat × Nat × Int)),
        let step (tagL tagR : Nat) (arr : Array (Nat × Nat × Int)) : Option (Array (Nat × Nat × Int)) :=
          matching.foldlM (init := arr) fun a0 s =>
            (List.range nT).foldlM (init := a0) fun a1 u => do
              let tL := tauBnd.getD u default; let tiL ← getTau tL
              (List.range nT).foldlM (init := a1) fun a2 v => do
                let tR := tauBnd.getD v default; let tiR ← getTau tR
                let hv ← getFace (Online.mkSDDFace p s tL tR tagL tagR)
                some (a2.push (u, v, hv - cCs - cY.getD tiL 0 - cY.getD tiR 0))
        step Online.tSD_L Online.tSD_M #[] = some (fe1.getD bi #[]) ∧
        step Online.tSD_M Online.tSD_M #[] = some (me1.getD bi #[]) ∧
        step Online.tSD_M Online.tSD_R #[] = some (le1.getD bi #[])) := by
  let runStage (tagL tagR : Nat) (s : Online.DPState) (acc : Array (Nat × Nat × Int)) :
      Option (Array (Nat × Nat × Int)) :=
    (List.range nT).foldlM (init := acc) fun a1 u => do
      let tL := tauBnd.getD u default; let tiL ← getTau tL
      (List.range nT).foldlM (init := a1) fun a2 v => do
        let tR := tauBnd.getD v default; let tiR ← getTau tR
        let hv ← getFace (Online.mkSDDFace p s tL tR tagL tagR)
        some (a2.push (u, v, hv - cCs - cY.getD tiL 0 - cY.getD tiR 0))
  let Inv (pre : List Online.DPState) (st : Array (Array (Nat × Nat × Int)) × Array (Array (Nat × Nat × Int)) × Array (Array (Nat × Nat × Int))) : Prop :=
    st.1.size = nBlk ∧ st.2.1.size = nBlk ∧ st.2.2.size = nBlk ∧
    ∀ bi < nBlk,
      let sk := svKeys.getD bi default
      let mPre := pre.filter fun s => (if cA == 1 then s.sv else s.svStd) == sk
      mPre.foldlM (init := #[]) (fun a s => runStage Online.tSD_L Online.tSD_M s a) = some (st.1.getD bi #[]) ∧
      mPre.foldlM (init := #[]) (fun a s => runStage Online.tSD_M Online.tSD_M s a) = some (st.2.1.getD bi #[]) ∧
      mPre.foldlM (init := #[]) (fun a s => runStage Online.tSD_M Online.tSD_R s a) = some (st.2.2.getD bi #[])
  rw [← Array.forIn_toList] at hfor
  have hInv : Inv psiSigs.toList (fe1, me1, le1) := by
    refine forIn_list_except_step_inv Inv ?_ ?_ hfor
    · subst hfe0; subst hme0; subst hle0
      exact ⟨by simp, by simp, by simp, fun bi hbi => by simp [Array.getD, hbi]⟩
    · intro pre s post ⟨feA, meA, leA⟩ hsplit ⟨hfsz, hmsz, hlsz, hAll⟩
      have hsMem : s ∈ psiSigs.toList := by rw [← hsplit]; simp
      obtain ⟨bi0, hbi0Lt, hbi0Get, hbi0Key⟩ := hskBij s hsMem
      dsimp only
      rw [hbi0Get]; dsimp only [Option.getD_some, Int.toNat_natCast]
      have hStageLoop : ∀ (tagL tagR : Nat) (bi : Nat) (arr : Array (Array (Nat × Nat × Int)))
          (cur : Array (Nat × Nat × Int)) (stOut : Array (Array (Nat × Nat × Int)))
          (hszA : arr.size = nBlk) (hbiLt : bi < nBlk),
          (∀ (f0 m0 l0 : Array (Array (Nat × Nat × Int))) (stg : Nat),
            (stg = 0 → f0 = arr) → (stg = 1 → m0 = arr) → (stg = 2 → l0 = arr) → True) →
          True := fun _ _ _ _ _ _ _ _ _ => trivial
      clear hStageLoop
      -- Run the inner stage loop directly with an explicit state invariant
      have hInner : ∀ (tagL tagR : Nat) (f0 m0 l0 : Array (Array (Nat × Nat × Int))) (out : _) (stg : Nat),
          f0.size = nBlk → m0.size = nBlk → l0.size = nBlk →
          forIn (m := Except String) [0:nT] (f0, m0, l0) (fun u (fu, mu, lu) => do
            let tL := tauBnd[u]!
            let some tiL := getTau tL | throw "psi_tiL"
            let (fv, mv, lv) ← forIn (m := Except String) [0:nT] (fu, mu, lu) (fun v (fv, mv, lv) => do
              let tR := tauBnd[v]!
              let some tiR := getTau tR | throw "psi_tiR"
              let f := Online.mkSDDFace p s tL tR tagL tagR
              let some hv := getFace f | throw "psi_f"
              let w := hv - cCs - cY.getD tiL 0 - cY.getD tiR 0
              if stg == 0 then pure (ForInStep.yield (fv.set! bi0 (fv[bi0]!.push (u, v, w)), mv, lv))
              else if stg == 1 then pure (ForInStep.yield (fv, mv.set! bi0 (mv[bi0]!.push (u, v, w)), lv))
              else pure (ForInStep.yield (fv, mv, lv.set! bi0 (lv[bi0]!.push (u, v, w)))))
            pure (ForInStep.yield (fv, mv, lv))) = .ok out →
          out.1.size = nBlk ∧ out.2.1.size = nBlk ∧ out.2.2.size = nBlk ∧
          (stg = 0 → out.2.1 = m0 ∧ out.2.2 = l0 ∧
            (∀ bi ≠ bi0, out.1.getD bi #[] = f0.getD bi #[]) ∧
            runStage tagL tagR s (f0.getD bi0 #[]) = some (out.1.getD bi0 #[])) ∧
          (stg = 1 → out.1 = f0 ∧ out.2.2 = l0 ∧
            (∀ bi ≠ bi0, out.2.1.getD bi #[] = m0.getD bi #[]) ∧
            runStage tagL tagR s (m0.getD bi0 #[]) = some (out.2.1.getD bi0 #[])) ∧
          (stg = 2 → out.1 = f0 ∧ out.2.1 = m0 ∧
            (∀ bi ≠ bi0, out.2.2.getD bi #[] = l0.getD bi #[]) ∧
            runStage tagL tagR s (l0.getD bi0 #[]) = some (out.2.2.getD bi0 #[])) := by
        intro tagL tagR f0 m0 l0 out stg hf0 hm0 hl0 hokU
        have hU := forIn_range0_state_push_eq hokU
          (fun u (fu, mu, lu) =>
            fu.size = nBlk ∧ mu.size = nBlk ∧ lu.size = nBlk ∧
            (stg = 0 → mu = m0 ∧ lu = l0 ∧ (∀ bi ≠ bi0, fu.getD bi #[] = f0.getD bi #[]) ∧
              (List.range u).foldlM (init := f0.getD bi0 #[]) (fun a1 u' => do
                let tL := tauBnd.getD u' default; let tiL ← getTau tL
                (List.range nT).foldlM (init := a1) fun a2 v => do
                  let tR := tauBnd.getD v default; let tiR ← getTau tR
                  let hv ← getFace (Online.mkSDDFace p s tL tR tagL tagR)
                  some (a2.push (u', v, hv - cCs - cY.getD tiL 0 - cY.getD tiR 0))) = some (fu.getD bi0 #[])) ∧
            (stg = 1 → fu = f0 ∧ lu = l0 ∧ (∀ bi ≠ bi0, mu.getD bi #[] = m0.getD bi #[]) ∧
              (List.range u).foldlM (init := m0.getD bi0 #[]) (fun a1 u' => do
                let tL := tauBnd.getD u' default; let tiL ← getTau tL
                (List.range nT).foldlM (init := a1) fun a2 v => do
                  let tR := tauBnd.getD v default; let tiR ← getTau tR
                  let hv ← getFace (Online.mkSDDFace p s tL tR tagL tagR)
                  some (a2.push (u', v, hv - cCs - cY.getD tiL 0 - cY.getD tiR 0))) = some (mu.getD bi0 #[])) ∧
            (stg = 2 → fu = f0 ∧ mu = m0 ∧ (∀ bi ≠ bi0, lu.getD bi #[] = l0.getD bi #[]) ∧
              (List.range u).foldlM (init := l0.getD bi0 #[]) (fun a1 u' => do
                let tL := tauBnd.getD u' default; let tiL ← getTau tL
                (List.range nT).foldlM (init := a1) fun a2 v => do
                  let tR := tauBnd.getD v default; let tiR ← getTau tR
                  let hv ← getFace (Online.mkSDDFace p s tL tR tagL tagR)
                  some (a2.push (u', v, hv - cCs - cY.getD tiL 0 - cY.getD tiR 0))) = some (lu.getD bi0 #[])))
          ⟨hf0, hm0, hl0, fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩,
            fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩, fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩⟩
          (fun u hu ⟨fu, mu, lu⟩ ⟨hfu, hmu, hlu, h0, h1, h2⟩ => by
            dsimp only
            cases htL : getTau tauBnd[u]! with
            | none => trivial
            | some tiL =>
              dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
              match hV : forIn (m := Except String) [0:nT] (fu, mu, lu) _ with
              | .error _ => trivial
              | .ok vout =>
                have hVinv := forIn_range0_state_push_eq hV
                  (fun v (fv, mv, lv) =>
                    fv.size = nBlk ∧ mv.size = nBlk ∧ lv.size = nBlk ∧
                    (stg = 0 → mv = mu ∧ lv = lu ∧ (∀ bi ≠ bi0, fv.getD bi #[] = fu.getD bi #[]) ∧
                      (List.range v).foldlM (init := fu.getD bi0 #[]) (fun a2 v' => do
                        let tR := tauBnd.getD v' default; let tiR ← getTau tR
                        let hv ← getFace (Online.mkSDDFace p s (tauBnd.getD u default) tR tagL tagR)
                        some (a2.push (u, v', hv - cCs - cY.getD tiL 0 - cY.getD tiR 0))) = some (fv.getD bi0 #[])) ∧
                    (stg = 1 → fv = fu ∧ lv = lu ∧ (∀ bi ≠ bi0, mv.getD bi #[] = mu.getD bi #[]) ∧
                      (List.range v).foldlM (init := mu.getD bi0 #[]) (fun a2 v' => do
                        let tR := tauBnd.getD v' default; let tiR ← getTau tR
                        let hv ← getFace (Online.mkSDDFace p s (tauBnd.getD u default) tR tagL tagR)
                        some (a2.push (u, v', hv - cCs - cY.getD tiL 0 - cY.getD tiR 0))) = some (mv.getD bi0 #[])) ∧
                    (stg = 2 → fv = fu ∧ mv = mu ∧ (∀ bi ≠ bi0, lv.getD bi #[] = lu.getD bi #[]) ∧
                      (List.range v).foldlM (init := lu.getD bi0 #[]) (fun a2 v' => do
                        let tR := tauBnd.getD v' default; let tiR ← getTau tR
                        let hv ← getFace (Online.mkSDDFace p s (tauBnd.getD u default) tR tagL tagR)
                        some (a2.push (u, v', hv - cCs - cY.getD tiL 0 - cY.getD tiR 0))) = some (lv.getD bi0 #[])))
                  ⟨hfu, hmu, hlu, fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩,
                    fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩, fun _ => ⟨rfl, rfl, fun _ _ => rfl, rfl⟩⟩
                  (fun v hv ⟨fv, mv, lv⟩ ⟨hfv, hmv, hlv, hv0, hv1, hv2⟩ => by
                    dsimp only
                    cases htR : getTau tauBnd[v]! with
                    | none => trivial
                      | some tiR =>
                        dsimp only
                        cases hfc : getFace (Online.mkSDDFace p s tauBnd[u]! tauBnd[v]! tagL tagR) with
                      | none => trivial
                      | some hvv =>
                        have htLD : tauBnd.getD u default = tauBnd[u]! := array_getD_eq_getBang tauBnd u
                        have htRD : tauBnd.getD v default = tauBnd[v]! := array_getD_eq_getBang tauBnd v
                        split_ifs with hs0 hs1
                        · have hs0' : stg = 0 := beq_iff_eq.mp hs0; subst hs0'
                          refine ⟨by simp [hfv], hmv, hlv, fun _ => ⟨(hv0 rfl).1, (hv0 rfl).2.1,
                            fun bi hne => by rw [array_getD_set!_ne' _ hne]; exact (hv0 rfl).2.2.1 bi hne, ?_⟩,
                            (fun h => by cases h), (fun h => by cases h)⟩
                          rw [List.range_succ, List.foldlM_append, (hv0 rfl).2.2.2]
                          simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
                            htRD, htLD, htR, hfc, array_getD_set!_self' fv (hfv.symm ▸ hbi0Lt)]
                          rw [show fv[bi0]! = fv.getD bi0 #[] from (array_getD_eq_getBang fv bi0).symm]; rfl
                        · have hs1' : stg = 1 := beq_iff_eq.mp hs1; subst hs1'
                          refine ⟨hfv, by simp [hmv], hlv, (fun h => by cases h), fun _ => ⟨(hv1 rfl).1, (hv1 rfl).2.1,
                            fun bi hne => by rw [array_getD_set!_ne' _ hne]; exact (hv1 rfl).2.2.1 bi hne, ?_⟩,
                            (fun h => by cases h)⟩
                          rw [List.range_succ, List.foldlM_append, (hv1 rfl).2.2.2]
                          simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
                            htRD, htLD, htR, hfc, array_getD_set!_self' mv (hmv.symm ▸ hbi0Lt)]
                          rw [show mv[bi0]! = mv.getD bi0 #[] from (array_getD_eq_getBang mv bi0).symm]; rfl
                        · refine ⟨hfv, hmv, by simp [hlv], (fun h => absurd (beq_iff_eq.mpr h) hs0), (fun h => absurd (beq_iff_eq.mpr h) hs1), fun h2' => ?_⟩
                          subst h2'
                          refine ⟨(hv2 rfl).1, (hv2 rfl).2.1,
                            fun bi hne => by rw [array_getD_set!_ne' _ hne]; exact (hv2 rfl).2.2.1 bi hne, ?_⟩
                          rw [List.range_succ, List.foldlM_append, (hv2 rfl).2.2.2]
                          simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
                            htRD, htLD, htR, hfc, array_getD_set!_self' lv (hlv.symm ▸ hbi0Lt)]
                          rw [show lv[bi0]! = lv.getD bi0 #[] from (array_getD_eq_getBang lv bi0).symm]; rfl)
                rcases vout with ⟨fv, mv, lv⟩
                have htLD : tauBnd.getD u default = tauBnd[u]! := array_getD_eq_getBang tauBnd u
                have hoptBind : ∀ {α β : Type} (x : Option α) (f : α → Option β),
                    (match x, f with | none, _ => none | some a, g => g a) = x.bind f := fun x f => by cases x <;> rfl
                refine ⟨hVinv.1, hVinv.2.1, hVinv.2.2.1, fun hs0 => ?_, fun hs1 => ?_, fun hs2 => ?_⟩
                · obtain ⟨h0m, h0l, h0ne, h0f⟩ := h0 hs0
                  obtain ⟨hvm, hvl, hvne, hvf⟩ := hVinv.2.2.2.1 hs0
                  refine ⟨hvm.trans h0m, hvl.trans h0l, fun bi hne => (hvne bi hne).trans (h0ne bi hne), ?_⟩
                  rw [List.range_succ, List.foldlM_append]
                  dsimp only [Bind.bind, Option.bind] at h0f hvf ⊢
                  rw [h0f]
                  simp only [Option.bind_eq_bind, List.foldlM_cons, List.foldlM_nil, htLD, htL] at hvf ⊢
                  rw [show ∀ (o : Option (Array (Nat × Nat × Int))), (o.bind fun init => pure init) = o from fun o => by cases o <;> rfl]
                  exact hvf
                · obtain ⟨h1f, h1l, h1ne, h1m⟩ := h1 hs1
                  obtain ⟨hvf, hvl, hvne, hvm⟩ := hVinv.2.2.2.2.1 hs1
                  refine ⟨hvf.trans h1f, hvl.trans h1l, fun bi hne => (hvne bi hne).trans (h1ne bi hne), ?_⟩
                  rw [List.range_succ, List.foldlM_append]
                  dsimp only [Bind.bind, Option.bind] at h1m hvm ⊢
                  rw [h1m]
                  simp only [Option.bind_eq_bind, List.foldlM_cons, List.foldlM_nil, htLD, htL] at hvm ⊢
                  rw [show ∀ (o : Option (Array (Nat × Nat × Int))), (o.bind fun init => pure init) = o from fun o => by cases o <;> rfl]
                  exact hvm
                · obtain ⟨h2f, h2m, h2ne, h2l⟩ := h2 hs2
                  obtain ⟨hvf, hvm, hvne, hvl⟩ := hVinv.2.2.2.2.2 hs2
                  refine ⟨hvf.trans h2f, hvm.trans h2m, fun bi hne => (hvne bi hne).trans (h2ne bi hne), ?_⟩
                  rw [List.range_succ, List.foldlM_append]
                  dsimp only [Bind.bind, Option.bind] at h2l hvl ⊢
                  rw [h2l]
                  simp only [Option.bind_eq_bind, List.foldlM_cons, List.foldlM_nil, htLD, htL] at hvl ⊢
                  rw [show ∀ (o : Option (Array (Nat × Nat × Int))), (o.bind fun init => pure init) = o from fun o => by cases o <;> rfl]
                  exact hvl)
        exact hU
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      split
      · rename_i out hStg
        rw [← Array.forIn_toList] at hStg
        simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Except.bind, Pure.pure, Except.pure] at hStg
        cases h0' : forIn (m := Except String) [0:nT] (feA, meA, leA) _ with
        | error _ => rw [h0'] at hStg; cases hStg
        | ok p0 =>
          rw [h0'] at hStg; dsimp only at hStg
          cases h1' : forIn (m := Except String) [0:nT] p0 _ with
          | error _ => rw [h1'] at hStg; cases hStg
          | ok p1 =>
            rw [h1'] at hStg; dsimp only at hStg
            cases h2' : forIn (m := Except String) [0:nT] p1 _ with
            | error _ => rw [h2'] at hStg; cases hStg
            | ok p2 =>
              rw [h2'] at hStg; simp only [Except.ok.injEq, ForInStep.yield.injEq] at hStg; subst hStg
              have hI0 := hInner Online.tSD_L Online.tSD_M feA meA leA p0 0 hfsz hmsz hlsz h0'
              have hI1 := hInner Online.tSD_M Online.tSD_M p0.1 p0.2.1 p0.2.2 p1 1 hI0.1 hI0.2.1 hI0.2.2.1 h1'
              have hI2 := hInner Online.tSD_M Online.tSD_R p1.1 p1.2.1 p1.2.2 p2 2 hI1.1 hI1.2.1 hI1.2.2.1 h2'
              obtain ⟨h0m, h0l, h0ne, h0f⟩ := hI0.2.2.2.1 rfl
              obtain ⟨h1f, h1l, h1ne, h1m⟩ := hI1.2.2.2.2.1 rfl
              obtain ⟨h2f, h2m, h2ne, h2l⟩ := hI2.2.2.2.2.2 rfl
              refine ⟨hI2.1, hI2.2.1, hI2.2.2.1, fun bi hbi => ?_⟩
              have hsk : ((if cA == 1 then s.sv else s.svStd) == svKeys.getD bi default) = (bi == bi0) := by
                rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
                constructor
                · intro hEq
                  have h1 : skMap.getOpt (svKeys.getD bi default) = some (Int.ofNat bi0) := by
                    rw [show (if cA = 1 then s.sv else s.svStd) = (if (cA == 1) = true then s.sv else s.svStd) from by simp] at hEq
                    exact hEq ▸ hbi0Get
                  have hbiKey : skMap.getOpt (svKeys.getD bi default) = some (Int.ofNat bi) := hskInv bi hbi
                  exact Int.ofNat.inj (Option.some.inj (hbiKey.symm.trans h1))
                · rintro rfl; exact (by simpa only [beq_iff_eq] using hbi0Key.symm)
              dsimp only
              rw [List.filter_append, List.filter_cons, List.filter_nil, hsk]
              by_cases hbb : bi = bi0
              · subst hbb; simp only [beq_self_eq_true, ↓reduceIte]
                obtain ⟨hpf, hpm, hpl⟩ := hAll bi hbi
                refine ⟨?_, ?_, ?_⟩
                · rw [List.foldlM_append, hpf]; simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
                  rw [h2f, h1f]; simpa using h0f
                · rw [List.foldlM_append, hpm]; simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
                  rw [h2m]; rw [h0m] at h1m; simpa using h1m
                · rw [List.foldlM_append, hpl]; simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
                  rw [h1l, h0l] at h2l; simpa using h2l
              · simp only [beq_false_of_ne hbb, Bool.false_eq_true, ↓reduceIte, List.append_nil]
                rw [h2f, h1f, h0ne bi hbb, h2m, h1ne bi hbb, h0m, h2ne bi hbb, h1l, h0l]
                exact hAll bi hbi
      · rename_i hStg
        rw [← Array.forIn_toList] at hStg
        simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Except.bind, Pure.pure, Except.pure] at hStg
        cases h0' : forIn (m := Except String) [0:nT] (feA, meA, leA) _ with
        | error _ => rw [h0'] at hStg; cases hStg
        | ok p0 =>
          rw [h0'] at hStg; dsimp only at hStg
          cases h1' : forIn (m := Except String) [0:nT] p0 _ with
          | error _ => rw [h1'] at hStg; cases hStg
          | ok p1 =>
            rw [h1'] at hStg; dsimp only at hStg
            cases h2' : forIn (m := Except String) [0:nT] p1 _ with
            | error _ => rw [h2'] at hStg; cases hStg
            | ok p2 => rw [h2'] at hStg; cases hStg
      · trivial
  exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, fun bi hbi _ => by
    have h := hInv.2.2.2 bi hbi
    dsimp only [runStage] at h
    simpa only [← Array.foldlM_toList, Array.toList_filter] using h⟩


end DiskCovering.N30.Lower.Residual.FlowDuality.ShardParity
