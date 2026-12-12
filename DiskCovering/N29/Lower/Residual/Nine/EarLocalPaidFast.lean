module

public import DiskCovering.N29.Lower.Residual.Nine.EarLocalArea
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalMoney
public import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
public import DiskCovering.N29.Lower.Residual.Nine.EarBankFast
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalArea
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalMoney
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
meta import DiskCovering.N29.Lower.Residual.Nine.EarBankFast

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open scoped Classical

noncomputable def each (rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch) (w : Slot→ℕ) (p : Key) :=
  (pick p rows).any (fun v=>«matches» p v && paid p w v.prices)
noncomputable def exhaust (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (i : ℕ) (w : Slot→ℕ) :=
  (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b i).any (fun k=>if k.1=.patch then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches b i).any (fun rows=>
    decide (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex.accounting w ∧ twoOwners w ∧ border w) && active.toList.all (each rows w)) else true)

noncomputable def bank (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) :=
  let L:=(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words 1).toArray
  (List.range L.size).all (fun i=>exhaust b i (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (L.getD i [])))

@[no_expose] private def lossLocalQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (1013 / 500)

private theorem lossLocalQ_den_pos : 0 < lossLocalQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

private theorem lossLocalQ_toRat :
    Lower.Classification.NativeBridge.toRat lossLocalQ = 1013 / 500 :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] private def unpackLocalWeights (p : Key) (v : Array ℤ) : Array ℤ :=
  let nx := lengthExtra p
  let h := (extraFaces p).length
  Array.ofFn fun (e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.Tags p) =>
    if e.val < 271 then v.getD (nx + e.val + (if e.val < 185 then 0 else 2 * h)) 0
    else if e.val - 271 < nx then v.getD (e.val - 271) 0
    else if e.val - 271 < nx + 2 * h then v.getD (185 + (e.val - 271)) 0
    else 1

private theorem array_ofFn_getD {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    (Array.ofFn f).getD i.val 0 = f i := by
  simp only [Array.getD, Array.size_ofFn, i.isLt, ↓reduceDIte]
  have hmem : (Array.ofFn f).getInternal i.val (by simp only [Array.size_ofFn]; exact i.isLt) =
      (Array.ofFn f)[i.val]'(by simp only [Array.size_ofFn]; exact i.isLt) := rfl
  rw [hmem, Array.getElem_ofFn]

private theorem unpackLocalWeights_getD (p : Key) (v : Array ℤ) (e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.Tags p) :
    (unpackLocalWeights p v).getD e.val 0 = weightFrom p v e := by
  unfold unpackLocalWeights weightFrom
  exact array_ofFn_getD _ e

private theorem accounts_signed (w : Slot → ℕ) (tbl : Vector Triple 26)
    (ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136) (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) :
    (accounts (1013/500) w tbl ph i).signed = decide (185 ≤ i.val) := by
  unfold accounts
  by_cases h1 : i.val < 17
  · have hb : decide (185 ≤ i.val) = false := decide_eq_false (by omega)
    rw [dite_eq_left h1, hb]; rfl
  · by_cases h2 : i.val < 43
    · have hb : decide (185 ≤ i.val) = false := decide_eq_false (by omega)
      rw [dite_eq_right h1, dite_eq_left h2, hb]; rfl
    · by_cases h3 : i.val < 49
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        have hb : decide (185 ≤ i.val) = false := decide_eq_false (by omega)
        have hbn : ∀ k : Fin 6, (areaCells w (1013/500) k).signed = false := by
          intro k; fin_cases k <;> rfl
        rw [hb, hbn]
      · by_cases h4 : i.val < 185
        · have hb : decide (185 ≤ i.val) = false := decide_eq_false (by omega)
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4, hb]; rfl
        · have hb : decide (185 ≤ i.val) = true := decide_eq_true (by omega)
          rw [hb, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
          by_cases h5 : i.val < 237
          · rw [dite_eq_left h5]; rfl
          · by_cases h6 : i.val < 254
            · rw [dite_eq_right h5, dite_eq_left h6]; rfl
            · rw [dite_eq_right h5, dite_eq_right h6]; rfl

private theorem accounts_radius (w : Slot → ℕ) (tbl : Vector Triple 26)
    (ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136) (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) :
    (accounts (1013/500) w tbl ph i).radius =
      if i.val < 17 then 2
      else if i.val < 43 then 3
      else if i.val = 43 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ
      else if i.val = 44 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ
      else if i.val = 45 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ
      else if i.val = 46 then
        Lower.Classification.NativeBridge.toRat lossLocalQ -
          22 * Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ
      else if i.val = 47 then
        Lower.Classification.NativeBridge.toRat lossLocalQ -
          13 * Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ
      else if i.val = 48 then
        Lower.Classification.NativeBridge.toRat lossLocalQ -
          9 * Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ
      else 0 := by
  unfold accounts
  by_cases h1 : i.val < 17
  · rw [dite_eq_left h1, ite_eq_left h1]; rfl
  · by_cases h2 : i.val < 43
    · rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; rfl
    · by_cases h3 : i.val < 49
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, ite_eq_right h1, ite_eq_right h2]
        have hb : ∀ k : Fin 6, (areaCells w (1013/500) k).radius =
            if k.val = 0 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ
            else if k.val = 1 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ
            else if k.val = 2 then Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ
            else if k.val = 3 then
              Lower.Classification.NativeBridge.toRat lossLocalQ -
                22 * Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ
            else if k.val = 4 then
              Lower.Classification.NativeBridge.toRat lossLocalQ -
                13 * Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ
            else
              Lower.Classification.NativeBridge.toRat lossLocalQ -
                9 * Lower.Classification.NativeBridge.toRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ := by
          intro k; fin_cases k <;>
            simp [areaCells, DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ_toRat, DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ_toRat, DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ_toRat,
              lossLocalQ_toRat, DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ_toRat]
        rw [hb ⟨i.val - 43, by omega⟩]
        rcases (by omega : i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨
            i.val = 46 ∨ i.val = 47 ∨ i.val = 48) with h | h | h | h | h | h <;> simp [h]
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, ite_eq_right h1, ite_eq_right h2,
          ite_eq_right (by omega : i.val ≠ 43), ite_eq_right (by omega : i.val ≠ 44),
          ite_eq_right (by omega : i.val ≠ 45), ite_eq_right (by omega : i.val ≠ 46),
          ite_eq_right (by omega : i.val ≠ 47), ite_eq_right (by omega : i.val ≠ 48)]
        by_cases h4 : i.val < 185
        · rw [dite_eq_left h4]; rfl
        · rw [dite_eq_right h4]
          by_cases h5 : i.val < 237
          · rw [dite_eq_left h5]; rfl
          · by_cases h6 : i.val < 254
            · rw [dite_eq_right h5, dite_eq_left h6]; rfl
            · rw [dite_eq_right h5, dite_eq_right h6]; rfl

private theorem accounts_constant (w : Slot → ℕ) (tbl : Vector Triple 26)
    (ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136) (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) :
    (accounts (1013/500) w tbl ph i).constant =
      if _ : i.val < 49 then 0
      else if h : i.val < 185 then (ph.get ⟨i.val - 49, by omega⟩).intercept
      else if i.val < 254 then 0
      else 1 := by
  unfold accounts
  by_cases h1 : i.val < 17
  · rw [dite_eq_left h1, dite_eq_left (by omega : i.val < 49)]; rfl
  · by_cases h2 : i.val < 43
    · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left (by omega : i.val < 49)]; rfl
    · by_cases h3 : i.val < 49
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, dite_eq_left h3]
        have hb : ∀ k : Fin 6, (areaCells w (1013/500) k).constant = 0 := by intro k; fin_cases k <;> rfl
        exact hb ⟨i.val - 43, by omega⟩
      · by_cases h4 : i.val < 185
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4,
            dite_eq_right h3, dite_eq_left h4]; rfl
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
            dite_eq_right h3, dite_eq_right h4]
          by_cases h5 : i.val < 237
          · rw [dite_eq_left h5, ite_eq_left (by omega : i.val < 254)]; rfl
          · by_cases h6 : i.val < 254
            · rw [dite_eq_right h5, dite_eq_left h6, ite_eq_left h6]; rfl
            · rw [dite_eq_right h5, dite_eq_right h6, ite_eq_right h6]; rfl

@[no_expose] private def paidFast (p : Key) (w : Slot → ℕ) (tbl : Vector Triple 26)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ)) (phCos phSin : Array ℤ)
    (phInt : Array Lower.NativeKernel.Q) (wiOK : Bool) (v : Array ℤ) : Bool :=
  let cArr := unpackLocalWeights p v
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.shape p &&
  decide (v.size = 271 + lengthExtra p + 2 * (extraFaces p).length ∧ (faces w).length = 26 ∧ realFaces w tbl) &&
  wiOK &&
  (Lower.NativeKernel.EarArea.checkNumericLocal cArr DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ
     lossLocalQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ
     phInt (extraEdges p).length (extraFaces p).length &&
   Lower.NativeKernel.EarArea.schurPairFast 74
     (Lower.NativeKernel.EarArea.addLocalExtraFlat 74 (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.localOffArr.get p)
       (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.localEdgesArr.get p) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.localFacesArr.get p)
       (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 74 true wArr tblArr phCos phSin cArr) cArr))

private theorem paid_of_fast {p : Key} {w : Slot → ℕ} {tbl : Vector Triple 26}
    {ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136} {wArr : Array ℕ} {tblArr : Array (ℕ × ℕ × ℕ)}
    {phCos phSin : Array ℤ} {phInt : Array Lower.NativeKernel.Q} {wiOK : Bool} {v : Array ℤ}
    (htbl : tbl = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (hph : ph = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)
    (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Face,
      tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept)
    (hwi : wiOK = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast w ph)
    (h : paidFast p w tbl wArr tblArr phCos phSin phInt wiOK v = true) : paid p w v = true := by
  unfold paidFast at h
  dsimp only at h
  obtain ⟨h0, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, hwi'⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨hsh, hszrf⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hnum, hpd⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨hsz, hfaces, hreal⟩ := of_decide_eq_true hszrf
  have hreal' : realFaces w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) := htbl ▸ hreal
  have hwi'' : within w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) :=
    (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast_eq w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)).mp (by rw [← hph, ← hwi]; exact hwi')
  have hsrc : decide (v.size = 271 + lengthExtra p + 2 * (extraFaces p).length ∧ (faces w).length = 26 ∧
      realFaces w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) ∧ within w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)) = true :=
    decide_eq_true ⟨hsz, hfaces, hreal', hwi''⟩
  have hc : ∀ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.Tags p, (unpackLocalWeights p v).getD e.val 0 = weightFrom p v e :=
    unpackLocalWeights_getD p v
  have hbaseEq : (fun e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags => (baseCells w e).form) =
      fun e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags => (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w tbl ph e).form := by
    funext e
    dsimp [baseCells]
    rw [htbl, hph]
    exact DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.accounts_form (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) e
  have hnumEq : Lower.NativeKernel.EarArea.checkNumericLocal (unpackLocalWeights p v)
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ lossLocalQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ
      DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ phInt
      (extraEdges p).length (extraFaces p).length =
      numeric (weightFrom p v) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.family p (baseCells w)) :=
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.checkNumericLocal_eq_of_base p (unpackLocalWeights p v) (weightFrom p v) hc
      (baseCells w) ph phInt lossLocalQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ
      lossLocalQ_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r43AreaQ_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r44AreaQ_den_pos DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.r45AreaQ_den_pos
      DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.lFaceQ_den_pos hphDen hphRat
      (fun i => by dsimp [baseCells]; exact accounts_signed w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) i)
      (fun i => by dsimp [baseCells]; exact accounts_radius w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) i)
      (fun i => by dsimp [baseCells]; rw [hph]; exact accounts_constant w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) i)
  have hnum' : numeric (weightFrom p v) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.family p (baseCells w)) = true :=
    hnumEq ▸ hnum
  have hpd' : pd (combined (lift DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) (weightFrom p v)
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.family p (baseCells w))) = true :=
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.localPd_of_schurFast p hsh w tbl ph wArr tblArr phCos phSin hwArr htblArr hcos hsin
      (baseCells w) (fun e => congrFun hbaseEq e) (unpackLocalWeights p v) (weightFrom p v) hc hpd
  unfold paid
  exact Bool.and_eq_true_iff.mpr ⟨hsrc, Bool.and_eq_true_iff.mpr ⟨hnum', hpd'⟩⟩

private def activeKeys : List Key :=
  (List.finRange 282).filter fun p => decide (p ∈ active)

@[no_expose] private def exhaustFastWith (w : Slot → ℕ) (tbl : Vector Triple 26)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ)) (phCos phSin : Array ℤ)
    (phInt : Array Lower.NativeKernel.Q) (wiOK : Bool) (rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch) : Bool :=
  activeKeys.all fun p =>
    (pick p rows).any fun v => «matches» p v &&
      paidFast p w tbl wArr tblArr phCos phSin phInt wiOK v.prices

private theorem exhaustFastWith_sound {w : Slot → ℕ} {tbl : Vector Triple 26}
    {ph : Vector DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase 136} {wArr : Array ℕ} {tblArr : Array (ℕ × ℕ × ℕ)}
    {phCos phSin : Array ℤ} {phInt : Array Lower.NativeKernel.Q} {wiOK : Bool}
    {rows : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch}
    (htbl : tbl = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (hph : ph = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)
    (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Face,
      tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept)
    (hwi : wiOK = DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast w ph)
    (h : exhaustFastWith w tbl wArr tblArr phCos phSin phInt wiOK rows = true) :
    active.toList.all (each rows w) = true := by
  unfold exhaustFastWith at h
  rw [List.all_eq_true] at h ⊢
  intro p hp'
  have hmem : p ∈ activeKeys := List.mem_filter.mpr ⟨List.mem_finRange p, decide_eq_true (Finset.mem_toList.mp hp')⟩
  exact DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.option_any_imp (fun v hv => by
    obtain ⟨hm, hpv⟩ := Bool.and_eq_true_iff.mp hv
    exact Bool.and_eq_true_iff.mpr ⟨hm,
      paid_of_fast htbl hph hwArr htblArr hcos hsin hphDen hphRat hwi hpv⟩) (h p hmem)

@[no_expose] def exhaustFast (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (i : ℕ) (w : Slot → ℕ) : Bool :=
  (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b i).any fun k =>
    if k.1 = .patch then
      (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches b i).any fun rows =>
        if decide (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex.accounting w ∧ twoOwners w ∧ border w) then
          let tbl := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
          let ph := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w
          let wArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr w
          let tblArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr tbl
          let phCos := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos ph
          let phSin := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin ph
          let phInt := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt ph
          let wiOK := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.withinFast w ph
          exhaustFastWith w tbl wArr tblArr phCos phSin phInt wiOK rows
        else false
    else true

theorem exhaust_of_fast {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {i : ℕ} {w : Slot → ℕ}
    (h : exhaustFast b i w = true) : exhaust b i w = true := by
  unfold exhaustFast at h
  unfold exhaust
  cases hk : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b i with
  | none => simp [hk] at h
  | some kp =>
    simp only [hk, Option.any_some] at h ⊢
    by_cases hp : kp.1 = .patch
    · simp only [hp, ite_true] at h ⊢
      cases hr : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.patches b i with
      | none => simp [hr] at h
      | some rows =>
        simp only [hr, Option.any_some] at h ⊢
        by_cases hacc : decide (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex.accounting w ∧ twoOwners w ∧ border w) = true
        · simp only [hacc, ite_true] at h
          refine Bool.and_eq_true_iff.mpr ⟨hacc, ?_⟩
          exact exhaustFastWith_sound rfl rfl (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr_getD w)
            (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr_getD (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w)) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhCos_getD (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w))
            (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhSin_getD (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w))
            (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_den_pos (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w))
            (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toPhInt_toRat (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)) rfl h
        · simp [hacc] at h
    · simp only [hp, ite_false] at h ⊢

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
