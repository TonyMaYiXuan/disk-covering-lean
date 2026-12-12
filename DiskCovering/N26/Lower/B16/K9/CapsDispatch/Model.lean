module

public import DiskCovering.N26.Lower.B16.K9.Front.Original
public import DiskCovering.N26.Lower.B16.K9.Stars.Original
public import DiskCovering.N26.Lower.B16.FanPrices.Placement
public import DiskCovering.N26.Lower.B16.K9.Domain.Geometry
public import DiskCovering.N26.Lower.NativeKernel
meta import DiskCovering.N26.Lower.B16.K9.Front.Original
meta import DiskCovering.N26.Lower.B16.K9.Stars.Original
meta import DiskCovering.N26.Lower.B16.K9.Domain.Geometry
meta import DiskCovering.N26.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.CapsDispatch.Residual.B16NineCapsDispatch
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate Ring.Residual.B16Ring Uniform.Residual.B16Uniform
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Residual.B16Caps.Fans FanPrices.Residual.B16Caps.Fans

abbrev Fan := List (List Nat)

inductive Terminal where
  | degree | negative | signed | area | path | window | trial | fanPrice | star
  | greedy | twoEars | priced | linked | endSigned
  deriving DecidableEq

def select {α : Type*} (xs : Array α) (i : Nat) (test : α → Bool) : Bool := (xs[i]?).any test

theorem select_mem {α : Type*} {xs : List α} {i : Nat} {test : α → Bool}
    (h : select xs.toArray i test=true) : ∃q∈xs,test q=true := by
  cases found : xs.toArray[i]? with
  | none => simp [select,found] at h
  | some q =>
    refine ⟨q,List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using found),?_⟩
    simpa [select,found] using h

def areas := CoreArea.Residual.B16CoreArea.certificates.toArray
def paths := CorePaths.Residual.B16CorePaths.certificates.toArray
def windows := WindowTrials.Residual.B16NineWindowTrials.catalog.toArray
def trials := TrialWindows.Residual.B16TrialWindows.catalog.toArray
def signedPrices := Signed.Residual.B16NineSigned.catalog.toArray
def greedyPrices := Greedy.Residual.B16NineGreedy.catalog.toArray
def prices := Prices.Residual.B16NinePrices.catalog.toArray
def linkedPrices := Linked.Residual.B16NineLinked.charts.toArray
def endSignedPrices := Signed.Residual.B16NineSigned.endCases.toArray

def Terminal.fanIndependent : Terminal → Bool
  | .signed | .greedy | .linked | .endSigned => true
  | _ => false

def centralRole (c : Nat) := DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.neighborMask (Finset.univ.filter
  fun t : Uniform.Residual.B16Uniform.Census.Face => c.testBit t.val)

/-- There are nine eight-spoke triangulations. Cache their codes so the
root degree is certified once before iterating over the actual ear placements. -/
def eightSpokeCodes := ((List.finRange 512).filter (fun m => Domain.Residual.B16NineDomain.degree m==8)).flatMap DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.cores

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eightSpokes : eightSpokeCodes.all (fun c => Domain.Residual.B16NineDomain.degree (centralRole c)==8)=true := by
  native_decide

def check (w : List Nat) (c : Nat) (r : Fan) (k : Terminal) (i : Nat) : Bool :=
  match k with
  | .degree => !fullDegrees (network r c)
  | .negative => !Ring.Residual.B16Ring.Metric.consistent (network r c)
  | .signed => select signedPrices i fun q => q.word==w && UncappedWords.Residual.B16UncappedWords.includes q.core c
  | .area => select areas i fun q => present q.packet (network r c)
  | .path => select paths i fun q => q.fits (network r c)
  | .window => select windows i fun q => q.fits w (network r c)
  | .trial => select trials i fun q => q.fits w (network r c)
  | .fanPrice => FanPrices.Residual.B16FanPrices.paidAt w c r (i/9) (i%9)
  | .star => Stars.Residual.B16NineStars.availableAt i c r
  | .greedy => select greedyPrices i fun q => q.word==w && q.supports c
  | .twoEars => decide (2≤Minimality.FanRefinements.capCount r) && eightSpokeCodes.contains c
  | .priced => select prices i fun q => (q.word==w && q.central==c) && q.caps.contains (tipMask r)
  | .linked => select linkedPrices i fun q => q.active c (Linked.Residual.B16NineLinked.address w) (Linked.Residual.B16NineLinked.width w)
  | .endSigned => select endSignedPrices i fun q => q.matches w c

theorem check_fanIndependent {w : List Nat} {c : Nat} {r₁ r₂ : Fan} {k : Terminal} {i : Nat}
    (hk : k.fanIndependent = true) : check w c r₁ k i = check w c r₂ k i := by
  cases k <;> simp [Terminal.fanIndependent] at hk <;> rfl

/-! ### Compiled NativeKernel dispatch (`checkFast` + `@[csimp] check_eq_fast`) -/

def coreMasks120 : Array UInt32 :=
  Array.ofFn (n := 120) fun f : Uniform.Residual.B16Uniform.Census.Face =>
    Ring.Residual.B16Ring.Metric.encodeU32 ((Uniform.Residual.B16Uniform.Census.triple f).image centerLabel)

def areasMasks : Array (Array UInt32) :=
  areas.map fun q => (q.packet.faces.map Ring.Residual.B16Ring.Metric.encodeU32).toArray

def pathsFast : Array (Array UInt32 × Bool × Array (Nat × Nat × Bool)) :=
  paths.map fun q =>
    ((q.base.packet.faces.map Ring.Residual.B16Ring.Metric.encodeU32).toArray,
     q.base.packet.paid.all (fun v => cornerOK q.base.packet v.2),
     (q.extra.map fun e => (e.2.1.val, e.2.2.1.val, e.2.2.2)).toArray)

def systemsMasks : Array (Array UInt32) :=
  Stars.Residual.B16NineStars.systems.toArray.map fun s => (s.faces.map Ring.Residual.B16Ring.Metric.encodeU32).toArray

def eightSpokeArr : Array Nat := eightSpokeCodes.toArray

structure FastWindow where
  word : List Nat
  faces : Array UInt32
  bands : Array TrialWindows.Residual.B16TrialWindows.Band
  cornersOK : Bool
  fans : Array (Nat × Nat)
  edges : Array (Nat × Nat × Bool)
  pairs : Array (Anchor × Anchor × Int)

def encodeWindow (s : TrialWindows.Residual.B16TrialWindows.System) : FastWindow :=
  let rowsList := s.rows.toList
  let cornersOK := rowsList.all fun r =>
    match r.1 with
    | .rod (.corner j v) _ => cornerOK s.packet (.corner j v)
    | _ => true
  let fans := (rowsList.filterMap fun r =>
    match r.1 with
    | .rod (.fan v i) _ => some (v.val, i.val)
    | _ => none).toArray
  let edges := (rowsList.filterMap fun r =>
    match r.1 with
    | .rod (.edge c d) _ => some (c.val, d.val, false)
    | .rod (.two c d) _ => some (c.val, d.val, true)
    | _ => none).toArray
  let pairs := (rowsList.filterMap fun r =>
    match r.1 with
    | .pair i j t => some (i, j, t)
    | _ => none).toArray
  ⟨s.word, (s.packet.faces.map Ring.Residual.B16Ring.Metric.encodeU32).toArray, s.bs, cornersOK, fans, edges, pairs⟩

def windowsFast : Array FastWindow := windows.map encodeWindow
def trialsFast : Array FastWindow := trials.map encodeWindow

def FastWindow.fitsNet (fw : FastWindow) (w : List Nat) (net : Array UInt32) : Bool :=
  if !(fw.word == w && fw.cornersOK && DiskCovering.N26.Lower.NativeKernel.arrayAllContained fw.faces net) then false
  else
    let M := DiskCovering.N26.Lower.NativeKernel.metricClosed net
    let bandsOK := (List.finRange 16).all fun i =>
      let p := (fw.bands[i.val]?.getD default).pin
      decide (p.mid - p.width ≤ Ring.Residual.B16Ring.Metric.lowerAngle M i ∧ Ring.Residual.B16Ring.Metric.upperAngle M i ≤ p.mid + p.width)
    if !bandsOK then false
    else
      let pairsOK := fw.pairs.all fun t =>
        decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B := 16) Ring.Residual.B16Ring.Metric.D0 M t.1 t.2.1 ≤ t.2.2)
      if !pairsOK then false
      else if fw.fans.isEmpty && fw.edges.isEmpty then true
      else
        let gs := net ++ DiskCovering.N26.Lower.NativeKernel.endMasks16
        let fansOK := fw.fans.all fun f =>
          let b1 := (DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs f.2).2.1
          (b1 &&& ((1 : UInt32) <<< f.1.toUInt32)) != 0
        fansOK && (fw.edges.isEmpty ||
          DiskCovering.N26.Lower.NativeKernel.checkEdgesClose (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) fw.edges)

def checkFast (w : List Nat) (c : Nat) (r : Fan) (k : Terminal) (i : Nat) : Bool :=
  match k with
  | .degree => !fullDegrees (network r c)
  | .negative => !DiskCovering.N26.Lower.NativeKernel.metricConsistent (DiskCovering.N26.Lower.NativeKernel.networkMasks coreMasks120 r c)
  | .signed => select signedPrices i fun q => q.word==w && UncappedWords.Residual.B16UncappedWords.includes q.core c
  | .area =>
      let net := DiskCovering.N26.Lower.NativeKernel.networkMasks coreMasks120 r c
      select areasMasks i fun ms => DiskCovering.N26.Lower.NativeKernel.arrayAllContained ms net
  | .path =>
      select pathsFast i fun p =>
        p.2.1 &&
        let net := DiskCovering.N26.Lower.NativeKernel.networkMasks coreMasks120 r c
        DiskCovering.N26.Lower.NativeKernel.arrayAllContained p.1 net &&
        DiskCovering.N26.Lower.NativeKernel.checkEdgesClose
          (DiskCovering.N26.Lower.NativeKernel.buildAdj26 (net ++ DiskCovering.N26.Lower.NativeKernel.endMasks16)) p.2.2
  | .window =>
      let net := DiskCovering.N26.Lower.NativeKernel.networkMasks coreMasks120 r c
      select windowsFast i fun fw => fw.fitsNet w net
  | .trial =>
      let net := DiskCovering.N26.Lower.NativeKernel.networkMasks coreMasks120 r c
      select trialsFast i fun fw => fw.fitsNet w net
  | .fanPrice => FanPrices.Residual.B16FanPrices.paidAt w c r (i/9) (i%9)
  | .star =>
      let net := DiskCovering.N26.Lower.NativeKernel.networkMasks coreMasks120 r c
      select systemsMasks i fun ms => DiskCovering.N26.Lower.NativeKernel.arrayAllContained ms net
  | .greedy => select greedyPrices i fun q => q.word==w && q.supports c
  | .twoEars => decide (2≤Minimality.FanRefinements.capCount r) &&
      DiskCovering.N26.Lower.NativeKernel.arrayContainsNat eightSpokeArr c
  | .priced => select prices i fun q => (q.word==w && q.central==c) && q.caps.contains (tipMask r)
  | .linked => select linkedPrices i fun q => q.active c (Linked.Residual.B16NineLinked.address w) (Linked.Residual.B16NineLinked.width w)
  | .endSigned => select endSignedPrices i fun q => q.matches w c

private theorem u32_ext_testBit {a b : UInt32}
    (h : ∀ k, a.toNat.testBit k = b.toNat.testBit k) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq h))

private theorem u32_shl26_toNat (a : Nat) (ha : a < 26) :
    ((1 : UInt32) <<< a.toUInt32).toNat = 2 ^ a := by
  have ha32 : a < 32 := by omega
  have hamod : a.toUInt32.toNat % 32 = a := by
    have hasize : a < UInt32.size := lt_trans ha32 (by decide)
    rw [UInt32.toNat_ofNat_of_lt' hasize, Nat.mod_eq_of_lt ha32]
  have hpow : 2 ^ a < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) ha32
  rw [UInt32.toNat_shiftLeft, hamod]
  change (1 <<< a) % 2 ^ 32 = 2 ^ a
  rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow]

private theorem encodeU32_testBit (s : Finset Center) (k : Nat) :
    (Ring.Residual.B16Ring.Metric.encodeU32 s).toNat.testBit k =
      if h : k < 26 then decide ((⟨k, h⟩ : Center) ∈ s) else false := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Ring.Residual.B16Ring.Metric.encodeU32, Finset.fold_empty, UInt32.toNat_zero, Nat.zero_testBit]
    split <;> simp
  | insert a s ha ih =>
    have hfold : Ring.Residual.B16Ring.Metric.encodeU32 (insert a s) = ((1 : UInt32) <<< a.val.toUInt32) ||| Ring.Residual.B16Ring.Metric.encodeU32 s :=
      Finset.fold_insert ha
    rw [hfold, UInt32.toNat_or, Nat.testBit_or, u32_shl26_toNat a.val a.isLt,
      Nat.testBit_two_pow, ih]
    by_cases hk : k < 26
    · simp only [hk, ↓reduceDIte]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
    · simp only [hk, ↓reduceDIte, Bool.or_false]
      have hne : a.val ≠ k := by have := a.isLt; omega
      simp [hne]

private theorem encodeU32_injective : Function.Injective Ring.Residual.B16Ring.Metric.encodeU32 := by
  intro s₁ s₂ heq
  ext v
  have h := congrArg (fun u : UInt32 => u.toNat.testBit v.val) heq
  rw [encodeU32_testBit, encodeU32_testBit, dite_eq_left v.isLt, dite_eq_left v.isLt] at h
  exact decide_eq_decide.mp h

private theorem faceMask3_eq_encodeU32 (a b c : Nat) :
    DiskCovering.N26.Lower.NativeKernel.faceMask3 a b c = Ring.Residual.B16Ring.Metric.encodeU32 (Classification.Uniform.triple a b c) := by
  apply u32_ext_testBit
  intro k
  have ha : a % 26 < 26 := Nat.mod_lt _ (by decide)
  have hb : b % 26 < 26 := Nat.mod_lt _ (by decide)
  have hc : c % 26 < 26 := Nat.mod_lt _ (by decide)
  rw [DiskCovering.N26.Lower.NativeKernel.faceMask3, UInt32.toNat_or, UInt32.toNat_or, Nat.testBit_or,
    Nat.testBit_or, u32_shl26_toNat _ ha, u32_shl26_toNat _ hb, u32_shl26_toNat _ hc,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, encodeU32_testBit]
  by_cases hk : k < 26
  · simp only [hk, ↓reduceDIte]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    simp only [Classification.Uniform.triple, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    change (a % 26 = k ∨ b % 26 = k) ∨ c % 26 = k ↔ k = a % 26 ∨ k = b % 26 ∨ k = c % 26
    tauto
  · simp only [hk, ↓reduceDIte]
    have h1 : a % 26 ≠ k := by omega
    have h2 : b % 26 ≠ k := by omega
    have h3 : c % 26 ≠ k := by omega
    simp [h1, h2, h3]

private theorem advanceBefore_cons_succ' (a : Nat) (ds : List Nat) (j : Nat) :
    B15.Macro.Residual.B15Macro.advanceBefore (a :: ds) (j + 1) = a + B15.Macro.Residual.B15Macro.advanceBefore ds j := by
  induction j with
  | zero => simp [B15.Macro.Residual.B15Macro.advanceBefore]
  | succ j ih =>
    simp only [B15.Macro.Residual.B15Macro.advanceBefore, List.getElem?_cons_succ] at ih ⊢
    omega

private theorem ringFaceMasksGo_eq (k i pref : Nat) (w : List Nat) (acc : Array UInt32) :
    (DiskCovering.N26.Lower.NativeKernel.ringFaceMasksGo k i pref w acc).toList =
      acc.toList ++ (List.range w.length).map fun t =>
        Ring.Residual.B16Ring.Metric.encodeU32 (Classification.Uniform.triple ((pref + B15.Macro.Residual.B15Macro.advanceBefore w t) % 16)
          (16 + (i + t + k - 1) % k) (16 + (i + t))) := by
  induction w generalizing i pref acc with
  | nil => simp [DiskCovering.N26.Lower.NativeKernel.ringFaceMasksGo]
  | cons d rest ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.ringFaceMasksGo, ih, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [Array.toList_push, List.append_assoc, Nat.add_zero, B15.Macro.Residual.B15Macro.advanceBefore,
      faceMask3_eq_encodeU32, List.singleton_append]
    congr 1; congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, advanceBefore_cons_succ']
    have h1 : i + 1 + t = i + (t + 1) := by omega
    have h2 : pref + d + B15.Macro.Residual.B15Macro.advanceBefore rest t = pref + (d + B15.Macro.Residual.B15Macro.advanceBefore rest t) := by omega
    rw [h1, h2]

private theorem ringFaceMasks_toList (w : List Nat) :
    (DiskCovering.N26.Lower.NativeKernel.ringFaceMasks w).toList =
      (ringFaces (wordPins w)).map Ring.Residual.B16Ring.Metric.encodeU32 := by
  rw [DiskCovering.N26.Lower.NativeKernel.ringFaceMasks, ringFaceMasksGo_eq]
  simp only [List.nil_append, Nat.zero_add, ringFaces, wordPins,
    List.length_ofFn, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hiw : i < w.length := List.mem_range.mp hi
  dsimp only [Function.comp_apply]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hiw, ↓reduceDIte, Option.getD_some]
  rfl

private theorem filterCoreMasksAux_eq (c : Nat) (r : Nat) (hr : r ≤ 120) (acc : Array UInt32) :
    (DiskCovering.N26.Lower.NativeKernel.filterCoreMasksAux coreMasks120 c r acc).toList =
      acc.toList ++ (((List.finRange 120).drop (120 - r)).filter (fun i => c.testBit i.val)).map
        fun f => Ring.Residual.B16Ring.Metric.encodeU32 ((Uniform.Residual.B16Uniform.Census.triple f).image centerLabel) := by
  induction r generalizing acc with
  | zero =>
    have hnil : (List.finRange 120).drop 120 = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.filterCoreMasksAux, hnil]
  | succ r ih =>
    have hlt : 120 - (r + 1) < (List.finRange 120).length := by simp; omega
    have hdrop : (List.finRange 120).drop (120 - (r + 1)) =
        ⟨120 - (r + 1), by omega⟩ :: (List.finRange 120).drop (120 - r) := by
      rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
      congr 1; congr 1; omega
    rw [DiskCovering.N26.Lower.NativeKernel.filterCoreMasksAux, hdrop, ih (by omega)]
    let f : Uniform.Residual.B16Uniform.Census.Face := ⟨120 - (r + 1), by omega⟩
    have hf : f.val < coreMasks120.size := by
      rw [coreMasks120, Array.size_ofFn]
      exact f.isLt
    have h1 : coreMasks120.getD (120 - (r + 1)) 0 = coreMasks120[f.val] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hf, Option.getD_some]
    have hget : coreMasks120.getD (120 - (r + 1)) 0 =
        Ring.Residual.B16Ring.Metric.encodeU32 ((Uniform.Residual.B16Uniform.Census.triple f).image centerLabel) := by
      rw [h1]
      simp only [coreMasks120, Array.getElem_ofFn]
    by_cases hbit : c.testBit (120 - (r + 1)) = true
    · simp only [hbit, ↓reduceIte, hget, Array.toList_push, List.append_assoc, List.singleton_append]
      rw [List.filter_cons_of_pos (by simpa using hbit), List.map_cons]
    · simp only [eq_false hbit, ↓reduceIte]
      rw [List.filter_cons_of_neg (by simpa using hbit)]

private theorem filterCoreMasks_toList (c : Nat) :
    (DiskCovering.N26.Lower.NativeKernel.filterCoreMasks coreMasks120 c).toList =
      (coreFaces c).map Ring.Residual.B16Ring.Metric.encodeU32 := by
  rw [DiskCovering.N26.Lower.NativeKernel.filterCoreMasks, filterCoreMasksAux_eq c 120 (le_refl 120)]
  simp only [List.nil_append, Nat.sub_self, List.drop_zero, coreFaces, List.map_map]
  rfl

private theorem sectorFaceMasksGo_eq (i off : Nat) (ds : List Nat) (acc : Array UInt32) :
    (DiskCovering.N26.Lower.NativeKernel.sectorFaceMasksGo i off ds acc).toList =
      acc.toList ++ (sectorFaces i off ds).map Ring.Residual.B16Ring.Metric.encodeU32 := by
  induction ds generalizing off acc with
  | nil => simp [DiskCovering.N26.Lower.NativeKernel.sectorFaceMasksGo, sectorFaces]
  | cons w rest ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.sectorFaceMasksGo, ih]
    have hsf : sectorFaces i off (w :: rest) =
        (Classification.Uniform.triple (off % 16) ((off + w) % 16) (16 + i) ::
          (if w = 2 then [Classification.Uniform.triple (off % 16) ((off + 1) % 16) ((off + 2) % 16)] else [])) ++
        sectorFaces i (off + w) rest := by
      change ((List.finRange (rest.length + 1)).flatMap fun j : Fin (rest.length + 1) =>
        let x := off + B15.Macro.Residual.B15Macro.advanceBefore (w :: rest) j.val
        let v := (w :: rest)[j.val]
        Classification.Uniform.triple (x % 16) ((x + v) % 16) (16 + i) ::
          (if v = 2 then [Classification.Uniform.triple (x % 16) ((x + 1) % 16) ((x + 2) % 16)] else [])) = _
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      congr 1
      conv_rhs => unfold sectorFaces
      apply List.flatMap_congr
      intro j _
      simp only [Fin.val_succ, advanceBefore_cons_succ',
        List.getElem_cons_succ, Nat.add_assoc]
    rw [hsf, List.map_append]
    by_cases hw : w = 2
    · subst hw
      simp [faceMask3_eq_encodeU32, Array.toList_push, List.append_assoc]
    · have hwb : (w == 2) = false := beq_false_of_ne hw
      simp [hw, hwb, faceMask3_eq_encodeU32, Array.toList_push, List.append_assoc]

private theorem outerFaceMasksGo_eq (i off : Nat) (rs : List (List Nat)) (acc : Array UInt32) :
    (DiskCovering.N26.Lower.NativeKernel.outerFaceMasksGo i off rs acc).toList =
      acc.toList ++ ((List.finRange rs.length).flatMap fun t =>
        sectorFaces (i + t.val) (off + B15.Macro.Residual.B15Macro.advanceBefore (rs.map List.sum) t.val) rs[t.val]).map
          Ring.Residual.B16Ring.Metric.encodeU32 := by
  induction rs generalizing i off acc with
  | nil => simp [DiskCovering.N26.Lower.NativeKernel.outerFaceMasksGo]
  | cons ds rest ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.outerFaceMasksGo, ih, sectorFaceMasksGo_eq]
    conv_rhs =>
      arg 2; arg 2
      change (List.finRange (rest.length + 1)).flatMap fun t : Fin (rest.length + 1) =>
        sectorFaces (i + t.val) (off + B15.Macro.Residual.B15Macro.advanceBefore ((ds :: rest).map List.sum) t.val)
          (ds :: rest)[t.val]
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [List.map_append]
    simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero,
      List.append_assoc, Fin.val_succ, List.getElem_cons_succ, List.map_cons,
      advanceBefore_cons_succ']
    have hadv0 : B15.Macro.Residual.B15Macro.advanceBefore (ds.sum :: rest.map List.sum) 0 = 0 := rfl
    rw [hadv0, Nat.add_zero]
    congr 1; congr 1
    apply congrArg (List.map Ring.Residual.B16Ring.Metric.encodeU32)
    apply List.flatMap_congr
    intro t _
    have h1 : i + 1 + t.val = i + (t.val + 1) := by omega
    have h2 : off + ds.sum + B15.Macro.Residual.B15Macro.advanceBefore (rest.map List.sum) t.val =
        off + (ds.sum + B15.Macro.Residual.B15Macro.advanceBefore (rest.map List.sum) t.val) := by omega
    rw [h1, h2]

private theorem outerFaceMasks_toList (rs : List (List Nat)) :
    (DiskCovering.N26.Lower.NativeKernel.outerFaceMasks rs).toList = (outerFaces rs).map Ring.Residual.B16Ring.Metric.encodeU32 := by
  rw [DiskCovering.N26.Lower.NativeKernel.outerFaceMasks, outerFaceMasksGo_eq]
  simp only [List.nil_append, Nat.zero_add]
  rfl

private theorem networkMasks_eq (r : Fan) (c : Nat) :
    DiskCovering.N26.Lower.NativeKernel.networkMasks coreMasks120 r c = ((network r c).map Ring.Residual.B16Ring.Metric.encodeU32).toArray := by
  apply Array.ext'
  rw [DiskCovering.N26.Lower.NativeKernel.networkMasks, Array.toList_append, Array.toList_append,
    ringFaceMasks_toList, filterCoreMasks_toList, outerFaceMasks_toList,
    List.toList_toArray, network, centralNet, List.map_append, List.map_append]

private theorem arrayContainsU32Aux_eq (arr : Array UInt32) (x : UInt32) (r : Nat) (hr : r ≤ arr.size) :
    DiskCovering.N26.Lower.NativeKernel.arrayContainsU32Aux arr x r = decide (x ∈ arr.toList.drop (arr.size - r)) := by
  induction r with
  | zero =>
    have hnil : arr.toList.drop arr.size = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.arrayContainsU32Aux, hnil]
  | succ r ih =>
    have hlt : arr.size - (r + 1) < arr.toList.length := by simp; omega
    have hlt' : arr.size - (r + 1) < arr.size := by omega
    have hdrop : arr.toList.drop (arr.size - (r + 1)) =
        arr[arr.size - (r + 1)] :: arr.toList.drop (arr.size - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp only [Array.getElem_toList]
      congr 1; rw [show arr.size - (r + 1) + 1 = arr.size - r by omega]
    have hget : arr.getD (arr.size - (r + 1)) 0 = arr[arr.size - (r + 1)] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
    rw [DiskCovering.N26.Lower.NativeKernel.arrayContainsU32Aux, hdrop, hget, ih (by omega)]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

private theorem arrayAllContainedAux_eq (need haveArr : Array UInt32) (r : Nat) (hr : r ≤ need.size) :
    DiskCovering.N26.Lower.NativeKernel.arrayAllContainedAux need haveArr r =
      (need.toList.drop (need.size - r)).all fun x => decide (x ∈ haveArr.toList) := by
  induction r with
  | zero =>
    have hnil : need.toList.drop need.size = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.arrayAllContainedAux, hnil]
  | succ r ih =>
    have hlt : need.size - (r + 1) < need.toList.length := by simp; omega
    have hlt' : need.size - (r + 1) < need.size := by omega
    have hdrop : need.toList.drop (need.size - (r + 1)) =
        need[need.size - (r + 1)] :: need.toList.drop (need.size - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp only [Array.getElem_toList]
      congr 1; rw [show need.size - (r + 1) + 1 = need.size - r by omega]
    have hget : need.getD (need.size - (r + 1)) 0 = need[need.size - (r + 1)] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
    rw [DiskCovering.N26.Lower.NativeKernel.arrayAllContainedAux, hdrop, List.all_cons, hget,
      DiskCovering.N26.Lower.NativeKernel.arrayContainsU32, arrayContainsU32Aux_eq haveArr _ haveArr.size (le_refl _),
      Nat.sub_self, List.drop_zero, ih (by omega)]

private theorem arrayAllContained_eq_faces (xs ys : Ring.Residual.B16Ring.Metric.Faces) :
    DiskCovering.N26.Lower.NativeKernel.arrayAllContained (xs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray (ys.map Ring.Residual.B16Ring.Metric.encodeU32).toArray =
      xs.all (fun f => decide (f ∈ ys)) := by
  rw [DiskCovering.N26.Lower.NativeKernel.arrayAllContained, arrayAllContainedAux_eq _ _ _ (le_refl _),
    Nat.sub_self, List.drop_zero, List.toList_toArray, List.toList_toArray, List.all_map]
  have hfn : (fun f => decide (Ring.Residual.B16Ring.Metric.encodeU32 f ∈ ys.map Ring.Residual.B16Ring.Metric.encodeU32)) =
      (fun f => decide (f ∈ ys)) := by
    funext f
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.mem_map]
    exact ⟨fun ⟨y, hy, he⟩ => encodeU32_injective he ▸ hy, fun hf => ⟨f, hf, rfl⟩⟩
  simpa only [Function.comp_def] using congrArg (xs.all) hfn

private theorem endMask_eq_encodeU32 (i : Anchor) :
    DiskCovering.N26.Lower.NativeKernel.endMask i.val = Ring.Residual.B16Ring.Metric.encodeU32 (Ring.Residual.B16Ring.Metric.ends i) := by
  have hrot : (finRotate 16 i).val = (i.val + 1) % 16 := by fin_cases i <;> decide
  apply u32_ext_testBit
  intro k
  have h1 : i.val < 26 := by have := i.isLt; omega
  have h2 : (i.val + 1) % 16 < 26 := by
    have := Nat.mod_lt (i.val + 1) (by decide : 0 < 16); omega
  rw [DiskCovering.N26.Lower.NativeKernel.endMask, UInt32.toNat_or, Nat.testBit_or,
    u32_shl26_toNat _ h1, u32_shl26_toNat _ h2,
    Nat.testBit_two_pow, Nat.testBit_two_pow, encodeU32_testBit]
  by_cases hk : k < 26
  · simp only [hk, ↓reduceDIte]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, Ring.Residual.B16Ring.Metric.ends, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    have hm1 : (modCenter i.val).val = i.val := by change i.val % 26 = i.val; omega
    have hm2 : (modCenter (finRotate 16 i).val).val = (i.val + 1) % 16 := by
      change (finRotate 16 i).val % 26 = (i.val + 1) % 16; rw [hrot]; omega
    rw [hm1, hm2]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  · simp only [hk, ↓reduceDIte]
    have hn1 : i.val ≠ k := by omega
    have hn2 : (i.val + 1) % 16 ≠ k := by omega
    simp [hn1, hn2]

private theorem groups_encodeU32_toList (fs : Ring.Residual.B16Ring.Metric.Faces) :
    ((fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16).toList =
      (Ring.Residual.B16Ring.Metric.groups fs).map Ring.Residual.B16Ring.Metric.encodeU32 := by
  rw [Array.toList_append, List.toList_toArray, Ring.Residual.B16Ring.Metric.groups, List.map_append]
  congr 1

private theorem buildAdj26_getD (gs : Array UInt32) (v : Center) :
    (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD v.val 0 =
      gs.toList.foldl (fun a g => if (g &&& ((1 : UInt32) <<< v.val.toUInt32)) != 0 then a ||| g else a) 0 := by
  have hv : v.val < (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).size := by
    rw [DiskCovering.N26.Lower.NativeKernel.buildAdj26, Array.size_ofFn]
    exact v.isLt
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hv, Option.getD_some]
  simp only [DiskCovering.N26.Lower.NativeKernel.buildAdj26, Array.getElem_ofFn, Array.foldl_toList]

private theorem buildAdj26_testBit (fs : Ring.Residual.B16Ring.Metric.Faces) (v : Center) (k : Nat) :
    let gs := (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16
    ((DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD v.val 0).toNat.testBit k =
      if h : k < 26 then
        (Ring.Residual.B16Ring.Metric.groups fs).any fun e => decide (v ∈ e ∧ (⟨k, h⟩ : Center) ∈ e)
      else false := by
  intro gs
  rw [buildAdj26_getD, groups_encodeU32_toList fs]
  have hfold : ∀ (es : Ring.Residual.B16Ring.Metric.Faces) (acc : UInt32),
      ((es.map Ring.Residual.B16Ring.Metric.encodeU32).foldl
        (fun a g => if (g &&& ((1 : UInt32) <<< v.val.toUInt32)) != 0 then a ||| g else a) acc).toNat.testBit k =
      (acc.toNat.testBit k ||
        if h : k < 26 then es.any fun e => decide (v ∈ e ∧ (⟨k, h⟩ : Center) ∈ e) else false) := by
    intro es
    induction es with
    | nil =>
      intro acc
      split <;> simp
    | cons e rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, ih]
      have hvbit : ((Ring.Residual.B16Ring.Metric.encodeU32 e &&& ((1 : UInt32) <<< v.val.toUInt32)) != 0) = decide (v ∈ e) := by
        rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
        constructor
        · intro hne
          by_contra hnot
          apply hne
          apply u32_ext_testBit
          intro t
          rw [UInt32.toNat_and, Nat.testBit_and, encodeU32_testBit,
            u32_shl26_toNat v.val v.isLt, Nat.testBit_two_pow, UInt32.toNat_zero, Nat.zero_testBit]
          by_cases htv : v.val = t
          · subst htv
            simp [v.isLt, hnot]
          · simp [htv]
        · intro hve h0
          have h := congrArg (fun u : UInt32 => u.toNat.testBit v.val) h0
          rw [UInt32.toNat_and, Nat.testBit_and, encodeU32_testBit,
            u32_shl26_toNat v.val v.isLt, Nat.testBit_two_pow] at h
          simp only [v.isLt, ↓reduceDIte, hve, decide_true, Bool.true_and,
            UInt32.toNat_zero, Nat.zero_testBit] at h
          cases h
      rw [hvbit]
      by_cases hve : v ∈ e
      · simp only [hve, decide_true, ↓reduceIte, UInt32.toNat_or, Nat.testBit_or, encodeU32_testBit]
        by_cases hk : k < 26
        · simp only [hk, ↓reduceDIte, List.any_cons, hve, true_and, Bool.or_assoc]
        · simp only [hk, ↓reduceDIte, Bool.or_false]
      · simp only [hve, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k < 26
        · simp only [hk, ↓reduceDIte, List.any_cons, hve, false_and, decide_false, Bool.false_or]
        · simp only [hk, ↓reduceDIte]
  rw [hfold (Ring.Residual.B16Ring.Metric.groups fs) 0]
  simp only [UInt32.toNat_zero, Nat.zero_testBit, Bool.false_or]

private theorem adj_bit_eq_beside (fs : Ring.Residual.B16Ring.Metric.Faces) (a b : Center) :
    let gs := (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16
    (((DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD a.val 0 &&& ((1 : UInt32) <<< b.val.toUInt32)) != 0) =
      CorePaths.Residual.B16CorePaths.beside fs a b := by
  intro gs
  rw [Bool.eq_iff_iff, bne_iff_ne]
  constructor
  · intro hne
    by_contra hnot
    have hbf : CorePaths.Residual.B16CorePaths.beside fs a b = false := Bool.eq_false_iff.mpr hnot
    apply hne
    apply u32_ext_testBit
    intro t
    rw [UInt32.toNat_and, Nat.testBit_and, buildAdj26_testBit fs a t,
      u32_shl26_toNat b.val b.isLt, Nat.testBit_two_pow, UInt32.toNat_zero, Nat.zero_testBit]
    by_cases htb : b.val = t
    · subst htb
      simp only [b.isLt, ↓reduceDIte, decide_true, Bool.and_true]
      exact hbf
    · simp [htb]
  · intro hbes h0
    have h := congrArg (fun u : UInt32 => u.toNat.testBit b.val) h0
    rw [UInt32.toNat_and, Nat.testBit_and, buildAdj26_testBit fs a b.val,
      u32_shl26_toNat b.val b.isLt, Nat.testBit_two_pow, UInt32.toNat_zero, Nat.zero_testBit] at h
    simp only [b.isLt, ↓reduceDIte, decide_true, Bool.and_true] at h
    have hbes' : (Ring.Residual.B16Ring.Metric.groups fs).any (fun e => decide (a ∈ e ∧ b ∈ e)) = true := hbes
    exact Bool.false_ne_true (h.symm.trans hbes')

private theorem adj_and_eq_two (fs : Ring.Residual.B16Ring.Metric.Faces) (a b : Center) :
    let gs := (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16
    (((DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD a.val 0 &&&
      (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD b.val 0) != 0) =
      (List.finRange 26).any fun z => CorePaths.Residual.B16CorePaths.beside fs a z && CorePaths.Residual.B16CorePaths.beside fs z b := by
  intro gs
  rw [Bool.eq_iff_iff, bne_iff_ne, List.any_eq_true]
  constructor
  · intro hne
    have hnat : ((DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD a.val 0 &&&
        (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD b.val 0).toNat ≠ 0 := fun h0 =>
      hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0)))
    have hex : ∃ k, ((DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD a.val 0 &&&
        (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs).getD b.val 0).toNat.testBit k = true := by
      by_contra hall
      push Not at hall
      apply hnat
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr (hall k)
    obtain ⟨k, hk⟩ := hex
    rw [UInt32.toNat_and, Nat.testBit_and, buildAdj26_testBit fs a k,
      buildAdj26_testBit fs b k] at hk
    by_cases hk26 : k < 26
    · simp only [hk26, ↓reduceDIte, Bool.and_eq_true] at hk
      refine ⟨⟨k, hk26⟩, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hk.1, ?_⟩⟩
      unfold CorePaths.Residual.B16CorePaths.beside
      rw [List.any_eq_true]
      obtain ⟨e, he, hab⟩ := List.any_eq_true.mp hk.2
      exact ⟨e, he, decide_eq_true (of_decide_eq_true hab).symm⟩
    · simp [hk26] at hk
  · rintro ⟨z, _, hz⟩ h0
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hz
    have h := congrArg (fun u : UInt32 => u.toNat.testBit z.val) h0
    rw [UInt32.toNat_and, Nat.testBit_and, buildAdj26_testBit fs a z.val,
      buildAdj26_testBit fs b z.val, UInt32.toNat_zero, Nat.zero_testBit] at h
    simp only [z.isLt, ↓reduceDIte] at h
    have h2' : (Ring.Residual.B16Ring.Metric.groups fs).any (fun e => decide (b ∈ e ∧ z ∈ e)) = true := by
      unfold CorePaths.Residual.B16CorePaths.beside at h2
      rw [List.any_eq_true] at h2 ⊢
      obtain ⟨e, he, hzb⟩ := h2
      exact ⟨e, he, decide_eq_true (of_decide_eq_true hzb).symm⟩
    have h1' : (Ring.Residual.B16Ring.Metric.groups fs).any (fun e => decide (a ∈ e ∧ z ∈ e)) = true := h1
    rw [h1', h2'] at h
    cases h

private theorem closeBit_eq_close (fs : Ring.Residual.B16Ring.Metric.Faces) (a b : Center) (far : Bool) :
    let gs := (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16
    DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) a.val b.val far =
      CorePaths.Residual.B16CorePaths.close fs a b far := by
  intro gs
  unfold DiskCovering.N26.Lower.NativeKernel.closeBit CorePaths.Residual.B16CorePaths.close
  dsimp only
  rw [adj_bit_eq_beside fs a b, adj_and_eq_two fs a b]

private theorem closeBit_true_eq_two (fs : Ring.Residual.B16Ring.Metric.Faces) (a b : Center) :
    let gs := (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16
    DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) a.val b.val true =
      (List.finRange 26).any fun z => TrialWindows.Residual.B16TrialWindows.joined fs a z && TrialWindows.Residual.B16TrialWindows.joined fs z b := by
  intro gs
  dsimp only [gs]
  rw [closeBit_eq_close fs a b true]
  unfold CorePaths.Residual.B16CorePaths.close
  simp only [Bool.true_and]
  change (CorePaths.Residual.B16CorePaths.beside fs a b ||
      (List.finRange 26).any fun z => CorePaths.Residual.B16CorePaths.beside fs a z && CorePaths.Residual.B16CorePaths.beside fs z b) =
    (List.finRange 26).any fun z => CorePaths.Residual.B16CorePaths.beside fs a z && CorePaths.Residual.B16CorePaths.beside fs z b
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  refine ⟨?_, Or.inr⟩
  rintro (h | h)
  · rw [List.any_eq_true]
    refine ⟨a, List.mem_finRange a, Bool.and_eq_true_iff.mpr ⟨?_, h⟩⟩
    obtain ⟨e, he, hab⟩ := List.any_eq_true.mp h
    have ha := (of_decide_eq_true hab).1
    exact List.any_eq_true.mpr ⟨e, he, decide_eq_true ⟨ha, ha⟩⟩
  · exact h

private theorem checkEdgesCloseAux_eq (adj : Array UInt32) (edges : Array (Nat × Nat × Bool))
    (r : Nat) (hr : r ≤ edges.size) :
    DiskCovering.N26.Lower.NativeKernel.checkEdgesCloseAux adj edges r =
      (edges.toList.drop (edges.size - r)).all fun e =>
        DiskCovering.N26.Lower.NativeKernel.closeBit adj e.1 e.2.1 e.2.2 := by
  induction r with
  | zero =>
    have hnil : edges.toList.drop edges.size = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.checkEdgesCloseAux, hnil]
  | succ r ih =>
    have hlt : edges.size - (r + 1) < edges.toList.length := by simp; omega
    have hlt' : edges.size - (r + 1) < edges.size := by omega
    have hdrop : edges.toList.drop (edges.size - (r + 1)) =
        edges[edges.size - (r + 1)] :: edges.toList.drop (edges.size - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp only [Array.getElem_toList]
      congr 1; rw [show edges.size - (r + 1) + 1 = edges.size - r by omega]
    have hget : edges.getD (edges.size - (r + 1)) (0, 0, false) = edges[edges.size - (r + 1)] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
    rw [DiskCovering.N26.Lower.NativeKernel.checkEdgesCloseAux, hdrop, List.all_cons, hget, ih (by omega)]

private theorem pathFits_eq (q : CorePaths.Residual.B16CorePaths.Price) (fs : Ring.Residual.B16Ring.Metric.Faces) :
    (q.base.packet.paid.all (fun v => cornerOK q.base.packet v.2) &&
      DiskCovering.N26.Lower.NativeKernel.arrayAllContained (q.base.packet.faces.map Ring.Residual.B16Ring.Metric.encodeU32).toArray
        (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray &&
      DiskCovering.N26.Lower.NativeKernel.checkEdgesClose
        (DiskCovering.N26.Lower.NativeKernel.buildAdj26 ((fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16))
        (q.extra.map fun e => (e.2.1.val, e.2.2.1.val, e.2.2.2)).toArray) =
      q.fits fs := by
  unfold CorePaths.Residual.B16CorePaths.Price.fits present
  rw [arrayAllContained_eq_faces, DiskCovering.N26.Lower.NativeKernel.checkEdgesClose,
    checkEdgesCloseAux_eq _ _ _ (le_refl _), Nat.sub_self, List.drop_zero,
    List.toList_toArray, List.all_map]
  have hitems : ((List.finRange q.items.size).all fun i => q.partOK fs q.items[i].2) =
      (q.list.all fun x => q.partOK fs x.2) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      have hidx' : idx < q.items.size := by simpa [CorePaths.Residual.B16CorePaths.Price.items] using hidx
      have hq := h ⟨idx, hidx'⟩ (List.mem_finRange _)
      simpa [CorePaths.Residual.B16CorePaths.Price.items] using hq
    · intro h i _
      have hi : i.val < q.list.length := by simpa [CorePaths.Residual.B16CorePaths.Price.items] using i.isLt
      have hq := h q.list[i.val] (List.getElem_mem hi)
      rw [Fin.getElem_fin]
      simpa [CorePaths.Residual.B16CorePaths.Price.items, List.getElem_toArray] using hq
  rw [hitems, CorePaths.Residual.B16CorePaths.Price.list, List.all_append, List.all_append,
    List.all_map, List.all_map, List.all_cons, List.all_nil, Bool.and_true]
  change (q.base.packet.paid.all (fun v => cornerOK q.base.packet v.2) &&
      q.base.packet.faces.all (fun f => decide (f ∈ fs)) &&
      q.extra.all (fun e => DiskCovering.N26.Lower.NativeKernel.closeBit
        (DiskCovering.N26.Lower.NativeKernel.buildAdj26 ((fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16))
        e.2.1.val e.2.2.1.val e.2.2.2)) =
    (q.base.packet.faces.all (fun f => decide (f ∈ fs)) &&
      (q.base.packet.paid.all (fun v => cornerOK q.base.packet v.2) &&
        q.extra.all (fun e => CorePaths.Residual.B16CorePaths.close fs e.2.1 e.2.2.1 e.2.2.2) && true))
  have hextra : (fun e : Nat × Center × Center × Bool => DiskCovering.N26.Lower.NativeKernel.closeBit
      (DiskCovering.N26.Lower.NativeKernel.buildAdj26 ((fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16))
      e.2.1.val e.2.2.1.val e.2.2.2) =
      (fun e : Nat × Center × Center × Bool => CorePaths.Residual.B16CorePaths.close fs e.2.1 e.2.2.1 e.2.2.2) := by
    funext e
    exact closeBit_eq_close fs e.2.1 e.2.2.1 e.2.2.2
  rw [hextra, Bool.and_true]
  cases q.base.packet.paid.all (fun v => cornerOK q.base.packet v.2) <;>
    cases q.base.packet.faces.all (fun f => decide (f ∈ fs)) <;>
    cases q.extra.all (fun e => CorePaths.Residual.B16CorePaths.close fs e.2.1 e.2.2.1 e.2.2.2) <;> rfl

private theorem ballsForAnchor_2_1 (gs : Array UInt32) (n : Nat) :
    (DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs n).2.1 =
      DiskCovering.N26.Lower.NativeKernel.ballStep gs (DiskCovering.N26.Lower.NativeKernel.endMask n) := rfl

private theorem ball_one_eq (fs : Ring.Residual.B16Ring.Metric.Faces) (i : Anchor) :
    Ring.Residual.B16Ring.Metric.ball fs i 1 =
      Ring.Residual.B16Ring.Metric.ends i ∪ ((Ring.Residual.B16Ring.Metric.groups fs).filter (fun e => decide ((Ring.Residual.B16Ring.Metric.ends i ∩ e).Nonempty))).foldl (· ∪ ·) ∅ := rfl

private theorem ballsForAnchor_ball1_bit (fs : Ring.Residual.B16Ring.Metric.Faces) (v : Center) (i : Anchor) :
    let gs := (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16
    (((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs i.val).2.1 &&& ((1 : UInt32) <<< v.val.toUInt32)) != 0) =
      decide (v ∈ Ring.Residual.B16Ring.Metric.ball fs i 1) := by
  intro gs
  have hstep : ∀ (u : UInt32) (S : Finset Center),
      (∀ k, u.toNat.testBit k = if h : k < 26 then decide (⟨k, h⟩ ∈ S) else false) →
      ∀ k, (DiskCovering.N26.Lower.NativeKernel.ballStep gs u).toNat.testBit k =
        if h : k < 26 then
          decide (⟨k, h⟩ ∈ S ∪ ((Ring.Residual.B16Ring.Metric.groups fs).filter (fun e => decide ((S ∩ e).Nonempty))).foldl (· ∪ ·) ∅)
        else false := by
    intro u S hS k
    unfold DiskCovering.N26.Lower.NativeKernel.ballStep
    rw [← Array.foldl_toList, groups_encodeU32_toList fs]
    have hfold : ∀ (es : Ring.Residual.B16Ring.Metric.Faces) (acc : UInt32) (T : Finset Center),
        (∀ t, acc.toNat.testBit t = if h : t < 26 then decide (⟨t, h⟩ ∈ T) else false) →
        ((es.map Ring.Residual.B16Ring.Metric.encodeU32).foldl
          (fun a g => if (u &&& g) != 0 then a ||| g else a) acc).toNat.testBit k =
        if h : k < 26 then
          decide (⟨k, h⟩ ∈ (es.filter (fun e => decide ((S ∩ e).Nonempty))).foldl (· ∪ ·) T)
        else false := by
      intro es
      induction es with
      | nil => intro acc T hT; exact hT k
      | cons e rest ih =>
        intro acc T hT
        have hmeet : ((u &&& Ring.Residual.B16Ring.Metric.encodeU32 e) != 0) = decide ((S ∩ e).Nonempty) := by
          rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
          constructor
          · intro hne
            have hnat : (u &&& Ring.Residual.B16Ring.Metric.encodeU32 e).toNat ≠ 0 := fun h0 =>
              hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0)))
            have hex : ∃ t, (u &&& Ring.Residual.B16Ring.Metric.encodeU32 e).toNat.testBit t = true := by
              by_contra hall; push Not at hall; apply hnat; apply Nat.eq_of_testBit_eq
              intro t; rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall t)
            obtain ⟨t, ht⟩ := hex
            rw [UInt32.toNat_and, Nat.testBit_and, hS t, encodeU32_testBit] at ht
            by_cases ht26 : t < 26
            · simp only [ht26, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at ht
              exact ⟨⟨t, ht26⟩, Finset.mem_inter.mpr ht⟩
            · simp [ht26] at ht
          · rintro ⟨x, hx⟩ h0
            obtain ⟨hxs, hxe⟩ := Finset.mem_inter.mp hx
            have ht := congrArg (fun w : UInt32 => w.toNat.testBit x.val) h0
            rw [UInt32.toNat_and, Nat.testBit_and, hS x.val, encodeU32_testBit] at ht
            simp only [x.isLt, ↓reduceDIte, hxs, hxe, decide_true, Bool.true_and,
              UInt32.toNat_zero, Nat.zero_testBit] at ht
            cases ht
        simp only [List.map_cons, List.foldl_cons, List.filter_cons, hmeet]
        split
        · apply ih (acc ||| Ring.Residual.B16Ring.Metric.encodeU32 e) (T ∪ e)
          intro t
          rw [UInt32.toNat_or, Nat.testBit_or, hT t, encodeU32_testBit]
          by_cases ht : t < 26
          · simp only [ht, ↓reduceDIte]
            rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
              decide_eq_true_eq, Finset.mem_union]
          · simp [ht]
        · exact ih acc T hT
    have hunion : ∀ (es : Ring.Residual.B16Ring.Metric.Faces) (T : Finset Center),
        es.foldl (· ∪ ·) T = T ∪ es.foldl (· ∪ ·) ∅ := by
      intro es
      induction es with
      | nil => intro T; simp
      | cons e rest ih =>
        intro T
        simp only [List.foldl_cons, ih (T ∪ e), Finset.empty_union, ih e, Finset.union_assoc]
    rw [hfold (Ring.Residual.B16Ring.Metric.groups fs) u S hS, hunion]
  have h0 : ∀ k, (DiskCovering.N26.Lower.NativeKernel.endMask i.val).toNat.testBit k =
      if h : k < 26 then decide (⟨k, h⟩ ∈ Ring.Residual.B16Ring.Metric.ends i) else false := by
    intro k
    rw [endMask_eq_encodeU32 i, encodeU32_testBit]
  have h1 := hstep (DiskCovering.N26.Lower.NativeKernel.endMask i.val) (Ring.Residual.B16Ring.Metric.ends i) h0
  rw [ballsForAnchor_2_1]
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro hne
    by_contra hnot
    rw [ball_one_eq] at hnot
    apply hne
    apply u32_ext_testBit
    intro t
    rw [UInt32.toNat_and, Nat.testBit_and, h1 t, u32_shl26_toNat v.val v.isLt,
      Nat.testBit_two_pow, UInt32.toNat_zero, Nat.zero_testBit]
    by_cases htv : v.val = t
    · subst htv
      simp only [v.isLt, ↓reduceDIte, decide_true, Bool.and_true]
      exact decide_eq_false hnot
    · simp [htv]
  · intro hv h0'
    rw [ball_one_eq] at hv
    have ht := congrArg (fun w : UInt32 => w.toNat.testBit v.val) h0'
    rw [UInt32.toNat_and, Nat.testBit_and, h1 v.val, u32_shl26_toNat v.val v.isLt,
      Nat.testBit_two_pow, UInt32.toNat_zero, Nat.zero_testBit] at ht
    simp only [v.isLt, ↓reduceDIte, hv, decide_true, Bool.and_true] at ht
    cases ht

private theorem and_pull_2 (x c p f e : Bool) :
    (x && (c && p && f && e)) = (c && (x && p) && f && e) := by
  cases x <;> cases c <;> cases p <;> cases f <;> cases e <;> rfl

private theorem and_pull_3 (x c p f e : Bool) :
    (x && (c && p && f && e)) = (c && p && (x && f) && e) := by
  cases x <;> cases c <;> cases p <;> cases f <;> cases e <;> rfl

private theorem and_pull_4 (x c p f e : Bool) :
    (x && (c && p && f && e)) = (c && p && f && (x && e)) := by
  cases x <;> cases c <;> cases p <;> cases f <;> cases e <;> rfl

private theorem fitsNet_eq (s : TrialWindows.Residual.B16TrialWindows.System) (w : List Nat) (fs : Ring.Residual.B16Ring.Metric.Faces) :
    (encodeWindow s).fitsNet w (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray = s.fits w fs := by
  unfold FastWindow.fitsNet encodeWindow TrialWindows.Residual.B16TrialWindows.System.fits
  dsimp only
  have hM : DiskCovering.N26.Lower.NativeKernel.metricClosed (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray = Ring.Residual.B16Ring.Metric.closed fs := by
    change Ring.Residual.B16Ring.Metric.closedNative fs = Ring.Residual.B16Ring.Metric.closed fs
    rw [Ring.Residual.B16Ring.Metric.closed_eq_native]
  rw [hM, arrayAllContained_eq_faces]
  set M := Ring.Residual.B16Ring.Metric.closed fs
  set gs := (fs.map Ring.Residual.B16Ring.Metric.encodeU32).toArray ++ DiskCovering.N26.Lower.NativeKernel.endMasks16
  set bWord := (s.word == w)
  set bPres := present s.packet fs
  set bBands := (List.finRange 16).all fun i =>
    let p := (s.band i).pin
    decide (p.mid - p.width ≤ Ring.Residual.B16Ring.Metric.lowerAngle M i ∧ Ring.Residual.B16Ring.Metric.upperAngle M i ≤ p.mid + p.width)
  have hrowsSplit : s.rows.toList.all (fun r => r.1.fits s.packet fs M) =
      ((s.rows.toList.all fun r => match r.1 with
          | .rod (.corner j v) _ => cornerOK s.packet (.corner j v) | _ => true) &&
       ((s.rows.toList.filterMap fun r => match r.1 with
          | .pair i j t => some (i, j, t) | _ => none).toArray.all fun t =>
          decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B := 16) Ring.Residual.B16Ring.Metric.D0 M t.1 t.2.1 ≤ t.2.2)) &&
       ((s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.fan v i) _ => some (v.val, i.val) | _ => none).toArray.all fun f =>
          ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs f.2).2.1 &&& ((1 : UInt32) <<< f.1.toUInt32)) != 0) &&
       ((s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.edge c d) _ => some (c.val, d.val, false)
          | .rod (.two c d) _ => some (c.val, d.val, true)
          | _ => none).toArray.all fun e =>
          DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) e.1 e.2.1 e.2.2)) := by
    simp only [List.all_toArray]
    have hloop : ∀ xs : List (TrialWindows.Residual.B16TrialWindows.Form × Nat),
        xs.all (fun r => r.1.fits s.packet fs M) =
        ((xs.all fun r => match r.1 with
            | .rod (.corner j v) _ => cornerOK s.packet (.corner j v) | _ => true) &&
         ((xs.filterMap fun r => match r.1 with
            | .pair i j t => some (i, j, t) | _ => none).all fun t =>
            decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B := 16) Ring.Residual.B16Ring.Metric.D0 M t.1 t.2.1 ≤ t.2.2)) &&
         ((xs.filterMap fun r => match r.1 with
            | .rod (.fan v i) _ => some (v.val, i.val) | _ => none).all fun f =>
            ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs f.2).2.1 &&& ((1 : UInt32) <<< f.1.toUInt32)) != 0) &&
         ((xs.filterMap fun r => match r.1 with
            | .rod (.edge c d) _ => some (c.val, d.val, false)
            | .rod (.two c d) _ => some (c.val, d.val, true)
            | _ => none).all fun e =>
            DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) e.1 e.2.1 e.2.2)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        rcases x with ⟨form, wt⟩
        simp only [List.all_cons, ih]
        cases form with
        | rod link axis =>
          cases link with
          | pin i b => simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, TrialWindows.Residual.B16TrialWindows.Link.ok, List.filterMap_cons, Bool.true_and]
          | corner j v =>
            simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, TrialWindows.Residual.B16TrialWindows.Link.ok, List.filterMap_cons,
              Bool.and_assoc]
          | fan v i =>
            simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, TrialWindows.Residual.B16TrialWindows.Link.ok, List.filterMap_cons, List.all_cons]
            rw [ballsForAnchor_ball1_bit fs v i]
            exact and_pull_3 _ _ _ _ _
          | edge c d =>
            simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, TrialWindows.Residual.B16TrialWindows.Link.ok, List.filterMap_cons, List.all_cons]
            have he := closeBit_eq_close fs c d false
            have he' : DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) c.val d.val false =
                TrialWindows.Residual.B16TrialWindows.joined fs c d := by
              simpa [CorePaths.Residual.B16CorePaths.close, CorePaths.Residual.B16CorePaths.beside, TrialWindows.Residual.B16TrialWindows.joined] using he
            rw [he']
            exact and_pull_4 _ _ _ _ _
          | two c d =>
            simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, TrialWindows.Residual.B16TrialWindows.Link.ok, List.filterMap_cons, List.all_cons]
            rw [closeBit_true_eq_two fs c d]
            exact and_pull_4 _ _ _ _ _
        | band _ _ => simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, List.filterMap_cons, Bool.true_and]
        | pair i j t =>
          simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, List.filterMap_cons, List.all_cons]
          exact and_pull_2 _ _ _ _ _
        | total _ => simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, List.filterMap_cons, Bool.true_and]
        | deep _ => simp only [TrialWindows.Residual.B16TrialWindows.Form.fits, List.filterMap_cons, Bool.true_and]
    exact hloop s.rows.toList
  have hedges : ∀ edges : Array (Nat × Nat × Bool),
      DiskCovering.N26.Lower.NativeKernel.checkEdgesClose (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) edges =
      (edges.all fun e =>
        DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) e.1 e.2.1 e.2.2) := by
    intro edges
    rw [DiskCovering.N26.Lower.NativeKernel.checkEdgesClose, checkEdgesCloseAux_eq _ _ _ (le_refl _),
      Nat.sub_self, List.drop_zero, List.all_toArray, List.toList_toArray]
  rw [hrowsSplit, hedges _]
  have hEmptyFans : ∀ (arr : Array (Nat × Nat)) (p : Nat × Nat → Bool),
      arr.isEmpty = true → arr.all p = true := by
    intro arr p hemp
    rw [Array.isEmpty_iff] at hemp
    simp [hemp]
  have hEmptyEdges : ∀ (arr : Array (Nat × Nat × Bool)) (p : Nat × Nat × Bool → Bool),
      arr.isEmpty = true → arr.all p = true := by
    intro arr p hemp
    rw [Array.isEmpty_iff] at hemp
    simp [hemp]
  change (if !(bWord &&
      (s.rows.toList.all fun r => match r.1 with
        | .rod (.corner j v) _ => cornerOK s.packet (.corner j v) | _ => true) &&
      bPres) then false
    else if !bBands then false
    else if !((s.rows.toList.filterMap fun r => match r.1 with
        | .pair i j t => some (i, j, t) | _ => none).toArray.all fun t =>
        decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B := 16) Ring.Residual.B16Ring.Metric.D0 M t.1 t.2.1 ≤ t.2.2)) then false
    else if (s.rows.toList.filterMap fun r => match r.1 with
        | .rod (.fan v i) _ => some (v.val, i.val) | _ => none).toArray.isEmpty &&
        (s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.edge c d) _ => some (c.val, d.val, false)
          | .rod (.two c d) _ => some (c.val, d.val, true)
          | _ => none).toArray.isEmpty then true
    else
      ((s.rows.toList.filterMap fun r => match r.1 with
        | .rod (.fan v i) _ => some (v.val, i.val) | _ => none).toArray.all fun f =>
        ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs f.2).2.1 &&& ((1 : UInt32) <<< f.1.toUInt32)) != 0) &&
      ((s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.edge c d) _ => some (c.val, d.val, false)
          | .rod (.two c d) _ => some (c.val, d.val, true)
          | _ => none).toArray.isEmpty ||
        ((s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.edge c d) _ => some (c.val, d.val, false)
          | .rod (.two c d) _ => some (c.val, d.val, true)
          | _ => none).toArray.all fun e =>
          DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) e.1 e.2.1 e.2.2))) = _
  by_cases hfansE : (s.rows.toList.filterMap fun r => match r.1 with
      | .rod (.fan v i) _ => some (v.val, i.val) | _ => none).toArray.isEmpty = true
  · have hfa := hEmptyFans _ (fun f => ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs f.2).2.1 &&& ((1 : UInt32) <<< f.1.toUInt32)) != 0) hfansE
    by_cases hedgesE : (s.rows.toList.filterMap fun r => match r.1 with
        | .rod (.edge c d) _ => some (c.val, d.val, false)
        | .rod (.two c d) _ => some (c.val, d.val, true)
        | _ => none).toArray.isEmpty = true
    · have hea := hEmptyEdges _ (fun e => DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) e.1 e.2.1 e.2.2) hedgesE
      rw [hfansE, hedgesE, hfa, hea]
      cases bWord <;> cases bPres <;> cases bBands <;>
        cases (s.rows.toList.all fun r => match r.1 with
          | .rod (.corner j v) _ => cornerOK s.packet (.corner j v) | _ => true) <;>
        cases ((s.rows.toList.filterMap fun r => match r.1 with
          | .pair i j t => some (i, j, t) | _ => none).toArray.all fun t =>
          decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B := 16) Ring.Residual.B16Ring.Metric.D0 M t.1 t.2.1 ≤ t.2.2)) <;> rfl
    · have hedgesF : (s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.edge c d) _ => some (c.val, d.val, false)
          | .rod (.two c d) _ => some (c.val, d.val, true)
          | _ => none).toArray.isEmpty = false := Bool.eq_false_iff.mpr hedgesE
      rw [hfansE, hedgesF, hfa]
      cases bWord <;> cases bPres <;> cases bBands <;>
        cases (s.rows.toList.all fun r => match r.1 with
          | .rod (.corner j v) _ => cornerOK s.packet (.corner j v) | _ => true) <;>
        cases ((s.rows.toList.filterMap fun r => match r.1 with
          | .pair i j t => some (i, j, t) | _ => none).toArray.all fun t =>
          decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B := 16) Ring.Residual.B16Ring.Metric.D0 M t.1 t.2.1 ≤ t.2.2)) <;>
        cases ((s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.edge c d) _ => some (c.val, d.val, false)
          | .rod (.two c d) _ => some (c.val, d.val, true)
          | _ => none).toArray.all fun e =>
          DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) e.1 e.2.1 e.2.2) <;> rfl
  · have hfansF : (s.rows.toList.filterMap fun r => match r.1 with
        | .rod (.fan v i) _ => some (v.val, i.val) | _ => none).toArray.isEmpty = false := Bool.eq_false_iff.mpr hfansE
    by_cases hedgesE : (s.rows.toList.filterMap fun r => match r.1 with
        | .rod (.edge c d) _ => some (c.val, d.val, false)
        | .rod (.two c d) _ => some (c.val, d.val, true)
        | _ => none).toArray.isEmpty = true
    · have hea := hEmptyEdges _ (fun e => DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) e.1 e.2.1 e.2.2) hedgesE
      rw [hfansF, hedgesE, hea]
      cases bWord <;> cases bPres <;> cases bBands <;>
        cases (s.rows.toList.all fun r => match r.1 with
          | .rod (.corner j v) _ => cornerOK s.packet (.corner j v) | _ => true) <;>
        cases ((s.rows.toList.filterMap fun r => match r.1 with
          | .pair i j t => some (i, j, t) | _ => none).toArray.all fun t =>
          decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B := 16) Ring.Residual.B16Ring.Metric.D0 M t.1 t.2.1 ≤ t.2.2)) <;>
        cases ((s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.fan v i) _ => some (v.val, i.val) | _ => none).toArray.all fun f =>
          ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs f.2).2.1 &&& ((1 : UInt32) <<< f.1.toUInt32)) != 0) <;> rfl
    · have hedgesF : (s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.edge c d) _ => some (c.val, d.val, false)
          | .rod (.two c d) _ => some (c.val, d.val, true)
          | _ => none).toArray.isEmpty = false := Bool.eq_false_iff.mpr hedgesE
      rw [hfansF, hedgesF]
      cases bWord <;> cases bPres <;> cases bBands <;>
        cases (s.rows.toList.all fun r => match r.1 with
          | .rod (.corner j v) _ => cornerOK s.packet (.corner j v) | _ => true) <;>
        cases ((s.rows.toList.filterMap fun r => match r.1 with
          | .pair i j t => some (i, j, t) | _ => none).toArray.all fun t =>
          decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (B := 16) Ring.Residual.B16Ring.Metric.D0 M t.1 t.2.1 ≤ t.2.2)) <;>
        cases ((s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.fan v i) _ => some (v.val, i.val) | _ => none).toArray.all fun f =>
          ((DiskCovering.N26.Lower.NativeKernel.ballsForAnchor gs f.2).2.1 &&& ((1 : UInt32) <<< f.1.toUInt32)) != 0) <;>
        cases ((s.rows.toList.filterMap fun r => match r.1 with
          | .rod (.edge c d) _ => some (c.val, d.val, false)
          | .rod (.two c d) _ => some (c.val, d.val, true)
          | _ => none).toArray.all fun e =>
          DiskCovering.N26.Lower.NativeKernel.closeBit (DiskCovering.N26.Lower.NativeKernel.buildAdj26 gs) e.1 e.2.1 e.2.2) <;> rfl

private theorem arrayContainsNatAux_eq (arr : Array Nat) (x : Nat) (r : Nat) (hr : r ≤ arr.size) :
    DiskCovering.N26.Lower.NativeKernel.arrayContainsNatAux arr x r = decide (x ∈ arr.toList.drop (arr.size - r)) := by
  induction r with
  | zero =>
    have hnil : arr.toList.drop arr.size = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.arrayContainsNatAux, hnil]
  | succ r ih =>
    have hlt : arr.size - (r + 1) < arr.toList.length := by simp; omega
    have hlt' : arr.size - (r + 1) < arr.size := by omega
    have hdrop : arr.toList.drop (arr.size - (r + 1)) =
        arr[arr.size - (r + 1)] :: arr.toList.drop (arr.size - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp only [Array.getElem_toList]
      congr 1; rw [show arr.size - (r + 1) + 1 = arr.size - r by omega]
    have hget : arr.getD (arr.size - (r + 1)) 0 = arr[arr.size - (r + 1)] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
    rw [DiskCovering.N26.Lower.NativeKernel.arrayContainsNatAux, hdrop, hget, ih (by omega)]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

private theorem select_map {α β : Type*} (xs : Array α) (f : α → β) (i : Nat) (p : β → Bool) :
    select (xs.map f) i p = select xs i (fun a => p (f a)) := by
  unfold select
  rw [Array.getElem?_map]
  cases xs[i]? <;> rfl

private theorem checkFast_eq (w : List Nat) (c : Nat) (r : Fan) (k : Terminal) (i : Nat) :
    checkFast w c r k i = check w c r k i := by
  cases k with
  | degree | signed | fanPrice | greedy | priced | linked | endSigned => rfl
  | negative =>
    rw [checkFast.eq_2, check.eq_2, networkMasks_eq, Ring.Residual.B16Ring.Metric.consistent_eq_native]
    rfl
  | area =>
    rw [checkFast.eq_4, check.eq_4, networkMasks_eq, areasMasks, select_map]
    congr 1; funext q
    exact arrayAllContained_eq_faces q.packet.faces (network r c)
  | path =>
    rw [checkFast.eq_5, check.eq_5]
    dsimp only
    rw [networkMasks_eq, pathsFast, select_map]
    congr 1; funext q
    dsimp only
    rw [← Bool.and_assoc]
    exact pathFits_eq q (network r c)
  | window =>
    rw [checkFast.eq_6, check.eq_6, networkMasks_eq, windowsFast, select_map]
    congr 1; funext s
    exact fitsNet_eq s w (network r c)
  | trial =>
    rw [checkFast.eq_7, check.eq_7, networkMasks_eq, trialsFast, select_map]
    congr 1; funext s
    exact fitsNet_eq s w (network r c)
  | star =>
    rw [checkFast.eq_9, check.eq_9, networkMasks_eq, systemsMasks, select_map, Stars.Residual.B16NineStars.availableAt]
    unfold select
    cases Stars.Residual.B16NineStars.systems.toArray[i]? with
    | none => rfl
    | some s =>
      simp only [Option.any_some]
      exact arrayAllContained_eq_faces s.faces (network r c)
  | twoEars =>
    rw [checkFast.eq_11, check.eq_11]
    apply congrArg (decide (2≤Minimality.FanRefinements.capCount r) && ·)
    have he : eightSpokeArr.toList = eightSpokeCodes := @List.toList_toArray _ eightSpokeCodes
    rw [DiskCovering.N26.Lower.NativeKernel.arrayContainsNat, arrayContainsNatAux_eq _ _ _ (le_refl _),
      Nat.sub_self, List.drop_zero, he, Bool.eq_iff_iff, decide_eq_true_eq, List.contains_iff_mem]

@[csimp] theorem check_eq_fast : @check = @checkFast := by
  funext w c r k i
  exact (checkFast_eq w c r k i).symm

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
  (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
  (single : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper)

include hm ten single cap s9 in
theorem check_absent (k : Terminal) (i : Nat) :
    check (word D A hb cut) (centralCode D A hb cut) (fan D hb A full cut) k i≠true := by
  let w := word D A hb cut
  let c := centralCode D A hb cut
  let r := fan D hb A full cut
  let fs := network r c
  have deg := Caps.Residual.B16Caps.Fans.necessary D A hm hb full cut cap ten (Or.inr s9)
  have early := WindowTrials.Residual.B16NineWindowTrials.necessary D A hm hb cut s9 full single cap
  have sign := Signed.Residual.B16NineSigned.actual_absent D A hm hb cut s9 ten full single cap
  intro hit
  change check w c r k i=true at hit
  cases k with
  | degree => simp [check,show fullDegrees (network r c)=true from deg.2] at hit
  | negative => simp [check,show Ring.Residual.B16Ring.Metric.consistent (network r c)=true from deg.1] at hit
  | signed =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=Signed.Residual.B16NineSigned.catalog) hit
    exact sign (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨q,mem,ok⟩)))
  | endSigned =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=Signed.Residual.B16NineSigned.endCases) hit
    exact sign (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨q,mem,ok⟩)))
  | area =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=CoreArea.Residual.B16CoreArea.certificates) hit
    apply early
    exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr
      (.inr (List.any_eq_true.mpr ⟨q,mem,ok⟩))))))
  | path =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=CorePaths.Residual.B16CorePaths.certificates) hit
    apply early
    exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨q,mem,ok⟩))))
  | window =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=WindowTrials.Residual.B16NineWindowTrials.catalog) hit
    exact early (Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨q,mem,ok⟩)))
  | trial =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=TrialWindows.Residual.B16TrialWindows.catalog) hit
    exact TrialWindows.Residual.B16TrialWindows.actual_absent D A hm hb full cut cap s9 single (List.any_eq_true.mpr ⟨q,mem,ok⟩)
  | fanPrice =>
    exact FanPrices.Residual.B16FanPrices.absentAt D A hm hb full cut cap ten (Or.inr s9) (i/9) (i%9) hit
  | star =>
    exact Stars.Residual.B16NineStars.actual_absent D A hm hb cap full cut s9 ten (Stars.Residual.B16NineStars.at_implies hit)
  | greedy =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=Greedy.Residual.B16NineGreedy.catalog) hit
    obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp ok
    exact Caps.Residual.B16Caps.Fans.greedy D A hb full cut cap hm (by omega) mem (beq_iff_eq.mp eq) yes
  | twoEars =>
    obtain ⟨ears,eight⟩ := Bool.and_eq_true_iff.mp hit
    have original := (Domain.Residual.B16NineDomain.originals D A hm hb s9 cap ten full cut).2.2.2.2
    apply original (of_decide_eq_true ears)
    have eq : centralRole c=Domain.Residual.B16NineDomain.roleAt A s9 cut := by
      dsimp only [c,centralRole,Domain.Residual.B16NineDomain.roleAt]
      rw [←Linked.Residual.B16NineLinked.actual_core A cut s9 hb]
      apply congrArg DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.neighborMask
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.bit_faces _ t
    have hit8 := List.all_eq_true.mp eightSpokes c (List.contains_iff_mem.mp eight)
    simpa only [eq] using (beq_iff_eq.mp hit8 : Domain.Residual.B16NineDomain.degree (centralRole c)=8)
  | priced =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=Prices.Residual.B16NinePrices.catalog) hit
    obtain ⟨both,mask⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨eq,core⟩ := Bool.and_eq_true_iff.mp both
    exact explicit_prices D A hb full cut cap hm (by omega) mem (beq_iff_eq.mp eq)
      (List.contains_iff_mem.mp mask) (beq_iff_eq.mp core)
  | linked =>
    obtain ⟨q,mem,ok⟩ := select_mem (xs:=Linked.Residual.B16NineLinked.charts) hit
    exact Linked.Residual.B16NineLinked.at_cut A cut s9 hb cap hm ten full q mem ok

end
end DiskCovering.N26.Lower.B16.K9.CapsDispatch.Residual.B16NineCapsDispatch
