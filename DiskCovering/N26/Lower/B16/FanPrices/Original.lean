module

public import DiskCovering.N26.Lower.B16.FanPrices.Oriented
public import DiskCovering.N26.Lower.NativeKernel
meta import DiskCovering.N26.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi Ring.Residual.B16Ring
open Uniform.Residual.B16Uniform DiskCovering.N26.Lower.Minimality Minimality.LocalStars Minimality.FullRim Minimality.PhysicalFans DiskCovering.N26.Lower.Residual.FanTopology
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16Caps.Fans Caps.Residual.B16Caps.Fans
open Uniform.Residual.B16Uniform.Census (arcOf arc_next)

def faceIds (q : Face) := Classification.Uniform.triple q.a q.b q.c

def layoutMatches (fs : Faces) (c : Nat) (rs : List (List Nat)) : Bool :=
  decide ((fs.map faceIds).Nodup) &&
    fs.all (covered (positiveRows rs ++ (if rs.length=9 then rootRows rs c else [])))

def rootIdx9 : Array Nat := #[7, 42, 69, 89, 103, 112, 117, 119, 35]

def layoutMatchesFast (fs : Faces) (c : Nat) (rs : List (List Nat)) : Bool :=
  DiskCovering.N26.Lower.NativeKernel.fanLayoutMatches
    (fs.map fun q => (q.a, q.b, q.c)).toArray
    (DiskCovering.N26.Lower.NativeKernel.fanRowsArr rootIdx9 rs c)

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

private theorem faceMask3_testBit (q : Face) (k : Nat) :
    (DiskCovering.N26.Lower.NativeKernel.faceMask3 q.a q.b q.c).toNat.testBit k =
      if h : k < 26 then decide ((⟨k, h⟩ : Center) ∈ faceIds q) else false := by
  have ha : q.a % 26 < 26 := Nat.mod_lt _ (by decide)
  have hb : q.b % 26 < 26 := Nat.mod_lt _ (by decide)
  have hc : q.c % 26 < 26 := Nat.mod_lt _ (by decide)
  rw [DiskCovering.N26.Lower.NativeKernel.faceMask3, UInt32.toNat_or, UInt32.toNat_or, Nat.testBit_or,
    Nat.testBit_or, u32_shl26_toNat _ ha, u32_shl26_toNat _ hb, u32_shl26_toNat _ hc,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases hk : k < 26
  · simp only [hk, ↓reduceDIte]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    simp only [faceIds, Classification.Uniform.triple, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    change (q.a % 26 = k ∨ q.b % 26 = k) ∨ q.c % 26 = k ↔
      k = q.a % 26 ∨ k = q.b % 26 ∨ k = q.c % 26
    tauto
  · simp only [hk, ↓reduceDIte]
    have h1 : q.a % 26 ≠ k := by omega
    have h2 : q.b % 26 ≠ k := by omega
    have h3 : q.c % 26 ≠ k := by omega
    simp [h1, h2, h3]

private theorem faceMask3_eq_iff (q₁ q₂ : Face) :
    DiskCovering.N26.Lower.NativeKernel.faceMask3 q₁.a q₁.b q₁.c = DiskCovering.N26.Lower.NativeKernel.faceMask3 q₂.a q₂.b q₂.c ↔
      faceIds q₁ = faceIds q₂ := by
  constructor
  · intro heq
    ext v
    have hbit := congrArg (fun u : UInt32 => u.toNat.testBit v.val) heq
    rw [faceMask3_testBit, faceMask3_testBit, dite_eq_left v.isLt, dite_eq_left v.isLt] at hbit
    exact decide_eq_decide.mp hbit
  · intro heq
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro k
    change (DiskCovering.N26.Lower.NativeKernel.faceMask3 q₁.a q₁.b q₁.c).toNat.testBit k =
      (DiskCovering.N26.Lower.NativeKernel.faceMask3 q₂.a q₂.b q₂.c).toNat.testBit k
    rw [faceMask3_testBit, faceMask3_testBit, heq]

private theorem arrayContainsU32From_eq (arr : Array UInt32) (x : UInt32) (r : Nat) (hr : r ≤ arr.size) :
    DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From arr x (arr.size - r) r =
      decide (x ∈ arr.toList.drop (arr.size - r)) := by
  have hgen : ∀ (start r : Nat), r ≤ arr.size → arr.size - r ≤ start →
      DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From arr x start r =
        decide (x ∈ arr.toList.drop start) := by
    intro start r
    induction r generalizing start with
    | zero =>
      intro _ hst
      have hnil : arr.toList.drop start = [] := List.drop_eq_nil_of_le (by simp; omega)
      simp [DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From, hnil]
    | succ r ih =>
      intro hr' hst
      rw [DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From]
      by_cases hle : start ≤ arr.size - (r + 1)
      · have heq : start = arr.size - (r + 1) := by omega
        subst heq
        have hlt : arr.size - (r + 1) < arr.toList.length := by simp; omega
        have hlt' : arr.size - (r + 1) < arr.size := by omega
        have hdrop : arr.toList.drop (arr.size - (r + 1)) =
            arr[arr.size - (r + 1)] :: arr.toList.drop (arr.size - r) := by
          rw [List.drop_eq_getElem_cons hlt]
          simp only [Array.getElem_toList]
          congr 1; rw [show arr.size - (r + 1) + 1 = arr.size - r by omega]
        have hget : arr.getD (arr.size - (r + 1)) 0 = arr[arr.size - (r + 1)] := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
        have hsub : arr.size - (r + 1) ≤ arr.size - (r + 1) := le_refl _
        have hstep : DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From arr x (arr.size - (r + 1)) r =
            decide (x ∈ arr.toList.drop (arr.size - r)) := by
          have hge : ∀ s₁ s₂ m, m ≤ arr.size → s₁ ≤ arr.size - m → s₂ ≤ arr.size - m →
              DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From arr x s₁ m =
                DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From arr x s₂ m := by
            intro s₁ s₂ m
            induction m with
            | zero => intro _ _ _; rfl
            | succ m ihm =>
              intro hm h1 h2
              rw [DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From, DiskCovering.N26.Lower.NativeKernel.arrayContainsU32From]
              have h1' : s₁ ≤ arr.size - (m + 1) := by omega
              have h2' : s₂ ≤ arr.size - (m + 1) := by omega
              simp only [h1', h2', ↓reduceIte, ihm (by omega) (by omega) (by omega)]
          rw [hge (arr.size - (r + 1)) (arr.size - r) r (by omega) (by omega) (le_refl _)]
          exact ih (arr.size - r) (by omega) (le_refl _)
        rw [ite_eq_left hsub, hget, hstep, hdrop]
        rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
          decide_eq_true_eq, List.mem_cons]
        exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
      · have hgt : arr.size - r ≤ start := by omega
        rw [ite_eq_right hle, Bool.false_or]
        exact ih start (by omega) hgt
  exact hgen (arr.size - r) r hr (le_refl _)

private theorem arrayNodupU32Aux_eq (arr : Array UInt32) (r : Nat) (hr : r ≤ arr.size) :
    DiskCovering.N26.Lower.NativeKernel.arrayNodupU32Aux arr r = decide (arr.toList.drop (arr.size - r)).Nodup := by
  induction r with
  | zero =>
    have hnil : arr.toList.drop arr.size = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.arrayNodupU32Aux, hnil]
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
    rw [DiskCovering.N26.Lower.NativeKernel.arrayNodupU32Aux, hdrop]
    rw [show arr.size - (r + 1) + 1 = arr.size - r by omega, hget,
      arrayContainsU32From_eq arr _ r (by omega), ih (by omega)]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, decide_eq_true_eq, List.nodup_cons]

private theorem arrayNodupU32_eq_faces (fs : Faces) :
    DiskCovering.N26.Lower.NativeKernel.arrayNodupU32 ((fs.map fun q => (q.a, q.b, q.c)).toArray.map fun t =>
        DiskCovering.N26.Lower.NativeKernel.faceMask3 t.1 t.2.1 t.2.2) =
      decide (fs.map faceIds).Nodup := by
  rw [DiskCovering.N26.Lower.NativeKernel.arrayNodupU32, arrayNodupU32Aux_eq _ _ (le_refl _),
    Nat.sub_self, List.drop_zero, Array.toList_map, List.toList_toArray, List.map_map]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  have hnodup : ∀ xs : Faces,
      (xs.map fun q => DiskCovering.N26.Lower.NativeKernel.faceMask3 q.a q.b q.c).Nodup ↔
        (xs.map faceIds).Nodup := by
    intro xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      constructor
      · rintro ⟨hnot, hrest⟩
        refine ⟨?_, ih.mp hrest⟩
        rintro ⟨y, hy, heq⟩
        exact hnot ⟨y, hy, (faceMask3_eq_iff y x).mpr heq⟩
      · rintro ⟨hnot, hrest⟩
        refine ⟨?_, ih.mpr hrest⟩
        rintro ⟨y, hy, heq⟩
        exact hnot ⟨y, hy, (faceMask3_eq_iff y x).mp heq⟩
  exact hnodup fs

private theorem advanceBefore_cons_succ (a : Nat) (ds : List Nat) (j : Nat) :
    B15.Macro.Residual.B15Macro.advanceBefore (a :: ds) (j + 1) = a + B15.Macro.Residual.B15Macro.advanceBefore ds j := by
  induction j with
  | zero => simp [B15.Macro.Residual.B15Macro.advanceBefore]
  | succ j ih =>
    simp only [B15.Macro.Residual.B15Macro.advanceBefore, List.getElem?_cons_succ] at ih ⊢
    omega

private theorem positiveSectorRowsGo_eq (i : Nat) (off : Nat) (ds : List Nat)
    (acc : Array (Nat × Nat × Nat)) :
    (DiskCovering.N26.Lower.NativeKernel.positiveSectorRowsGo i off ds acc).toList =
      acc.toList ++ (positiveSector i off ds).map fun q => (q.a, q.b, q.c) := by
  induction ds generalizing off acc with
  | nil => simp [DiskCovering.N26.Lower.NativeKernel.positiveSectorRowsGo, positiveSector]
  | cons w rest ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.positiveSectorRowsGo, ih]
    have hfin : List.finRange (w :: rest).length =
        ⟨0, by simp⟩ :: (List.finRange rest.length).map Fin.succ := List.finRange_succ
    have hps : positiveSector i off (w :: rest) =
        (⟨off % 16, (off + w) % 16, 16 + i⟩ ::
          (if w = 2 then [⟨off % 16, (off + 1) % 16, (off + 2) % 16⟩] else [])) ++
        positiveSector i (off + w) rest := by
      unfold positiveSector
      rw [hfin, List.flatMap_cons, List.flatMap_map]
      refine congrArg₂ (· ++ ·) (by simp [B15.Macro.Residual.B15Macro.advanceBefore]) ?_
      apply List.flatMap_congr
      intro j _
      simp only [Fin.val_succ, advanceBefore_cons_succ,
        List.getElem_cons_succ, Nat.add_assoc]
    rw [hps, List.map_append]
    by_cases hw : w = 2
    · subst hw; simp [Array.toList_push, List.append_assoc]
    · have hwb : (w == 2) = false := beq_false_of_ne hw
      simp [hw, hwb, Array.toList_push, List.append_assoc]

private theorem positiveRowsGo_eq (k : Nat) (i off : Nat) (rs : List (List Nat))
    (acc : Array (Nat × Nat × Nat)) :
    (DiskCovering.N26.Lower.NativeKernel.positiveRowsGo k i off rs acc).toList =
      acc.toList ++ ((List.finRange rs.length).flatMap fun t =>
        let o := off + B15.Macro.Residual.B15Macro.advanceBefore (rs.map List.sum) t.val
        let left := (i + t.val + k - 1) % k
        (⟨o % 16, 16 + (i + t.val), 16 + left⟩ :: positiveSector (i + t.val) o rs[t.val])).map
          fun q => (q.a, q.b, q.c) := by
  induction rs generalizing i off acc with
  | nil => simp [DiskCovering.N26.Lower.NativeKernel.positiveRowsGo]
  | cons ds rest ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.positiveRowsGo, ih, positiveSectorRowsGo_eq]
    have hfin : List.finRange (ds :: rest).length =
        ⟨0, by simp⟩ :: (List.finRange rest.length).map Fin.succ := List.finRange_succ
    rw [hfin, List.flatMap_cons, List.flatMap_map, List.map_append]
    simp only [Array.toList_push, List.append_assoc, List.map_cons, List.cons_append]
    have h0 : B15.Macro.Residual.B15Macro.advanceBefore (ds.sum :: rest.map List.sum) 0 = 0 := rfl
    simp only [h0, Nat.add_zero, List.getElem_cons_zero]
    refine congrArg (acc.toList ++ ·) (congrArg (_ :: ·) (congrArg (List.append _) ?_))
    apply congrArg (List.append _)
    apply congrArg (List.map _)
    apply List.flatMap_congr
    intro t _
    simp only [Fin.val_succ, advanceBefore_cons_succ, List.getElem_cons_succ]
    have h1 : i + 1 + t.val = i + (t.val + 1) := by omega
    have h2 : off + ds.sum + B15.Macro.Residual.B15Macro.advanceBefore (rest.map List.sum) t.val =
        off + (ds.sum + B15.Macro.Residual.B15Macro.advanceBefore (rest.map List.sum) t.val) := by omega
    rw [h1, h2]

private theorem positiveRowsArr_toList (rs : List (List Nat)) :
    (DiskCovering.N26.Lower.NativeKernel.positiveRowsArr rs).toList =
      (positiveRows rs).map fun q => (q.a, q.b, q.c) := by
  rw [DiskCovering.N26.Lower.NativeKernel.positiveRowsArr, positiveRowsGo_eq]
  simp only [List.nil_append, Nat.zero_add]
  rfl

private theorem rootIdx9_val_lt (i : Fin 9) : rootIdx9.getD i.val 120 < 120 := by
  fin_cases i <;> decide

private theorem rootIdx9_triple (i : Fin 9) :
    (Uniform.Residual.B16Uniform.Census.triple ⟨rootIdx9.getD i.val 120, rootIdx9_val_lt i⟩).image centerLabel =
      Classification.Uniform.triple (16 + i.val) (16 + (i.val + 1) % 9) 25 := by
  fin_cases i <;> decide

private theorem centerLabel_injective : Function.Injective centerLabel := by
  intro a b h
  have := congrArg Fin.val h
  change 16 + a.val = 16 + b.val at this
  exact Fin.ext (by omega)

private theorem mem_coreFaces_root9 (c : Nat) (i : Fin 9) :
    (Classification.Uniform.triple (16 + i.val) (16 + (i.val + 1) % 9) 25 ∈ coreFaces c) ↔
      c.testBit (rootIdx9.getD i.val 120) = true := by
  unfold coreFaces
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, heq⟩
    have hbit : c.testBit f.val = true := (List.mem_filter.mp hf).2
    have himg : (Uniform.Residual.B16Uniform.Census.triple f).image centerLabel =
        (Uniform.Residual.B16Uniform.Census.triple ⟨rootIdx9.getD i.val 120, rootIdx9_val_lt i⟩).image centerLabel :=
      heq.trans (rootIdx9_triple i).symm
    have ht : Uniform.Residual.B16Uniform.Census.triple f =
        Uniform.Residual.B16Uniform.Census.triple ⟨rootIdx9.getD i.val 120, rootIdx9_val_lt i⟩ :=
      Finset.image_injective centerLabel_injective himg
    have hfeq : f = ⟨rootIdx9.getD i.val 120, rootIdx9_val_lt i⟩ :=
      Uniform.Residual.B16Uniform.Census.finiteShape.2.2.2.1 ht
    simpa only [hfeq] using hbit
  · intro hbit
    refine ⟨⟨rootIdx9.getD i.val 120, rootIdx9_val_lt i⟩, ?_, rootIdx9_triple i⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _, hbit⟩

private theorem rootRows9Aux_eq (c : Nat) (r : Nat) (hr : r ≤ 9) (acc : Array (Nat × Nat × Nat)) :
    (DiskCovering.N26.Lower.NativeKernel.rootRows9Aux rootIdx9 c r acc).toList =
      acc.toList ++ (((List.finRange 9).drop (9 - r)).filterMap fun i =>
        let j := (i.val + 1) % 9
        if Classification.Uniform.triple (16 + i.val) (16 + j) 25 ∈ coreFaces c then
          some (16 + i.val, 16 + j, 25)
        else none) := by
  induction r generalizing acc with
  | zero =>
    have hnil : (List.finRange 9).drop 9 = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.rootRows9Aux, hnil]
  | succ r ih =>
    have hlt : 9 - (r + 1) < (List.finRange 9).length := by simp; omega
    have hdrop : (List.finRange 9).drop (9 - (r + 1)) =
        ⟨9 - (r + 1), by omega⟩ :: (List.finRange 9).drop (9 - r) := by
      rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
      congr 1; congr 1; omega
    rw [DiskCovering.N26.Lower.NativeKernel.rootRows9Aux, hdrop, ih (by omega)]
    let i : Fin 9 := ⟨9 - (r + 1), by omega⟩
    have hiff := mem_coreFaces_root9 c i
    change (if c.testBit (rootIdx9.getD i.val 120) = true then
        acc.push (16 + i.val, 16 + (i.val + 1) % 9, 25) else acc).toList ++ _ =
      acc.toList ++ (i :: (List.finRange 9).drop (9 - r)).filterMap fun x =>
        if Classification.Uniform.triple (16 + x.val) (16 + (x.val + 1) % 9) 25 ∈ coreFaces c then
          some (16 + x.val, 16 + (x.val + 1) % 9, 25)
        else none
    by_cases hbit : c.testBit (rootIdx9.getD i.val 120) = true
    · have hmem : Classification.Uniform.triple (16 + i.val) (16 + (i.val + 1) % 9) 25 ∈ coreFaces c := hiff.mpr hbit
      rw [ite_eq_left hbit, Array.toList_push, List.append_assoc, List.singleton_append,
        List.filterMap_cons]
      simp only [hmem, ↓reduceIte]
    · have hmem : ¬ Classification.Uniform.triple (16 + i.val) (16 + (i.val + 1) % 9) 25 ∈ coreFaces c :=
        fun hm => hbit (hiff.mp hm)
      rw [ite_eq_right hbit, List.filterMap_cons]
      simp only [hmem, ↓reduceIte]

private theorem fanRowsArr_toList (rs : List (List Nat)) (c : Nat) :
    (DiskCovering.N26.Lower.NativeKernel.fanRowsArr rootIdx9 rs c).toList =
      (positiveRows rs ++ (if rs.length = 9 then rootRows rs c else [])).map fun q => (q.a, q.b, q.c) := by
  unfold DiskCovering.N26.Lower.NativeKernel.fanRowsArr
  by_cases h9 : rs.length = 9
  · have h9b : (rs.length == 9) = true := beq_iff_eq.mpr h9
    rw [h9b]
    simp only [h9, ↓reduceIte, List.map_append]
    rw [rootRows9Aux_eq c 9 (le_refl 9), positiveRowsArr_toList, Nat.sub_self, List.drop_zero]
    congr 1
    unfold rootRows
    rw [h9]
    have hmap : ∀ xs : List (Fin 9),
        (xs.filterMap fun i => if Classification.Uniform.triple (16 + i.val) (16 + (i.val + 1) % 9) 25 ∈ coreFaces c
          then some (16 + i.val, 16 + (i.val + 1) % 9, 25) else none) =
        (xs.filterMap fun i => if Classification.Uniform.triple (16 + i.val) (16 + (i.val + 1) % 9) 25 ∈ coreFaces c
          then some (⟨16 + i.val, 16 + (i.val + 1) % 9, 25⟩ : Face) else none).map fun q => (q.a, q.b, q.c) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        by_cases hm : Classification.Uniform.triple (16 + x.val) (16 + (x.val + 1) % 9) 25 ∈ coreFaces c
        · simp [hm, ih]
        · simp [hm, ih]
    exact hmap (List.finRange 9)
  · have h9b : (rs.length == 9) = false := beq_false_of_ne h9
    rw [h9b]
    simp only [h9, Bool.false_eq_true, ↓reduceIte, List.append_nil, positiveRowsArr_toList]

private theorem equiv3_eq (q u : Face) :
    DiskCovering.N26.Lower.NativeKernel.equiv3 q.a q.b q.c u.a u.b u.c = equivalent q u := by
  unfold DiskCovering.N26.Lower.NativeKernel.equiv3 equivalent
  cases q; cases u
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, DiskCovering.N26.Lower.Residual.FanTopology.Face.mk.injEq]
  tauto

private theorem covered3Aux_eq (rows : Faces) (q : Face) (r : Nat) (hr : r ≤ rows.length) :
    let rArr := (rows.map fun u => (u.a, u.b, u.c)).toArray
    DiskCovering.N26.Lower.NativeKernel.covered3Aux rArr (q.a, q.b, q.c) r =
      (rows.drop (rows.length - r)).any fun u => equivalent q u := by
  have hsz : ((rows.map fun u => (u.a, u.b, u.c)).toArray).size = rows.length := by simp
  induction r with
  | zero =>
    have hnil : rows.drop rows.length = [] := List.drop_eq_nil_of_le (le_refl _)
    simp [DiskCovering.N26.Lower.NativeKernel.covered3Aux, hnil]
  | succ r ih =>
    have hlt : rows.length - (r + 1) < rows.length := by omega
    have hlt' : rows.length - (r + 1) < ((rows.map fun u => (u.a, u.b, u.c)).toArray).size := hsz ▸ hlt
    have hdrop : rows.drop (rows.length - (r + 1)) =
        rows[rows.length - (r + 1)] :: rows.drop (rows.length - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 1; rw [show rows.length - (r + 1) + 1 = rows.length - r by omega]
    have hget : ((rows.map fun u => (u.a, u.b, u.c)).toArray).getD
        (((rows.map fun u => (u.a, u.b, u.c)).toArray).size - (r + 1)) (0, 0, 0) =
        (rows[rows.length - (r + 1)].a, rows[rows.length - (r + 1)].b, rows[rows.length - (r + 1)].c) := by
      rw [hsz, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
      simp only [List.getElem_toArray, List.getElem_map]
    dsimp only
    rw [DiskCovering.N26.Lower.NativeKernel.covered3Aux, hdrop, List.any_cons]
    have hih := ih (by omega)
    dsimp only at hih
    have hfirst : DiskCovering.N26.Lower.NativeKernel.equiv3 q.a q.b q.c
        (((rows.map fun u => (u.a, u.b, u.c)).toArray).getD
          (((rows.map fun u => (u.a, u.b, u.c)).toArray).size - (r + 1)) (0, 0, 0)).1
        (((rows.map fun u => (u.a, u.b, u.c)).toArray).getD
          (((rows.map fun u => (u.a, u.b, u.c)).toArray).size - (r + 1)) (0, 0, 0)).2.1
        (((rows.map fun u => (u.a, u.b, u.c)).toArray).getD
          (((rows.map fun u => (u.a, u.b, u.c)).toArray).size - (r + 1)) (0, 0, 0)).2.2 =
        equivalent q rows[rows.length - (r + 1)] := by
      rw [hget]
      exact equiv3_eq q _
    exact congrArg₂ Bool.or hfirst hih

private theorem allCovered3Aux_eq (rows fs : Faces) (r : Nat) (hr : r ≤ fs.length) :
    let rArr := (rows.map fun u => (u.a, u.b, u.c)).toArray
    let fArr := (fs.map fun q => (q.a, q.b, q.c)).toArray
    DiskCovering.N26.Lower.NativeKernel.allCovered3Aux rArr fArr r =
      (fs.drop (fs.length - r)).all (covered rows) := by
  have hszR : ((rows.map fun u => (u.a, u.b, u.c)).toArray).size = rows.length := by simp
  have hszF : ((fs.map fun q => (q.a, q.b, q.c)).toArray).size = fs.length := by simp
  induction r with
  | zero =>
    have hnil : fs.drop fs.length = [] := List.drop_eq_nil_of_le (le_refl _)
    simp [DiskCovering.N26.Lower.NativeKernel.allCovered3Aux, hnil]
  | succ r ih =>
    have hlt : fs.length - (r + 1) < fs.length := by omega
    have hlt' : fs.length - (r + 1) < ((fs.map fun q => (q.a, q.b, q.c)).toArray).size := hszF ▸ hlt
    have hdrop : fs.drop (fs.length - (r + 1)) =
        fs[fs.length - (r + 1)] :: fs.drop (fs.length - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 1; rw [show fs.length - (r + 1) + 1 = fs.length - r by omega]
    have hget : ((fs.map fun q => (q.a, q.b, q.c)).toArray).getD
        (((fs.map fun q => (q.a, q.b, q.c)).toArray).size - (r + 1)) (0, 0, 0) =
        (fs[fs.length - (r + 1)].a, fs[fs.length - (r + 1)].b, fs[fs.length - (r + 1)].c) := by
      rw [hszF, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
      simp only [List.getElem_toArray, List.getElem_map]
    dsimp only
    rw [DiskCovering.N26.Lower.NativeKernel.allCovered3Aux, hdrop, List.all_cons]
    have hih := ih (by omega)
    dsimp only at hih
    have hfirst : DiskCovering.N26.Lower.NativeKernel.covered3Aux ((rows.map fun u => (u.a, u.b, u.c)).toArray)
        (((fs.map fun q => (q.a, q.b, q.c)).toArray).getD
          (((fs.map fun q => (q.a, q.b, q.c)).toArray).size - (r + 1)) (0, 0, 0))
        ((rows.map fun u => (u.a, u.b, u.c)).toArray).size =
        covered rows fs[fs.length - (r + 1)] := by
      rw [hget, hszR]
      unfold covered
      have hc := covered3Aux_eq rows fs[fs.length - (r + 1)] rows.length (le_refl _)
      simpa only [Nat.sub_self, List.drop_zero] using hc
    exact congrArg₂ Bool.and hfirst hih

private theorem layoutMatchesFast_eq (fs : Faces) (c : Nat) (rs : List (List Nat)) :
    layoutMatchesFast fs c rs = layoutMatches fs c rs := by
  unfold layoutMatchesFast DiskCovering.N26.Lower.NativeKernel.fanLayoutMatches layoutMatches
  set rows := positiveRows rs ++ (if rs.length = 9 then rootRows rs c else [])
  have hrowsArr : DiskCovering.N26.Lower.NativeKernel.fanRowsArr rootIdx9 rs c =
      (rows.map fun u => (u.a, u.b, u.c)).toArray := by
    apply Array.ext'
    rw [fanRowsArr_toList, List.toList_toArray]
  rw [hrowsArr, arrayNodupU32_eq_faces fs]
  have hszF : ((fs.map fun q => (q.a, q.b, q.c)).toArray).size = fs.length := by simp
  rw [hszF]
  have hcov := allCovered3Aux_eq rows fs fs.length (le_refl _)
  simp only [Nat.sub_self, List.drop_zero] at hcov
  rw [hcov]

@[csimp] theorem layoutMatches_eq_fast : @layoutMatches = @layoutMatchesFast := by
  funext fs c rs
  exact (layoutMatchesFast_eq fs c rs).symm

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center)
  (cut : Fin A.rim.size) (cap : R≤workingUpper)

include hm cap full in
private theorem actual_match (small : A.rim.size≤10) (injective : Function.Injective (label D A hb cut))
    {q : Faces} (hit : layoutMatches q (centralCode D A hb cut) (fan D hb A full cut)=true) :
    Nonempty (Chart D q) := by
  let L := label D A hb cut
  let s := fun n => L (modCenter n)
  let rs := fan D hb A full cut
  have len : rs.length=A.rim.size := by simp [rs,fan]
  obtain ⟨nd,check⟩ := Bool.and_eq_true_iff.mp hit
  have ok (j : Fin q.length) : rowTrue D s q[j.val] := by
    have coveredRow := List.all_eq_true.mp check _ (List.getElem_mem j.isLt)
    obtain ⟨f,hf,cmp⟩ := List.any_eq_true.mp coveredRow
    apply equivalent_sound D s _ f cmp
    rcases List.mem_append.mp hf with ann|star
    · exact all_positive D A hb full cut cap hm small f ann
    · change f∈(if rs.length=9 then rootRows rs (centralCode D A hb cut) else []) at star
      by_cases h9 : rs.length=9
      · rw [ite_eq_left h9] at star
        exact deep_positive D A hb full cut (len ▸ h9) f star
      · rw [ite_eq_right h9] at star
        exact (List.not_mem_nil star).elim
  let F := fun j => (ok j).choose
  have sh (j : Fin q.length) : (faceIds q[j.val]).image L=(F j).val := by
    have e := (ok j).choose_spec.1
    simp only [faceIds,Classification.Uniform.triple,Finset.image_insert,Finset.image_singleton]
    exact e.symm
  have fi : Function.Injective F := by
    intro i j eq
    have imageEq : (faceIds q[i.val]).image L=(faceIds q[j.val]).image L :=
      (sh i).trans ((congrArg Subtype.val eq).trans (sh j).symm)
    have he := Finset.image_injective injective imageEq
    have hi : i.val<(q.map faceIds).length := by simpa only [List.length_map] using i.isLt
    have hj : j.val<(q.map faceIds).length := by simpa only [List.length_map] using j.isLt
    apply Fin.ext
    exact (of_decide_eq_true nd).getElem_inj_iff.mp
      (show (q.map faceIds)[i.val]'hi=(q.map faceIds)[j.val]'hj by simpa only [List.getElem_map] using he)
  refine ⟨⟨false,arcOf D hb (firstOwner (D:=D) A cut),?_,s,?_,F,fi,?_⟩⟩
  · exact arc_next D hb (firstOwner (D:=D) A cut)
  · exact lab_outer D A hb cut
  · intro i
    obtain ⟨shape,edge⟩ := (ok i).choose_spec
    have different := triple_ne (F i) shape
    exact oriented_of_edge D.normalizedCover false s q[i.val] (F i) different.1 different.2.1
      different.2.2 (by rw [shape]; simp) edge

include cap hm hb full in
theorem chart_of_match (ten : (originalBlock A.root).card=10) (size : A.rim.size=8 ∨ A.rim.size=9)
    {q : Faces} (hit : layoutMatches q (centralCode D A hb cut) (fan D hb A full cut)=true) :
    Nonempty (Chart D q) := by
  let l := label D A hb cut
  obtain ⟨T,lab⟩ := labelled_central D A hb (by rcases size with h|h <;> omega) cut
  have inner : Function.Injective (T.label ∘ centerLabel) ∧
      Finset.univ.image (T.label ∘ centerLabel)=originalBlock A.root := by
    rw [lab]
    rcases size with h|h
    · have b := eight_faces_complete D A hb cut h ten; exact ⟨b.1,b.2.1⟩
    · have b := K9.Prices.Residual.B16NinePrices.nine_faces_complete D A hb cut h ten; exact ⟨b.1,b.2.1⟩
  have inj : Function.Injective l := by
    rw [show l=T.label from lab.symm]
    exact Caps.Residual.B16Caps.Fans.label_injective D A full T inner.1 inner.2
  exact actual_match D A hm hb full cut cap (by rcases size with h|h <;> omega) inj hit

include cap hm hb full in
theorem actual_absent (ten : (originalBlock A.root).card=10) (size : A.rim.size=8 ∨ A.rim.size=9)
    {q : Faces} (mem : q∈catalog) : layoutMatches q (centralCode D A hb cut) (fan D hb A full cut)≠true := by
  intro h
  obtain ⟨T⟩ := chart_of_match D A hm hb full cut cap ten size h
  exact paid mem T hm hb cap

end
end DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
