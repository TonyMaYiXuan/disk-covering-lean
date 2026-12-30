module

public import DiskCovering.N29.Lower.B17.Central.Exhaust
meta import DiskCovering.N29.Lower.B17.Central.Exhaust
import Std.Data.HashMap
meta import Std.Data.HashMap

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped BigOperators

private def has64 (m : UInt64) (i : Nat) : Bool := (m &&& ((1 : UInt64) <<< i.toUInt64)) != 0
private def set64 (m : UInt64) (i : Nat) : UInt64 := m ||| ((1 : UInt64) <<< i.toUInt64)

private theorem has64_iff (m : UInt64) (i : Nat) (hi : i < 64) :
    has64 m i = m.toBitVec.getLsbD i := by
  apply Bool.eq_iff_iff.mpr
  simp only [has64, bne_iff_ne, ne_eq, ← UInt64.toBitVec_inj, UInt64.toBitVec_and,
    UInt64.toBitVec_shiftLeft]
  have hm : (i.toUInt64.toBitVec % (64 : UInt64).toBitVec).toNat = i := by
    change (i % 2^64) % 64 = i
    omega
  change (m.toBitVec &&& (1 : UInt64).toBitVec <<< (i.toUInt64.toBitVec % (64 : UInt64).toBitVec).toNat ≠ (0 : UInt64).toBitVec) ↔ m.toBitVec.getLsbD i = true
  rw [hm]
  change (m.toBitVec &&& 1#64 <<< i ≠ 0#64) ↔ m.toBitVec.getLsbD i = true
  constructor
  · intro hne
    by_contra hfalse
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_zero,
      hk, decide_true, Bool.true_and]
    by_cases hki : k = i
    · subst hki; simp [hfalse]
    · by_cases hlt : k < i <;> simp [hlt]; omega
  · intro htrue heq
    have hg := congrArg (fun v : BitVec 64 => v.getLsbD i) heq
    have h1 : (m.toBitVec &&& 1#64 <<< i).getLsbD i = true := by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hi, htrue,
        decide_true, Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self]; decide
    rw [h1] at hg
    simp at hg

private theorem has64_set64 (m : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    has64 (set64 m i) j = (decide (i = j) || has64 m j) := by
  rw [has64_iff _ j hj, has64_iff m j hj]
  have hm : (i.toUInt64.toBitVec % (64 : UInt64).toBitVec).toNat = i := by
    change (i % 2^64) % 64 = i
    omega
  have h1 : (1 : UInt64).toBitVec = 1#64 := rfl
  simp only [set64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or]
  change (m.toBitVec.getLsbD j || ((1 : UInt64).toBitVec <<< (i.toUInt64.toBitVec % (64 : UInt64).toBitVec).toNat).getLsbD j) =
    (decide (i = j) || m.toBitVec.getLsbD j)
  rw [h1, hm]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hj, decide_true, Bool.true_and]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hlt : j < i
    · simp [hij, hlt]
    · simp [hij, hlt]; omega

private theorem has64_or (a b : UInt64) (i : Nat) (hi : i < 64) :
    has64 (a ||| b) i = (has64 a i || has64 b i) := by
  simp [has64_iff, hi, UInt64.toBitVec_or]

private theorem has64_and (a b : UInt64) (i : Nat) (hi : i < 64) :
    has64 (a &&& b) i = (has64 a i && has64 b i) := by
  simp [has64_iff, hi, UInt64.toBitVec_and]

private theorem has64_not (a : UInt64) (i : Nat) (hi : i < 64) :
    has64 (~~~a) i = !has64 a i := by
  simp [has64_iff, hi, UInt64.toBitVec_not]

private theorem has64_zero (i : Nat) : has64 0 i = false := by
  simp [has64]

private theorem eq_of_has64_eq {a b : UInt64} (h : ∀ i < 64, has64 a i = has64 b i) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa [has64_iff _ i hi] using h i hi

private def fin100 : List (Fin 100) := List.finRange 100
private def fin51 : List (Fin 51) := List.finRange 51
private def fin40 : List (Fin 40) := List.finRange 40
private def fin472 : List (Fin 472) := List.finRange 472

private theorem pool_info : pool.length = 100 ∧ pool.Nodup := by native_decide
private theorem two_info : two.length = 51 ∧ two.Nodup := by native_decide

private def poolVec : Vector Face 100 := Vector.ofFn (fun i => pool[i.val]'(by rw [pool_info.1]; exact i.isLt))
private def twoVec : Vector Face 51 := Vector.ofFn (fun i => two[i.val]'(by rw [two_info.1]; exact i.isLt))

private theorem pool_eq_map : fin100.map (fun i => poolVec[i.val]) = pool := by native_decide
private theorem two_eq_map : fin51.map (fun i => twoVec[i.val]) = two := by native_decide

private theorem poolVec_inj : ∀ i j : Fin 100, poolVec[i.val] = poolVec[j.val] → i = j := by native_decide
private theorem twoVec_inj : ∀ i j : Fin 51, twoVec[i.val] = twoVec[j.val] → i = j := by native_decide

private def faceEdgeTriples : Vector (Fin 51 × Fin 51 × Fin 51) 100 :=
  Vector.ofFn fun fi : Fin 100 =>
    let f := poolVec.get fi
    let es := (fin51.filter fun e => decide (twoVec.get e ⊆ f))
    (es[0]?.getD 0, es[1]?.getD 0, es[2]?.getD 0)

private def faceEdgesArr : Vector UInt64 100 :=
  Vector.ofFn fun fi : Fin 100 =>
    let (a, b, c) := faceEdgeTriples.get fi
    set64 (set64 (set64 0 a.val) b.val) c.val

private def quotaMask : UInt64 :=
  fin51.foldl (fun m e => if twoVec.get e ∈ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary then set64 m e.val else m) 0

private def faceV10 : Vector Bool 100 := Vector.ofFn fun fi => decide ((10 : Site) ∈ poolVec.get fi)
private def faceV11 : Vector Bool 100 := Vector.ofFn fun fi => decide ((11 : Site) ∈ poolVec.get fi)

private def quadEdgeList (i : Fin 10) (ks : List Nat) : List Face :=
  match ks with
  | [] => []
  | k :: rest => ({shellSite i, shellSite (slot i k)} : Face) :: quadEdgeList (slot i k) rest

private theorem faceEdges_raw :
    ∀ fi : Fin 100,
      let (a, b, c) := faceEdgeTriples.get fi
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (poolVec[fi.val]).powersetCard 2 = ({twoVec[a.val], twoVec[b.val], twoVec[c.val]} : Complex) ∧
      (∀ e : Fin 51, twoVec[e.val] ⊆ poolVec[fi.val] ↔ (e = a ∨ e = b ∨ e = c)) := by native_decide

private theorem faceEdges_spec (fi : Fin 100) :
    let (a, b, c) := faceEdgeTriples.get fi
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (∀ e : Face, e ∈ (poolVec[fi.val]).powersetCard 2 ↔ e = twoVec[a.val] ∨ e = twoVec[b.val] ∨ e = twoVec[c.val]) ∧
    (∀ e : Fin 51, twoVec[e.val] ⊆ poolVec[fi.val] ↔ (e = a ∨ e = b ∨ e = c)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := faceEdges_raw fi
  refine ⟨h1, h2, h3, ?_, h5⟩
  intro e
  rw [h4]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private theorem quotaMask_spec :
    ∀ e : Fin 51, has64 quotaMask e.val = decide (twoVec[e.val] ∈ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary) := by native_decide

private theorem faceV10_spec :
    ∀ fi : Fin 100, faceV10[fi.val] = decide ((10 : Site) ∈ poolVec[fi.val]) := by native_decide

private theorem faceV11_spec :
    ∀ fi : Fin 100, faceV11[fi.val] = decide ((11 : Site) ∈ poolVec[fi.val]) := by native_decide

private theorem cuts_len : cuts.length = 10 := by native_decide

private def quadMasksVec : Vector UInt64 100 :=
  Vector.ofFn fun m : Fin 100 =>
    let i : Fin 10 := ⟨m.val / 10, by omega⟩
    let ks := cuts[m.val % 10]'(by rw [cuts_len]; omega)
    let es := quadEdgeList i ks
    fin51.foldl (fun acc e => if twoVec.get e ∈ es then set64 acc e.val else acc) 0

private theorem quadMasksVec_spec :
    ∀ (i k : Fin 10),
      let qm := quadMasksVec[10 * i.val + k.val]
      (∀ e : Fin 51, has64 qm e.val = decide (twoVec[e.val] ∈ quadEdgeList i (cuts[k.val]'(by rw [cuts_len]; exact k.isLt)))) ∧
      (∀ f ∈ quadEdgeList i (cuts[k.val]'(by rw [cuts_len]; exact k.isLt)), f ∈ two) := by
  native_decide

private def tablesFast : Vector (Vector Nat 100) 40 :=
  Vector.ofFn fun p : Fin 40 =>
    let vt := tables.get p
    Vector.ofFn fun fi : Fin 100 => vt[bitFace poolVec[fi.val]]?.getD 0

private def catalogueFP : Vector Nat 472 :=
  Vector.ofFn fun j : Fin 472 => fingerprint (template j.val) (tables.get 0)

private theorem catalogueFP_inj : ∀ i j : Fin 472, catalogueFP[i.val] = catalogueFP[j.val] → i = j := by native_decide

private theorem catalogue_eq_vec : fin472.map (fun q : Fin 472 => (catalogueFP[q.val], q.val)) = catalogue := by
  native_decide

private def catalogueMap : Std.HashMap Nat Nat :=
  fin472.foldl (fun m j => m.insert catalogueFP[j.val] j.val) {}

private def poolBitToIdx : Array Nat :=
  pool.zipIdx.foldl (fun a p => a.setIfInBounds (bitFace p.1) p.2) (Array.replicate 4096 100)

private def templateBase : Vector (UInt64 × UInt64) 472 :=
  Vector.ofFn fun j : Fin 472 =>
    let tm := template j.val
    fin100.foldl (fun (acc : UInt64 × UInt64) fi =>
      if poolVec[fi.val] ∈ tm then
        if fi.val < 64 then (set64 acc.1 fi.val, acc.2) else (acc.1, set64 acc.2 (fi.val - 64))
      else acc) (0, 0)

private def facePerm : Vector (Vector (Fin 100) 100) 40 :=
  Vector.ofFn fun p : Fin 40 =>
    let emb := DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding (pos p)
    Vector.ofFn fun fi : Fin 100 =>
      let idx := poolBitToIdx.getD (bitFace ((poolVec[fi.val]).map emb)) 100
      if h : idx < 100 then ⟨idx, h⟩ else 0

private def permMask (p : Fin 40) (m : UInt64 × UInt64) : UInt64 × UInt64 :=
  let perm := facePerm.get p
  fin100.foldl (fun (acc : UInt64 × UInt64) fi =>
    let has := if fi.val < 64 then has64 m.1 fi.val else has64 m.2 (fi.val - 64)
    if has then
      let dst := (perm.get fi).val
      if dst < 64 then (set64 acc.1 dst, acc.2) else (acc.1, set64 acc.2 (dst - 64))
    else acc) (0, 0)

private def templateMasks : Vector (Vector (UInt64 × UInt64) 40) 472 :=
  Vector.ofFn fun j : Fin 472 =>
    let base := templateBase.get j
    Vector.ofFn fun p : Fin 40 => permMask p base

private theorem tablesFast_spec :
    ∀ p : Fin 40, ∀ fi : Fin 100, (tablesFast.get p).get fi = (tables.get p)[bitFace poolVec[fi.val]]?.getD 0 := by
  native_decide

private theorem facePerm_spec :
    ∀ p : Fin 40, ∀ fi : Fin 100, poolVec[(facePerm.get p).get fi |>.val] = (poolVec[fi.val]).map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding (pos p)) := by
  native_decide

private theorem templateMasks_get (j : Fin 472) (p : Fin 40) :
    (templateMasks[j.val])[p.val] = permMask p templateBase[j.val] := by
  simp only [templateMasks, Vector.getElem_ofFn]
  rfl

private theorem templateBase_spec :
    ∀ j : Fin 472,
      (templateBase[j.val]).2.toNat < 2^36 ∧
      ((fin100.filter fun i => if i.val < 64 then has64 (templateBase[j.val]).1 i.val else has64 (templateBase[j.val]).2 (i.val - 64)).map fun i => poolVec[i.val]).toFinset = template j.val := by
  native_decide

private theorem quotaMask_hi : ∀ k, 51 ≤ k → k < 64 → has64 quotaMask k = false := by native_decide

private theorem hasFaceEdges_iff :
    ∀ fi : Fin 100, ∀ e : Fin 51,
      has64 (faceEdgesArr.get fi) e.val = decide (twoVec[e.val] ∈ (poolVec[fi.val]).powersetCard 2) := by
  native_decide

private theorem hasFaceEdges_sub_iff :
    ∀ fi : Fin 100, ∀ e : Fin 51,
      has64 (faceEdgesArr.get fi) e.val = decide (twoVec[e.val] ⊆ poolVec[fi.val]) := by
  native_decide

private theorem faceEdgesArr_hi : ∀ fi : Fin 100, ∀ k, 51 ≤ k → k < 64 → has64 (faceEdgesArr.get fi) k = false := by
  native_decide

attribute [local irreducible] pool two poolVec twoVec
  faceEdgeTriples faceEdgesArr quotaMask faceV10 faceV11 quadMasksVec
  tablesFast catalogueFP catalogueMap poolBitToIdx templateBase facePerm templateMasks
  tables catalogue

private structure State where
  f0 : UInt64
  f1 : UInt64
  e1 : UInt64
  e2 : UInt64
  card : Nat
  skelCard : Nat
  v10 : Nat
  v11 : Nat

@[inline] private def hasFace (f0 f1 : UInt64) (i : Nat) : Bool :=
  if i < 64 then has64 f0 i else has64 f1 (i - 64)

private def decode (f0 f1 : UInt64) : Complex :=
  ((fin100.filter fun i => hasFace f0 f1 i.val).map fun i => poolVec[i.val]).toFinset

private theorem mem_decode (f0 f1 : UInt64) (t : Face) :
    t ∈ decode f0 f1 ↔ ∃ i : Fin 100, hasFace f0 f1 i.val = true ∧ poolVec[i.val] = t := by
  simp [decode, fin100]

private theorem decode_sub_pool (f0 f1 : UInt64) : decode f0 f1 ⊆ pool.toFinset := by
  intro t ht
  obtain ⟨i, _, rfl⟩ := (mem_decode f0 f1 t).mp ht
  rw [← pool_eq_map]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem skeleton_sub_two {s : Complex} (hs : s ⊆ pool.toFinset) : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton s ⊆ two.toFinset := by
  intro e he
  obtain ⟨f, hf, hsub⟩ := Finset.mem_biUnion.mp he
  have hfp := List.mem_toFinset.mp (hs hf)
  rw [← pool_eq_map, List.mem_map] at hfp
  obtain ⟨fi, _, rfl⟩ := hfp
  rcases (faceEdges_spec fi).2.2.2.1 e |>.mp hsub with h | h | h <;> rw [h, ← two_eq_map] <;>
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)

private structure Valid (st : State) : Prop where
  e1_hi : ∀ k, 51 ≤ k → k < 64 → has64 st.e1 k = false
  e2_hi : ∀ k, 51 ≤ k → k < 64 → has64 st.e2 k = false
  card_ok : st.card = (decode st.f0 st.f1).card
  e1_ok : ∀ e : Fin 51, has64 st.e1 e.val = decide (1 ≤ atEdge (decode st.f0 st.f1) twoVec[e.val])
  e2_ok : ∀ e : Fin 51, has64 st.e2 e.val = decide (2 ≤ atEdge (decode st.f0 st.f1) twoVec[e.val])
  skel_ok : st.skelCard = (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton (decode st.f0 st.f1)).card
  bound_ok : ∀ e : Fin 51, atEdge (decode st.f0 st.f1) twoVec[e.val] ≤ quota twoVec[e.val]
  v10_ok : st.v10 = atVertex (decode st.f0 st.f1) 10
  v11_ok : st.v11 = atVertex (decode st.f0 st.f1) 11

@[inline] private def fullMaskOf (st : State) : UInt64 := st.e2 ||| (st.e1 &&& quotaMask)

private theorem fullMask_spec {st : State} (hv : Valid st) (e : Fin 51) :
    has64 (fullMaskOf st) e.val = !decide (atEdge (decode st.f0 st.f1) twoVec[e.val] < quota twoVec[e.val]) := by
  rw [fullMaskOf, has64_or _ _ _ (by omega), has64_and _ _ _ (by omega), hv.e2_ok e, hv.e1_ok e, quotaMask_spec e]
  have hb := hv.bound_ok e
  unfold quota at hb ⊢
  by_cases hm : twoVec[e.val] ∈ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary
  · simp only [hm, ↓reduceIte, decide_true, Bool.and_true] at hb ⊢
    rcases (by omega : atEdge (decode st.f0 st.f1) twoVec[e.val] = 0 ∨ atEdge (decode st.f0 st.f1) twoVec[e.val] = 1) with h | h <;>
      simp [h]
  · simp only [hm, ↓reduceIte, decide_false, Bool.and_false, Bool.or_false] at hb ⊢
    rcases (by omega : atEdge (decode st.f0 st.f1) twoVec[e.val] = 0 ∨ atEdge (decode st.f0 st.f1) twoVec[e.val] = 1 ∨
      atEdge (decode st.f0 st.f1) twoVec[e.val] = 2) with h | h | h <;> simp [h]

@[inline] private def addEdgeStep (e : Fin 51) (e1 e2 : UInt64) (sc : Nat) : UInt64 × UInt64 × Nat :=
  if has64 e1 e.val then (e1, set64 e2 e.val, sc)
  else (set64 e1 e.val, e2, sc + 1)

private def insertState (st : State) (fi : Fin 100) : State :=
  let (eA, eB, eC) := faceEdgeTriples.get fi
  let (e1, e2, sc) := addEdgeStep eA st.e1 st.e2 st.skelCard
  let (e1, e2, sc) := addEdgeStep eB e1 e2 sc
  let (e1, e2, sc) := addEdgeStep eC e1 e2 sc
  { f0 := if fi.val < 64 then set64 st.f0 fi.val else st.f0
    f1 := if fi.val < 64 then st.f1 else set64 st.f1 (fi.val - 64)
    e1 := e1
    e2 := e2
    card := st.card + 1
    skelCard := sc
    v10 := if faceV10[fi.val] then st.v10 + 1 else st.v10
    v11 := if faceV11[fi.val] then st.v11 + 1 else st.v11 }

private theorem insertState_f0 (st : State) (fi : Fin 100) :
    (insertState st fi).f0 = if fi.val < 64 then set64 st.f0 fi.val else st.f0 := rfl
private theorem insertState_f1 (st : State) (fi : Fin 100) :
    (insertState st fi).f1 = if fi.val < 64 then st.f1 else set64 st.f1 (fi.val - 64) := rfl
private theorem insertState_card (st : State) (fi : Fin 100) :
    (insertState st fi).card = st.card + 1 := rfl
private theorem insertState_v10 (st : State) (fi : Fin 100) :
    (insertState st fi).v10 = if faceV10[fi.val] then st.v10 + 1 else st.v10 := rfl
private theorem insertState_v11 (st : State) (fi : Fin 100) :
    (insertState st fi).v11 = if faceV11[fi.val] then st.v11 + 1 else st.v11 := rfl

private theorem decode_insertState {st : State} (fi : Fin 100) :
    decode (if fi.val < 64 then set64 st.f0 fi.val else st.f0)
           (if fi.val < 64 then st.f1 else set64 st.f1 (fi.val - 64)) =
      insert poolVec[fi.val] (decode st.f0 st.f1) := by
  ext t
  rw [Finset.mem_insert, mem_decode, mem_decode]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases heq : i = fi
    · left; subst heq; rfl
    · right; refine ⟨i, ?_, rfl⟩
      dsimp only [hasFace] at hi ⊢
      by_cases hfi : fi.val < 64 <;> by_cases hi' : i.val < 64 <;> simp only [hfi, hi', ↓reduceIte] at hi ⊢
      · rw [has64_set64 _ _ _ hfi hi'] at hi
        have hne : fi.val ≠ i.val := fun h => heq (Fin.ext h.symm)
        simpa [hne] using hi
      · exact hi
      · exact hi
      · rw [has64_set64 _ _ _ (by omega) (by omega)] at hi
        have hne : fi.val - 64 ≠ i.val - 64 := fun h => heq (Fin.ext (by omega))
        simpa [hne] using hi
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · refine ⟨fi, ?_, rfl⟩
      dsimp only [hasFace]
      by_cases hfi : fi.val < 64
      · simp [hfi, has64_set64]
      · simp [hfi, has64_set64, show fi.val - 64 < 64 by omega]
    · refine ⟨i, ?_, rfl⟩
      dsimp only [hasFace] at hi ⊢
      by_cases hfi : fi.val < 64 <;> by_cases hi' : i.val < 64
      · simp only [hfi, hi', ↓reduceIte] at hi ⊢
        rw [has64_set64 _ _ _ hfi hi']; exact Bool.or_eq_true_iff.mpr (Or.inr hi)
      · simp only [hfi, hi', ↓reduceIte] at hi ⊢; exact hi
      · simp only [hfi, hi', ↓reduceIte] at hi ⊢; exact hi
      · simp only [hfi, hi', ↓reduceIte] at hi ⊢
        rw [has64_set64 _ _ _ (by omega) (by omega)]; exact Bool.or_eq_true_iff.mpr (Or.inr hi)

private theorem mem_skeleton_iff_has64 {st : State} (hv : Valid st) (e : Fin 51) :
    twoVec[e.val] ∈ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton (decode st.f0 st.f1) ↔ has64 st.e1 e.val = true := by
  rw [hv.e1_ok e, decide_eq_true_eq]
  constructor
  · intro he
    obtain ⟨f, hf, hps⟩ := Finset.mem_biUnion.mp he
    exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, (Finset.mem_powersetCard.mp hps).1⟩⟩
  · intro hpos
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    obtain ⟨hfs, hsubf⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_biUnion.mpr ⟨f, hfs, Finset.mem_powersetCard.mpr ⟨hsubf, ?_⟩⟩
    have hm2 : twoVec[e.val] ∈ two := by rw [← two_eq_map]; exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
    unfold two at hm2
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hm2).2)).1).2

private theorem skeleton_insert_pool (s : Complex) (fi : Fin 100) :
    let eA := (faceEdgeTriples.get fi).1
    let eB := (faceEdgeTriples.get fi).2.1
    let eC := (faceEdgeTriples.get fi).2.2
    DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton (insert poolVec[fi.val] s) =
      DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton s ∪ {twoVec[eA.val], twoVec[eB.val], twoVec[eC.val]} := by
  ext e
  simp only [DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union]
  constructor
  · rintro ⟨f, rfl | hf, he⟩
    · right; exact (faceEdges_spec fi).2.2.2.1 e |>.mp he
    · left; exact ⟨f, hf, he⟩
  · rintro (⟨f, hf, he⟩ | he)
    · exact ⟨f, Or.inr hf, he⟩
    · exact ⟨poolVec[fi.val], Or.inl rfl, (faceEdges_spec fi).2.2.2.1 e |>.mpr he⟩

private theorem card_union_three (S : Complex) (a b c : Face) (ha hb hc : Bool)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ma : a ∈ S ↔ ha = true) (mb : b ∈ S ↔ hb = true) (mc : c ∈ S ↔ hc = true) :
    (S ∪ {a, b, c}).card =
      S.card + ((if ha then 0 else 1) + (if hb then 0 else 1) + (if hc then 0 else 1)) := by
  have hu3 : S ∪ {a, b, c} = insert a (insert b (insert c S)) := by
    rw [Finset.union_insert, Finset.union_insert, Finset.union_singleton]
  have step1 : (insert a (insert b (insert c S))).card =
      (insert b (insert c S)).card + (if ha then 0 else 1) := by
    cases ha with
    | true => rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ma.mpr rfl)))]; simp
    | false =>
      have hna : a ∉ S := fun hm => Bool.false_ne_true (ma.mp hm)
      have hnm : a ∉ insert b (insert c S) := by simp only [Finset.mem_insert, not_or]; exact ⟨hab, hac, hna⟩
      rw [Finset.card_insert_of_notMem hnm]; simp
  have step2 : (insert b (insert c S)).card =
      (insert c S).card + (if hb then 0 else 1) := by
    cases hb with
    | true => rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (mb.mpr rfl))]; simp
    | false =>
      have hnb : b ∉ S := fun hm => Bool.false_ne_true (mb.mp hm)
      have hnm : b ∉ insert c S := by simp only [Finset.mem_insert, not_or]; exact ⟨hbc, hnb⟩
      rw [Finset.card_insert_of_notMem hnm]; simp
  have step3 : (insert c S).card = S.card + (if hc then 0 else 1) := by
    cases hc with
    | true => rw [Finset.insert_eq_of_mem (mc.mpr rfl)]; simp
    | false =>
      have hnc : c ∉ S := fun hm => Bool.false_ne_true (mc.mp hm)
      rw [Finset.card_insert_of_notMem hnc]; simp
  rw [hu3]; omega

set_option maxHeartbeats 800000 in
private theorem insertState_valid {st : State} (hv : Valid st) (fi : Fin 100)
    (hf : hasFace st.f0 st.f1 fi.val = false)
    (hfull : (faceEdgesArr.get fi &&& fullMaskOf st) = 0) :
    Valid (insertState st fi) := by
  have hnotmem : poolVec[fi.val] ∉ decode st.f0 st.f1 := by
    intro hm
    obtain ⟨j, hj, heq⟩ := (mem_decode _ _ _).mp hm
    have := poolVec_inj j fi heq
    subst this
    simp [hf] at hj
  have hfe : ∀ e : Fin 51, twoVec[e.val] ⊆ poolVec[fi.val] →
      atEdge (decode st.f0 st.f1) twoVec[e.val] < quota twoVec[e.val] := by
    intro e hsub
    have he := hasFaceEdges_sub_iff fi e
    have ht : has64 (faceEdgesArr.get fi) e.val = true := by rw [he]; exact decide_eq_true hsub
    have hz : has64 (faceEdgesArr.get fi &&& fullMaskOf st) e.val = false := by rw [hfull, has64_zero]
    rw [has64_and _ _ _ (by omega), ht, Bool.true_and, fullMask_spec hv e] at hz
    simpa using hz
  obtain ⟨ha, hb, hc, _, hsub_spec⟩ := faceEdges_spec fi
  set eA := (faceEdgeTriples.get fi).1
  set eB := (faceEdgeTriples.get fi).2.1
  set eC := (faceEdgeTriples.get fi).2.2
  have atE (e : Fin 51) :
      atEdge (insert poolVec[fi.val] (decode st.f0 st.f1)) twoVec[e.val] =
        atEdge (decode st.f0 st.f1) twoVec[e.val] + (if e = eA ∨ e = eB ∨ e = eC then 1 else 0) := by
    unfold atEdge
    rw [Finset.filter_insert]
    by_cases h1 : twoVec[e.val] ⊆ poolVec[fi.val] <;> by_cases h2 : (e = eA ∨ e = eB ∨ e = eC)
    · simp only [h1, h2, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1)]
    · exfalso; exact h2 ((hsub_spec e).mp h1)
    · exfalso; exact h1 ((hsub_spec e).mpr h2)
    · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
  have hadd (e : Fin 51) (e1 e2 : UInt64) (sc : Nat) :
      let r := addEdgeStep e e1 e2 sc
      (∀ k, 51 ≤ k → k < 64 → has64 r.1 k = has64 e1 k) ∧
      (∀ k, 51 ≤ k → k < 64 → has64 r.2.1 k = has64 e2 k) ∧
      (∀ x : Fin 51, has64 r.1 x.val = (decide (x = e) || has64 e1 x.val)) ∧
      (∀ x : Fin 51, has64 r.2.1 x.val = ((decide (x = e) && has64 e1 e.val) || has64 e2 x.val)) ∧
      (r.2.2 = sc + if has64 e1 e.val then 0 else 1) := by
    dsimp only [addEdgeStep]
    split_ifs with hpe
    · refine ⟨fun _ _ _ => rfl, fun k hk1 hk2 => ?_, fun x => ?_, fun x => ?_, by simp⟩
      · rw [has64_set64 _ _ _ (by omega) hk2]; simp [show e.val ≠ k by omega]
      · by_cases hxe : x = e
        · subst hxe; simp [hpe]
        · simp [hxe]
      · rw [has64_set64 _ _ _ (by omega) (by omega), hpe, Bool.and_true]
        by_cases hxe : x = e
        · subst hxe; simp
        · simp [hxe, show e.val ≠ x.val from fun h => hxe (Fin.ext h.symm)]
    · refine ⟨fun k hk1 hk2 => ?_, fun _ _ _ => rfl, fun x => ?_, fun x => ?_, by simp⟩
      · rw [has64_set64 _ _ _ (by omega) hk2]; simp [show e.val ≠ k by omega]
      · rw [has64_set64 _ _ _ (by omega) (by omega)]
        by_cases hxe : x = e
        · subst hxe; simp
        · simp [hxe, show e.val ≠ x.val from fun h => hxe (Fin.ext h.symm)]
      · by_cases hxe : x = e
        · subst hxe; simp [hpe]
        · simp [hxe]
  set p1 := addEdgeStep eA st.e1 st.e2 st.skelCard
  set p2 := addEdgeStep eB p1.1 p1.2.1 p1.2.2
  set p3 := addEdgeStep eC p2.1 p2.2.1 p2.2.2
  have h1 := hadd eA st.e1 st.e2 st.skelCard
  have h2 := hadd eB p1.1 p1.2.1 p1.2.2
  have h3 := hadd eC p2.1 p2.2.1 p2.2.2
  have hins_e1 : (insertState st fi).e1 = p3.1 := rfl
  have hins_e2 : (insertState st fi).e2 = p3.2.1 := rfl
  have hins_sc : (insertState st fi).skelCard = p3.2.2 := rfl
  have hins_dec : decode (insertState st fi).f0 (insertState st fi).f1 = insert poolVec[fi.val] (decode st.f0 st.f1) := by
    rw [insertState_f0, insertState_f1, decode_insertState]
  have he1_res : ∀ x : Fin 51, has64 p3.1 x.val = (decide (x = eA ∨ x = eB ∨ x = eC) || has64 st.e1 x.val) := by
    intro x
    rw [h3.2.2.1 x, h2.2.2.1 x, h1.2.2.1 x]
    by_cases xa : x = eA <;> by_cases xb : x = eB <;> by_cases xc : x = eC <;> simp [xa, xb, xc]
  have he2_res : ∀ x : Fin 51, has64 p3.2.1 x.val = decide (2 ≤ atEdge (insert poolVec[fi.val] (decode st.f0 st.f1)) twoVec[x.val]) := by
    intro x
    rw [h3.2.2.2.1 x, h2.2.2.2.1 x, h1.2.2.2.1 x, h2.2.2.1 eC, h1.2.2.1 eC, h1.2.2.1 eB]
    rw [hv.e2_ok x, hv.e1_ok eC, hv.e1_ok eB, hv.e1_ok eA, atE x]
    by_cases xa : x = eA <;> by_cases xb : x = eB <;> by_cases xc : x = eC
    · exact absurd (xa.symm.trans xb) ha
    · exact absurd (xa.symm.trans xb) ha
    · exact absurd (xa.symm.trans xc) hb
    · subst xa; simp [show eA ≠ eC from hb, show eA ≠ eB from ha]
      cases hcnt : atEdge (decode st.f0 st.f1) twoVec[eA.val] <;> simp
    · exact absurd (xb.symm.trans xc) hc
    · subst xb; simp [show eB ≠ eA from ha.symm, show eB ≠ eC from hc]
      cases hcnt : atEdge (decode st.f0 st.f1) twoVec[eB.val] <;> simp
    · subst xc; simp [show eC ≠ eA from hb.symm, show eC ≠ eB from hc.symm]
      cases hcnt : atEdge (decode st.f0 st.f1) twoVec[eC.val] <;> simp
    · simp [xa, xb, xc]
  constructor
  · intro k hk1 hk2
    rw [hins_e1, h3.1 k hk1 hk2, h2.1 k hk1 hk2, h1.1 k hk1 hk2, hv.e1_hi k hk1 hk2]
  · intro k hk1 hk2
    rw [hins_e2, h3.2.1 k hk1 hk2, h2.2.1 k hk1 hk2, h1.2.1 k hk1 hk2, hv.e2_hi k hk1 hk2]
  · rw [insertState_card, hins_dec, Finset.card_insert_of_notMem hnotmem, hv.card_ok]
  · intro e
    rw [hins_e1, hins_dec, atE e, he1_res e, hv.e1_ok e]
    by_cases hmem : e = eA ∨ e = eB ∨ e = eC <;> simp [hmem]
  · intro e
    rw [hins_e2, hins_dec]
    exact he2_res e
  · rw [hins_sc, hins_dec]
    rw [skeleton_insert_pool]
    have hneAB : twoVec[eA.val] ≠ twoVec[eB.val] := fun h => ha (twoVec_inj _ _ h)
    have hneAC : twoVec[eA.val] ≠ twoVec[eC.val] := fun h => hb (twoVec_inj _ _ h)
    have hneBC : twoVec[eB.val] ≠ twoVec[eC.val] := fun h => hc (twoVec_inj _ _ h)
    have new_card := card_union_three (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton (decode st.f0 st.f1))
      twoVec[eA.val] twoVec[eB.val] twoVec[eC.val]
      (has64 st.e1 eA.val) (has64 st.e1 eB.val) (has64 st.e1 eC.val)
      hneAB hneAC hneBC (mem_skeleton_iff_has64 hv eA) (mem_skeleton_iff_has64 hv eB) (mem_skeleton_iff_has64 hv eC)
    rw [new_card, ← hv.skel_ok]
    have hsc3 : p3.2.2 = p2.2.2 + if has64 p2.1 eC.val then 0 else 1 := h3.2.2.2.2
    have hsc2 : p2.2.2 = p1.2.2 + if has64 p1.1 eB.val then 0 else 1 := h2.2.2.2.2
    have hsc1 : p1.2.2 = st.skelCard + if has64 st.e1 eA.val then 0 else 1 := h1.2.2.2.2
    have hneBA : eB ≠ eA := ha.symm
    have hneCA : eC ≠ eA := hb.symm
    have hneCB : eC ≠ eB := hc.symm
    have hbe : has64 p1.1 eB.val = has64 st.e1 eB.val := by
      rw [h1.2.2.1 eB, decide_eq_false hneBA, Bool.false_or]
    have hce : has64 p2.1 eC.val = has64 st.e1 eC.val := by
      rw [h2.2.2.1 eC, h1.2.2.1 eC, decide_eq_false hneCB, decide_eq_false hneCA, Bool.false_or, Bool.false_or]
    rw [hbe] at hsc2
    rw [hce] at hsc3
    omega
  · intro e
    rw [hins_dec, atE e]
    by_cases hmem : e = eA ∨ e = eB ∨ e = eC
    · have hlt := hfe e ((hsub_spec e).mpr hmem)
      simp [hmem]; omega
    · simp [hmem]; exact hv.bound_ok e
  · rw [insertState_v10, hins_dec, faceV10_spec fi]
    unfold atVertex
    rw [Finset.filter_insert]
    by_cases h10 : (10 : Site) ∈ poolVec[fi.val]
    · simp only [h10, decide_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1), hv.v10_ok]; rfl
    · simp only [h10, decide_false, ↓reduceIte]
      exact hv.v10_ok
  · rw [insertState_v11, hins_dec, faceV11_spec fi]
    unfold atVertex
    rw [Finset.filter_insert]
    by_cases h11 : (11 : Site) ∈ poolVec[fi.val]
    · simp only [h11, decide_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1), hv.v11_ok]; rfl
    · simp only [h11, decide_false, ↓reduceIte]
      exact hv.v11_ok

private theorem empty_decode : decode 0 0 = ∅ := by
  ext t
  simp [mem_decode, hasFace, has64_zero]

private theorem empty_valid : Valid ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  constructor
  · intro _ _ _; exact has64_zero _
  · intro _ _ _; exact has64_zero _
  · simp [empty_decode]
  · intro e; simp [empty_decode, has64_zero, atEdge]
  · intro e; simp [empty_decode, has64_zero, atEdge]
  · simp [empty_decode, DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton]
  · intro e
    rw [empty_decode]
    have hz : atEdge (∅ : Complex) twoVec[e.val] = 0 := by simp [atEdge]
    rw [hz]; exact Nat.zero_le _
  · simp [empty_decode, atVertex]
  · simp [empty_decode, atVertex]

private theorem edgeTrace_eq_true_iff (es : Complex) :
    ∀ (ks : List Nat) (i : Fin 10), edgeTrace es i ks = true ↔ ∀ f ∈ quadEdgeList i ks, f ∈ es
  | [], _ => by simp [edgeTrace, quadEdgeList]
  | k :: ks, i => by
    simp only [edgeTrace, quadEdgeList, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
      forall_eq_or_imp, edgeTrace_eq_true_iff es ks (slot i k)]

@[inline] private def requiredFast (st : State) : Bool :=
  let fm := fullMaskOf st
  st.skelCard == 23 &&
  (st.e1 &&& quotaMask) == quotaMask &&
  (st.e1 &&& (~~~fm)) == 0 &&
  4 ≤ st.v10 &&
  4 ≤ st.v11 &&
  fin100.all fun m => (st.e1 &&& quadMasksVec[m.val]) != quadMasksVec[m.val]

private theorem requiredFast_of_required {st : State} (hv : Valid st) (hreq : required (decode st.f0 st.f1)) :
    requiredFast st = true := by
  obtain ⟨_, _, hsk, hbd, hquo, _, hv10, hv11, hnq⟩ := hreq
  dsimp only [requiredFast]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hv.skel_ok, hsk]
  · apply eq_of_has64_eq
    intro k hk
    by_cases h51 : k < 51
    · let e : Fin 51 := ⟨k, h51⟩
      rw [has64_and _ _ _ hk]
      have hqm := quotaMask_spec e
      change (has64 st.e1 e.val && has64 quotaMask e.val) = has64 quotaMask e.val
      rw [hqm]
      by_cases hm : twoVec[e.val] ∈ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary
      · have hs1 : has64 st.e1 e.val = true := (mem_skeleton_iff_has64 hv e).mp (hbd hm)
        simp [hm, hs1]
      · simp [hm]
    · rw [has64_and _ _ _ hk, hv.e1_hi k (by omega) hk, quotaMask_hi k (by omega) hk]
      rfl
  · apply eq_of_has64_eq
    intro k hk
    rw [has64_and _ _ _ hk, has64_not _ _ hk, has64_zero]
    by_cases h51 : k < 51
    · let e : Fin 51 := ⟨k, h51⟩
      change (has64 st.e1 e.val && !has64 (fullMaskOf st) e.val) = false
      by_cases hs1 : has64 st.e1 e.val = true
      · have hmem : twoVec[e.val] ∈ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton (decode st.f0 st.f1) := (mem_skeleton_iff_has64 hv e).mpr hs1
        have heq := hquo _ hmem
        rw [fullMask_spec hv e, heq]
        simp
      · have hfalse : has64 st.e1 e.val = false := Bool.eq_false_iff.mpr hs1
        simp [hfalse]
    · rw [hv.e1_hi k (by omega) hk]; rfl
  · rw [hv.v10_ok]; exact hv10
  · rw [hv.v11_ok]; exact hv11
  · rw [List.all_eq_true]
    intro m _
    rw [bne_iff_ne, ne_eq]
    intro heq
    let i : Fin 10 := ⟨m.val / 10, by omega⟩
    let k : Fin 10 := ⟨m.val % 10, by omega⟩
    have hqspec := quadMasksVec_spec i k
    dsimp only at hqspec
    have hnq_ik : edgeTrace (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton (decode st.f0 st.f1)) i (cuts[k.val]'(by rw [cuts_len]; exact k.isLt)) = false := by
      unfold noQuadrilateral at hnq
      rw [List.all_eq_true] at hnq
      have hi_mem := List.all_eq_true.mp (hnq i (List.mem_finRange i)) (cuts[k.val]'(by rw [cuts_len]; exact k.isLt)) (List.getElem_mem _)
      simpa using hi_mem
    have htr : edgeTrace (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton (decode st.f0 st.f1)) i (cuts[k.val]'(by rw [cuts_len]; exact k.isLt)) = true := by
      rw [edgeTrace_eq_true_iff]
      intro f hf
      have hf2 := hqspec.2 f hf
      rw [← two_eq_map, List.mem_map] at hf2
      obtain ⟨e, _, rfl⟩ := hf2
      have hqm_e : has64 quadMasksVec[m.val] e.val = true := by
        have h1 := hqspec.1 e
        have hidx : 10 * i.val + k.val = m.val := by dsimp only [i, k]; omega
        simp only [hidx] at h1
        rw [h1, decide_eq_true_eq]
        exact hf
      have he_and : has64 (st.e1 &&& quadMasksVec[m.val]) e.val = true := by rw [heq]; exact hqm_e
      rw [has64_and _ _ _ (by omega), hqm_e, Bool.and_true] at he_and
      exact (mem_skeleton_iff_has64 hv e).mpr he_and
    rw [hnq_ik] at htr
    exact Bool.false_ne_true htr

private theorem sum_toFinset_nodup {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) :
    l.toFinset.sum f = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
    have hnm : a ∉ l.toFinset := fun h => ha (List.mem_toFinset.mp h)
    simp only [List.toFinset_cons, Finset.sum_insert hnm, List.map_cons, List.sum_cons]
    rw [ih hl']

private theorem foldl_add_eq_sum {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]
    omega

private theorem find?_mem_pred {α : Type} (l : List α) (p : α → Bool) (x : α)
    (h : l.find? p = some x) : x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.find?] at h
    cases hpa : p a with
    | true =>
      simp only [hpa, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, hpa⟩
    | false =>
      simp only [hpa] at h
      obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private theorem find?_ne_none_of_mem {α : Type} (l : List α) (p : α → Bool) (x : α)
    (hx : x ∈ l) (hp : p x = true) : l.find? p ≠ none := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.find?]
    cases hpa : p a with
    | true => simp
    | false =>
      simp only
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hp] at hpa; contradiction
      · exact ih hx'

private def setFace (m : UInt64 × UInt64) (i : Nat) : UInt64 × UInt64 :=
  if i < 64 then (set64 m.1 i, m.2) else (m.1, set64 m.2 (i - 64))

private theorem hasFace_setFace (m : UInt64 × UInt64) (i j : Fin 100) :
    hasFace (setFace m i.val).1 (setFace m i.val).2 j.val = (decide (i = j) || hasFace m.1 m.2 j.val) := by
  dsimp only [setFace, hasFace]
  by_cases hi : i.val < 64 <;> by_cases hj : j.val < 64 <;> simp only [hi, hj, ↓reduceIte]
  · rw [has64_set64 _ _ _ hi hj]; simp only [Fin.ext_iff]
  · simp [show i ≠ j from fun h => by subst h; contradiction]
  · simp [show i ≠ j from fun h => by subst h; contradiction]
  · rw [has64_set64 _ _ _ (by omega) (by omega)]
    congr 1; exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff]; omega)

private theorem permMask_fold_invariant (p : Fin 40) (m : UInt64 × UInt64)
    (xs : List (Fin 100)) (acc : UInt64 × UInt64) (dst : Fin 100) :
    let step := fun (a : UInt64 × UInt64) (fi : Fin 100) =>
      if hasFace m.1 m.2 fi.val then setFace a ((facePerm.get p).get fi).val else a
    hasFace (xs.foldl step acc).1 (xs.foldl step acc).2 dst.val =
      (hasFace acc.1 acc.2 dst.val || xs.any fun fi => hasFace m.1 m.2 fi.val && decide ((facePerm.get p).get fi = dst)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons fi xs ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hmf : hasFace m.1 m.2 fi.val = true
    · simp only [hmf, ↓reduceIte, Bool.true_and]
      rw [hasFace_setFace acc ((facePerm.get p).get fi) dst]
      by_cases hEq : (facePerm.get p).get fi = dst <;> by_cases hAcc : hasFace acc.1 acc.2 dst.val = true <;>
        simp [hEq, hAcc]
    · have hmf0 : hasFace m.1 m.2 fi.val = false := Bool.eq_false_iff.mpr hmf
      simp [hmf0]

private theorem decode_permMask (p : Fin 40) (m : UInt64 × UInt64) :
    decode (permMask p m).1 (permMask p m).2 = (decode m.1 m.2).image (fun f => f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding (pos p))) := by
  have hperm_eq : permMask p m =
      fin100.foldl (fun (a : UInt64 × UInt64) (fi : Fin 100) =>
        if hasFace m.1 m.2 fi.val then setFace a ((facePerm.get p).get fi).val else a) (0, 0) := rfl
  ext t
  simp only [mem_decode, Finset.mem_image]
  constructor
  · rintro ⟨dst, hdst, rfl⟩
    rw [hperm_eq, permMask_fold_invariant] at hdst
    have hz : hasFace 0 0 dst.val = false := by
      dsimp only [hasFace]; split_ifs <;> exact has64_zero _
    rw [hz, Bool.false_or, List.any_eq_true] at hdst
    obtain ⟨fi, _, hpair⟩ := hdst
    obtain ⟨hmf, heq⟩ := Bool.and_eq_true_iff.mp hpair
    have heq' := of_decide_eq_true heq
    refine ⟨poolVec[fi.val], ⟨fi, hmf, rfl⟩, ?_⟩
    rw [← heq', ← facePerm_spec p fi]
  · rintro ⟨f, ⟨fi, hmf, rfl⟩, rfl⟩
    let dst := (facePerm.get p).get fi
    refine ⟨dst, ?_, ?_⟩
    · rw [hperm_eq, permMask_fold_invariant]
      apply Bool.or_eq_true_iff.mpr; right
      rw [List.any_eq_true]
      exact ⟨fi, List.mem_finRange fi, Bool.and_eq_true_iff.mpr ⟨hmf, decide_eq_true rfl⟩⟩
    · exact facePerm_spec p fi

private def locatedFast (st : State) : Bool :=
  let faces := fin100.filter (fun fi => hasFace st.f0 st.f1 fi.val)
  let best := fin40.foldl (fun (pair : Nat × Fin 40) p =>
    let tbl := tablesFast[p.val]
    let key := faces.foldl (fun acc fi => acc + tbl[fi.val]) 0
    if pair.1 < key then (key, p) else pair) (0, 0)
  let j := catalogueMap.getD best.1 472
  if hj : j < 472 then
    (catalogueFP[j] == best.1) && ((templateMasks[j])[best.2.val] == (st.f0, st.f1))
  else false

private theorem located_of_fast {st : State} (h : locatedFast st = true) :
    located (decode st.f0 st.f1) = true := by
  dsimp only [locatedFast] at h
  set faces := fin100.filter (fun fi => hasFace st.f0 st.f1 fi.val)
  have hdec : decode st.f0 st.f1 = (faces.map fun fi => poolVec[fi.val]).toFinset := rfl
  have hnd : (faces.map fun fi => poolVec[fi.val]).Nodup :=
    List.Nodup.map (fun a b hab => poolVec_inj a b hab) ((List.nodup_finRange 100).filter _)
  have hfp (p : Fin 40) :
      faces.foldl (fun acc fi => acc + (tablesFast[p.val])[fi.val]) 0 =
        fingerprint (decode st.f0 st.f1) (tables.get p) := by
    rw [foldl_add_eq_sum, Nat.zero_add]
    unfold fingerprint
    rw [hdec, sum_toFinset_nodup _ hnd, List.map_map]
    congr 1
    apply List.map_congr_left
    intro fi _
    exact tablesFast_spec p fi
  have hcanon :
      fin40.foldl (fun (pair : Nat × Fin 40) p =>
        let tbl := tablesFast[p.val]
        let key := faces.foldl (fun acc fi => acc + tbl[fi.val]) 0
        if pair.1 < key then (key, p) else pair) (0, 0) = canonical (decode st.f0 st.f1) := by
    unfold canonical fin40
    have step : ∀ (ps : List (Fin 40)) (init : Nat × Fin 40),
        ps.foldl (fun (pair : Nat × Fin 40) p =>
          let tbl := tablesFast[p.val]
          let key := faces.foldl (fun acc fi => acc + tbl[fi.val]) 0
          if pair.1 < key then (key, p) else pair) init =
        ps.foldl (fun pair i =>
          let key := fingerprint (decode st.f0 st.f1) (tables.get i)
          if pair.1 < key then (key, i) else pair) init := by
      intro ps init
      induction ps generalizing init with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.foldl_cons]
        rw [hfp p]
        exact ih _
    exact step (List.finRange 40) (0, 0)
  set best := fin40.foldl (fun (pair : Nat × Fin 40) p =>
    let tbl := tablesFast[p.val]
    let key := faces.foldl (fun acc fi => acc + tbl[fi.val]) 0
    if pair.1 < key then (key, p) else pair) (0, 0)
  set j := catalogueMap.getD best.1 472
  split_ifs at h with hj
  obtain ⟨hfp_eq, hmask_eq⟩ := Bool.and_eq_true_iff.mp h
  have hfp_eq' : catalogueFP[j] = best.1 := beq_iff_eq.mp hfp_eq
  have hmask_eq' : (templateMasks[j])[best.2.val] = (st.f0, st.f1) := beq_iff_eq.mp hmask_eq
  let jf : Fin 472 := ⟨j, hj⟩
  have hmem_cat : (best.1, j) ∈ catalogue := by
    rw [← catalogue_eq_vec, List.mem_map]
    exact ⟨jf, List.mem_finRange jf, by simp [jf, hfp_eq']⟩
  have hne : catalogue.find? (fun q => decide (q.1 = best.1)) ≠ none :=
    find?_ne_none_of_mem _ _ (best.1, j) hmem_cat (decide_eq_true rfl)
  cases hfind : catalogue.find? (fun q => decide (q.1 = best.1)) with
  | none => exact absurd hfind hne
  | some row =>
    obtain ⟨hrmem, hrp⟩ := find?_mem_pred _ _ row hfind
    have hr1 : row.1 = best.1 := of_decide_eq_true hrp
    rw [← catalogue_eq_vec, List.mem_map] at hrmem
    obtain ⟨rf, _, rfl⟩ := hrmem
    dsimp only at hr1
    have hrf_eq : rf = jf := catalogueFP_inj rf jf (hr1.trans hfp_eq'.symm)
    have hcand : candidate (decode st.f0 st.f1) = some (rf.val, pos best.2) := by
      unfold candidate
      dsimp only
      rw [← hcanon, hfind]
      rfl
    show locatedOf (decode st.f0 st.f1) (candidate (decode st.f0 st.f1)) = true
    rw [hcand]
    simp only [locatedOf, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have htbase : decode (templateBase[j]).1 (templateBase[j]).2 = template j := (templateBase_spec jf).2
    have htm_eq : permMask best.2 templateBase[j] = (st.f0, st.f1) := by
      rw [← templateMasks_get jf best.2]; exact hmask_eq'
    rw [hrf_eq]
    exact (by rw [← htbase, ← decode_permMask best.2 templateBase[j], htm_eq] :
      (template jf.val).image (fun f => f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding (pos best.2))) = decode st.f0 st.f1)

@[inline] private def availMask (st : State) (fi : Fin 100) : Bool :=
  !hasFace st.f0 st.f1 fi.val && (faceEdgesArr.get fi &&& fullMaskOf st) == 0

@[inline] private def forcedMask (st : State) (fi : Fin 100) : Bool :=
  !hasFace st.f0 st.f1 fi.val && (faceEdgesArr.get fi &&& st.e1) == faceEdgesArr.get fi

private theorem availMask_iff {st : State} (hv : Valid st) (fi : Fin 100) :
    availMask st fi = available (decode st.f0 st.f1) poolVec[fi.val] := by
  dsimp only [availMask, available]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hnf, hand⟩
    constructor
    · intro hm
      obtain ⟨j, hj, heq⟩ := (mem_decode _ _ _).mp hm
      have := poolVec_inj j fi heq
      subst this
      rw [hnf] at hj; contradiction
    · intro e he
      have he2 : ∃ idx : Fin 51, e = twoVec[idx.val] := by
        rcases (faceEdges_spec fi).2.2.2.1 e |>.mp he with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨idx, rfl⟩ := he2
      have ht : has64 (faceEdgesArr.get fi) idx.val = true := by
        rw [hasFaceEdges_iff]; exact decide_eq_true he
      have hz : has64 (faceEdgesArr.get fi &&& fullMaskOf st) idx.val = false := by rw [hand, has64_zero]
      rw [has64_and _ _ _ (by omega), ht, Bool.true_and, fullMask_spec hv idx] at hz
      simpa using hz
  · rintro ⟨hnm, hedge⟩
    constructor
    · cases hf : hasFace st.f0 st.f1 fi.val with
      | false => rfl
      | true => exfalso; exact hnm ((mem_decode _ _ _).mpr ⟨fi, hf, rfl⟩)
    · apply eq_of_has64_eq
      intro k hk
      rw [has64_and _ _ _ hk, has64_zero]
      by_cases h51 : k < 51
      · let e : Fin 51 := ⟨k, h51⟩
        change (has64 (faceEdgesArr.get fi) e.val && has64 (fullMaskOf st) e.val) = false
        by_cases ht : has64 (faceEdgesArr.get fi) e.val = true
        · have he_ps : twoVec[e.val] ∈ (poolVec[fi.val]).powersetCard 2 := by
            rw [hasFaceEdges_iff] at ht; exact of_decide_eq_true ht
          have hlt := hedge _ he_ps
          rw [fullMask_spec hv e]
          simp [hlt]
        · have hf0 : has64 (faceEdgesArr.get fi) e.val = false := Bool.eq_false_iff.mpr ht
          simp [hf0]
      · rw [faceEdgesArr_hi fi k (by omega) hk]; rfl

private theorem forcedMask_iff {st : State} (hv : Valid st) (fi : Fin 100) :
    forcedMask st fi = join (decode st.f0 st.f1) poolVec[fi.val] := by
  dsimp only [forcedMask, join]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hnf, hand⟩
    constructor
    · intro hm
      obtain ⟨j, hj, heq⟩ := (mem_decode _ _ _).mp hm
      have := poolVec_inj j fi heq
      subst this; rw [hnf] at hj; contradiction
    · intro e he
      have he2 : ∃ idx : Fin 51, e = twoVec[idx.val] := by
        rcases (faceEdges_spec fi).2.2.2.1 e |>.mp he with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨idx, rfl⟩ := he2
      have ht : has64 (faceEdgesArr.get fi) idx.val = true := by
        rw [hasFaceEdges_iff]; exact decide_eq_true he
      have hband : has64 (faceEdgesArr.get fi &&& st.e1) idx.val = true := by rw [hand]; exact ht
      rw [has64_and _ _ _ (by omega), ht, Bool.true_and] at hband
      exact (mem_skeleton_iff_has64 hv idx).mpr hband
  · rintro ⟨hnm, hsub⟩
    constructor
    · cases hf : hasFace st.f0 st.f1 fi.val with
      | false => rfl
      | true => exfalso; exact hnm ((mem_decode _ _ _).mpr ⟨fi, hf, rfl⟩)
    · apply eq_of_has64_eq
      intro k hk
      rw [has64_and _ _ _ hk]
      by_cases h51 : k < 51
      · let e : Fin 51 := ⟨k, h51⟩
        change (has64 (faceEdgesArr.get fi) e.val && has64 st.e1 e.val) = has64 (faceEdgesArr.get fi) e.val
        by_cases ht : has64 (faceEdgesArr.get fi) e.val = true
        · have he_ps : twoVec[e.val] ∈ (poolVec[fi.val]).powersetCard 2 := by
            rw [hasFaceEdges_iff] at ht; exact of_decide_eq_true ht
          have hs1 : has64 st.e1 e.val = true := (mem_skeleton_iff_has64 hv e).mp (hsub he_ps)
          simp [ht, hs1]
        · have hf0 : has64 (faceEdgesArr.get fi) e.val = false := Bool.eq_false_iff.mpr ht
          simp [hf0]
      · rw [faceEdgesArr_hi fi k (by omega) hk]; simp

@[inline] private def countEdgeOpt (opt : List (Fin 100)) (e : Fin 51) : Nat :=
  opt.foldl (fun c fi => if has64 (faceEdgesArr.get fi) e.val then c + 1 else c) 0

private theorem countEdgeOpt_eq (opt : List (Fin 100)) (e : Fin 51) :
    countEdgeOpt opt e = (opt.filter fun fi => has64 (faceEdgesArr.get fi) e.val).length := by
  dsimp only [countEdgeOpt]
  have step (xs : List (Fin 100)) (init : Nat) :
      xs.foldl (fun c fi => if has64 (faceEdgesArr.get fi) e.val then c + 1 else c) init =
        init + (xs.filter fun fi => has64 (faceEdgesArr.get fi) e.val).length := by
    induction xs generalizing init with
    | nil => simp
    | cons fi xs ih =>
      simp only [List.foldl_cons, List.filter_cons]
      cases hc : has64 (faceEdgesArr.get fi) e.val with
      | true => simp only [↓reduceIte, List.length_cons]; rw [ih]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
  simpa using step opt 0

private def branchesFast (st : State) (opt fcd : List (Fin 100)) : List (Fin 100) :=
  match fcd.head? with
  | some fi => if fi ∈ opt then [fi] else []
  | none =>
    let sfMask := (quotaMask ||| st.e1) &&& (~~~fullMaskOf st)
    let sf := fin51.filter fun e => has64 sfMask e.val
    let best := sf.foldl (fun (acc : Nat × Option (Fin 51)) e =>
      let cnt := countEdgeOpt opt e
      if cnt < acc.1 then (cnt, some e) else acc) (opt.length, none)
    match best.2 with
    | none => opt
    | some e => opt.filter fun fi => has64 (faceEdgesArr.get fi) e.val

private theorem branchesFast_subset_opt (st : State) (opt fcd : List (Fin 100)) :
    ∀ fi ∈ branchesFast st opt fcd, fi ∈ opt := by
  dsimp only [branchesFast]
  cases fcd.head? with
  | some x =>
    dsimp only
    split_ifs with h
    · intro fi hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact h
    · intro fi hmem; simp at hmem
  | none =>
    dsimp only
    let sfMask := (quotaMask ||| st.e1) &&& (~~~fullMaskOf st)
    let sf := fin51.filter fun e => has64 sfMask e.val
    let rowOf : Option (Fin 51) → List (Fin 100)
      | none => opt
      | some e => opt.filter fun fi => has64 (faceEdgesArr.get fi) e.val
    have hinv : ∀ (es : List (Fin 51)) (acc : Nat × Option (Fin 51)),
        (∀ fi ∈ rowOf acc.2, fi ∈ opt) →
        ∀ fi ∈ rowOf (es.foldl (fun (a : Nat × Option (Fin 51)) e =>
          let cnt := countEdgeOpt opt e
          if cnt < a.1 then (cnt, some e) else a) acc).2, fi ∈ opt := by
      intro es
      induction es with
      | nil => intro acc h; exact h
      | cons e es ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · intro fi hmem; exact (List.mem_filter.mp hmem).1
        · exact h
    exact hinv sf (opt.length, none) (fun _ h => h)

private theorem branchesFast_eq {st : State} (hv : Valid st) :
    let opt := fin100.filter (availMask st)
    let fcd := fin100.filter (forcedMask st)
    (branchesFast st opt fcd).map (fun fi => poolVec[fi.val]) = branches (decode st.f0 st.f1) := by
  intro opt fcd
  have hopt_eq : opt.map (fun fi => poolVec[fi.val]) = choices (decode st.f0 st.f1) := by
    unfold choices
    rw [← pool_eq_map, List.filter_map]
    congr 1; apply List.filter_congr
    intro fi _; exact availMask_iff hv fi
  have hfcd_eq : fcd.map (fun fi => poolVec[fi.val]) = forced (decode st.f0 st.f1) := by
    unfold forced
    rw [← pool_eq_map, List.filter_map]
    congr 1; apply List.filter_congr
    intro fi _; exact forcedMask_iff hv fi
  dsimp only [branchesFast, branches]
  rw [← hfcd_eq, ← hopt_eq]
  cases hfhd : fcd.head? with
  | none =>
    simp only [List.head?_map, hfhd, Option.map_none]
    let sfMask := (quotaMask ||| st.e1) &&& (~~~fullMaskOf st)
    let sf := fin51.filter fun e => has64 sfMask e.val
    have hsf_eq : sf.map (fun e => twoVec[e.val]) = shortfalls (decode st.f0 st.f1) := by
      unfold shortfalls
      rw [← two_eq_map, List.filter_map]
      congr 1; apply List.filter_congr
      intro e _
      dsimp only [sfMask]
      have he1_b : has64 st.e1 e.val = decide (twoVec[e.val] ∈ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.skeleton (decode st.f0 st.f1)) :=
        Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using (mem_skeleton_iff_has64 hv e).symm)
      rw [has64_and _ _ _ (by omega), has64_or _ _ _ (by omega), has64_not _ _ (by omega),
        quotaMask_spec e, he1_b, fullMask_spec hv e]
      simp only [Bool.not_not]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, Function.comp_def, decide_eq_true_eq]
    have hrow_map (e : Fin 51) :
        (opt.filter fun fi => has64 (faceEdgesArr.get fi) e.val).map (fun fi => poolVec[fi.val]) =
          (opt.map fun fi => poolVec[fi.val]).filter fun t => decide (twoVec[e.val] ⊆ t) := by
      rw [List.filter_map]
      congr 1; apply List.filter_congr
      intro fi _; exact hasFaceEdges_sub_iff fi e
    rw [← hsf_eq, List.map_map]
    dsimp only [Function.comp_def]
    let rowOf : Option (Fin 51) → List (Fin 100)
      | none => opt
      | some e => opt.filter fun fi => has64 (faceEdgesArr.get fi) e.val
    have hfold : ∀ (es : List (Fin 51)) (acc : Nat × Option (Fin 51)),
        acc.1 = (rowOf acc.2).length →
        (rowOf (es.foldl (fun (a : Nat × Option (Fin 51)) e =>
          let cnt := countEdgeOpt opt e
          if cnt < a.1 then (cnt, some e) else a) acc).2).map (fun fi => poolVec[fi.val]) =
        (es.map fun e => (opt.map fun fi => poolVec[fi.val]).filter fun t => decide (twoVec[e.val] ⊆ t)).foldl
          (fun best row => if row.length < best.length then row else best)
          ((rowOf acc.2).map fun fi => poolVec[fi.val]) := by
      intro es
      induction es with
      | nil => intro acc _; rfl
      | cons e es ih =>
        intro acc hlen
        simp only [List.map_cons, List.foldl_cons]
        rw [← hrow_map e]
        have hlen' : countEdgeOpt opt e = (rowOf (some e)).length := countEdgeOpt_eq opt e
        rw [List.length_map, List.length_map, ← hlen, ← hlen']
        by_cases hlt : countEdgeOpt opt e < acc.1
        · simp only [hlt, ↓reduceIte]
          exact ih (countEdgeOpt opt e, some e) hlen'
        · simp only [hlt, ↓reduceIte]
          exact ih acc hlen
    exact hfold sf (opt.length, none) rfl
  | some fi =>
    simp only [List.head?_map, hfhd, Option.map_some]
    have hmem_iff : fi ∈ opt ↔ poolVec[fi.val] ∈ opt.map fun x => poolVec[x.val] := by
      constructor
      · intro h; exact List.mem_map.mpr ⟨fi, h, rfl⟩
      · intro h
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
        have := poolVec_inj x fi heq
        subst this; exact hx
    by_cases hmem : fi ∈ opt
    · have hmem' := hmem_iff.mp hmem
      simp [hmem, hmem']
    · have hmem' : poolVec[fi.val] ∉ opt.map fun x => poolVec[x.val] := fun h => hmem (hmem_iff.mpr h)
      simp [hmem, hmem']

private def searchFast (st : State) (rem : Nat) : Bool :=
  match rem with
  | 0 => !requiredFast st || locatedFast st
  | n + 1 =>
    let fcd := fin100.filter (forcedMask st)
    if !(st.skelCard ≤ 23 && st.card + fcd.length ≤ 12) then true
    else
      let opt := fin100.filter (availMask st)
      (branchesFast st opt fcd).all fun fi => searchFast (insertState st fi) n

private theorem searchFast_sound (rem : Nat) :
    ∀ {st : State}, Valid st → searchFast st rem = true → search (decode st.f0 st.f1) rem = true := by
  induction rem with
  | zero =>
    intro st hv hs
    unfold searchFast at hs
    unfold search
    cases hreq : decide (required (decode st.f0 st.f1)) with
    | false => simp
    | true =>
      have hr : required (decode st.f0 st.f1) := of_decide_eq_true hreq
      have hrf := requiredFast_of_required hv hr
      rw [hrf] at hs
      simp only [Bool.not_true, Bool.false_or] at hs
      simp [located_of_fast hs]
  | succ n ih =>
    intro st hv hs
    unfold searchFast at hs
    unfold search
    set opt := fin100.filter (availMask st)
    set fcd := fin100.filter (forcedMask st)
    have hfits_eq : decide (st.skelCard ≤ 23 ∧ st.card + fcd.length ≤ 12) = fits (decode st.f0 st.f1) := by
      unfold fits
      rw [hv.skel_ok, hv.card_ok]
      have hfcd_nd : (fcd.map fun fi => poolVec[fi.val]).Nodup :=
        List.Nodup.map (fun a b hab => poolVec_inj a b hab) ((List.nodup_finRange 100).filter _)
      have hfcd_map : fcd.map (fun fi => poolVec[fi.val]) = forced (decode st.f0 st.f1) := by
        unfold forced fcd
        rw [← pool_eq_map, List.filter_map]
        congr 1; apply List.filter_congr; intro fi _; exact forcedMask_iff hv fi
      rw [← hfcd_map, List.toFinset_card_of_nodup hfcd_nd, List.length_map]
    by_cases hfits : st.skelCard ≤ 23 ∧ st.card + fcd.length ≤ 12
    · have hfits_b : fits (decode st.f0 st.f1) = true := by rw [← hfits_eq]; exact decide_eq_true hfits
      simp only [hfits_b, Bool.not_true, Bool.false_or]
      rw [List.all_eq_true]
      intro t ht
      rw [← branchesFast_eq hv, List.mem_map] at ht
      obtain ⟨fi, hfi_mem, rfl⟩ := ht
      have hopt_fi := (List.mem_filter.mp (branchesFast_subset_opt st opt fcd fi hfi_mem)).2
      dsimp only [availMask] at hopt_fi
      obtain ⟨hfa, hfb⟩ := Bool.and_eq_true_iff.mp hopt_fi
      have hv' : Valid (insertState st fi) :=
        insertState_valid hv fi (by simpa using hfa) (beq_iff_eq.mp hfb)
      have hins_dec : insert poolVec[fi.val] (decode st.f0 st.f1) = decode (insertState st fi).f0 (insertState st fi).f1 := by
        rw [insertState_f0, insertState_f1, decode_insertState]
      rw [hins_dec]
      have hs' : searchFast (insertState st fi) n = true := by
        have hs_all : ∀ x ∈ branchesFast st opt fcd, searchFast (insertState st x) n = true := by
          have hs_or : (23 < st.skelCard ∨ 12 < st.card + fcd.length) ∨
              ∀ x ∈ branchesFast st opt fcd, searchFast (insertState st x) n = true := by
            simpa [List.all_eq_true] using hs
          rcases hs_or with (hgt | hgt) | hall
          · exfalso; omega
          · exfalso; omega
          · exact hall
        exact hs_all fi hfi_mem
      exact ih hv' hs'
    · have hfits_b : fits (decode st.f0 st.f1) = false := by rw [← hfits_eq]; exact decide_eq_false hfits
      simp [hfits_b]

private theorem whole_fast : searchFast ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ 12 = true := by native_decide

/-- All possible fixed-label central disks, recomputed via verified bitmask search from empty. -/
theorem checked_whole : search ∅ 12 = true := by
  have h := searchFast_sound 12 empty_valid whole_fast
  rw [empty_decode] at h
  exact h

end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
