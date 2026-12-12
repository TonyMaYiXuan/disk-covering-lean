module

public import DiskCovering.N29.Lower.B16.K10.SectorRoute
meta import DiskCovering.N29.Lower.B16.K10.SectorRoute

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (centralStar)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes)
open Fin.NatCast

def undo (s : Shell) (b : Bool) (j : Shell) : Shell := if b then s-j else j-s
def chartSite (s : Shell) (b : Bool) (v : Site13) : Site13 :=
  if h:v.val<10 then shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b ⟨v.val,h⟩) else v
def chartPerm (p : Fin 6) : Fin 6 := ![1,0,3,2,5,4] p
def Sector.spun (m : Sector) (s : Shell) (b : Bool) : Sector :=
  let ears:=(List.finRange 10).filter (fun i=>m.ears.testBit (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b i).val)
  let mask:=(ears.map fun j=>2^j.val).sum
  let advance:=if b then m.root.getD ((m.parts.getD 0 0)%m.root.length) 0 else m.start
  let v:=m.parts
  let parts:=if !b then v else if m.triangle then [v.getD 0 0,v.getD 2 0,v.getD 1 0]
    else [v.getD 0 0,v.getD 3 0,v.getD 2 0,v.getD 1 0]
  ⟨m.triangle,mask,undo s b advance,parts,if b && m.triangle then chartPerm m.perm else m.perm⟩

def Sector.neighbors (m : Sector) (v : Site13) :=
  ((faceSet m.faces).filter (fun f=>v∈f)).biUnion (fun f=>f.erase v)
def Sector.incident (m : Sector) (v : Site13) := ((faceSet m.faces).filter (fun f=>v∈f)).card
def Sector.deepLoss (m : Sector) (j : Fin 3) := loss (m.incident (m.deep j.val))
def Sector.normalTax (m : Sector) := if m.triangle then
  max (max (m.deepLoss 0) (max (m.deepLoss 1) (m.deepLoss 2)))
    ((m.deepLoss 0 + m.deepLoss 1 + m.deepLoss 2)/3)
  else max (m.deepLoss 0 + m.deepLoss 2) (m.deepLoss 1)
def Sector.signature (m : Sector) : Nat × List Nat :=
  (if m.triangle then 1 else 2,m.ears::m.start.val::m.parts)

def spunOK (i : Shape) (m : Sector) (s : Shell) (b : Bool) : Prop :=
  let t:=m.spun s b
  t.ok t.faces ∧ (faceSet t.faces).image (fun f=>f.image (chartSite s b))=DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source i ∧
  (∀ j∈t.peaks,t.incident (shell13 j)=1 ∧ ∃ F∈t.faces,
    shell13 (j-1)∈nodes F ∧ shell13 (j+1)∈nodes F) ∧
  (∀ j : Fin 3,4≤t.incident (t.deep j.val) ∧ t.incident (t.deep j.val)≤9) ∧
  (∀ j k : Fin 3,t.deep j.val=t.deep k.val→j=k) ∧
  (∀ j : Fin 3,10≤(t.deep j.val).val) ∧
  (¬t.triangle → ∀ F∈t.faces,t.deep 0∉nodes F ∨ t.deep 2∉nodes F)
instance (i m s b) : Decidable (spunOK i m s b) := by
  unfold spunOK
  dsimp only
  let t := m.spun s b
  let _ : Decidable (∀ j∈t.peaks,t.incident (shell13 j)=1 ∧ ∃ F∈t.faces,
      shell13 (j-1)∈nodes F ∧ shell13 (j+1)∈nodes F) := List.decidableBAll _ _
  let _ : Decidable (¬t.triangle → ∀ F∈t.faces,t.deep 0∉nodes F ∨ t.deep 2∉nodes F) := inferInstance
  infer_instance

def testSource (i : Shape) : Bool :=
  match atShape i with
  | none=>false
  | some code=>match description code with
    | some (.cap _) => true
    | some (.sector m) => decide (∀ (s : Shell) (b : Bool),spunOK i m s b)
    | none=>false

private def triMask (t : Tri13) : Nat :=
  (1 <<< t.1.val) ||| (1 <<< t.2.1.val) ||| (1 <<< t.2.2.val)

private def faceMask (f : Finset Site13) : Nat := f.sum fun v => 2 ^ v.val

private def triRankTab : Array Nat :=
  TenDisk.Catalog.triples.zipIdx.foldl (fun a q => a.setIfInBounds (faceMask q.1) q.2)
    (Array.replicate 8192 286)

private theorem triRankTab_sound :
    ∀ k : Fin 286,
      (match TenDisk.Catalog.triples[k.val]? with
      | some f => triRankTab[faceMask f]?.getD 286 == k.val
      | none => false) = true := by native_decide

private theorem triples_len_286 : TenDisk.Catalog.triples.length = 286 := by native_decide

private theorem zipIdx_map_fst_aux {α : Type _} (xs : List α) (n : Nat) :
    (xs.zipIdx n).map Prod.fst = xs := by
  induction xs generalizing n <;> simp [List.zipIdx, *]

private theorem zipIdx_map_snd_aux {α : Type _} (xs : List α) (n : Nat) :
    (xs.zipIdx n).map Prod.snd = List.range' n xs.length := by
  induction xs generalizing n <;> simp [List.zipIdx, List.range'_succ, *]

private theorem triMask_eq_faceMask (a b c : Site13) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triMask (a, b, c) = faceMask (nodes (a, b, c)) := by
  have h : ∀ u v w : Site13, u ≠ v → u ≠ w → v ≠ w →
      triMask (u, v, w) = faceMask (nodes (u, v, w)) := by native_decide
  exact h a b c hab hac hbc

private theorem triRankTab_mem_source {i : Shape} {f : Finset Site13} {r : Nat}
    (hbit : ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat).testBit (285 - r) = true)
    (heq : TenDisk.Catalog.triples[r]? = some f) :
    f ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source i := by
  unfold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨(f, r), List.mem_filter.mpr ⟨?_, hbit⟩, rfl⟩
  exact List.mem_iff_getElem?.mpr ⟨r, by simp [heq]⟩

private theorem source_card_eq_14 : ∀ i : Shape,
    ((List.range 286).filter fun r => ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat).testBit (285 - r)).length = 14 := by
  native_decide

private theorem source_card_14 (i : Shape) : (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source i).card = 14 := by
  have hmapSnd : (TenDisk.Catalog.triples.zipIdx.map Prod.snd) = List.range 286 := by
    rw [zipIdx_map_snd_aux, triples_len_286, List.range_eq_range']
  have hcode : (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source i).card ≤ 14 := by
    unfold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    have hlen : (TenDisk.Catalog.triples.zipIdx.filter fun q =>
        ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat).testBit (285 - q.2)).length =
        ((List.range 286).filter fun r =>
          ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat).testBit (285 - r)).length := by
      rw [← hmapSnd, List.filter_map, List.length_map]
      rfl
    rw [hlen, source_card_eq_14 i]
  have hge : 14 ≤ (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source i).card := by
    have hnodup : TenDisk.Catalog.triples.Nodup := by native_decide
    unfold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source
    have hmapNodup : ((TenDisk.Catalog.triples.zipIdx.filter fun q =>
        ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat).testBit (285 - q.2)).map Prod.fst).Nodup := by
      have hsub : ((TenDisk.Catalog.triples.zipIdx.filter fun q =>
          ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat).testBit (285 - q.2)).map Prod.fst).Sublist
          (TenDisk.Catalog.triples.zipIdx.map Prod.fst) :=
        List.Sublist.map Prod.fst List.filter_sublist
      change List.Sublist _ (TenDisk.Catalog.triples.zipIdx.map Prod.fst) at hsub
      rw [show (TenDisk.Catalog.triples.zipIdx 0).map Prod.fst = TenDisk.Catalog.triples from zipIdx_map_fst_aux _ 0] at hsub
      exact hnodup.sublist hsub
    rw [List.toFinset_card_of_nodup hmapNodup, List.length_map]
    have hlen : (TenDisk.Catalog.triples.zipIdx.filter fun q =>
        ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat).testBit (285 - q.2)).length =
        ((List.range 286).filter fun r =>
          ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat).testBit (285 - r)).length := by
      rw [← hmapSnd, List.filter_map, List.length_map]
      rfl
    rw [hlen, source_card_eq_14 i]
  omega

private theorem chartSite_inj (s : Shell) (b : Bool) : Function.Injective (chartSite s b) := by
  have h : ∀ (s : Shell) (b : Bool), Function.Injective (chartSite s b) := by native_decide
  exact h s b

private def spunOKFast (code : Nat) (m : Sector) (s : Shell) (b : Bool) : Bool :=
  let t := m.spun s b
  let fs := t.faces
  let peaks := t.peaks
  let d0 := t.deep 0
  let d1 := t.deep 1
  let d2 := t.deep 2
  let ms := fs.map triMask
  let inc := fun v : Site13 =>
    fs.foldl (fun (c : Nat) F => if F.1 == v || F.2.1 == v || F.2.2 == v then c + 1 else c) (0 : Nat)
  !t.ears.testBit t.start.val &&
  decide (t.root.length = t.parts.sum) &&
  peaks.all (fun j => !peaks.contains (j + 1)) &&
  decide (fs.length = 14) &&
  decide (balance fs ((List.finRange 10).map shell13)) &&
  fs.all (fun F => F.1 != F.2.1 && F.1 != F.2.2 && F.2.1 != F.2.2) &&
  decide ms.Nodup &&
  fs.all (fun F =>
    let F' : Tri13 := (chartSite s b F.1, chartSite s b F.2.1, chartSite s b F.2.2)
    let rk := triRankTab[triMask F']?.getD 286
    decide (rk < 286) && code.testBit (285 - rk)) &&
  peaks.all (fun j =>
    inc (shell13 j) == 1 &&
    fs.any (fun F =>
      let a := shell13 (j - 1); let c := shell13 (j + 1)
      (F.1 == a || F.2.1 == a || F.2.2 == a) && (F.1 == c || F.2.1 == c || F.2.2 == c))) &&
  decide (4 ≤ inc d0 ∧ inc d0 ≤ 9 ∧ 4 ≤ inc d1 ∧ inc d1 ≤ 9 ∧ 4 ≤ inc d2 ∧ inc d2 ≤ 9) &&
  decide (d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧ 10 ≤ d0.val ∧ 10 ≤ d1.val ∧ 10 ≤ d2.val) &&
  (t.triangle || fs.all (fun F =>
    !(F.1 == d0 || F.2.1 == d0 || F.2.2 == d0) || !(F.1 == d2 || F.2.1 == d2 || F.2.2 == d2)))

private theorem foldl_inc_eq (fs : List Tri13) (v : Site13) :
    fs.foldl (fun (c : Nat) F => if F.1 == v || F.2.1 == v || F.2.2 == v then c + 1 else c) 0 =
      (fs.filter (fun F => decide (v ∈ nodes F))).length := by
  have hgen (acc : Nat) :
      fs.foldl (fun (c : Nat) F => if F.1 == v || F.2.1 == v || F.2.2 == v then c + 1 else c) acc =
        acc + (fs.filter (fun F => decide (v ∈ nodes F))).length := by
    induction fs generalizing acc with
    | nil => simp
    | cons F fs ih =>
      simp only [List.foldl_cons, List.filter_cons]
      have hmem : (F.1 == v || F.2.1 == v || F.2.2 == v) = decide (v ∈ nodes F) := by
        rcases F with ⟨a, b, c⟩
        apply Bool.eq_iff_iff.mpr
        simp only [nodes, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
        tauto
      rw [hmem]
      cases decide (v ∈ nodes F)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
      · simp only [↓reduceIte, List.length_cons, ih (acc + 1)]; omega
  simpa using hgen 0

private theorem incident_eq_filter (t : Sector) (hnodup : (t.faces.map nodes).Nodup) (v : Site13) :
    t.incident v = (t.faces.filter (fun F => decide (v ∈ nodes F))).length := by
  unfold Sector.incident faceSet
  have hfilt : (t.faces.map nodes).toFinset.filter (fun f => v ∈ f) =
      ((t.faces.filter (fun F => decide (v ∈ nodes F))).map nodes).toFinset := by
    ext f
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨F, hF, rfl⟩, hv⟩
      exact ⟨F, ⟨hF, hv⟩, rfl⟩
    · rintro ⟨F, ⟨hF, hv⟩, rfl⟩
      exact ⟨⟨F, hF, rfl⟩, hv⟩
  rw [hfilt, List.toFinset_card_of_nodup, List.length_map]
  have hsub : ((t.faces.filter (fun F => decide (v ∈ nodes F))).map nodes).Sublist (t.faces.map nodes) :=
    List.Sublist.map nodes List.filter_sublist
  exact hnodup.sublist hsub

private theorem triRankTab_exact (F : Finset Site13) (r : Nat)
    (hlook : triRankTab[faceMask F]?.getD 286 = r)
    (hcard : F.card = 3) :
    TenDisk.Catalog.triples[r]? = some F := by
  have hmem : F ∈ TenDisk.Catalog.triples.toFinset := by
    rw [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.all_triples, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hcard⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hmem)
  have hklt : k < 286 := by
    have := (List.getElem?_eq_some_iff.mp hk).1
    rw [triples_len_286] at this
    exact this
  have htab := triRankTab_sound ⟨k, hklt⟩
  rw [hk] at htab
  simp only [beq_iff_eq] at htab
  have heq : k = r := htab.symm.trans hlook
  rwa [heq] at hk

private theorem spunOK_of_fast {i : Shape} {m : Sector} {s : Shell} {b : Bool}
    (h : spunOKFast ((DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat) m s b = true) :
    spunOK i m s b := by
  unfold spunOKFast at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hear, hroot⟩, hpeaksAdj⟩, hlen⟩, hbal⟩, hdistinct⟩, hmsNodup⟩, hsrc⟩, hpeaks⟩, hdeg⟩, hdeep⟩, htri⟩ := h
  set t := m.spun s b
  have hnodup : (t.faces.map nodes).Nodup := by
    have hmap : t.faces.map triMask = (t.faces.map nodes).map faceMask := by
      rw [List.map_map]
      apply List.map_congr_left
      intro F hF
      obtain ⟨⟨h12, h13⟩, h23⟩ := hdistinct F hF
      exact triMask_eq_faceMask F.1 F.2.1 F.2.2 h12 h13 h23
    rw [hmap] at hmsNodup
    exact List.Nodup.of_map faceMask hmsNodup
  have hinc (v : Site13) : t.incident v =
      t.faces.foldl (fun (c : Nat) F => if (F.1 = v ∨ F.2.1 = v) ∨ F.2.2 = v then c + 1 else c) 0 := by
    have heq := foldl_inc_eq t.faces v
    simp only [Bool.or_eq_true, beq_iff_eq] at heq
    rw [heq, incident_eq_filter t hnodup v]
  have hsrcEq : (faceSet t.faces).image (fun f => f.image (chartSite s b)) = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source i := by
    have hsub : (faceSet t.faces).image (fun f => f.image (chartSite s b)) ⊆ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source i := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
      obtain ⟨⟨h12, h13⟩, h23⟩ := hdistinct F hF
      obtain ⟨hrk, hbit⟩ := hsrc F hF
      have hinj := chartSite_inj s b
      have h12' : chartSite s b F.1 ≠ chartSite s b F.2.1 := hinj.ne h12
      have h13' : chartSite s b F.1 ≠ chartSite s b F.2.2 := hinj.ne h13
      have h23' : chartSite s b F.2.1 ≠ chartSite s b F.2.2 := hinj.ne h23
      have hnodes : (nodes F).image (chartSite s b) =
          nodes (chartSite s b F.1, chartSite s b F.2.1, chartSite s b F.2.2) := by
        simp [nodes, Finset.image_insert, Finset.image_singleton]
      have hmaskEq : triMask (chartSite s b F.1, chartSite s b F.2.1, chartSite s b F.2.2) =
          faceMask ((nodes F).image (chartSite s b)) := by
        rw [hnodes]
        exact triMask_eq_faceMask _ _ _ h12' h13' h23'
      rw [hmaskEq] at hrk hbit
      have hcard3 : ((nodes F).image (chartSite s b)).card = 3 := by
        rw [hnodes]; unfold nodes
        rw [Finset.card_insert_of_notMem (by simp [h12', h13']),
          Finset.card_insert_of_notMem (by simp [h23']), Finset.card_singleton]
      have hget := triRankTab_exact _ _ rfl hcard3
      exact triRankTab_mem_source hbit hget
    apply Finset.eq_of_subset_of_card_le hsub
    rw [source_card_14 i, Finset.card_image_of_injective _ (Finset.image_injective (chartSite_inj s b)),
      faceSet, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  refine ⟨⟨fun hh => Bool.false_ne_true (hear.symm.trans hh), hroot, fun j hj hmem => ?_, hlen, rfl, hbal, hnodup⟩,
    hsrcEq, fun j hj => ?_, fun j => ?_, fun j k hjk => ?_, fun j => ?_, fun hnt F hF => ?_⟩
  · have := hpeaksAdj j hj
    exact absurd hmem (by simpa [List.contains_iff_mem] using this)
  · obtain ⟨hi1, F, hF, hhas⟩ := hpeaks j hj
    rw [hinc]
    refine ⟨hi1, F, hF, ?_, ?_⟩
    · rcases hhas.1 with (ha | ha) | ha <;> simp [nodes, ha]
    · rcases hhas.2 with (hc | hc) | hc <;> simp [nodes, hc]
  · rw [hinc]
    fin_cases j <;> dsimp
    · exact ⟨hdeg.1, hdeg.2.1⟩
    · exact ⟨hdeg.2.2.1, hdeg.2.2.2.1⟩
    · exact ⟨hdeg.2.2.2.2.1, hdeg.2.2.2.2.2⟩
  · fin_cases j <;> fin_cases k
    all_goals first | rfl | exact absurd hjk hdeep.1 | exact absurd hjk hdeep.2.1 |
      exact absurd hjk hdeep.2.2.1 | exact absurd hjk.symm hdeep.1 |
      exact absurd hjk.symm hdeep.2.1 | exact absurd hjk.symm hdeep.2.2.1
  · fin_cases j
    · exact hdeep.2.2.2.1
    · exact hdeep.2.2.2.2.1
    · exact hdeep.2.2.2.2.2
  · rcases htri with ht | hall
    · exact absurd ht hnt
    · have hF' := hall F hF
      simp only [nodes, Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases hF' with h0 | h2
      · left
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
        exact ⟨h0.1.1.symm, h0.1.2.symm, h0.2.symm⟩
      · right
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
        exact ⟨h2.1.1.symm, h2.1.2.symm, h2.2.symm⟩

private def testSourceFast (i : Shape) : Bool :=
  match atShape i with
  | none => false
  | some code => match description code with
    | some (.cap _) => true
    | some (.sector m) =>
      let srcCode := (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes[i.val]?.getD 0).toNat
      (List.finRange 10).all fun s => spunOKFast srcCode m s false && spunOKFast srcCode m s true
    | none => false

private theorem testSource_of_fast (i : Shape) (h : testSourceFast i = true) :
    testSource i = true := by
  unfold testSource
  unfold testSourceFast at h
  cases ha : atShape i with
  | none => simp [ha] at h
  | some code =>
    simp only [ha] at h ⊢
    cases hd : description code with
    | none => simp [hd] at h
    | some desc =>
      simp only [hd] at h ⊢
      cases desc with
      | cap c => rfl
      | sector m =>
        apply decide_eq_true
        intro s b
        have hs := List.all_eq_true.mp h s (List.mem_finRange s)
        obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hs
        cases b
        · exact spunOK_of_fast hf
        · exact spunOK_of_fast ht

private theorem models_fast : ∀ i : Shape, testSourceFast i = true := by native_decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem models : ∀ i : Shape,testSource i=true :=
  fun i => testSource_of_fast i (models_fast i)

noncomputable section
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open scoped BigOperators Classical
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl}
def SectorRoute.model (R : SectorRoute D Q W L) : Sector := R.sector.spun R.mesh.start R.mesh.backward
def SectorRoute.relabel (R : SectorRoute D Q W L) : Site13 ↪ Fin n :=
  (⟨chartSite R.mesh.start R.mesh.backward,(by native_decide : ∀ s : Shell,∀ b : Bool,Function.Injective (chartSite s b)) _ _⟩ :
    Site13 ↪ Site13).trans L.label
theorem SectorRoute.shell_label (R : SectorRoute D Q W L) (j : Shell) :
    R.relabel (shell13 j)=v (W.perm (pose R.route R.flip R.start j)) := by
  simpa [SectorRoute.relabel,chartSite,shell13,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite,j.isLt] using R.mesh.actual j
theorem SectorRoute.deep_label (R : SectorRoute D Q W L) (z : Site13) (h : 10≤z.val) :
    R.relabel z∈B15.Classification.FifteenOuter.deep D Q := by
  simpa [SectorRoute.relabel,chartSite,not_lt.mpr h] using L.deep z h
theorem SectorRoute.valid (R : SectorRoute D Q W L) : spunOK L.index R.sector R.mesh.start R.mesh.backward := by
  have test:=models L.index
  have all : ∀ (s : Shell) (b : Bool),spunOK L.index R.sector s b := by
    simpa only [testSource,R.mesh.spec.1,R.description,decide_eq_true_eq] using test
  exact all _ _
theorem SectorRoute.faces (R : SectorRoute D Q W L) :
    (faceSet R.model.faces).image (fun t=>t.map R.relabel)=onBlock D.labels.1 Q := by
  rw [←L.faces,←R.valid.2.1,Finset.image_image]
  apply Finset.image_congr
  intro t _
  simp [relabel,Finset.map_eq_image,Finset.image_image,Function.comp_def]
theorem SectorRoute.incidence (R : SectorRoute D Q W L) (i : Site13) :
    R.model.incident i=centralStar D Q (R.relabel i) := by
  unfold Sector.incident centralStar
  rw [←R.faces,Finset.filter_image,Finset.card_image_of_injective _ (Finset.map_injective R.relabel)]
  congr 1
  ext F;simp
theorem SectorRoute.trueFace (R : SectorRoute D Q W L) {f : Tri13} (mem : f∈R.model.faces) :
    (nodes f).map R.relabel∈D.labels.1 := by
  have t : nodes f∈faceSet R.model.faces := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem,rfl⟩)
  have m:=Finset.mem_image_of_mem (fun F=>Finset.map R.relabel F) t
  rw [R.faces] at m
  exact (Finset.mem_filter.mp m).1

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
