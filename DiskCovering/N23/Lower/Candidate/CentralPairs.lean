module

public import DiskCovering.N23.Lower.Candidate.CentralCatalogue
public import DiskCovering.N23.Lower.Candidate.CanonicalFanInput
public import DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex
import Std.Data.HashSet.Lemmas
meta import DiskCovering.N23.Lower.Candidate.CentralCatalogue
meta import DiskCovering.N23.Lower.Candidate.CanonicalFanInput
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex

@[expose] public section

/-! The original 277 × 120 canonical pairs, checked against literal
source face subsets. The two combinatorial rejections return explicit
vertices (low degree or a zero-fan separating chord); their impossibility
in a real prepared cover is proved in the geometry layer.

Only this light directory and the complete Catalan central catalogue are
used here. No area matrix, DBM closure, optimizer, or replacement geometry
is part of this finite gate.
-/
namespace DiskCovering.N23.Lower.Candidate.CentralPairs

open DiskCovering.N23.Lower.Candidate.WheelCatalogue DiskCovering.N23.Lower.Candidate.CentralCatalogue
open scoped BigOperators

def annulusFaces (f : Fan) : Finset (Finset ℕ) :=
  ((List.finRange 7).flatMap (fun i =>
    (List.range (f i)).map (fun k => vertices ((Role.fan i k).face f)) ++
      [vertices ((Role.rim i).face f)])).toFinset

def centralFaces (q : Disk) : Finset (Finset ℕ) :=
  q.image (fun t => t.image (fun v => 15+v.val))

def networkFaces (f : Fan) (q : Disk) : Finset (Finset ℕ) :=
  annulusFaces f ∪ centralFaces q

def wheel : Disk := Finset.univ.image rootFace

def badDegree (f : Fan) (q : Disk) : Bool :=
  decide (∃ i : Fin 7, DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree q (rim i)+f i+1<4)

def badSeparation (f : Fan) (q : Disk) : Bool :=
  decide (∃ i : Fin 7, f i=0 ∧
    adjacent q (rim ((finRotate 7).symm i)) (rim (finRotate 7 i)))

def candidate (f : Fan) (q : Disk) : Bool := decide (q=wheel ∧ ∀ i,2≤f i)

def matchCheck (f : Fan) (q : Disk) (s : DiskCovering.N23.Lower.Residual.Source) : Bool :=
  decide (3≤s.section ∧ s.section≤6 ∧ s.boundary=15 ∧
    (s.centers=22 ∨ s.centers=23) ∧ s.fans=List.ofFn f) &&
  s.faces.all (fun t => decide
    (t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers ∧ vertices t∈networkFaces f q))

def matched (f : Fan) (q : Disk) : Bool := Residual.Directory.sources.any (matchCheck f q)

structure Matching (f : Fan) (q : Disk) (s : DiskCovering.N23.Lower.Residual.Source) : Prop where
  boundary : s.boundary=15
  centers : s.centers=22 ∨ s.centers=23
  face : ∀ t∈s.faces, t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers ∧
    vertices t∈networkFaces f q

theorem matchCheck_sound {f : Fan} {q : Disk} {s : DiskCovering.N23.Lower.Residual.Source}
    (h : matchCheck f q s=true) : Matching f q s := by
  rw [matchCheck,Bool.and_eq_true_iff] at h
  obtain ⟨_,_,hb,hc,_⟩ := of_decide_eq_true h.1
  refine ⟨hb,hc,?_⟩
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h.2 t ht)

def pairCheck : Bool := DiskCovering.N23.Lower.Candidate.CanonicalFanInput.words.all (fun f =>
  catalogue.checkAll (fun q =>
    ((badDegree f q || badSeparation f q) || candidate f q) || matched f q))

private def sourceFitsFan (f : Fan) (s : DiskCovering.N23.Lower.Residual.Source) : Bool :=
  decide (3≤s.section ∧ s.section≤6 ∧ s.boundary=15 ∧
    (s.centers=22 ∨ s.centers=23) ∧ s.fans=List.ofFn f)

private def sourceFitsFaces (faces : Finset (Finset Nat)) (s : DiskCovering.N23.Lower.Residual.Source) : Bool :=
  s.faces.all (fun t => decide
    (t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers ∧ vertices t∈faces))

private def neighbours (q : Disk) (i : Vertex) : Finset Vertex :=
  ((q.filter (i ∈ ·)).biUnion id).erase i

private theorem neighbours_eq (q : Disk) (i : Vertex) : neighbours q i =
    DiskCovering.N23.Lower.Candidate.CentralCatalogue.neighbors q i := by
  ext j
  simp only [neighbours, DiskCovering.N23.Lower.Candidate.CentralCatalogue.neighbors, Finset.mem_erase, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, adjacent, id_eq]
  constructor
  · rintro ⟨ne, t, ⟨ht, hi⟩, hj⟩
    exact ⟨ne.symm, t, ht, hi, hj⟩
  · rintro ⟨ne, t, ht, hi, hj⟩
    exact ⟨ne.symm, t, ⟨ht, hi⟩, hj⟩

private def fastDegree (f : Fan) (q : Disk) : Bool :=
  decide (∃ i : Fin 7, (neighbours q (rim i)).card+f i+1<4)

private def fastSeparation (f : Fan) (q : Disk) : Bool :=
  decide (∃ i : Fin 7, f i=0 ∧
    rim (finRotate 7 i) ∈ neighbours q (rim ((finRotate 7).symm i)))

private theorem fastDegree_eq (f : Fan) (q : Disk) : fastDegree f q = badDegree f q := by
  unfold fastDegree badDegree
  apply decide_eq_decide.mpr
  simp only [neighbours_eq, DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree]

private theorem fastSeparation_eq (f : Fan) (q : Disk) :
    fastSeparation f q = badSeparation f q := by
  apply decide_eq_decide.mpr
  simp only [neighbours_eq, DiskCovering.N23.Lower.Candidate.CentralCatalogue.neighbors, Finset.mem_filter, Finset.mem_univ, true_and]

private def indexedPairCheck : Bool :=
  DiskCovering.N23.Lower.Candidate.CanonicalFanInput.words.all fun f =>
    let sources := Residual.Directory.sources.filter (sourceFitsFan f)
    let annulus := annulusFaces f
    catalogue.checkAll fun q =>
      ((fastDegree f q || fastSeparation f q) || candidate f q) ||
        (let faces := annulus ∪ centralFaces q
         sources.any (sourceFitsFaces faces))

private theorem indexedPairCheck_eq : indexedPairCheck = pairCheck := by
  simp only [indexedPairCheck, pairCheck, List.any_filter, fastDegree_eq, fastSeparation_eq]
  rfl

theorem pair_checked : pairCheck=true := by
  rw [← indexedPairCheck_eq]
  native_decide

theorem classification (f : Fan) (hf : f∈DiskCovering.N23.Lower.Candidate.CanonicalFanInput.words)
    (q : Disk) (hq : q∈catalogue) :
    (∃ i : Fin 7, DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree q (rim i)+f i+1<4) ∨
    (∃ i : Fin 7, f i=0 ∧ adjacent q (rim ((finRotate 7).symm i)) (rim (finRotate 7 i))) ∨
    (q=wheel ∧ ∀ i,2≤f i) ∨
    ∃ s∈Residual.Directory.sources, Matching f q s := by
  have checked := pair_checked
  unfold pairCheck at checked
  have hf' := List.all_eq_true.mp checked f hf
  have h := (Finset.checkAll_eq_true _ _).mp hf' q hq
  simp only [Bool.or_eq_true_iff] at h
  rcases h with ((hd | hs) | hc) | hm
  · exact Or.inl (of_decide_eq_true hd)
  · exact Or.inr (Or.inl (of_decide_eq_true hs))
  · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true hc)))
  · obtain ⟨s,hs,hmatch⟩ := List.any_eq_true.mp hm
    exact Or.inr (Or.inr (Or.inr ⟨s,hs,matchCheck_sound hmatch⟩))

def selectedFan (f : Fan) : Fan := fun i => f ((selectSymmetry f).rim i)

def SelectionComplete : Prop := ∀ a : Fin 6 → Fin 5,
  Admissible (complete a) → selectedFan (complete a)∈DiskCovering.N23.Lower.Candidate.CanonicalFanInput.words

instance selectionDecidable : Decidable SelectionComplete := by
  unfold SelectionComplete
  infer_instance

def selectionCheck : Bool := decide SelectionComplete

private def fanIndex : Std.HashSet (List Nat) :=
  Std.HashSet.ofList (DiskCovering.N23.Lower.Candidate.CanonicalFanInput.words.map List.ofFn)

private theorem fanIndex_eq (f : Fan) :
    fanIndex.contains (List.ofFn f) = true ↔ f ∈ DiskCovering.N23.Lower.Candidate.CanonicalFanInput.words := by
  simp only [fanIndex, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map,
    List.ofFn_inj, exists_eq_right]

private def selectionCached : Bool :=
  let index := fanIndex
  (Finset.univ : Finset (Fin 6 → Fin 5)).checkAll fun a =>
    let f := complete a
    if Admissible f then
      let sym := selectSymmetry f
      index.contains (List.ofFn fun i => f (sym.rim i))
    else true

private theorem selectionCached_eq : selectionCached = decide SelectionComplete := by
  rw [Bool.eq_iff_iff]
  simp only [selectionCached, Finset.checkAll_eq_true, Finset.mem_univ, true_implies,
    ite_eq_right_iff, fanIndex_eq, SelectionComplete, decide_eq_true_eq]
  rfl

theorem selection_checked : decide SelectionComplete = true := by
  rw [← selectionCached_eq]
  native_decide

theorem selectedFan_mem (f : Fan) (hf : Admissible f) :
    selectedFan f∈DiskCovering.N23.Lower.Candidate.CanonicalFanInput.words := by
  obtain ⟨a,ha⟩ := complete_of_admissible f hf
  have exhaustive : SelectionComplete := @of_decide_eq_true SelectionComplete selectionDecidable selection_checked
  have h := exhaustive a
  rw [ha] at h
  exact h hf

def inverseShift (a : Symmetry) : Fin 7 :=
  if a.reversed then a.shift else ⟨(7-a.shift.val)%7,Nat.mod_lt _ (by decide)⟩

theorem core_inverse_check : ∀ (shift : Fin 7) (rev : Bool) (v : Fin 8),
    dihedralLabel (inverseShift ⟨shift,rev⟩) rev (dihedralLabel shift rev v)=v ∧
    dihedralLabel shift rev (dihedralLabel (inverseShift ⟨shift,rev⟩) rev v)=v := by
  native_decide

def coreEquiv (a : Symmetry) : Fin 8 ≃ Fin 8 where
  toFun := dihedralLabel a.shift a.reversed
  invFun := dihedralLabel (inverseShift a) a.reversed
  left_inv := fun v => (core_inverse_check a.shift a.reversed v).1
  right_inv := fun v => (core_inverse_check a.shift a.reversed v).2

theorem core_root (a : Symmetry) : coreEquiv a root=root := by
  change dihedralLabel a.shift a.reversed root = root
  rfl

theorem core_rim (a : Symmetry) (i : Fin 7) : coreEquiv a (rim i)=rim (a.rim i) := by
  apply Fin.ext
  change (dihedralLabel a.shift a.reversed (rim i)).val = (rim (a.rim i)).val
  rw [dihedralLabel, dite_eq_left (show (rim i).val < 7 from i.isLt)]
  simp only [rim,Fin.val_castSucc,WheelCatalogue.Symmetry.rim]
  cases a.reversed <;> rfl

def mapDisk (e : Fin 8 ≃ Fin 8) (q : Disk) : Disk := q.image (fun t => t.image e)

theorem map_adjacent (e : Fin 8 ≃ Fin 8) (q : Disk) (a b : Fin 8) :
    adjacent (mapDisk e q) a b ↔ adjacent q (e.symm a) (e.symm b) := by
  constructor
  · rintro ⟨hab,t,ht,ha,hb⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨x,hx,hxa⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,hyb⟩ := Finset.mem_image.mp hb
    refine ⟨e.symm.injective.ne hab,u,hu,?_,?_
      ⟩
    · simpa only [← hxa,Equiv.symm_apply_apply] using hx
    · simpa only [← hyb,Equiv.symm_apply_apply] using hy
  · rintro ⟨hab,t,ht,ha,hb⟩
    refine ⟨fun h => hab (congrArg e.symm h),t.image e,
      Finset.mem_image.mpr ⟨t,ht,rfl⟩,?_,?_
      ⟩
    · exact Finset.mem_image.mpr ⟨e.symm a,ha,e.apply_symm_apply a⟩
    · exact Finset.mem_image.mpr ⟨e.symm b,hb,e.apply_symm_apply b⟩

theorem map_degree (e : Fin 8 ≃ Fin 8) (q : Disk) (a : Fin 8) :
    DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree (mapDisk e q) a=DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree q (e.symm a) := by
  have he : (neighbors (mapDisk e q) a).image e.symm=neighbors q (e.symm a) := by
    ext b
    constructor
    · rintro hb
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (map_adjacent e q a c).mp (Finset.mem_filter.mp hc).2⟩
    · intro hb
      refine Finset.mem_image.mpr ⟨e b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_
        ⟩,e.symm_apply_apply b⟩
      apply (map_adjacent e q a (e b)).mpr
      simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp hb).2
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ e.symm.injective] at hc
  exact hc

def selectedDisk (f : Fan) (q : Disk) : Disk := mapDisk (coreEquiv (selectSymmetry f)).symm q

theorem selectedDisk_mem (f : Fan) (q : Disk) (hq : q∈catalogue) :
    selectedDisk f q∈catalogue :=
  dihedral_closed q hq (inverseShift (selectSymmetry f)) (selectSymmetry f).reversed

theorem selected_degree (f : Fan) (q : Disk) (i : Fin 7) :
    DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree (selectedDisk f q) (rim i)=
      DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree q (rim ((selectSymmetry f).rim i)) := by
  rw [selectedDisk,map_degree,Equiv.symm_symm,core_rim]

theorem selected_root_degree (f : Fan) (q : Disk) :
    DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree (selectedDisk f q) root=DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree q root := by
  rw [selectedDisk,map_degree,Equiv.symm_symm,core_root]

theorem wheel_degree : DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree wheel root=7 := by native_decide

private theorem rim_neighbors_check : ∀ (shift : Fin 7) (rev : Bool) (i : Fin 7),
    ({(⟨shift,rev⟩ : Symmetry).rim ((finRotate 7).symm i),
       (⟨shift,rev⟩ : Symmetry).rim (finRotate 7 i)} : Finset (Fin 7)) =
      {((finRotate 7).symm ((⟨shift,rev⟩ : Symmetry).rim i)),
       finRotate 7 ((⟨shift,rev⟩ : Symmetry).rim i)} := by native_decide

private theorem rim_neighbors_distinct : ∀ i : Fin 7,
    (finRotate 7).symm i≠finRotate 7 i := by native_decide

theorem selected_separation (f : Fan) (q : Disk) (i : Fin 7)
    (h : adjacent (selectedDisk f q) (rim ((finRotate 7).symm i)) (rim (finRotate 7 i))) :
    adjacent q (rim ((finRotate 7).symm ((selectSymmetry f).rim i)))
      (rim (finRotate 7 ((selectSymmetry f).rim i))) := by
  rw [selectedDisk,map_adjacent,Equiv.symm_symm,core_rim,core_rim] at h
  have he := rim_neighbors_check (selectSymmetry f).shift (selectSymmetry f).reversed i
  have hn : (selectSymmetry f).rim ((finRotate 7).symm i)≠
      (selectSymmetry f).rim (finRotate 7 i) := by
    intro hh
    exact h.1 (congrArg rim hh)
  have hm := (Geometry.FiniteComplex.FinitePolygonComplex.pair_eq_pair hn
    (rim_neighbors_distinct ((selectSymmetry f).rim i))).mp he
  rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simpa only [ha,hb] using h
  · obtain ⟨hne,t,ht,ha',hb'⟩ := h
    exact ⟨by simpa only [ha,hb] using hne.symm,t,ht,
      by simpa only [hb] using hb',by simpa only [ha] using ha'⟩

theorem face_label_image (a : Symmetry) (f : Fan) (t : DiskCovering.N23.Lower.Residual.Face) :
    vertices (a.face f t)=(vertices t).image (a.label f) := by
  simp only [WheelCatalogue.Symmetry.face,vertices,Finset.image_insert,Finset.image_singleton]

theorem core_label (a : Symmetry) (f : Fan) (v : Fin 8) :
    a.label f (15+v.val)=15+(coreEquiv a v).val := by
  change a.label f (15+v.val) = 15+(dihedralLabel a.shift a.reversed v).val
  by_cases hv : v.val<7
  · have h0 : ¬15+v.val<15 := by omega
    have h1 : 15+v.val<22 := by omega
    simp only [WheelCatalogue.Symmetry.label,dite_eq_right h0,dite_eq_left h1,Nat.add_sub_cancel_left,
      dihedralLabel,dite_eq_left hv,WheelCatalogue.Symmetry.rim]
    cases a.reversed <;> rfl
  · have h0 : ¬15+v.val<15 := by omega
    have h1 : ¬15+v.val<22 := by omega
    rw [WheelCatalogue.Symmetry.label, dite_eq_right h0, dite_eq_right h1, dihedralLabel, dite_eq_right hv]
    rfl

def AnnulusRelabelComplete : Prop := ∀ a : Fin 6 → Fin 5,
  Admissible (complete a) → ∀ t∈annulusFaces (selectedFan (complete a)),
    t.image ((selectSymmetry (complete a)).label (complete a))∈annulusFaces (complete a)

instance annulusRelabelDecidable : Decidable AnnulusRelabelComplete := by
  unfold AnnulusRelabelComplete
  infer_instance

def annulusRelabelCheck : Bool := decide AnnulusRelabelComplete

private def relabelCached : Bool :=
  (Finset.univ : Finset (Fin 6 → Fin 5)).checkAll fun a =>
    let f := complete a
    if Admissible f then
      let sym := selectSymmetry f
      let original := annulusFaces f
      (annulusFaces (fun i => f (sym.rim i))).checkAll fun t =>
        decide (t.image (sym.label f) ∈ original)
    else true

private theorem relabelCached_eq : relabelCached = decide AnnulusRelabelComplete := by
  rw [Bool.eq_iff_iff]
  simp only [relabelCached, Finset.checkAll_eq_true, Finset.mem_univ, true_implies,
    ite_eq_right_iff, AnnulusRelabelComplete, decide_eq_true_eq]
  rfl

theorem annulus_relabel_checked : decide AnnulusRelabelComplete = true := by
  rw [← relabelCached_eq]
  native_decide

theorem annulus_relabel (f : Fan) (hf : Admissible f) (t : Finset ℕ)
    (ht : t∈annulusFaces (selectedFan f)) :
    t.image ((selectSymmetry f).label f)∈annulusFaces f := by
  obtain ⟨a,ha⟩ := complete_of_admissible f hf
  have exhaustive : AnnulusRelabelComplete := @of_decide_eq_true AnnulusRelabelComplete annulusRelabelDecidable annulus_relabel_checked
  have h := exhaustive a
  rw [ha] at h
  exact h hf t ht

theorem network_relabel (f : Fan) (hf : Admissible f) (q : Disk) (t : Finset ℕ)
    (ht : t∈networkFaces (selectedFan f) (selectedDisk f q)) :
    t.image ((selectSymmetry f).label f)∈networkFaces f q := by
  rcases Finset.mem_union.mp ht with ht | ht
  · exact Finset.mem_union_left _ (annulus_relabel f hf t ht)
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨v,hv,?_
      ⟩
    rw [Finset.image_image,Finset.image_image]
    apply Finset.image_congr
    intro x _
    change 15+x.val = (selectSymmetry f).label f
      (15+((coreEquiv (selectSymmetry f)).symm x).val)
    rw [core_label,Equiv.apply_symm_apply]

structure PhysicalMatching (f : Fan) (q : Disk) (s : DiskCovering.N23.Lower.Residual.Source) : Prop where
  boundary : s.boundary=15
  centers : s.centers=22 ∨ s.centers=23
  face : ∀ t∈s.faces, t.1<s.centers ∧ t.2.1<s.centers ∧ t.2.2<s.centers ∧
    vertices ((selectSymmetry f).face f t)∈networkFaces f q

theorem physicalMatching {f : Fan} {q : Disk} {s : DiskCovering.N23.Lower.Residual.Source}
    (hf : Admissible f) (M : Matching (selectedFan f) (selectedDisk f q) s) :
    PhysicalMatching f q s := by
  refine ⟨M.boundary,M.centers,?_
    ⟩
  intro t ht
  obtain ⟨ha,hb,hc,hm⟩ := M.face t ht
  refine ⟨ha,hb,hc,?_
    ⟩
  rw [face_label_image]
  exact network_relabel f hf q (vertices t) hm

end DiskCovering.N23.Lower.Candidate.CentralPairs
