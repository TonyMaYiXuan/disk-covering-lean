module

public import DiskCovering.N18.Lower.Classification.SupportExtractionEuler
public import DiskCovering.N18.Lower.Classification.CapFanLabeling
public import DiskCovering.N18.Lower.Classification.IrredundantDegree

@[expose] public section

/-!
The literal inner labeling of the actual supported disk.

The first k labels are the k vertices of the extracted supported circle,
in their existing order.  There is at most one further actual inner site.
Every III face is encoded injectively, so the Euler count and every actual
edge incidence survive the encoding.  In the one-deep case all neighbors
of the last vertex are inner, and its actual degree is at least four.
These are precisely the inputs of the independently defined finite
small-disk checker; no polygon table is supplied as an assumption.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

namespace InnerLabelCode

variable {n : ℕ} (label : Fin n ≃ InnerVertex P)

theorem value_label (i : Fin n) :
    innerLabelValue P label (label i).val=i.val := by
  simp [innerLabelValue,(label i).property]

theorem value_lt (v : Vertex P) (hv : v∈P.innerSites) :
    innerLabelValue P label v<n := by
  simpa only [innerLabelValue,dite_eq_left hv] using (label.symm ⟨v,hv⟩).isLt

theorem value_injective : Set.InjOn (innerLabelValue P label) P.innerSites := by
  intro u hu v hv h
  have hi : label.symm ⟨u,hu⟩=label.symm ⟨v,hv⟩ := by
    apply Fin.ext
    have hu' : u ∈ P.innerSites := hu
    have hv' : v ∈ P.innerSites := hv
    unfold innerLabelValue at h
    rw [dite_eq_left hu',dite_eq_left hv'] at h
    exact h
  exact congrArg Subtype.val (label.symm.injective hi)

theorem label_value_injective : Function.Injective (fun i : Fin n => (label i).val) := by
  intro i j h
  exact label.injective (Subtype.ext h)

def faceCode (f : Face P) : Finset ℕ := f.val.image (innerLabelValue P label)

theorem mem_faceCode (f : Face P) (hf : III P f) (i : Fin n) :
    i.val∈faceCode P label f ↔ (label i).val∈f.val := by
  constructor
  · intro hi
    obtain ⟨v,hvf,hvi⟩ := Finset.mem_image.mp hi
    have heq : v=(label i).val := value_injective P label
      (III_vertex_inner P f hf v hvf) (label i).property
      (hvi.trans (value_label P label i).symm)
    simpa only [← heq] using hvf
  · intro hi
    exact Finset.mem_image.mpr ⟨(label i).val,hi,value_label P label i⟩

theorem faceCode_card (f : Face P) (hf : III P f) : (faceCode P label f).card=3 := by
  have hinj : Set.InjOn (innerLabelValue P label) f.val := by
    intro u hu v hv h
    exact value_injective P label (III_vertex_inner P f hf u hu)
      (III_vertex_inner P f hf v hv) h
  exact (Finset.card_image_of_injOn hinj).trans f.card

theorem faceCode_subset (f : Face P) (hf : III P f) :
    faceCode P label f⊆Finset.range n := by
  intro i hi
  obtain ⟨v,hvf,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (value_lt P label v (III_vertex_inner P f hf v hvf))

theorem faceCode_injective : Set.InjOn (faceCode P label) (innerFaces P) := by
  intro f hf g hg hfg
  have hfIII : III P f := (Finset.mem_filter.mp hf).2
  have hgIII : III P g := (Finset.mem_filter.mp hg).2
  apply Subtype.ext
  ext v
  constructor
  · intro hv
    have hm : innerLabelValue P label v∈faceCode P label g := by
      rw [← hfg]
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hcode⟩ := Finset.mem_image.mp hm
    have heq : w=v := value_injective P label (III_vertex_inner P g hgIII w hw)
      (III_vertex_inner P f hfIII v hv) hcode
    simpa only [heq] using hw
  · intro hv
    have hm : innerLabelValue P label v∈faceCode P label f := by
      rw [hfg]
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hcode⟩ := Finset.mem_image.mp hm
    have heq : w=v := value_injective P label (III_vertex_inner P f hfIII w hw)
      (III_vertex_inner P g hgIII v hv) hcode
    simpa only [heq] using hw

theorem faces_eq : actualInnerFaceSets P label=(innerFaces P).image (faceCode P label) := rfl

theorem faces_card : (actualInnerFaceSets P label).card=(innerFaces P).card := by
  rw [faces_eq]
  exact Finset.card_image_of_injOn (faceCode_injective P label)

theorem faces_triangles : ∀ f∈actualInnerFaceSets P label,
    f⊆Finset.range n ∧ f.card=3 := by
  intro q hq
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
  have hIII : III P f := (Finset.mem_filter.mp hf).2
  exact ⟨faceCode_subset P label f hIII,faceCode_card P label f hIII⟩

theorem pair_multiplicity (a b : Fin n) (hab : a≠b) :
    DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity (actualInnerFaceSets P label) {a.val,b.val}=
      (Finset.univ.filter (fun f : Face P => III P f ∧
        incident P f s((label a).val,(label b).val))).card := by
  have hab' : (label a).val≠(label b).val := (label_value_injective P label).ne hab
  let T : Finset (Face P) := Finset.univ.filter (fun f => III P f ∧
    incident P f s((label a).val,(label b).val))
  have hfilter : (actualInnerFaceSets P label).filter
      (fun f => {a.val,b.val}⊆f)=T.image (faceCode P label) := by
    ext q
    constructor
    · intro hq
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
      have hIII : III P f := (Finset.mem_filter.mp hf).2
      have hp := (Finset.mem_filter.mp hq).2
      refine Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hIII,?_⟩,rfl⟩
      exact (pair_incident_iff P f _ _).2 ⟨hab',
        (mem_faceCode P label f hIII a).1 (hp (by simp)),
        (mem_faceCode P label f hIII b).1 (hp (by simp))⟩
    · intro hq
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
      have hIII := (Finset.mem_filter.mp hf).2.1
      have hp := (pair_incident_iff P f _ _).1 (Finset.mem_filter.mp hf).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hIII⟩,rfl⟩,?_⟩
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact (mem_faceCode P label f hIII a).2 hp.2.1
      · exact (mem_faceCode P label f hIII b).2 hp.2.2
  unfold DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity
  rw [hfilter]
  apply Finset.card_image_of_injOn
  intro f hf g hg h
  exact faceCode_injective P label
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hf).2.1⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hg).2.1⟩) h

end InnerLabelCode

namespace SupportedExtraction

variable (S : SupportedExtraction P)

def rawBranch : DiskCovering.N18.Lower.Classification.Census.Branch :=
  ⟨P.boundary.count,S.circle.length,P.innerSites.card-S.circle.length⟩

theorem rawBranch_mem : S.rawBranch P∈DiskCovering.N18.Lower.Classification.Census.branches := by
  have h := (S.actual_eighteen P).2
  rcases h with ⟨hB,hI,hk⟩ | ⟨hB,hI,hk⟩ | ⟨hB,hI,hk⟩ |
    ⟨hB,hI,hk⟩ | ⟨hB,hI,hk⟩ <;> simp [rawBranch,DiskCovering.N18.Lower.Classification.Census.branches,hB,hI,hk]

theorem rawBranch_inner_count :
    (S.rawBranch P).k+(S.rawBranch P).deep=P.innerSites.card := by
  have hle := P.circle_card_le_inner (S.toSupportedCircle P)
  dsimp [rawBranch]
  omega

/-- Extend the actual cyclic injection by the sole missing actual site,
when it exists. The circle's order and its first k labels are unchanged. -/
theorem innerLabel_exists : ∃ label :
    Fin ((S.rawBranch P).k+(S.rawBranch P).deep) ≃ InnerVertex P,
    ∀ i : Fin S.circle.length,
      (label ⟨i.val,by dsimp [rawBranch]; omega⟩).val=S.circle.vertex i := by
  have hcsub := S.circle.vertices_inner P
  have hccard := S.circle.vertices_card P
  rcases S.inner_count_alternatives P with hsame | ⟨hdeep,_⟩
  · have heq : S.circle.vertices P=P.innerSites :=
      Finset.eq_of_subset_of_card_le hcsub (by omega)
    have hn : (S.rawBranch P).k+(S.rawBranch P).deep=S.circle.length := by
      dsimp [rawBranch]
      omega
    let f : Fin ((S.rawBranch P).k+(S.rawBranch P).deep) → InnerVertex P := fun i =>
      ⟨S.circle.vertex ⟨i.val,by rw [← hn]; exact i.isLt⟩,
        hcsub (S.circle.vertex_mem P _)⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hv := congrArg Subtype.val hij
      have hi := S.circle.vertex_injective hv
      exact Fin.ext (congrArg (fun t : Fin S.circle.length => t.val) hi)
    have hsurj : Function.Surjective f := by
      intro v
      have hv : v.val∈S.circle.vertices P := heq.symm ▸ v.property
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
      refine ⟨⟨i.val,by rw [hn]; exact i.isLt⟩,?_⟩
      exact Subtype.ext hi
    refine ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,?_⟩
    intro i
    rfl
  · obtain ⟨z,hzface,hzorigin⟩ := S.selected_origin_site P
    have hzinner : z∈P.innerSites := S.origin.inner z hzface
    have hznot : z∉S.circle.vertices P := by
      intro hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact (not_lt_of_ge hzorigin) (S.deep_circle_no_origin P hdeep i)
    have hinsert : insert z (S.circle.vertices P)⊆P.innerSites := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hzinner
      · exact hcsub hv
    have heq : insert z (S.circle.vertices P)=P.innerSites := by
      apply Finset.eq_of_subset_of_card_le hinsert
      simpa only [Finset.card_insert_of_notMem hznot,hccard,hdeep] using
        (le_rfl : S.circle.length+1≤S.circle.length+1)
    have hn : (S.rawBranch P).k+(S.rawBranch P).deep=S.circle.length+1 := by
      dsimp [rawBranch]
      omega
    let f : Fin ((S.rawBranch P).k+(S.rawBranch P).deep) → InnerVertex P := fun i =>
      if hi : i.val<S.circle.length then
        ⟨S.circle.vertex ⟨i.val,hi⟩,hcsub (S.circle.vertex_mem P _)⟩ else ⟨z,hzinner⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hv := congrArg Subtype.val hij
      by_cases hi : i.val<S.circle.length <;> by_cases hj : j.val<S.circle.length
      · simp only [f,dite_eq_left hi,dite_eq_left hj] at hv
        exact Fin.ext (congrArg (fun t : Fin S.circle.length => t.val)
          (S.circle.vertex_injective hv))
      · simp only [f,dite_eq_left hi,dite_eq_right hj] at hv
        exact False.elim (hznot (hv ▸ S.circle.vertex_mem P ⟨i.val,hi⟩))
      · simp only [f,dite_eq_right hi,dite_eq_left hj] at hv
        exact False.elim (hznot (hv.symm ▸ S.circle.vertex_mem P ⟨j.val,hj⟩))
      · apply Fin.ext
        have hib := i.isLt
        have hjb := j.isLt
        omega
    have hsurj : Function.Surjective f := by
      intro v
      have hv : v.val∈insert z (S.circle.vertices P) := heq.symm ▸ v.property
      rcases Finset.mem_insert.mp hv with hv | hv
      · refine ⟨⟨S.circle.length,by rw [hn]; omega⟩,?_⟩
        apply Subtype.ext
        simpa [f] using hv.symm
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
        refine ⟨⟨i.val,by rw [hn]; omega⟩,?_⟩
        apply Subtype.ext
        simpa [f,i.isLt] using hi
    refine ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,?_⟩
    intro i
    change (f ⟨i.val,by dsimp [rawBranch]; omega⟩).val = S.circle.vertex i
    simp [f,i.isLt]

theorem innerGraph_connected (S : SupportedExtraction P) : (innerGraph P).Connected := by
  let root : InnerVertex P := ⟨S.circle.vertex ⟨0,S.circle.length_pos⟩,
    S.circle.vertices_inner P (S.circle.vertex_mem P _)⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨root,?_⟩
  intro target
  have hwalk : ∀ {v : Vertex P},
      Relation.ReflTransGen (selectedGraph P S.coeff).Adj root.val v →
      ∀ hv : v∈P.innerSites, (innerGraph P).Reachable root ⟨v,hv⟩ := by
    intro v hr
    induction hr with
    | refl => intro _; exact SimpleGraph.Reachable.rfl
    | tail _ hab ih =>
        intro hv
        obtain ⟨hne,f,hf,hfa,hfb⟩ := hab
        have haInner := III_vertex_inner P f (S.onlyIII f hf) _ hfa
        exact (ih haInner).trans (SimpleGraph.Adj.reachable
          (show (innerGraph P).Adj ⟨_,haInner⟩ ⟨_,hv⟩ from
            selectedGraph_le P S.coeff ⟨hne,f,hf,hfa,hfb⟩))
  apply hwalk
  have hreach := S.selected_connected P root.val root.property target.val target.property
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  exact hreach

private theorem pairFinset_eq_cases {α : Type*} [DecidableEq α]
    {a b c d : α} (hab : a≠b) (h : ({a,b} : Finset α)={c,d}) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ha : a=c ∨ a=d := by
    have hm : a∈({c,d} : Finset α) := h ▸ (by simp)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hb : b=c ∨ b=d := by
    have hm : b∈({c,d} : Finset α) := h ▸ (by simp)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hab (ha.trans hb.symm))
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact False.elim (hab (ha.trans hb.symm))

private theorem cycle_pair_code {k a b : ℕ} (hab : a≠b) :
    ({a,b} : Finset ℕ)∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet k ↔
      ∃ i : Fin k, s(a,b)=s(i.val,(finRotate k i).val) := by
  constructor
  · intro h
    obtain ⟨i,hi,hset⟩ := Finset.mem_image.mp h
    let j : Fin k := ⟨i,Finset.mem_range.mp hi⟩
    refine ⟨j,?_⟩
    rw [finRotate_val]
    exact Sym2.eq_iff.mpr (pairFinset_eq_cases hab hset.symm)
  · rintro ⟨i,hi⟩
    refine Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
    rcases Sym2.eq_iff.mp hi with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb,finRotate_val]
    · rw [ha,hb,finRotate_val]
      ext j
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto

variable (label : Fin ((S.rawBranch P).k+(S.rawBranch P).deep) ≃ InnerVertex P)
variable (hlabel : ∀ i : Fin S.circle.length,
  (label ⟨i.val,by dsimp [rawBranch]; omega⟩).val=S.circle.vertex i)

include hlabel

theorem label_circle_code (i : Fin S.circle.length) :
    innerLabelValue P label (S.circle.vertex i)=i.val := by
  rw [← hlabel i]
  exact DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.value_label P label _

theorem label_pair_boundary
    (a b : Fin ((S.rawBranch P).k+(S.rawBranch P).deep)) (hab : a≠b) :
    ({a.val,b.val} : Finset ℕ)∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet S.circle.length ↔
      ∃ i : Fin S.circle.length,
        s((label a).val,(label b).val)=
          s(S.circle.vertex i,S.circle.vertex (finRotate S.circle.length i)) := by
  rw [cycle_pair_code (fun h => hab (Fin.ext h))]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rcases Sym2.eq_iff.mp hi with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha' : a=⟨i.val,by dsimp [rawBranch]; omega⟩ := Fin.ext ha
      have hb' : b=⟨(finRotate S.circle.length i).val,by dsimp [rawBranch]; omega⟩ := Fin.ext hb
      rw [ha',hb',hlabel i,hlabel (finRotate S.circle.length i)]
    · have ha' : a=⟨(finRotate S.circle.length i).val,by dsimp [rawBranch]; omega⟩ := Fin.ext ha
      have hb' : b=⟨i.val,by dsimp [rawBranch]; omega⟩ := Fin.ext hb
      rw [ha',hb',hlabel i,hlabel (finRotate S.circle.length i)]
      exact Sym2.eq_swap
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    have hm := congrArg (Sym2.map (innerLabelValue P label)) hi
    change s(innerLabelValue P label (label a).val,innerLabelValue P label (label b).val)=
      s(innerLabelValue P label (S.circle.vertex i),
        innerLabelValue P label (S.circle.vertex (finRotate S.circle.length i))) at hm
    simpa only [DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.value_label,S.label_circle_code P label hlabel] using hm

theorem label_pair_incidence
    (a b : Fin ((S.rawBranch P).k+(S.rawBranch P).deep)) (hab : a≠b) :
    if ({a.val,b.val} : Finset ℕ)∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet S.circle.length then
      DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity (actualInnerFaceSets P label) {a.val,b.val}=1
    else DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity (actualInnerFaceSets P label) {a.val,b.val}=0 ∨
      DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity (actualInnerFaceSets P label) {a.val,b.val}=2 := by
  simp_rw [DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.pair_multiplicity P label a b hab]
  by_cases hcyc : ({a.val,b.val} : Finset ℕ)∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet S.circle.length
  · rw [ite_eq_left hcyc]
    obtain ⟨i,hi⟩ := (S.label_pair_boundary P label hlabel a b hab).1 hcyc
    let e : Edge P := ⟨s((label a).val,(label b).val),by
      rw [hi]
      exact (S.circle.edge P i).property⟩
    have h := S.inner_boundary_exact P e
    rw [ite_eq_left ⟨i,hi⟩] at h
    exact h
  · rw [ite_eq_right hcyc]
    have hnot : ¬∃ i : Fin S.circle.length,
        s((label a).val,(label b).val)=
          s(S.circle.vertex i,S.circle.vertex (finRotate S.circle.length i)) :=
      fun h => hcyc ((S.label_pair_boundary P label hlabel a b hab).2 h)
    by_cases he : s((label a).val,(label b).val)∈(graph P).edgeSet
    · right
      let e : Edge P := ⟨s((label a).val,(label b).val),he⟩
      have hII : ∀ v, v∈e.val → v∈P.innerSites := by
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact (label a).property
        · exact (label b).property
      have h := S.inner_boundary_exact P e
      rw [ite_eq_right hnot,ite_eq_left hII] at h
      exact h
    · left
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨f,hf⟩
      exact he (incident_edge P f _ (Finset.mem_filter.mp hf).2.2)

theorem label_deep_neighbors (hd : (S.rawBranch P).deep=1) :
    4≤(DiskCovering.N18.Lower.Classification.Census.vertexNeighbors (actualInnerFaceSets P label) (S.rawBranch P).k).card := by
  let d : Fin ((S.rawBranch P).k+(S.rawBranch P).deep) :=
    ⟨(S.rawBranch P).k,by omega⟩
  let v : Vertex P := (label d).val
  have hv : v∈P.innerSites := (label d).property
  have hvnot : v∉S.circle.vertices P := by
    intro hvc
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hvc
    have hid : (⟨i.val,by dsimp [rawBranch]; omega⟩ :
        Fin ((S.rawBranch P).k+(S.rawBranch P).deep))=d :=
      DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.label_value_injective P label ((hlabel i).trans hi)
    have hval := congrArg Fin.val hid
    have hiB := i.isLt
    dsimp [d,rawBranch] at hval
    omega
  have hdegree := inner_degree_ge_four P v (Finset.mem_sdiff.mp hv).2
  have hneighborInner : ∀ a∈(graph P).neighborFinset v, a∈P.innerSites := by
    intro a ha
    have hadj := (graph P).mem_neighborFinset v a |>.mp ha
    have hnot : a∉P.diagram.toPreparedCover.boundaryOwners := by
      intro ho
      exact S.deep_no_outer_neighbor P v hv hvnot a ho hadj
    simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites,hnot]
  have hsubset : ((graph P).neighborFinset v).image (innerLabelValue P label)⊆
      DiskCovering.N18.Lower.Classification.Census.vertexNeighbors (actualInnerFaceSets P label) (S.rawBranch P).k := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    have hadj := (graph P).mem_neighborFinset v a |>.mp ha
    have haInner := hneighborInner a ha
    let e : Edge P := ⟨s(v,a), by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩
    have hII : ∀ w,w∈e.val → w∈P.innerSites := by
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hv
      · exact haInner
    obtain ⟨f,hf,hfe⟩ := S.all_II_edges_retained P e hII
    have hfIII := S.onlyIII f hf
    have hp := (pair_incident_iff P f v a).1 hfe
    have hvcode : innerLabelValue P label v=(S.rawBranch P).k :=
      DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.value_label P label d
    have hne : innerLabelValue P label a≠(S.rawBranch P).k := by
      intro h
      have hav : a=v := DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.value_injective P label haInner hv (h.trans hvcode.symm)
      exact hadj.ne hav.symm
    apply Finset.mem_erase.mpr
    refine ⟨hne,Finset.mem_biUnion.mpr ⟨DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.faceCode P label f,?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr
        ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfIII⟩,rfl⟩,?_⟩
      exact Finset.mem_image.mpr ⟨v,hp.2.1,hvcode⟩
    · exact Finset.mem_image.mpr ⟨a,hp.2.2,rfl⟩
  have hcard : (((graph P).neighborFinset v).image (innerLabelValue P label)).card=
      (graph P).degree v := by
    have hinj : Set.InjOn (innerLabelValue P label) ((graph P).neighborFinset v) := by
      intro a ha b hb hab
      exact DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.value_injective P label
        (hneighborInner a ha) (hneighborInner b hb) hab
    rw [Finset.card_image_of_injOn hinj,SimpleGraph.card_neighborFinset_eq_degree]
  have hle := Finset.card_le_card hsubset
  omega

theorem label_inner_incidence : DiskCovering.N18.Lower.Classification.Census.InnerIncidence (S.rawBranch P)
    (actualInnerFaceSets P label) := by
  constructor
  · intro e he
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a<(S.rawBranch P).k+(S.rawBranch P).deep :=
      Finset.mem_range.mp (hsub (by simp))
    have hb : b<(S.rawBranch P).k+(S.rawBranch P).deep :=
      Finset.mem_range.mp (hsub (by simp))
    exact S.label_pair_incidence P label hlabel ⟨a,ha⟩ ⟨b,hb⟩
      (fun h => hab (congrArg Fin.val h))
  · exact S.label_deep_neighbors P label hlabel

omit hlabel

/-- Actual supported-circle extraction supplies the complete raw inner
labeling and its independently checked dissection. -/
theorem rawInnerLabeling_exists (S : SupportedExtraction P) : Nonempty (RawInnerLabeling P) := by
  obtain ⟨label,hlabel⟩ := S.innerLabel_exists P
  have hcount : (actualInnerFaceSets P label).card=DiskCovering.N18.Lower.Classification.Census.innerFaceNumber (S.rawBranch P) := by
    rw [DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.faces_card]
    have h := (S.inner_face_count P).2
    change (innerFaces P).card =
      2*((S.rawBranch P).k+(S.rawBranch P).deep) - (S.rawBranch P).k - 2
    rw [S.rawBranch_inner_count P]
    simpa only [rawBranch] using h
  refine ⟨{
    branch := S.rawBranch P
    branch_mem := S.rawBranch_mem P
    actual_count := (S.actual_eighteen P).1
    boundary_count := rfl
    innerLabel := label
    circle := S.toSupportedCircle P
    circle_ray := S.toSupportedCircle_rayCover P
    circle_next := Or.inl rfl
    circle_label := hlabel
    dissection := DiskCovering.N18.Lower.Classification.Census.dissection_of_small_inner_incidence (S.rawBranch_mem P)
      (actualInnerFaceSets P label) (DiskCovering.N18.Lower.Classification.ActualDisk.InnerLabelCode.faces_triangles P label)
      hcount (S.label_inner_incidence P label hlabel)
    connected := S.innerGraph_connected P
    boundary_exact := S.inner_boundary_exact P
  }⟩

end SupportedExtraction

/-- No geometric witness or labeling is an extra input to this producer. -/
theorem actual_raw_inner_labeling : Nonempty (RawInnerLabeling P) := by
  obtain ⟨S⟩ := supportedExtraction_exists P
  exact S.rawInnerLabeling_exists P

end
end DiskCovering.N18.Lower.Classification.ActualDisk
