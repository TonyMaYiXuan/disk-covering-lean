module

public import DiskCovering.N27.Lower.Residual.ActualFaceFilling
public import DiskCovering.N27.Lower.Classification.SmallTemplates
public import DiskCovering.N27.Lower.Geometry.FiniteTriangleFilling

@[expose] public section

/-!
# Exact triangle slots of a selected actual filling

Every present binary slot is one of the original selected faces, with the
same physical labels.  A bijection transports the complete incident-face
counts.  F₂ boundary coefficients and the actual four-clique exclusion
then supply the small shared polygon-filling checker.
-/
namespace DiskCovering.N27.Lower.Residual.ActualFillingSlots

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} {C : ActualCompetitor R} {n t : ℕ}

def row (S : Finset C.Face) (site : Fin n → Fin C.siteCount)
    (slots : Fin t → Triangle n) (j : Fin t) : Bool :=
  decide (∃ f∈S,f.val=(vertices (slots j)).image site)

@[simp] theorem row_present (S : Finset C.Face) (site : Fin n → Fin C.siteCount)
    (slots : Fin t → Triangle n) (j : Fin t) :
    row S site slots j=true ↔ ∃ f∈S,f.val=(vertices (slots j)).image site := by
  simp only [row,decide_eq_true_eq]

theorem unique_slot (S : Finset C.Face) (site : Fin n → Fin C.siteCount)
    (hinj : Function.Injective site)
    (hcover : ∀ f∈S,∀ v∈f.val,∃ i,site i=v)
    (slots : Fin t → Triangle n)
    (hslots : ∀ A : Finset (Fin n),A.card=3 → ∃! j,vertices (slots j)=A)
    (f : C.Face) (hf : f∈S) : ∃! j,f.val=(vertices (slots j)).image site := by
  let A := Finset.univ.filter (fun i => site i∈f.val)
  have himage : A.image site=f.val := by
    ext v
    constructor
    · rintro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,hi⟩ := hcover f hf v hv
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa only [hi] using hv⟩,hi⟩
  have hc : A.card=3 := by
    have h := Finset.card_image_of_injective A hinj
    rw [himage,f.card] at h
    exact h.symm
  obtain ⟨j,hj,hu⟩ := hslots A hc
  refine ⟨j,by dsimp only; rw [hj,himage],?_⟩
  intro k hk
  apply hu k
  apply Finset.image_injective hinj
  exact hk.symm.trans himage.symm

def slotFace (S : Finset C.Face) (site : Fin n → Fin C.siteCount)
    (slots : Fin t → Triangle n) (j : Fin t) (hj : row S site slots j=true) : C.Face :=
  Classical.choose ((row_present S site slots j).mp hj)

theorem slotFace_spec (S : Finset C.Face) (site : Fin n → Fin C.siteCount)
    (slots : Fin t → Triangle n) (j : Fin t) (hj : row S site slots j=true) :
    slotFace S site slots j hj∈S ∧
      (slotFace S site slots j hj).val=(vertices (slots j)).image site :=
  Classical.choose_spec ((row_present S site slots j).mp hj)

theorem image_mem_iff (site : Fin n → Fin C.siteCount) (hinj : Function.Injective site)
    (A : Finset (Fin n)) (u : Fin n) : site u∈A.image site ↔ u∈A := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact hinj he ▸ hi
  · exact fun h => Finset.mem_image.mpr ⟨u,h,rfl⟩

theorem incidence (S : Finset C.Face) (site : Fin n → Fin C.siteCount)
    (hinj : Function.Injective site)
    (hcover : ∀ f∈S,∀ v∈f.val,∃ i,site i=v)
    (slots : Fin t → Triangle n)
    (hslots : ∀ A : Finset (Fin n),A.card=3 → ∃! j,vertices (slots j)=A)
    (u v : Fin n) :
    edgeMultiplicity slots (binaryState (row S site slots)) u v=
      (S.filter (fun f => site u∈f.val ∧ site v∈f.val)).card := by
  let J := Finset.univ.filter (fun j =>
    row S site slots j=true ∧ u∈vertices (slots j) ∧ v∈vertices (slots j))
  let T := S.filter (fun f => site u∈f.val ∧ site v∈f.val)
  have hmul : edgeMultiplicity slots (binaryState (row S site slots)) u v=J.card := by
    simp [edgeMultiplicity,binaryState_ne_zero,J]
  let encode : ↥J ≃ ↥T := {
    toFun := fun j =>
      let hj := (Finset.mem_filter.mp j.property).2
      let f := slotFace S site slots j.val hj.1
      let hs := slotFace_spec S site slots j.val hj.1
      ⟨f,Finset.mem_filter.mpr ⟨hs.1,
        by rw [hs.2]; exact (image_mem_iff site hinj _ u).mpr hj.2.1,
        by rw [hs.2]; exact (image_mem_iff site hinj _ v).mpr hj.2.2⟩⟩
    invFun := fun f =>
      let hf := Finset.mem_filter.mp f.property
      let j := Classical.choose (unique_slot S site hinj hcover slots hslots f.val hf.1)
      let hj := (Classical.choose_spec
        (unique_slot S site hinj hcover slots hslots f.val hf.1)).1
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (row_present S site slots j).mpr ⟨f.val,hf.1,hj⟩,
        by apply (image_mem_iff site hinj _ u).mp; rw [← hj]; exact hf.2.1,
        by apply (image_mem_iff site hinj _ v).mp; rw [← hj]; exact hf.2.2⟩⟩
    left_inv := by
      intro j
      apply Subtype.ext
      let hj := (Finset.mem_filter.mp j.property).2
      let f := slotFace S site slots j.val hj.1
      have hs := slotFace_spec S site slots j.val hj.1
      exact ((Classical.choose_spec
        (unique_slot S site hinj hcover slots hslots f hs.1)).2 j.val hs.2).symm
    right_inv := by
      intro f
      apply Subtype.ext
      apply Subtype.ext
      let hf := Finset.mem_filter.mp f.property
      let j := Classical.choose (unique_slot S site hinj hcover slots hslots f.val hf.1)
      have hj := (Classical.choose_spec
        (unique_slot S site hinj hcover slots hslots f.val hf.1)).1
      have hp : row S site slots j=true :=
        (row_present S site slots j).mpr ⟨f.val,hf.1,hj⟩
      exact (slotFace_spec S site slots j hp).2.trans hj.symm }
  rw [hmul]
  have hc := Fintype.card_congr encode
  simpa only [Fintype.card_coe] using hc

theorem no_four_clique (S : Finset C.Face) (site : Fin n → Fin C.siteCount)
    (hinj : Function.Injective site) (slots : Fin t → Triangle n) :
    noFourClique slots (row S site slots) := by
  intro v hv hadj
  apply Classification.SmallTemplates.no_four_clique C (site∘v) (hinj.comp hv)
  intro a b hab
  obtain ⟨hne,j,hj,haj,hbj⟩ := hadj a b hab
  obtain ⟨f,_hf,hlabels⟩ := (row_present S site slots j).mp hj
  have ha : site (v a)∈f.val := by
    rw [hlabels]
    exact (image_mem_iff site hinj _ _).mpr haj
  have hb : site (v b)∈f.val := by
    rw [hlabels]
    exact (image_mem_iff site hinj _ _).mpr hbj
  exact C.face_adjacency f ha hb (hinj.ne hne)

/-- The required ring input is derived from the same actual F₂ filling.
The boundary equation is stated for original physical edges; nonexistent
diagonals are handled by zero actual incidence. -/
theorem filling_input (F : ActualFaceFilling C) (site : Fin n → Fin C.siteCount)
    (hinj : Function.Injective site)
    (hcover : ∀ f∈F.faces,∀ v∈f.val,∃ i,site i=v)
    (slots : Fin t → Triangle n)
    (hslots : ∀ A : Finset (Fin n),A.card=3 → ∃! j,vertices (slots j)=A)
    (hring : ∀ u v : Fin n,u≠v → ringPair u v →
      (actualLinkSkeleton C.centers).Adj (site u) (site v))
    (hchain : ∀ (u v : Fin n) (hadj : (actualLinkSkeleton C.centers).Adj (site u) (site v)),
      F.chain (C.actualPairEdge (site u) (site v) hadj)=
        if ringPair u v then 1 else 0) :
    FillingInput slots (row F.faces site slots) := by
  refine ⟨no_four_clique F.faces site hinj slots,?_⟩
  intro u v huv
  rw [incidence F.faces site hinj hcover slots hslots]
  have hne : site u≠site v := hinj.ne huv
  let S := F.faces.filter (fun f => site u∈f.val ∧ site v∈f.val)
  have hbound : S.card≤2 := by
    have hsub : S⊆Finset.univ.filter
        (fun f : C.Face => s(site u,site v)∈f.linkTriangle.edges) := by
      intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (f.linkTriangle_edge _ _).mpr ⟨hne,(Finset.mem_filter.mp hf).2⟩⟩
    have hc := Finset.card_le_card hsub
    rw [actualLink_pair_faces_card C.centers _ _ hne] at hc
    exact hc.trans (voronoiPairFaces_card_le_two C.centers
      C.prepared.general_position.injective C.prepared.general_position.no_three
      C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three hne)
  refine ⟨hbound,?_⟩
  by_cases hadj : (actualLinkSkeleton C.centers).Adj (site u) (site v)
  · let e := C.actualPairEdge (site u) (site v) hadj
    have heq : F.faces.filter (fun f => e.val∈f.linkTriangle.edges)=S := by
      ext f
      simp only [S,e,Finset.mem_filter,Classification.ActualCompetitor.actualPairEdge,
        Classification.ActualFaceGeometry.Face.linkTriangle_edge]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hne,h.2⟩⟩
    have hp := F.edge_parity e
    rw [heq,hchain u v hadj] at hp
    exact hp
  · have hS : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have hp := (Finset.mem_filter.mp hf).2
      exact hadj (C.face_adjacency f hp.1 hp.2 hne)
    have hn : ¬ringPair u v := fun h => hadj (hring u v huv h)
    change (S.card : ZMod 2)=_
    rw [hS,Finset.card_empty,ite_eq_right hn]
    rfl

/-- A fan statement about the complete selected actual face family.
Every triangle in the fan is asserted to be an actual selected face;
the second conjunct identifies all selected faces.  Quantifying only
over existing actual faces would lose the existence direction. -/
def ActualFan (S : Finset C.Face) (site : Fin n → Fin C.siteCount) : Prop :=
  ∃ pivot : Fin n,
    (∀ k : Fin (n-2),∃ f∈S,
      f.val={site pivot,site ((finRotate n)^[k.val+1] pivot),
        site ((finRotate n)^[k.val+2] pivot)}) ∧
    ∀ f : C.Face,f∈S ↔ ∃ k : Fin (n-2),
      f.val={site pivot,site ((finRotate n)^[k.val+1] pivot),
        site ((finRotate n)^[k.val+2] pivot)}

theorem actual_fan (S : Finset C.Face) (site : Fin n → Fin C.siteCount)
    (hinj : Function.Injective site)
    (hcover : ∀ f∈S,∀ v∈f.val,∃ i,site i=v)
    (slots : Fin t → Triangle n)
    (hslots : ∀ A : Finset (Fin n),A.card=3 → ∃! j,vertices (slots j)=A)
    (htriple : ∀ (p : Fin n) (k : Fin (n-2)),
      ({p,(finRotate n)^[k.val+1] p,
        (finRotate n)^[k.val+2] p} : Finset (Fin n)).card=3)
    (hfan : IsFan slots (binaryState (row S site slots))) : ActualFan S site := by
  obtain ⟨p,hp⟩ := hfan
  have hget : ∀ k : Fin (n-2),∃ f∈S,
      f.val={site p,site ((finRotate n)^[k.val+1] p),
        site ((finRotate n)^[k.val+2] p)} := by
    intro k
    obtain ⟨j,hj,_⟩ := hslots _ (htriple p k)
    have hr : row S site slots j=true :=
      (binaryState_ne_zero _ j).mp ((hp j).mpr ⟨k,hj⟩)
    obtain ⟨f,hf,hlabels⟩ := (row_present S site slots j).mp hr
    refine ⟨f,hf,?_⟩
    rw [hlabels,hj]
    simp
  refine ⟨p,hget,?_⟩
  intro f
  constructor
  · intro hf
    obtain ⟨j,hj,_⟩ := unique_slot S site hinj hcover slots hslots f hf
    have hr : row S site slots j=true := (row_present S site slots j).mpr ⟨f,hf,hj⟩
    obtain ⟨k,hk⟩ := (hp j).mp ((binaryState_ne_zero _ j).mpr hr)
    refine ⟨k,?_⟩
    rw [hj,hk]
    simp
  · rintro ⟨k,hk⟩
    obtain ⟨g,hg,hglabels⟩ := hget k
    have he : f=g := by
      apply Subtype.ext
      exact hk.trans hglabels.symm
    exact he.symm ▸ hg

end
end DiskCovering.N27.Lower.Residual.ActualFillingSlots
