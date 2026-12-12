module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.DirectedBoundary
public import DiskCovering.N20.Lower.Classification.FiniteCoreBridge
public import DiskCovering.Geometry.Basic.PreparedCover

@[expose] public section

/-!
Lossless encoding of genuine positively oriented Voronoi faces.  A face
is cyclically rotated, never reflected, so its least new label comes first.
All cardinalities, signed edge counts, and the hereditary free-edge theorem
are transported from the original face family.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState
open Geometry.Basic (PreparedCover)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.FiniteCoreBridge
noncomputable section

def rotateMin (a b c : ℕ) : Tri :=
  if a < b ∧ a < c then (a,b,c)
  else if b < a ∧ b < c then (b,c,a) else (c,a,b)

theorem rotateMin_sites (a b c : ℕ) : sites (rotateMin a b c)={a,b,c} := by
  unfold rotateMin
  split_ifs <;> ext x <;> simp only [sites,Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem rotateMin_edges (a b c : ℕ) :
    directedEdges (rotateMin a b c)={(a,b),(b,c),(c,a)} := by
  unfold rotateMin
  split_ifs <;> ext x <;> simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem rotateMin_valid {n a b c : ℕ} (ha : a<n) (hb : b<n) (hc : c<n)
    (hab : a≠b) (hbc : b≠c) (hac : a≠c) : rotateMin a b c ∈ «universe» n := by
  unfold rotateMin
  split_ifs with h₁ h₂
  · exact List.mem_toFinset.mpr ((mem_triangleList n a b c).mpr
      ⟨ha,hb,hc,h₁.1,h₁.2,hbc⟩)
  · exact List.mem_toFinset.mpr ((mem_triangleList n b c a).mpr
      ⟨hb,hc,ha,h₂.2,h₂.1,hac.symm⟩)
  · exact List.mem_toFinset.mpr ((mem_triangleList n c a b).mpr
      ⟨hc,ha,hb,by omega,by omega,hab⟩)

variable {m : ℕ} {center : Fin m → Point}
variable (label : Fin m → ℕ)

def edgeMap (e : Fin m × Fin m) : Edge := (label e.1,label e.2)

@[simp] theorem edgeMap_swap (e : Fin m × Fin m) :
    edgeMap label e.swap=(edgeMap label e).swap := rfl

theorem edgeMap_injective (hl : Function.Injective label) :
    Function.Injective (edgeMap label) := by
  intro e f h
  exact Prod.ext (hl (congrArg Prod.fst h)) (hl (congrArg Prod.snd h))

def code (f : ActualFace center) : Tri :=
  rotateMin (label (f.labels 0)) (label f.positiveSecond) (label f.positiveThird)

theorem code_sites (f : ActualFace center) : sites (code label f)=f.val.image label := by
  have h := f.positive_labels
  have hv := f.eq_three_members h.1 h.2.2.1 h.2.1
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  rw [code,rotateMin_sites,hv]
  simp

theorem code_edges (f : ActualFace center) :
    directedEdges (code label f)=f.positiveEdges.image (edgeMap label) := by
  rw [code,rotateMin_edges]
  simp [DiskCovering.N20.Lower.Classification.SupportedCycle.ActualFace.positiveEdges,edgeMap]

theorem code_valid (hl : Function.Injective label) {n : ℕ} (f : ActualFace center)
    (hn : ∀ v ∈ f.val,label v<n) : code label f ∈ «universe» n := by
  have h := f.positive_labels
  exact rotateMin_valid (hn _ h.2.2.2.1) (hn _ h.2.2.2.2.1) (hn _ h.2.2.2.2.2)
    (hl.ne h.1) (hl.ne h.2.1) (hl.ne h.2.2.1)

theorem code_injective (hl : Function.Injective label) :
    Function.Injective (code label : ActualFace center → Tri) := by
  intro f g h
  have he : f.val.image label=g.val.image label := by
    simpa only [code_sites] using congrArg sites h
  apply Subtype.ext
  ext v
  constructor
  · intro hv
    have hm : label v ∈ g.val.image label := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hm
    exact hl hwv ▸ hw
  · intro hv
    have hm : label v ∈ f.val.image label := by
      rw [he]
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hm
    exact hl hwv ▸ hw

theorem faceImage_injective (hl : Function.Injective label) :
    Function.Injective (fun f : ActualFace center => f.val.image label) := by
  intro f g h
  change f.val.image label = g.val.image label at h
  apply Subtype.ext
  ext v
  constructor
  · intro hv
    have hm : label v ∈ g.val.image label := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hm
    exact hl hwv ▸ hw
  · intro hv
    have hm : label v ∈ f.val.image label := by
      rw [h]
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hm
    exact hl hwv ▸ hw
theorem code_edge_iff (hl : Function.Injective label) (f : ActualFace center)
    (e : Fin m × Fin m) :
    edgeMap label e ∈ directedEdges (code label f) ↔ e ∈ f.positiveEdges := by
  rw [code_edges]
  constructor
  · intro he
    obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp he
    exact edgeMap_injective label hl hqe ▸ hq
  · intro he
    exact Finset.mem_image.mpr ⟨e,he,rfl⟩

theorem positive_edge_no_reverse (f : ActualFace center) (e : Fin m × Fin m)
    (he : e ∈ f.positiveEdges) : e.swap ∉ f.positiveEdges := by
  have h := f.positive_labels
  simp only [DiskCovering.N20.Lower.Classification.SupportedCycle.ActualFace.positiveEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  all_goals simp [DiskCovering.N20.Lower.Classification.SupportedCycle.ActualFace.positiveEdges,h.1,h.2.1,h.2.2.1,
    Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2.1]

def state (F : Finset (ActualFace center)) : State := F.image (code label)

theorem state_faces (F : Finset (ActualFace center)) :
    faceSet (state label F)=F.image (fun f => f.val.image label) := by
  simp only [faceSet,state,Finset.image_image]
  simp only [Function.comp_def,code_sites]

theorem faceImage_mem (hl : Function.Injective label)
    (F : Finset (ActualFace center)) (f : ActualFace center) :
    f.val.image label ∈ faceSet (state label F) ↔ f ∈ F := by
  rw [state_faces]
  constructor
  · intro hf
    obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp hf
    exact faceImage_injective label hl hgf ▸ hg
  · intro hf
    exact Finset.mem_image.mpr ⟨f,hf,rfl⟩

theorem shared_pair (hl : Function.Injective label)
    (f g : ActualFace center) (e : DiskCovering.N20.Lower.Classification.CoreEnumeration.Face) (he : e.card=2)
    (hef : e ⊆ f.val.image label) (heg : e ⊆ g.val.image label) :
    ∃ i j : Fin m,i≠j ∧ i ∈ f.val ∧ j ∈ f.val ∧ i ∈ g.val ∧ j ∈ g.val := by
  let p : Fin 2 ↪o ℕ := e.orderEmbOfFin he
  have hp (i : Fin 2) : p i ∈ e := e.orderEmbOfFin_mem he i
  obtain ⟨i,hif,hi⟩ := Finset.mem_image.mp (hef (hp 0))
  obtain ⟨j,hjf,hj⟩ := Finset.mem_image.mp (hef (hp 1))
  obtain ⟨i',hig,hi'⟩ := Finset.mem_image.mp (heg (hp 0))
  obtain ⟨j',hjg,hj'⟩ := Finset.mem_image.mp (heg (hp 1))
  have hii : i'=i := hl (hi'.trans hi.symm)
  have hjj : j'=j := hl (hj'.trans hj.symm)
  subst i'
  subst j'
  refine ⟨i,j,?_,hif,hjf,hig,hjg⟩
  intro hij
  have heq : p 0=p 1 := hi.symm.trans ((congrArg label hij).trans hj)
  exact p.injective.ne (by decide : (0 : Fin 2)≠1) heq

theorem state_valid (hl : Function.Injective label) {n : ℕ}
    (F : Finset (ActualFace center)) (hn : ∀ f ∈ F,∀ v ∈ f.val,label v<n) :
    state label F ⊆ «universe» n := by
  intro t ht
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
  exact code_valid label hl f (hn f hf)

theorem count_relabel (hl : Function.Injective label)
    (F : Finset (ActualFace center)) (e : Fin m × Fin m) :
    count (state label F) (edgeMap label e)=(F.filter fun f => e ∈ f.positiveEdges).card := by
  have he : (state label F).filter (fun t => edgeMap label e ∈ directedEdges t)=
      (F.filter fun f => e ∈ f.positiveEdges).image (code label) := by
    ext t
    simp only [Finset.mem_filter,state,Finset.mem_image]
    constructor
    · rintro ⟨⟨f,hf,rfl⟩,he⟩
      exact ⟨f,⟨hf,(code_edge_iff label hl f e).1 he⟩,rfl⟩
    · rintro ⟨f,⟨hf,he⟩,rfl⟩
      exact ⟨⟨f,hf,rfl⟩,(code_edge_iff label hl f e).2 he⟩
  rw [count,he,Finset.card_image_of_injective _ (code_injective label hl)]

theorem count_positive (F : Finset (ActualFace center)) (e : Edge) :
    0 < count (state label F) e ↔ e ∈ (actualDirectedEdges F).image (edgeMap label) := by
  rw [count,Finset.card_pos]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
    rw [code_edges] at he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨q,Finset.mem_biUnion.mpr ⟨f,hf,hq⟩,rfl⟩
  · intro he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f,hf,hq⟩ := Finset.mem_biUnion.mp hq
    refine ⟨code label f,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f,hf,rfl⟩,?_⟩⟩
    rw [code_edges]
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩

theorem boundary_mem_iff (hl : Function.Injective label)
    (F : Finset (ActualFace center)) (e : Edge) :
    e ∈ (actualDirectedBoundary F).image (edgeMap label) ↔
      0 < count (state label F) e ∧ count (state label F) e.swap=0 := by
  constructor
  · intro he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hq,hqr⟩ := Finset.mem_filter.mp hq
    refine ⟨(count_positive label F _).2 (Finset.mem_image.mpr ⟨q,hq,rfl⟩),?_⟩
    by_contra hn
    have hp := (count_positive label F _).1 (Nat.pos_of_ne_zero hn)
    obtain ⟨p,hp,hpq⟩ := Finset.mem_image.mp hp
    have he : p=q.swap := edgeMap_injective label hl hpq
    exact hqr (he ▸ hp)
  · rintro ⟨hp,hz⟩
    obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp ((count_positive label F e).1 hp)
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,hqe⟩
    intro hqr
    have hpos := (count_positive label F e.swap).2
      (Finset.mem_image.mpr ⟨q.swap,hqr,by simpa using congrArg Prod.swap hqe⟩)
    omega

variable {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
variable (label : Fin C.m → ℕ) (hl : Function.Injective label)

include hl in
theorem count_le_one (F : Finset (ActualFace C.center)) (e : Edge) :
    count (state label F) e ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  obtain ⟨ht,het⟩ := Finset.mem_filter.mp ht
  obtain ⟨hu,heu⟩ := Finset.mem_filter.mp hu
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hu
  rw [code_edges] at het heu
  obtain ⟨p,hp,hpe⟩ := Finset.mem_image.mp het
  obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp heu
  have hpq := edgeMap_injective label hl (hpe.trans hqe.symm)
  subst q
  have hfg := positive_actual_edge_unique C.general_position.injective
    C.general_position.no_three C.general_position.no_four C.general_position.no_boundary_three
    f g p hp hq
  exact congrArg (code label) hfg

include hl in
theorem state_unique (n : ℕ) (F : Finset (ActualFace C.center)) :
    Unique n (state label F) := fun e _ => count_le_one C label hl F e

include hl in
theorem signed_count (F : Finset (ActualFace C.center)) (e : Edge) :
    signedCount (state label F) e=
      (if e ∈ (actualDirectedBoundary F).image (edgeMap label) then 1 else 0)-
      (if e.swap ∈ (actualDirectedBoundary F).image (edgeMap label) then 1 else 0) := by
  have hf := count_le_one C label hl F e
  have hr := count_le_one C label hl F e.swap
  have h₁ := boundary_mem_iff label hl F e
  have h₂ := boundary_mem_iff label hl F e.swap
  simp only [Prod.swap_swap] at h₂
  unfold signedCount
  simp only [h₁, h₂]
  split_ifs <;> omega

include hl in
theorem state_boundary (n k : ℕ) (F : Finset (ActualFace C.center))
    (hb : (actualDirectedBoundary F).image (edgeMap label)=ring k) :
    Boundary n k (state label F) := by
  intro e _
  rw [signed_count C label hl F e,hb]
  rfl

private theorem actual_free_directed (F : Finset (ActualFace C.center))
    (hF : F.Nonempty) : ∃ e : Fin C.m × Fin C.m,
      (F.filter fun f => e ∈ f.positiveEdges).card=1 ∧
      (F.filter fun f => e.swap ∈ f.positiveEdges).card=0 := by
  classical
  obtain ⟨i,j,hij,hcard⟩ := actual_faces_have_free_edge C.general_position.injective
    C.general_position.no_three C.general_position.no_four C.general_position.no_boundary_three F hF
  obtain ⟨f,hfonly⟩ := Finset.card_eq_one.mp hcard
  have hf : f ∈ F ∧ i ∈ f.val ∧ j ∈ f.val := by
    have hm : f ∈ F.filter (fun g => i ∈ g.val ∧ j ∈ g.val) := by rw [hfonly]; simp
    exact Finset.mem_filter.mp hm
  have honly (g : ActualFace C.center) (hg : g ∈ F) (hi : i ∈ g.val) (hj : j ∈ g.val) : g=f := by
    have hm : g ∈ F.filter (fun f => i ∈ f.val ∧ j ∈ f.val) :=
      Finset.mem_filter.mpr ⟨hg,hi,hj⟩
    rw [hfonly] at hm
    exact Finset.mem_singleton.mp hm
  have finish (e : Fin C.m × Fin C.m) (he : e ∈ f.positiveEdges)
      (hne : e.1≠e.2)
      (hpair : ∀ g ∈ F,e.1 ∈ g.val → e.2 ∈ g.val → g=f) :
      (F.filter fun g => e ∈ g.positiveEdges).card=1 ∧
        (F.filter fun g => e.swap ∈ g.positiveEdges).card=0 := by
    have hforward : F.filter (fun g => e ∈ g.positiveEdges)={f} := by
      ext g
      constructor
      · intro hg
        obtain ⟨hg,hge⟩ := Finset.mem_filter.mp hg
        have hp := (g.positive_edge_iff_pair e hne).1 (Or.inl hge)
        exact Finset.mem_singleton.mpr (hpair g hg hp.1 hp.2)
      · intro hg
        have hgf := Finset.mem_singleton.mp hg
        subst g
        exact Finset.mem_filter.mpr ⟨hf.1,he⟩
    have hreverse : F.filter (fun g => e.swap ∈ g.positiveEdges)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g hg
      obtain ⟨hg,hge⟩ := Finset.mem_filter.mp hg
      have hp := (g.positive_edge_iff_pair e hne).1 (Or.inr hge)
      have hgf := hpair g hg hp.1 hp.2
      subst g
      exact positive_edge_no_reverse f e he hge
    simp [hforward,hreverse]
  rcases (f.positive_edge_iff_pair (i,j) hij).2 hf.2 with he | he
  · exact ⟨(i,j),finish (i,j) he hij honly⟩
  · exact ⟨(j,i),finish (j,i) he hij.symm (fun g hg hj hi => honly g hg hi hj)⟩

include hl in
theorem state_free {n : ℕ} (F : Finset (ActualFace C.center))
    (hvalid : state label F ⊆ «universe» n) : Free n (state label F) := by
  classical
  intro S hS hSne
  let A := F.filter (fun f => code label f ∈ S)
  have hA : state label A=S := by
    ext t
    constructor
    · intro ht
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hf).2
    · intro ht
      obtain ⟨f,hf,hft⟩ := Finset.mem_image.mp (hS ht)
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,by rwa [hft]⟩,hft⟩
  have hAne : A.Nonempty := by
    obtain ⟨t,ht⟩ := hSne
    rw [← hA] at ht
    obtain ⟨f,hf,_⟩ := Finset.mem_image.mp ht
    exact ⟨f,hf⟩
  obtain ⟨e,hf,hr⟩ := actual_free_directed C A hAne
  have hpos : 0 < count S (edgeMap label e) := by
    rw [← hA,count_relabel label hl,hf]
    decide
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
  refine ⟨edgeMap label e,directed_edge_valid (hvalid (hS ht)) he,?_,?_⟩
  · rw [← hA,count_relabel label hl]
    exact hf
  · rw [← hA,← edgeMap_swap,count_relabel label hl]
    exact hr

/-- Every coded unordered edge comes from the same two original sites in
one of the selected actual faces. -/
theorem hasEdge_source (F : Finset (ActualFace C.center)) {e : Edge}
    (he : hasEdge (state label F) e) :
    ∃ a b : Fin C.m, ∃ f ∈ F,
      label a=e.1 ∧ label b=e.2 ∧ a≠b ∧ a ∈ f.val ∧ b ∈ f.val := by
  rcases Nat.add_pos_iff_pos_or_pos.mp he with hp | hp
  · obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp ((count_positive label F e).1 hp)
    obtain ⟨f,hf,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hneq,c,_,_,ha,hb,_⟩ := f.positive_edge_side C.general_position.no_three q hq
    exact ⟨q.1,q.2,f,hf,congrArg Prod.fst hqe,congrArg Prod.snd hqe,hneq,ha,hb⟩
  · obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp ((count_positive label F e.swap).1 hp)
    obtain ⟨f,hf,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hneq,c,_,_,ha,hb,_⟩ := f.positive_edge_side C.general_position.no_three q hq
    exact ⟨q.2,q.1,f,hf,congrArg Prod.snd hqe,congrArg Prod.fst hqe,hneq.symm,hb,ha⟩

include hl in
theorem state_flag (n : ℕ) (F : Finset (ActualFace C.center))
    (hclique : ∀ a b c : Fin C.m,a≠b → b≠c → a≠c →
      (∃ f ∈ F,a ∈ f.val ∧ b ∈ f.val) →
      (∃ f ∈ F,b ∈ f.val ∧ c ∈ f.val) →
      (∃ f ∈ F,c ∈ f.val ∧ a ∈ f.val) →
      ∃ f ∈ F,f.val={a,b,c}) : Flag n (state label F) := by
  intro t ht hedge
  rcases t with ⟨a,b,c⟩
  have ht' := (mem_triangleList n a b c).1 (List.mem_toFinset.mp ht)
  have hab : a≠b := ne_of_lt ht'.2.2.2.1
  have hac : a≠c := ne_of_lt ht'.2.2.2.2.1
  have hbc : b≠c := ht'.2.2.2.2.2
  have hAB := hedge (a,b) (by simp [directedEdges])
  have hBC := hedge (b,c) (by simp [directedEdges])
  have hCA := hedge (c,a) (by simp [directedEdges])
  obtain ⟨x,y,fAB,hfAB,hxa,hyb,hxy,hxf,hyf⟩ := hasEdge_source C label F hAB
  obtain ⟨y',z,fBC,hfBC,hy'b,hzc,hyz,hy'g,hzg⟩ := hasEdge_source C label F hBC
  obtain ⟨z',x',fCA,hfCA,hz'c,hx'a,hzx,hz'h,hx'h⟩ := hasEdge_source C label F hCA
  have hyy : y'=y := hl (hy'b.trans hyb.symm)
  have hzz : z'=z := hl (hz'c.trans hzc.symm)
  have hxx : x'=x := hl (hx'a.trans hxa.symm)
  subst y'
  subst z'
  subst x'
  obtain ⟨f,hf,hval⟩ := hclique x y z hxy hyz hzx.symm
    ⟨fAB,hfAB,hxf,hyf⟩ ⟨fBC,hfBC,hy'g,hzg⟩ ⟨fCA,hfCA,hz'h,hx'h⟩
  rw [state_faces]
  apply Finset.mem_image.mpr
  refine ⟨f,hf,?_⟩
  simp [hval,hxa,hyb,hzc,sites]

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState
