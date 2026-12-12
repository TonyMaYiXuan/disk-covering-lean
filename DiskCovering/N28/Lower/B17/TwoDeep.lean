module

public import DiskCovering.N28.Lower.B18.SingleDeep.Ears
public import DiskCovering.N28.Lower.B17.StarLoss
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N28.Lower.B17.TwoDeep
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchEuler
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Rod.TwoLayerBoundaryCount
open B18.SingleDeep.Links (site site_injective site_next near near_of_adjacent)
open scoped Classical
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

theorem symm {i j : Fin 28} (h : VoronoiAdjacent d i j) : VoronoiAdjacent d j i :=
  ⟨h.1.symm,by obtain ⟨p,hi,hj⟩ := h.2; exact ⟨p,hj,hi⟩⟩

include A in
theorem in_face (f : VoronoiFace d) {i j : Fin 28} (hi : i∈f.val) (hj : j∈f.val)
    (hij : i≠j) : VoronoiAdjacent d i j :=
  ⟨hij,f.witness,f.witness_mem A.diagram.normalized.no_three_collinear _ hi,
    f.witness_mem A.diagram.normalized.no_three_collinear _ hj⟩

theorem label {x y v : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hv : v∈originalBlock A.root) :
    v=x ∨ v=y ∨ ∃ i : Fin 9,site A h9 i=v := by
  by_cases hs : v∈shellSites d
  · right; right
    have hm := Finset.mem_inter.mpr ⟨hv,hs⟩
    rw [← A.rim.vertex_image] at hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    exact ⟨Fin.cast h9 i,by simpa [site] using hi⟩
  · have h := Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root hv,hs⟩
    change v∈deepSites d at h
    rw [hd] at h
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using h : v=x ∨ v=y) with hx|hy
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy)

private theorem one_sep : ∀ j : Fin 9, j≠j+1 := by decide +kernel
private theorem two_sep : ∀ j : Fin 9, j≠j+2 := by decide +kernel
private theorem plus_two : ∀ j : Fin 9, (j+1)+1=j+2 := by decide +kernel

theorem next_edge (h9 : A.rim.size=9) (i : Fin 9) :
    VoronoiAdjacent d (site A h9 i) (site A h9 (i+1)) := by
  let j := Fin.cast h9.symm i
  let f := A.rim.outsideFace j
  have h := A.rim.outside_vertices j
  apply in_face A f
  · rw [h]; simp [site,j]
  · rw [h]; simp [site,site_next A h9,j]
  · exact (site_injective A h9).ne (one_sep i)

private theorem same_incidence {z : Fin 28} (hz : z∈deepSites d) :
    ((edges d (originalBlock A.root)).filter (fun e=>z∈e)).card =
    ((faceSets d (originalBlock A.root)).filter (fun f=>z∈f)).card := by
  let Q := originalBlock A.root
  have hQ : z∈Q := A.deep hz
  have hdeep := (Finset.mem_sdiff.mp hz).2
  have closed {v} (hv : VoronoiAdjacent d z v) : v∈Q :=
    block_deep_neighbors A.root (deep_bypass A.diagram.normalized) hQ hdeep hv
  have he : (edges d Q).filter (fun e=>z∈e)=(neighbors d z).image (fun v=>({z,v}:Finset _)) := by
    ext e
    constructor
    · intro hh
      obtain ⟨hm,hz'⟩ := Finset.mem_filter.mp hh
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (edge_card_two hm)
      have hA := (pair_mem_voronoiEdges_iff d a b).mp (Finset.mem_filter.mp hm).1
      rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hz' : z=a ∨ z=b) with h|h
      · subst a; exact Finset.mem_image.mpr ⟨b,mem_neighbors.mpr hA,rfl⟩
      · subst b; exact Finset.mem_image.mpr ⟨a,mem_neighbors.mpr (symm hA),Finset.pair_comm _ _⟩
    · intro hh
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh
      have hA := mem_neighbors.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff d z v).mpr hA,
        Finset.insert_subset_iff.mpr ⟨hQ,Finset.singleton_subset_iff.mpr (closed hA)⟩⟩,by simp⟩
  have hi : Function.Injective (fun v : Fin 28=>({z,v}:Finset _)) := by
    intro u v h
    change ({z,u}:Finset _)={z,v} at h
    have hu : u∈({z,v}:Finset _) := h ▸ (by simp : u∈({z,u}:Finset _))
    have hv : v∈({z,u}:Finset _) := h.symm ▸ (by simp : v∈({z,v}:Finset _))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    aesop
  let equiv : IncidentFace d z ≃ ↥((faceSets d Q).filter (fun f=>z∈f)) :=
    { toFun := fun f => ⟨f.val.val,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨f.val.property,by
        intro i hmi
        by_cases he : z=i
        · exact he ▸ hQ
        · exact closed (in_face A f.val f.property hmi he)⟩,f.property⟩⟩
      invFun := fun v => ⟨⟨v.val,(Finset.mem_filter.mp (Finset.mem_filter.mp v.property).1).1⟩,
        (Finset.mem_filter.mp v.property).2⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  have hc := Fintype.card_congr equiv
  rw [Fintype.card_coe] at hc
  rw [incident_card_eq_neighbor_card A.diagram.normalized (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)] at hc
  rw [he,Finset.card_image_of_injective _ hi]
  exact hc

private def pure (X : Finset (Finset (Fin 28))) (x y : Fin 28) := X.filter (fun f => x∉f ∧ y∉f)

private theorem split_card (X : Finset (Finset (Fin 28))) (x y : Fin 28)
    (h : ∀ f∈X,x∈f → y∉f) :
    (X.filter (fun f=>x∈f)).card+(X.filter (fun f=>y∈f)).card+(pure X x y).card=X.card := by
  let Y := X.filter (fun f=>x∉f)
  have h₁ := X.card_filter_add_card_filter_not (fun f=>x∈f)
  have h₂ := Y.card_filter_add_card_filter_not (fun f=>y∈f)
  have h₃ : Y.filter (fun f=>y∈f)=X.filter (fun f=>y∈f) := by
    ext f
    simp only [Y,Finset.mem_filter]
    aesop
  have h₄ : Y.filter (fun f=>y∉f)=pure X x y := by
    ext f
    simp [Y,pure,and_assoc]
  rw [h₃,h₄] at h₂
  dsimp only [Y] at h₂
  omega

def pair (h9 : A.rim.size=9) (step i : Fin 9) : Finset (Fin 28) :=
  {site A h9 i,site A h9 (i+step)}
def ear (h9 : A.rim.size=9) (i : Fin 9) : Finset (Fin 28) :=
  {site A h9 i,site A h9 (i+1),site A h9 (i+2)}
private def skips (h9 : A.rim.size=9) :=
  Finset.univ.filter (fun i : Fin 9 => VoronoiAdjacent d (site A h9 i) (site A h9 (i+2)))

theorem ear_inj (h9 : A.rim.size=9) : Function.Injective (ear A h9) := by
  let T (i : Fin 9) : Finset (Fin 9) := {i,i+1,i+2}
  have hT : Function.Injective T := by decide
  have he (i : Fin 9) : ear A h9 i=(T i).image (site A h9) := by simp [T,ear]
  intro i j hij
  apply hT
  exact (Finset.image_injective (site_injective A h9)) (by simpa only [he] using hij)

private theorem pure_count {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    (pure (edges d (originalBlock A.root)) x y).card ≤
      9+(pure (faceSets d (originalBlock A.root)) x y).card := by
  let Q := originalBlock A.root
  let S := skips A h9
  let s := site A h9
  have hE : pure (edges d Q) x y ⊆ Finset.univ.image (pair A h9 1) ∪ S.image (pair A h9 2) := by
    intro e h
    obtain ⟨hm,hx,hy⟩ := Finset.mem_filter.mp h
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp (edge_card_two hm)
    have hf := Finset.mem_filter.mp hm
    have huv' : VoronoiAdjacent d u v := (pair_mem_voronoiEdges_iff d u v).mp hf.1
    have ui : ∃ a,s a=u := by
      rcases label A h9 hd (hf.2 (by simp : u∈({u,v}:Finset _))) with h|h|h
      · exact (hx (h ▸ (by simp : u∈({u,v}:Finset _)))).elim
      · exact (hy (h ▸ (by simp : u∈({u,v}:Finset _)))).elim
      · exact h
    have vi : ∃ b,s b=v := by
      rcases label A h9 hd (hf.2 (by simp : v∈({u,v}:Finset _))) with h|h|h
      · exact (hx (h ▸ (by simp : v∈({u,v}:Finset _)))).elim
      · exact (hy (h ▸ (by simp : v∈({u,v}:Finset _)))).elim
      · exact h
    obtain ⟨a,ha⟩:=ui
    obtain ⟨b,hb⟩:=vi
    subst u
    subst v
    rcases near_of_adjacent A h9 hu hn huv' with h|h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by simp [pair,s,h]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,by simp [pair,s,h,Finset.pair_comm]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa only [h] using huv'⟩,by simp [pair,s,h]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa only [h] using symm huv'⟩,by simp [pair,s,h,Finset.pair_comm]⟩)
  have hF : S.image (ear A h9) ⊆ pure (faceSets d Q) x y := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    have h₁ := next_edge A h9 i
    have h₂ := next_edge A h9 (i+1)
    rw [plus_two] at h₂
    have h₃ := (Finset.mem_filter.mp hi).2
    obtain ⟨face,hface⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
      A.diagram.normalized hp h₁ h₂ (symm h₃)
    have hs (k : Fin 9) : s k∈Q ∧ s k∈shellSites d :=
      Finset.mem_inter.mp (A.rim.vertex_mem (Fin.cast h9.symm k))
    have ha : ear A h9 i ⊆ Q ∩ shellSites d := by
      intro v hv
      simp only [ear,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> exact Finset.mem_inter.mpr (hs _)
    have deb (v : Fin 28) (h : v∈deepSites d) (hm : v∈ear A h9 i) : False :=
      (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (ha hm)).2
    have hactual : ear A h9 i ∈ voronoiFaces d := by
      unfold ear
      rw [←hface]
      exact face.property
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hactual,
      fun j hj => (Finset.mem_inter.mp (ha hj)).1⟩,
      deb x (by rw [hd]; simp),deb y (by rw [hd]; simp)⟩
  have h₁:=Finset.card_le_card hE
  have h₂:=Finset.card_union_le (Finset.univ.image (pair A h9 1)) (S.image (pair A h9 2))
  have h₃:=Finset.card_image_le (f:=pair A h9 1) (s:=Finset.univ)
  have h₄:=Finset.card_image_le (f:=pair A h9 2) (s:=S)
  have h₅:=Finset.card_le_card hF
  rw [Finset.card_image_of_injective _ (ear_inj A h9)] at h₅
  simp only [Finset.card_univ,Fintype.card_fin] at h₃
  change (pure (edges d Q) x y).card≤9+(pure (faceSets d Q) x y).card
  omega

/-- A nine-shell original block with two deep centers necessarily contains
their true edge. Every short interior shell chord already pays for its own
genuine three-cycle face. Euler forbids a second component of deep centers. -/
theorem adjacent {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hxy : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    VoronoiAdjacent d x y := by
  let Q := originalBlock A.root
  have hx : x∈deepSites d := by rw [hd]; simp
  have hy : y∈deepSites d := by rw [hd]; simp
  have hdiff : Q \ shellSites d=deepSites d := by
    ext i
    simp only [Finset.mem_sdiff,deepSites]
    exact ⟨fun h=>⟨originalBlock_subset A.root h.1,h.2⟩,fun h=>⟨A.deep (Finset.mem_sdiff.mpr h),h.2⟩⟩
  have hq := Finset.card_sdiff_add_card_inter Q (shellSites d)
  rw [hdiff,hd,← A.rim.size_eq_shell_card,h9] at hq
  have htwo : ({x,y}:Finset _).card=2 := Finset.card_pair_eq_two_iff.mpr hxy
  rw [htwo] at hq
  by_contra no
  have e := split_card (edges d Q) x y (by
    intro f hf hxf hyf
    obtain ⟨_,p,hp⟩ := (mem_voronoiEdges_iff d f).mp (Finset.mem_filter.mp hf).1
    exact no ⟨hxy,p,hp x hxf,hp y hyf⟩)
  have f := split_card (faceSets d Q) x y (by
    intro f hf hxf hyf
    exact no (in_face A ⟨f,(Finset.mem_filter.mp hf).1⟩ hxf hyf hxy))
  have he := euler_card A.diagram.normalized A.root A.deep
  have hx' := same_incidence A hx
  have hy' := same_incidence A hy
  have h := pure_count A h9 hd hu hn hp
  dsimp only [Q] at *
  omega

structure Ports (h9 : A.rim.size=9) (x y : Fin 28) where
  first : Fin 9
  second : Fin 9
  separated : first.val+2≤second.val ∧ second.val≤first.val+7
  faceFirst : VoronoiFace d
  faceSecond : VoronoiFace d
  first_vertices : faceFirst.val={x,y,site A h9 first}
  second_vertices : faceSecond.val={x,y,site A h9 second}
  complete : ∀ f : VoronoiFace d,x∈f.val → y∈f.val → f=faceFirst ∨ f=faceSecond

/-- The two ends on the common deep edge are original distinct shell centers.
Four-clique exclusion forbids adjacent ends, including across the seam. -/
theorem original_ports {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hxy : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    Nonempty (Ports A h9 x y) := by
  have h := adjacent A h9 hd hxy hu hn hp
  have dx : x∈deepSites d := by rw [hd]; simp
  have hh := Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card A.diagram.normalized
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) h
  obtain ⟨f,g,hfg,hset⟩ := Finset.card_eq_two.mp hh
  have iff_ (k : VoronoiFace d) : x∈k.val ∧ y∈k.val ↔ k=f ∨ k=g := by
    have hm := Finset.ext_iff.mp hset k
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using hm
  have hf := (iff_ f).2 (Or.inl rfl)
  have hg := (iff_ g).2 (Or.inr rfl)
  have third (F : VoronoiFace d) (hx : x∈F.val) (hy : y∈F.val) :
      ∃ i : Fin 9,F.val={x,y,site A h9 i} ∧ VoronoiAdjacent d x (site A h9 i) ∧
        VoronoiAdjacent d y (site A h9 i) := by
    obtain ⟨v,hv,hvx,hvy⟩ := face_exists_third_label F x y
    have hxv := in_face A F hx hv hvx.symm
    have hvQ := block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (A.deep dx)
      (Finset.mem_sdiff.mp dx).2 hxv
    rcases label A h9 hd hvQ with h|h|⟨i,hi⟩
    · exact (hvx h).elim
    · exact (hvy h).elim
    · rw [← hi] at hxv hv hvx hvy
      exact ⟨i,face_vertices_of_three A.diagram.normalized F hxy hvx.symm hvy.symm hx hy hv,
        hxv,in_face A F hy hv hvy.symm⟩
  obtain ⟨a,ha,hxa,hya⟩ := third f hf.1 hf.2
  obtain ⟨b,hb,hxb,hyb⟩ := third g hg.1 hg.2
  have hab : a≠b := by
    rintro rfl
    exact hfg (Subtype.ext (ha.trans hb.symm))
  have hno := Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent A.diagram.normalized hp h hxa hxb hya hyb
  have hnext : b≠a+1 := fun he => hno (by simpa only [he] using next_edge A h9 a)
  have hprev : a≠b+1 := fun he => hno (symm (by simpa only [he] using next_edge A h9 b))
  have sep : ∀ i j : Fin 9,i<j → j≠i+1 → i≠j+1 → i.val+2≤j.val ∧ j.val ≤ i.val+7 := by decide
  rcases lt_or_gt_of_ne hab with ht|ht
  · exact ⟨⟨a,b,sep a b ht hnext hprev,f,g,ha,hb,fun k h₁ h₂ => (iff_ k).1 ⟨h₁,h₂⟩⟩⟩
  · exact ⟨⟨b,a,sep b a ht hprev hnext,g,f,hb,ha,fun k h₁ h₂ => ((iff_ k).1 ⟨h₁,h₂⟩).symm⟩⟩

/-- A two-step chord is determined by the true three-cycle about its middle shell site. -/
def Starts (h9 : A.rim.size=9) (i : Fin 9) : Prop :=
  VoronoiAdjacent d (site A h9 i) (site A h9 (i+2))

theorem shellQ (h9 : A.rim.size=9) (i : Fin 9) :
    site A h9 i∈originalBlock A.root ∧ site A h9 i∈shellSites d :=
  Finset.mem_inter.mp (A.rim.vertex_mem (Fin.cast h9.symm i))

theorem true_ear (h9 : A.rim.size=9) (hp : PrivateWitnesses d σ) {i : Fin 9}
    (hi : Starts A h9 i) : ear A h9 i∈faceSets d (originalBlock A.root) := by
  have h₂:=next_edge A h9 (i+1)
  rw [plus_two] at h₂
  obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
    A.diagram.normalized hp (next_edge A h9 i) h₂ (symm hi)
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · unfold ear
    rw [←hf]
    exact f.property
  ·
    intro z hz
    simp only [ear,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> exact (shellQ A h9 _).1

theorem rim_unique (h9 : A.rim.size=9) (i : Fin 9)
    {f g : Finset (Fin 28)} (hf : f∈faceSets d (originalBlock A.root))
    (hg : g∈faceSets d (originalBlock A.root)) (hf' : pair A h9 1 i⊆f) (hg' : pair A h9 1 i⊆g) : f=g := by
  let Q:=originalBlock A.root
  let e:=pair A h9 1 i
  have he : e∈edges d Q := Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff d _ _).mpr (next_edge A h9 i),
    Finset.insert_subset_iff.mpr ⟨(shellQ A h9 i).1,
      Finset.singleton_subset_iff.mpr (shellQ A h9 (i+1)).1⟩⟩
  have hb : e∈boundaryPairs d Q := by
    refine Finset.mem_image.mpr ⟨(site A h9 i,site A h9 (i+1)),?_,rfl⟩
    rw [A.rim.rim_complete]
    refine Finset.mem_image.mpr ⟨Fin.cast h9.symm i,Finset.mem_univ _,?_⟩
    simp [site,site_next A h9]
  have hc := original_edge_incidence A.diagram.normalized A.root A.rootDeep A.deep
    (by have := A.ten; omega) e he
  rw [ite_eq_left hb] at hc
  exact Finset.card_le_one.mp hc.le _ (Finset.mem_filter.mpr ⟨hf,hf'⟩) _ (Finset.mem_filter.mpr ⟨hg,hg'⟩)

theorem disjoint_ears (h9 : A.rim.size=9) (hp : PrivateWitnesses d σ) (i : Fin 9) :
    Starts A h9 i → ¬ Starts A h9 (i+1) := by
  intro h h'
  have eq := rim_unique A h9 (i+1) (true_ear A h9 hp h) (true_ear A h9 hp h')
    (by simp [pair,ear,plus_two]) (by simp [pair,ear,plus_two])
  exact (one_sep i) ((ear_inj A h9) eq)

theorem nonshell {z : Fin 28} (hz : z∈deepSites d) (h9 : A.rim.size=9) (i : Fin 9) :
    z≠site A h9 i := by
  rintro rfl
  exact (Finset.mem_sdiff.mp hz).2 (shellQ A h9 i).2

private theorem ear_face_at_deep {z : Fin 28} (hz : z∈deepSites d)
    (h9 : A.rim.size=9) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) {i : Fin 9} (hs : Starts A h9 i)
    (f : VoronoiFace d) (hd : z∈f.val) (ht : site A h9 (i+1)∈f.val) :
    ∀ j : Fin 9,site A h9 j∈f.val → j=i+1 := by
  intro j hj
  by_contra he
  let k := i+1
  have hsj := in_face A f ht hj ((site_injective A h9).ne (Ne.symm he))
  have within : f.val⊆originalBlock A.root := by
    intro u hu
    by_cases eq : z=u
    · exact eq ▸ A.deep hz
    · exact block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (A.deep hz)
        (Finset.mem_sdiff.mp hz).2 (in_face A f hd hu eq)
  have hmem : f.val∈faceSets d (originalBlock A.root) :=
    Finset.mem_filter.mpr ⟨f.property,within⟩
  have noEq : ear A h9 i≠f.val := by
    intro eq
    have hm : z∈ear A h9 i := eq.symm ▸ hd
    simp only [ear,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h|h|h <;> exact nonshell A hz h9 _ h
  have arith₁ : ∀ i j : Fin 9, i+1=j+1 → j=i := by decide
  have arith₂ : ∀ i j : Fin 9, i+1=j+2 → j+1=i := by decide
  rcases near_of_adjacent A h9 hu hn hsj with h|h|h|h
  · have eq := rim_unique A h9 (i+1) (true_ear A h9 hp hs) hmem
      (by simp [pair,ear,plus_two]) (by
        unfold pair
        rw [←h]
        exact Finset.insert_subset_iff.mpr ⟨ht,Finset.singleton_subset_iff.mpr hj⟩)
    exact noEq eq
  · have e := arith₁ i j h
    subst j
    exact noEq (rim_unique A h9 i (true_ear A h9 hp hs) hmem (by simp [pair,ear])
      (Finset.insert_subset_iff.mpr ⟨hj,Finset.singleton_subset_iff.mpr ht⟩))
  · exact disjoint_ears A h9 hp i hs (by simpa only [Starts,←h] using hsj)
  · have h' : Starts A h9 j := by simpa only [Starts,←h] using symm hsj
    exact disjoint_ears A h9 hp j h' (by simpa only [arith₂ i j h] using hs)

/-- An ear tip cannot meet either of the two true deep sites. A DDS face
alone could not supply the second face of the corresponding interior edge. -/
theorem no_deep_at_tip {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hxy : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    {i : Fin 9} (hs : Starts A h9 i) : ¬ VoronoiAdjacent d x (site A h9 (i+1)) := by
  intro adj
  let q := site A h9 (i+1)
  have hx : x∈deepSites d := by rw [hd]; simp
  let fs := Finset.univ.filter (fun f : VoronoiFace d => x∈f.val ∧ q∈f.val)
  have hc : fs.card=2 := Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card A.diagram.normalized
    (mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1) adj
  have small : fs.card≤1 := Finset.card_le_one.mpr (by
    intro f hf g hg
    have common (F : VoronoiFace d) (hF : F∈fs) : F.val={x,q,y} := by
      obtain ⟨hf,hq⟩ := (Finset.mem_filter.mp hF).2
      obtain ⟨v,hv,hvx,hvq⟩ := face_exists_third_label F x q
      have hvQ := block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (A.deep hx)
        (Finset.mem_sdiff.mp hx).2 (in_face A F hf hv hvx.symm)
      rcases label A h9 hd hvQ with h|h|⟨j,hj⟩
      · exact (hvx h).elim
      · subst v
        exact face_vertices_of_three A.diagram.normalized F adj.1 hxy hvq.symm hf hq hv
      · have eh := ear_face_at_deep A hx h9 hu hn hp hs F hf hq j (hj.symm ▸ hv)
        exact (hvq (hj.symm.trans (congrArg (site A h9) eh))).elim
    exact Subtype.ext ((common f hf).trans (common g hg).symm))
  omega

/-- A DDS endpoint is always retained when the shell ears are removed. -/
theorem Ports.ends_retained {x y : Fin 28} {h9 : A.rim.size=9} (P : Ports A h9 x y)
    (hd : deepSites d={x,y}) (hxy : x≠y) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) (i : Fin 9) (hi : Starts A h9 i) :
    i+1≠P.first ∧ i+1≠P.second := by
  have no := no_deep_at_tip A h9 hd hxy hu hn hp hi
  have hx : x∈deepSites d := by rw [hd]; simp
  constructor
  · rintro he
    apply no
    exact in_face A P.faceFirst (by rw [P.first_vertices]; simp)
      (by rw [P.first_vertices,he]; simp) (nonshell A hx h9 _)
  · rintro he
    apply no
    exact in_face A P.faceSecond (by rw [P.second_vertices]; simp)
      (by rw [P.second_vertices,he]; simp) (nonshell A hx h9 _)

def Tip (h9 : A.rim.size=9) (j : Fin 9) : Prop := Starts A h9 (j-1)

def CommonFace (h9 : A.rim.size=9) (x y : Fin 28) (i j : Fin 9) : Prop :=
  ∃ z∈({x,y}:Finset _), ∃ f : VoronoiFace d,f.val={site A h9 i,site A h9 j,z}

private theorem beside : ∀ a b : Fin 9,near a b → near (a+1) b → b=a+2 ∨ b+1=a := by unfold near; decide +kernel
private theorem middle : ∀ a b : Fin 9,near a b → near (a+2) b → b=a+1 := by unfold near; decide +kernel

/-- Each consecutive retained pair on the rim supplies a true DSS face,
with the same deep center witnessing both endpoints. -/
theorem regular_face {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (i : Fin 9)
    (ha : ¬ Tip A h9 i) (hb : ¬ Tip A h9 (i+1)) : CommonFace A h9 x y i (i+1) := by
  let k:=Fin.cast h9.symm i
  let f:=A.rim.insideFace k
  obtain ⟨z,hz,hv,hw,hvw,hwu,hvu,_⟩ := directed_edge_owners A.diagram.normalized f (A.rim.inside_edge k)
  have hs : A.rim.vertex (finRotate A.rim.size k)=site A h9 (i+1) := by simp [site,site_next A h9,k]
  rw [hs] at hw hvw hwu
  change site A h9 i∈f.val at hv
  change site A h9 i≠_ at hvw hvu
  have shape := face_vertices_of_three A.diagram.normalized f hvw hvu hwu hv hw hz
  rcases label A h9 hd (A.rim.inside_subset k hz) with h|h|⟨j,hj⟩
  · exact ⟨x,by simp,f,by simpa only [h] using shape⟩
  · exact ⟨y,by simp,f,by simpa only [h] using shape⟩
  · rw [←hj] at hz hwu hvu
    have h₁:=in_face A f hv hz hvu
    have h₂:=in_face A f hw hz hwu
    rcases beside i j (near_of_adjacent A h9 hu hn h₁) (near_of_adjacent A h9 hu hn h₂) with he|he
    · exact (hb (by simpa only [Tip,add_sub_cancel_right,Starts,he] using h₁)).elim
    · have e₁ : j=i-1 := by rw [←he]; simp
      have e₂ : j+2=i+1 := by rw [←he,plus_two]
      exact (ha (by simpa only [Tip,←e₁,Starts,e₂] using symm h₂)).elim

/-- The other side of every original two-step chord is a DSS triangle;
the actual SSS ear consumes exactly one of its two central incident faces. -/
theorem skip_face {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (i : Fin 9) (hi : Starts A h9 i) : CommonFace A h9 x y i (i+2) := by
  let Q:=originalBlock A.root
  let e:=pair A h9 2 i
  let fs:=(faceSets d Q).filter (fun f=>e⊆f)
  have he : e∈edges d Q := Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff d _ _).mpr hi,
    Finset.insert_subset_iff.mpr ⟨(shellQ A h9 i).1,
      Finset.singleton_subset_iff.mpr (shellQ A h9 (i+2)).1⟩⟩
  have off : e∉boundaryPairs d Q := by
    intro h
    have hr := B16.K9.NineShell.rim_step A.rim ((finCongr h9.symm).injective.ne
      (two_sep i)) h
    change (Fin.cast h9.symm (i+2)=finRotate _ (Fin.cast h9.symm i)) ∨
      (Fin.cast h9.symm i=finRotate _ (Fin.cast h9.symm (i+2))) at hr
    rw [←site_next A h9,←site_next A h9] at hr
    rcases hr with hh|hh
    · exact ((by decide +kernel : ∀ j : Fin 9, j+2≠j+1) i) ((finCongr h9.symm).injective hh)
    · exact ((by decide +kernel : ∀ j : Fin 9, j≠(j+2)+1) i) ((finCongr h9.symm).injective hh)
  have hc:=original_edge_incidence A.diagram.normalized A.root A.rootDeep A.deep
    (by have := A.ten; omega) e he
  rw [ite_eq_right off] at hc
  change fs.card=2 at hc
  have hear : ear A h9 i∈fs := Finset.mem_filter.mpr ⟨true_ear A h9 hp hi,by simp [e,pair,ear]⟩
  obtain ⟨g,hg,hge⟩ : ∃ g∈fs,g≠ear A h9 i := by
    by_contra! bad
    have sub : fs⊆{ear A h9 i} := by intro v hv; simp [bad v hv]
    have h:=Finset.card_le_card sub
    simp only [Finset.card_singleton] at h
    omega
  obtain ⟨hmem,hedge⟩:=Finset.mem_filter.mp hg
  obtain ⟨hreal,hQ⟩:=Finset.mem_filter.mp hmem
  let f : VoronoiFace d := ⟨g,hreal⟩
  have hv : site A h9 i∈f.val := hedge (by simp [e,pair])
  have hw : site A h9 (i+2)∈f.val := hedge (by simp [e,pair])
  obtain ⟨z,hz,hzi,hzj⟩:=face_exists_third_label f (site A h9 i) (site A h9 (i+2))
  have shape:=face_vertices_of_three A.diagram.normalized f hi.1 hzi.symm hzj.symm hv hw hz
  rcases label A h9 hd (hQ hz) with h|h|⟨j,hj⟩
  · exact ⟨x,by simp,f,by simpa only [h] using shape⟩
  · exact ⟨y,by simp,f,by simpa only [h] using shape⟩
  · rw [←hj] at hz hzi hzj shape
    have hm:=middle i j (near_of_adjacent A h9 hu hn (in_face A f hv hz hzi.symm))
      (near_of_adjacent A h9 hu hn (in_face A f hw hz hzj.symm))
    exact (hge (by simpa [ear,hm,Finset.pair_comm] using shape)).elim

end
end DiskCovering.N28.Lower.B17.TwoDeep
