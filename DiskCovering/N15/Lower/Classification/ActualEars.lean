module

public import DiskCovering.N15.Lower.Classification.ActualFaceTypes
public import DiskCovering.N15.Lower.Classification.OuterChordGeometry
meta import DiskCovering.N15.Lower.Classification.ActualFaceTypes
meta import DiskCovering.N15.Lower.Classification.OuterChordGeometry

@[expose] public section

/-!
All real BBB faces and all real BB chords are isolated single ears.

The four-rod geometry restricts each outer pair to circular distance at
most one (B=10) or two (B=11).  A BBB triple is consequently one consecutive
triple.  Exact BB incidence and Euler prove that every chord is the root
of one of these actual triangles.  No polygon pocket or supplied ear table
is assumed.
-/

namespace DiskCovering.N15.Lower.Classification

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

namespace EarIndices

def prev {B : ℕ} (i : Fin B) : Fin B := (finRotate B).symm i

def triple {B : ℕ} (i : Fin B) : Finset (Fin B) := {prev i,i,finRotate B i}
def root {B : ℕ} (i : Fin B) : Finset (Fin B) := {prev i,finRotate B i}

def near {B : ℕ} (i j : Fin B) : Prop :=
  min (DiskCovering.N15.Lower.Classification.OwnerBlocks.distance B i.val j.val) (DiskCovering.N15.Lower.Classification.OwnerBlocks.distance B j.val i.val) ≤ B-9

instance {B : ℕ} (i j : Fin B) : Decidable (near i j) := by
  unfold near
  infer_instance

private theorem no_three_ten : ∀ i j k : Fin 10,
    i ≠ j → j ≠ k → i ≠ k → near i j → near j k → near i k → False := by
  native_decide

private theorem three_eleven : ∀ i j k : Fin 11,
    i ≠ j → j ≠ k → i ≠ k → near i j → near j k → near i k →
      ∃! b : Fin 11, ({i,j,k} : Finset (Fin 11)) = triple b := by
  unfold ExistsUnique
  native_decide

theorem triple_of_near {B : ℕ} (hB : B = 10 ∨ B = 11)
    (i j k : Fin B) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h₁ : near i j) (h₂ : near j k) (h₃ : near i k) :
    B = 11 ∧ ∃! b : Fin B, ({i,j,k} : Finset (Fin B)) = triple b := by
  rcases hB with rfl | rfl
  · exact False.elim (no_three_ten i j k hij hjk hik h₁ h₂ h₃)
  · exact ⟨rfl,three_eleven i j k hij hjk hik h₁ h₂ h₃⟩

private theorem root_eleven_injective :
    Function.Injective (root : Fin 11 → Finset (Fin 11)) := by native_decide

private theorem root_eleven_not_boundary : ∀ b i : Fin 11,
    root b ≠ ({i,finRotate 11 i} : Finset (Fin 11)) := by native_decide

private theorem root_eleven_card : ∀ b : Fin 11, (root b).card = 2 := by native_decide

private theorem triple_eleven_card : ∀ b : Fin 11, (triple b).card = 3 := by native_decide

private theorem triple_eleven_injective :
    Function.Injective (triple : Fin 11 → Finset (Fin 11)) := by native_decide

theorem root_injective {B : ℕ} (hB : B = 11) :
    Function.Injective (root : Fin B → Finset (Fin B)) := by subst B; exact root_eleven_injective

theorem root_not_boundary {B : ℕ} (hB : B = 11) (b i : Fin B) :
    root b ≠ ({i,finRotate B i} : Finset (Fin B)) := by
  subst B
  exact root_eleven_not_boundary b i

theorem root_card {B : ℕ} (hB : B = 11) (b : Fin B) : (root b).card = 2 := by
  subst B
  exact root_eleven_card b

theorem triple_card {B : ℕ} (hB : B = 11) (b : Fin B) : (triple b).card = 3 := by
  subst B
  exact triple_eleven_card b

theorem triple_injective {B : ℕ} (hB : B = 11) :
    Function.Injective (triple : Fin B → Finset (Fin B)) := by
  subst B
  exact triple_eleven_injective

end EarIndices

noncomputable section

namespace ActualBoundaryData

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- The actual three outer labels around an ear middle. -/
def earSites (b : Fin D.boundaryCount) : Finset (Fin D.prepared.m) :=
  (DiskCovering.N15.Lower.Classification.EarIndices.triple b).image D.cycle.owner

def earRoot (b : Fin D.boundaryCount) : Finset (Fin D.prepared.m) :=
  (DiskCovering.N15.Lower.Classification.EarIndices.root b).image D.cycle.owner

/-- A deleted owner is detected by the existence of its actual BBB face. -/
def EarMiddle (b : Fin D.boundaryCount) : Prop :=
  ∃ f : D.ActualFace, f.val = D.earSites b

theorem owner_image_injective :
    Function.Injective (fun s : Finset (Fin D.boundaryCount) => s.image D.cycle.owner) := by
  intro s t h
  change s.image D.cycle.owner = t.image D.cycle.owner at h
  ext b
  constructor
  · intro hb
    have hm : D.cycle.owner b ∈ t.image D.cycle.owner := by
      rw [←h]
      exact Finset.mem_image.mpr ⟨b,hb,rfl⟩
    obtain ⟨c,hc,hcb⟩ := Finset.mem_image.mp hm
    simpa only [D.cycle.owner_injective hcb] using hc
  · intro hb
    have hm : D.cycle.owner b ∈ s.image D.cycle.owner := by
      rw [h]
      exact Finset.mem_image.mpr ⟨b,hb,rfl⟩
    obtain ⟨c,hc,hcb⟩ := Finset.mem_image.mp hm
    simpa only [D.cycle.owner_injective hcb] using hc

@[simp] theorem earSites_eq (b : Fin D.boundaryCount) :
    D.earSites b = {D.cycle.owner (D.boundaryPrev b),D.cycle.owner b,
      D.cycle.owner (D.cycle.next b)} := by
  simp [earSites,DiskCovering.N15.Lower.Classification.EarIndices.triple,DiskCovering.N15.Lower.Classification.EarIndices.prev,boundaryPrev,(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]

@[simp] theorem earRoot_eq (b : Fin D.boundaryCount) :
    D.earRoot b = {D.cycle.owner (D.boundaryPrev b),D.cycle.owner (D.cycle.next b)} := by
  simp [earRoot,DiskCovering.N15.Lower.Classification.EarIndices.root,DiskCovering.N15.Lower.Classification.EarIndices.prev,boundaryPrev,(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]

/-- The short-distance theorem is applied to all three pairs of the same
actual face before the finite consecutive-triple result is consumed. -/
theorem BBB_is_unique_ear (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (f : D.ActualFace) (hf : D.faceOuterCount f = 3) :
    D.boundaryCount = 11 ∧ ∃! b : Fin D.boundaryCount, f.val = D.earSites b := by
  classical
  have houter := (D.faceOuterCount_three_iff f).mp hf
  have hex (i : Fin 3) : ∃ a : Fin D.boundaryCount, D.cycle.owner a = f.labels i :=
    (D.cycle.owner_range _).mp (houter (f.labels_mem i))
  choose a ha using hex
  have hai : Function.Injective a := by
    intro i j hij
    apply f.labels.injective
    rw [←ha i,←ha j,hij]
  have hnear (i j : Fin 3) : DiskCovering.N15.Lower.Classification.EarIndices.near (a i) (a j) :=
    D.actual_outer_face_distance hρ hB f (a i) (a j)
      (by rw [ha]; exact f.labels_mem i) (by rw [ha]; exact f.labels_mem j)
  obtain ⟨hB11,b,hb,hunique⟩ := DiskCovering.N15.Lower.Classification.EarIndices.triple_of_near hB (a 0) (a 1) (a 2)
    (hai.ne (by decide)) (hai.ne (by decide)) (hai.ne (by decide))
    (hnear 0 1) (hnear 1 2) (hnear 0 2)
  have hlabels : f.val = ({a 0,a 1,a 2} : Finset (Fin D.boundaryCount)).image D.cycle.owner := by
    ext v
    simp only [Finset.image_insert,Finset.image_singleton,Finset.mem_insert,
      Finset.mem_singleton,ha,f.mem_iff_labels]
  have hfb : f.val = D.earSites b := by rw [hlabels,hb]; rfl
  refine ⟨hB11,b,hfb,?_⟩
  intro c hc
  apply DiskCovering.N15.Lower.Classification.EarIndices.triple_injective hB11
  apply D.owner_image_injective
  exact hc.symm.trans hfb

theorem earSites_boundary (b : Fin D.boundaryCount) :
    D.earSites b ⊆ D.prepared.toPreparedCover.boundaryOwners := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  exact (D.cycle.owner_range _).mpr ⟨i,rfl⟩

theorem EarMiddle.face_is_BBB {b : Fin D.boundaryCount} {f : D.ActualFace}
    (hf : f.val = D.earSites b) : D.faceOuterCount f = 3 := by
  apply (D.faceOuterCount_three_iff f).mpr
  rw [hf]
  exact D.earSites_boundary b

theorem earRoot_subset_earSites (b : Fin D.boundaryCount) : D.earRoot b ⊆ D.earSites b := by
  rw [D.earRoot_eq,D.earSites_eq]
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
  tauto

theorem earRoot_not_boundary (hB : D.boundaryCount = 11) (b : Fin D.boundaryCount) :
    D.earRoot b ∉ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) := by
  intro he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
  apply DiskCovering.N15.Lower.Classification.EarIndices.root_not_boundary hB b i
  apply D.owner_image_injective
  simpa only [earRoot, Finset.image_insert, Finset.image_singleton,
    DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, (DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)] using hi.symm

theorem earRoot_is_chord (hB : D.boundaryCount = 11)
    (b : Fin D.boundaryCount) (hb : D.EarMiddle b) : D.earRoot b ∈ D.outerChords := by
  obtain ⟨f,hf⟩ := hb
  have hsub : D.earRoot b ⊆ f.val := by rw [hf]; exact D.earRoot_subset_earSites b
  have hcard : (D.earRoot b).card = 2 := by
    rw [earRoot,Finset.card_image_of_injective _ D.cycle.owner_injective]
    exact DiskCovering.N15.Lower.Classification.EarIndices.root_card hB b
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨D.face_pair_is_actual_edge f _ hsub hcard,?_⟩,
    D.earRoot_not_boundary hB b⟩
  exact (D.earRoot_subset_earSites b).trans (D.earSites_boundary b)

abbrev BBBFace := {f : D.ActualFace // f ∈ D.faceTypes 3}

def BBB_middle (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (f : D.BBBFace) : Fin D.boundaryCount :=
  Classical.choose (D.BBB_is_unique_ear hρ hB f.val ((D.mem_faceTypes 3 f.val).mp f.prop)).2

theorem BBB_middle_spec (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (f : D.BBBFace) :
    f.val.val = D.earSites (D.BBB_middle hρ hB f) :=
  (Classical.choose_spec (D.BBB_is_unique_ear hρ hB f.val
    ((D.mem_faceTypes 3 f.val).mp f.prop)).2).1

def BBB_root (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (f : D.BBBFace) :
    {e // e ∈ D.outerChords} :=
  ⟨D.earRoot (D.BBB_middle hρ hB f),
    D.earRoot_is_chord (D.BBB_is_unique_ear hρ hB f.val
      ((D.mem_faceTypes 3 f.val).mp f.prop)).1 _ ⟨f.val,D.BBB_middle_spec hρ hB f⟩⟩

theorem BBB_root_injective (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) :
    Function.Injective (D.BBB_root hρ hB) := by
  intro f g hfg
  have h11 := (D.BBB_is_unique_ear hρ hB f.val ((D.mem_faceTypes 3 f.val).mp f.prop)).1
  have hroot := congrArg Subtype.val hfg
  have hmid : D.BBB_middle hρ hB f = D.BBB_middle hρ hB g :=
    DiskCovering.N15.Lower.Classification.EarIndices.root_injective h11 (D.owner_image_injective hroot)
  apply Subtype.ext
  apply Subtype.ext
  rw [D.BBB_middle_spec hρ hB f,D.BBB_middle_spec hρ hB g,hmid]

/-- Exact incidence plus the real short-pair theorem accounts for every
outer chord by one original consecutive BBB triangle. -/
theorem every_outer_chord_is_ear (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (e : Finset (Fin D.prepared.m)) (he : e ∈ D.outerChords) :
    ∃ b : Fin D.boundaryCount, D.EarMiddle b ∧ e = D.earRoot b := by
  classical
  let F := D.BBB_root hρ hB
  let S : Finset {e // e ∈ D.outerChords} := Finset.univ.image F
  have hS : S.card = Fintype.card D.BBBFace := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (D.BBB_root_injective hρ hB),Finset.card_univ]
  have hc : Fintype.card D.BBBFace = Fintype.card {e // e ∈ D.outerChords} := by
    simpa only [BBBFace,Fintype.card_coe] using D.actual_BBB_card_eq_outerChords hρ
  have hfull : S = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ S) (by rw [Finset.card_univ,←hc,←hS])
  have hm : (⟨e,he⟩ : {e // e ∈ D.outerChords}) ∈ S := by rw [hfull]; simp
  obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hm
  have hval := congrArg Subtype.val hf
  exact ⟨D.BBB_middle hρ hB f,⟨f.val,D.BBB_middle_spec hρ hB f⟩,hval.symm⟩

/-- The ten-owner branch contains no BBB face and therefore no BB chord. -/
theorem no_ears_or_chords_ten (hρ : ρ < radiusMajorant) (hB : D.boundaryCount = 10) :
    (D.faceTypes 3) = ∅ ∧ D.outerChords = ∅ := by
  have hfaces : D.faceTypes 3 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have h11 := (D.BBB_is_unique_ear hρ (Or.inl hB) f ((D.mem_faceTypes 3 f).mp hf)).1
    omega
  refine ⟨hfaces,?_⟩
  apply Finset.card_eq_zero.mp
  have hc := D.actual_BBB_card_eq_outerChords hρ
  rw [hfaces,Finset.card_empty] at hc
  exact hc.symm

private theorem degree_one_neighbor_unique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (ha : G.degree a = 1) (hab : G.Adj a b) : ∀ x, G.Adj a x → x = b := by
  classical
  have hc : (G.neighborFinset a).card = 1 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using ha
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  have hb : b = z := by
    have hb := (G.mem_neighborFinset a b).mpr hab
    simpa only [hz,Finset.mem_singleton] using hb
  intro x hx
  have hx' := (G.mem_neighborFinset a x).mpr hx
  have hxx : x = z := by simpa only [hz,Finset.mem_singleton] using hx'
  exact hxx.trans hb.symm

private theorem connected_degree_one_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (hconn : G.Connected) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hab : G.Adj a b) : ∀ x, x = a ∨ x = b := by
  intro x
  have hr := hconn.preconnected a x
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Or.inl rfl
  | tail hpath hadj ih =>
    rcases ih with he | he
    · rw [he] at hadj
      exact Or.inr (degree_one_neighbor_unique G a b ha hab _ hadj)
    · rw [he] at hadj
      exact Or.inl (degree_one_neighbor_unique G b a hb hab.symm _ hadj)

theorem boundaryPrev_next (b : Fin D.boundaryCount) :
    D.boundaryPrev (D.cycle.next b) = b := by
  change (finRotate D.boundaryCount).symm (D.cycle.next b) = b
  rw [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]
  exact (finRotate D.boundaryCount).symm_apply_apply b

/-- An actual ear gives an edge directly between the two endpoints of its
middle owner's link.  Both endpoint degrees are one; connectedness forces
this to be the entire link, so no hidden inner or outer neighbor remains. -/
theorem ear_only_neighbors (hρ : ρ < radiusMajorant)
    (b : Fin D.boundaryCount) (hb : D.EarMiddle b)
    (u : Fin D.prepared.m) (hu : D.Skeleton.Adj (D.cycle.owner b) u) :
    u = D.cycle.owner (D.boundaryPrev b) ∨ u = D.cycle.owner (D.cycle.next b) := by
  classical
  obtain ⟨f,hf⟩ := hb
  let p := D.boundaryPrevNeighbor hρ b
  let n := D.boundaryNextNeighbor hρ b
  have hpn : (D.neighborLink (D.cycle.owner b)).Adj p n := by
    have hpne : p.val ≠ n.val := by
      intro he
      exact D.boundaryPrev_ne_next hρ b (D.cycle.owner_injective he)
    change p.val ≠ n.val ∧ p.val ≠ D.cycle.owner b ∧
      n.val ≠ D.cycle.owner b ∧ ∃ g : D.ActualFace,
        D.cycle.owner b ∈ g.linkTriangle.vertices ∧ p.val ∈ g.linkTriangle.vertices ∧
          n.val ∈ g.linkTriangle.vertices
    refine ⟨hpne,p.property.1.symm,n.property.1.symm,f,?_,?_,?_⟩
    all_goals rw [f.linkTriangle_vertices,hf,D.earSites_eq]
    all_goals simp [p,n,boundaryPrevNeighbor,boundaryNextNeighbor]
  have hpdeg : (D.neighborLink (D.cycle.owner b)).degree p = 1 := by
    rw [D.neighborLink_degree hρ]
    have ho := (D.boundary_neighbor_outer_iff hρ b p).mpr (Or.inl rfl)
    simp only [ho,ite_true]
  have hndeg : (D.neighborLink (D.cycle.owner b)).degree n = 1 := by
    rw [D.neighborLink_degree hρ]
    have ho := (D.boundary_neighbor_outer_iff hρ b n).mpr (Or.inr rfl)
    simp only [ho,ite_true]
  rcases connected_degree_one_pair (D.neighborLink (D.cycle.owner b)) p n
      (D.neighborLink_connected hρ _) hpdeg hndeg hpn ⟨u,hu⟩ with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

/-- The middle of a deleted ear belongs to no other actual face. -/
theorem ear_only_face (hρ : ρ < radiusMajorant)
    (b : Fin D.boundaryCount) (hb : D.EarMiddle b)
    (f : D.ActualFace) (hf : D.cycle.owner b ∈ f.val) : f.val = D.earSites b := by
  obtain ⟨g,hg⟩ := hb
  have hcard : (D.earSites b).card = 3 := by rw [←hg]; exact g.card
  have hsub : f.val ⊆ D.earSites b := by
    intro u hu
    by_cases he : u = D.cycle.owner b
    · rw [he,D.earSites_eq]
      simp
    · have hadj : D.Skeleton.Adj (D.cycle.owner b) u := by
        apply f.linkTriangle.adj_of_mem_vertices D.Skeleton
          (f.linkTriangle_valid D.prepared.general_position.no_three) (Ne.symm he)
        · rw [f.linkTriangle_vertices]; exact hf
        · rw [f.linkTriangle_vertices]; exact hu
      rcases D.ear_only_neighbors hρ b ⟨g,hg⟩ u hadj with he | he
      · rw [he,D.earSites_eq]; simp
      · rw [he,D.earSites_eq]; simp
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard,f.card])

theorem ear_no_inner_neighbor (hρ : ρ < radiusMajorant)
    (b : Fin D.boundaryCount) (hb : D.EarMiddle b)
    (u : Fin D.prepared.m) (hu : D.IsInner u) :
    ¬ D.Skeleton.Adj (D.cycle.owner b) u := by
  intro he
  rcases D.ear_only_neighbors hρ b hb u he with he | he
  · rw [he] at hu
    exact D.owner_not_inner _ hu
  · rw [he] at hu
    exact D.owner_not_inner _ hu

/-- Consecutive original owners cannot both be ear middles. -/
theorem ear_not_next (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (b : Fin D.boundaryCount) (hb : D.EarMiddle b) : ¬ D.EarMiddle (D.cycle.next b) := by
  intro hn
  obtain ⟨f,hf⟩ := hb
  obtain ⟨g,hg⟩ := hn
  have h11 := (D.BBB_is_unique_ear hρ hB f (EarMiddle.face_is_BBB D hf)).1
  have hbg : D.cycle.owner b ∈ g.val := by
    rw [hg,D.earSites_eq,D.boundaryPrev_next]
    simp
  have hgb := D.ear_only_face hρ b ⟨f,hf⟩ g hbg
  have he : D.cycle.next b = b :=
    DiskCovering.N15.Lower.Classification.EarIndices.triple_injective h11 (D.owner_image_injective (hg.symm.trans hgb))
  exact D.cycle.next_ne_self (by
    have hc : 10 ≤ D.cycle.count := D.ten_le_boundaryCount hρ
    omega) b he

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
