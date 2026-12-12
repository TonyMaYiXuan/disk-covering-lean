module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.Classification.ActualWord
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
meta import DiskCovering.N28.Lower.Classification.BoundaryRotation
meta import DiskCovering.N28.Lower.Classification.ActualWord

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OuterEar
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount
export DiskCovering.N28.Lower.Classification.ActualCentral (Steps)
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section

/-- Owner index pairs, before any point coordinates or geometry are forgotten. -/
def edge {m : Nat} (i : Fin m) : Finset (Fin m) := {i,finRotate m i}
def triple {m : Nat} (i : Fin m) : Finset (Fin m) := {i,finRotate m i,finRotate m (finRotate m i)}
def outer {m : Nat} (g : Finset (Fin m)) := Finset.univ.filter (fun i => ¬edge i⊆g)

private def cycleTest (m : Nat) : Prop := ∀ a b c : Fin m,a≠b → a≠c → b≠c →
  let g:Finset (Fin m):={a,b,c}
  (∃ u∈g,∃ v∈g,u≠v ∧ ∀ j : Fin m,edge j≠{u,v}) ∧
  ((outer g).card≤m-2 → ∃ i : Fin m,g=triple i)
private instance (m : Nat) : Decidable (cycleTest m) := by unfold cycleTest; infer_instance
private theorem sixteen : cycleTest 16 := by native_decide
private theorem seventeen : cycleTest 17 := by native_decide
private theorem eighteen : cycleTest 18 := by native_decide

private theorem cycle {m : Nat} (hm : m=16 ∨ m=17 ∨ m=18) (g : Finset (Fin m)) (hg : g.card=3) :
    (∃ u∈g,∃ v∈g,u≠v ∧ ∀ j : Fin m,edge j≠{u,v}) ∧
    ((outer g).card≤m-2 → ∃ i : Fin m,g=triple i) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp hg
  have h : cycleTest m := by
    rcases hm with rfl|rfl|rfl
    · exact sixteen
    · exact seventeen
    · exact eighteen
  exact h a b c ab ac bc

private def seamTest (m : Nat) : Prop := ∀ i : Fin m,
  let j:=finRotate m (finRotate m i)
  i≠j ∧ (∀ k : Fin m,edge k≠{i,j}) ∧ (outer (triple i)).card=m-2
private instance (m : Nat) : Decidable (seamTest m) := by unfold seamTest; infer_instance
private theorem seam16 : seamTest 16 := by native_decide
private theorem seam17 : seamTest 17 := by native_decide
private theorem seam18 : seamTest 18 := by native_decide

variable {n : Nat} {d : Fin n → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def ownerSet (f : VoronoiFace d) : Finset (Fin n) := f.val∩unitBoundaryCells d

def indices (C : BoundaryCycle d) (E : OwnerFace d) :=
  Finset.univ.filter (fun i : Fin C.count=>C.owner i∈E.val.val)

private theorem labels (E : OwnerFace d) : (indices C E).image C.owner=E.val.val := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  · intro h
    obtain ⟨i,hi⟩:=(C.owner_range j).mp (E.property h)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ h⟩,hi⟩

private theorem image_edge (i : Fin C.count) : (edge i).image C.owner=(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) i := by
  simp [edge,Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,boundary_next_eq_finRotate C]

theorem two {f : VoronoiFace d} (h : ¬f.val⊆unitBoundaryCells d)
    {u v : Fin C.count} (hu : C.owner u∈f.val) (hv : C.owner v∈f.val) (hne : u≠v) :
    ownerSet f={C.owner u,C.owner v} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_inter.mpr ⟨hu,C.owner_boundary _⟩,Finset.mem_inter.mpr ⟨hv,C.owner_boundary _⟩⟩
  · have p : (ownerSet f).card<f.val.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun eq=>h (Finset.inter_eq_left.mp eq)⟩)
    rw [f.card] at p
    rw [Finset.card_pair_eq_two_iff.mpr (C.owner_injective.ne hne)]
    omega

theorem not_all (hQ : originalBlock A.root=interiorSites d) (s : Steps A) :
    ¬(A.middleFace s.1 s.2).val⊆unitBoundaryCells d := by
  obtain ⟨a,b,_,h⟩:=A.advance_faces hQ s.1 s.2
  intro hem
  have hs := mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem s.1)).1)
  exact hs (hem (by change A.rim.vertex s.1 ∈ ((A.star s.1).face _).val; rw [h]; simp))

private theorem supported (hQ : originalBlock A.root=interiorSites d) (E : OwnerFace d)
    (hE : Fintype.card (OwnerFace d)=1) {f : VoronoiFace d} (he : f≠E.val)
    {u v : Fin C.count} (hu : C.owner u∈f.val) (hv : C.owner v∈f.val) (hne : u≠v) :
    ∃ s : Steps A,A.middleFace s.1 s.2=f := by
  have no : ¬f.val⊆unitBoundaryCells d := fun hall => he
    (congrArg Subtype.val (Fintype.card_le_one_iff.mp hE.le ⟨f,hall⟩ E))
  have out : ¬f.val⊆originalBlock A.root := fun supp =>
    mem_interiorSites.mp (originalBlock_subset A.root (supp hu)) (C.owner_boundary _)
  rcases A.exterior_cases hQ f out with h|⟨i,h⟩|⟨i,j,h⟩
  · exact (no h).elim
  · have z:=two no hu hv hne
    change f.val ∩ unitBoundaryCells d=_ at z
    rw [←h,rim_has_one_owner A i] at z
    have hc:=congrArg Finset.card z
    simp [Finset.card_pair_eq_two_iff.mpr (C.owner_injective.ne hne)] at hc
  · exact ⟨⟨i,j⟩,h⟩

private theorem chord (hQ : originalBlock A.root=interiorSites d) (E : OwnerFace d)
    (hE : Fintype.card (OwnerFace d)=1) {u v : Fin C.count} (hu : u∈indices C E) (hv : v∈indices C E)
    (hne : u≠v) (he : ∀j : Fin C.count,edge j≠{u,v}) :
    ∃ s : Steps A,ownerSet (A.middleFace s.1 s.2)={C.owner u,C.owner v} := by
  let p:Finset (Fin n):={C.owner u,C.owner v}
  have uu: C.owner u∈E.val.val := (Finset.mem_filter.mp hu).2
  have vv: C.owner v∈E.val.val := (Finset.mem_filter.mp hv).2
  have adj : VoronoiAdjacent d (C.owner u) (C.owner v) :=
    ⟨C.owner_injective.ne hne,E.val.witness,E.val.witness_mem A.diagram.normalized.no_three_collinear _ uu,
      E.val.witness_mem A.diagram.normalized.no_three_collinear _ vv⟩
  have mem : p∈edges d Finset.univ := Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff _ _ _).mpr adj,Finset.subset_univ _⟩
  have free : p∉boundaryPairs d Finset.univ := by
    rw [boundaryPairs,full_rim_eq_outer C A.diagram.normalized A.diagram.radius_lt_half,outerEdges,Finset.image_image]
    intro hp
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hp
    apply he j
    apply Finset.image_injective C.owner_injective
    simpa [edge,p,Function.comp_def,boundary_next_eq_finRotate C] using hj
  have count:=full_edge_incidence A.diagram.normalized A.diagram.radius_lt_half p mem
  rw [ite_eq_right free] at count
  let fs:=(faceSets d Finset.univ).filter (fun f=>p⊆f)
  have exists_g : ∃ f∈fs,f≠E.val.val := by
    by_contra! no
    have hh : fs⊆{E.val.val} := fun f hf => Finset.mem_singleton.mpr (no f hf)
    have hc:=Finset.card_le_card hh
    change fs.card=2 at count
    simp only [Finset.card_singleton] at hc
    omega
  obtain ⟨g,hg,ne⟩:=exists_g
  obtain ⟨hg,pair⟩:=Finset.mem_filter.mp hg
  let G : VoronoiFace d:=⟨g,(Finset.mem_filter.mp hg).1⟩
  have gh : G≠E.val := fun eq=>ne (congrArg Subtype.val eq)
  have gu : C.owner u∈G.val := pair (by simp [p])
  have gv : C.owner v∈G.val := pair (by simp [p])
  obtain ⟨s,hs⟩:=supported A hQ E hE gh gu gv hne
  exact ⟨s,two (not_all A hQ s) (hs.symm ▸ gu) (hs.symm ▸ gv) hne⟩

private theorem outside_mem {E : OwnerFace d} (j : Fin C.count) :
    j∈outer (indices C E) ↔ ¬(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) j⊆E.val.val := by
  simp [outer,edge,indices,Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,boundary_next_eq_finRotate C,
    Finset.insert_subset_iff,Finset.singleton_subset_iff]

private theorem buy_ordinary (hQ : originalBlock A.root=interiorSites d) (E : OwnerFace d)
    (hE : Fintype.card (OwnerFace d)=1) (j : ↥(outer (indices C E))) :
    ∃ s : Steps A,ownerSet (A.middleFace s.1 s.2)=(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) j.val := by
  obtain ⟨f,ef⟩:=outer_edge_face C A.diagram.normalized A.diagram.radius_lt_half j.val
  obtain ⟨_,_,hf,hg,_,_,_,_⟩:=directed_edge_owners A.diagram.normalized f ef
  have ne : j.val≠C.next j.val := fun eq=>C.neighbor_labels_ne
    (by have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega) j.val (congrArg C.owner eq)
  have neq : f≠E.val := by
    intro eq
    exact ((outside_mem j.val).mp j.property) (by simpa only [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,Finset.insert_subset_iff,
      Finset.singleton_subset_iff,eq] using And.intro hf hg)
  obtain ⟨s,hs⟩:=supported A hQ E hE neq hf hg ne
  exact ⟨s,two (not_all A hQ s) (hs.symm ▸ hf) (hs.symm ▸ hg) ne⟩

def available (A : Frame d σ C) (s : Steps A) := (Finset.univ : Finset (Steps A)).erase s

private theorem read_slots (hQ : originalBlock A.root=interiorSites d) (E : OwnerFace d)
    (hE : Fintype.card (OwnerFace d)=1) (s : Steps A)
    (cut : ∀ j : Fin C.count,(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) j≠ownerSet (A.middleFace s.1 s.2)) :
    ∃ f : ↥(outer (indices C E)) ↪ ↥(available A s), ∀ j,
      ownerSet (A.middleFace (f j).val.1 (f j).val.2)=(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) j.val := by
  choose step hs using buy_ordinary A hQ E hE
  have away (j) : step j≠s := fun eq=>cut j.val (by rw [←hs j,eq])
  let f (j) : ↥(available A s) := ⟨step j,Finset.mem_erase.mpr ⟨away j,Finset.mem_univ _⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    have es : step i=step j:=congrArg Subtype.val eq
    apply Subtype.ext
    apply (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_injective C) (by have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega)
    rw [←hs i,←hs j,es]
  exact ⟨⟨f,inj⟩,hs⟩

private theorem cut_card (hQ : originalBlock A.root=interiorSites d) (hE : Fintype.card (OwnerFace d)=1)
    (s : Steps A) : (available A s).card=C.count-2 := by
  have steps : Fintype.card (Steps A)=C.count-1 := by
    have h:=A.advance_sum hQ
    simp only [Steps,Fintype.card_sigma,Fintype.card_fin]
    omega
  simp [available,Finset.card_erase_of_mem,steps,Nat.sub_sub]

/-- The actual three-owner face has two consecutive original outer sides.
The only nonboundary pair cuts from i to i+2. It is the base of a true SOO
slot; every other SOO slot owns a different original ordinary boundary edge. -/
theorem true_cut_any (hB : C.count=16 ∨ C.count=17 ∨ C.count=18) (hQ : originalBlock A.root=interiorSites d)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) :
    ∃ (i : Fin C.count) (s : Steps A),
      E.val.val={C.owner i,C.owner (C.next i),C.owner (C.next (C.next i))} ∧
      ownerSet (A.middleFace s.1 s.2)={C.owner i,C.owner (C.next (C.next i))} ∧
      ∃ f : ↥(outer (indices C E)) ≃ ↥(available A s), ∀ j,
        ownerSet (A.middleFace (f j).val.1 (f j).val.2)=(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) j.val := by
  let g:=indices C E
  have hg : g.card=3 := by rw [←Finset.card_image_of_injective g C.owner_injective,labels,E.val.card]
  obtain ⟨⟨u,hu,v,hv,uv,he⟩,ord⟩:=cycle hB g hg
  have cut_ne {s : Steps A} {u v : Fin C.count} (hs : ownerSet (A.middleFace s.1 s.2)={C.owner u,C.owner v})
      (h : ∀j : Fin C.count,edge j≠{u,v}) (j : Fin C.count) : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) j≠ownerSet (A.middleFace s.1 s.2) := by
    intro eq
    apply h j
    apply Finset.image_injective C.owner_injective
    simpa only [image_edge,Finset.image_insert,Finset.image_singleton,hs] using eq.trans hs
  obtain ⟨s,hs⟩:=chord A hQ E hE hu hv uv he
  obtain ⟨f,_⟩:=read_slots A hQ E hE s (cut_ne hs he)
  have hcard:=Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_coe,cut_card A hQ hE] at hcard
  obtain ⟨i,hi⟩:=ord hcard
  have hs' : seamTest C.count := by
    rcases hB with h|h|h
    · rw [h]; exact seam16
    · rw [h]; exact seam17
    · rw [h]; exact seam18
  obtain ⟨ne,edge_ne,sz⟩:=hs' i
  have hu : i∈g := by rw [hi]; simp [triple]
  have hv : finRotate _ (finRotate _ i)∈g := by rw [hi]; simp [triple]
  obtain ⟨s,hs⟩:=chord A hQ E hE hu hv ne edge_ne
  obtain ⟨f,hf⟩:=read_slots A hQ E hE s (cut_ne hs edge_ne)
  have card : Fintype.card ↥(outer g)=Fintype.card ↥(available A s) := by simp only [Fintype.card_coe,hi,sz,cut_card A hQ hE]
  let iso:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,card⟩)
  refine ⟨i,s,?_,by simpa only [boundary_next_eq_finRotate C] using hs,iso,hf⟩
  rw [←labels E,show indices C E=triple i from hi]
  simp [triple,boundary_next_eq_finRotate C]
theorem true_cut (hB : C.count=17 ∨ C.count=18) (hQ : originalBlock A.root=interiorSites d)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) :
    ∃ (i : Fin C.count) (s : Steps A),
      E.val.val={C.owner i,C.owner (C.next i),C.owner (C.next (C.next i))} ∧
      ownerSet (A.middleFace s.1 s.2)={C.owner i,C.owner (C.next (C.next i))} ∧
      ∃ f : ↥(outer (indices C E)) ≃ ↥(available A s), ∀ j,
        ownerSet (A.middleFace (f j).val.1 (f j).val.2)=(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) j.val := true_cut_any A (Or.inr hB) hQ E hE

theorem middle_directed (hQ : originalBlock A.root=interiorSites d) (s : Steps A) :
    (C.owner (A.ownerAt hQ s.1 s.2.castSucc),C.owner (A.ownerAt hQ s.1 s.2.succ)) ∈
      directedEdges (positiveTriangle (A.middleFace s.1 s.2)) := by
  let P:=A.star s.1
  let k : Fin (P.length-1):=⟨s.2.val+1,by have := s.2.isLt; unfold ActualCentral.Frame.advance at this; dsimp [P]; omega⟩
  let a:=A.slot s.1 s.2.castSucc
  let b:=A.slot s.1 s.2.succ
  have out:=P.face_direction k
  have hm : P.vertex b∈(positiveTriangle (P.face k)).vertices := by
    rw [positiveTriangle_vertices,P.face_vertices]; simp [b,ActualCentral.Frame.slot,k]
  have diff : P.vertex b≠P.vertex a := by
    intro eq
    have h:=congrArg Fin.val (P.vertex.injective eq)
    simp [b,a,ActualCentral.Frame.slot] at h
  have h:=Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid A.diagram.normalized _) out hm (P.vertex_ne b) diff
  rw [A.ownerAt_eq, A.ownerAt_eq]
  change (P.vertex a, P.vertex b) ∈ directedEdges (positiveTriangle (P.face k))
  exact h.1

/-- The skipped original boundary owner and the direction of the cut are
fixed by the positive orientations of the original OOO and SOO faces. -/
structure Reading (hQ : originalBlock A.root=interiorSites d) (E : OwnerFace d) where
  start : Fin C.count
  cut : Steps A
  ear : E.val.val={C.owner start,C.owner (C.next start),C.owner (C.next (C.next start))}
  first : A.ownerAt hQ cut.1 cut.2.castSucc=start
  last : A.ownerAt hQ cut.1 cut.2.succ=C.next (C.next start)
  ordinary : ∀ s : Steps A,s≠cut → A.ownerAt hQ s.1 s.2.succ=C.next (A.ownerAt hQ s.1 s.2.castSucc)

theorem original_reading_any (hB : C.count=16 ∨ C.count=17 ∨ C.count=18) (hQ : originalBlock A.root=interiorSites d)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) : Nonempty (Reading A hQ E) := by
  obtain ⟨i,s,ear,base,order,read⟩:=true_cut_any A hB hQ E hE
  let j:=C.next i
  let k:=C.next j
  let a:=A.ownerAt hQ s.1 s.2.castSucc
  let b:=A.ownerAt hQ s.1 s.2.succ
  have path:=middle_directed A hQ s
  obtain ⟨_,_,ha,hb,ab,_,_,_⟩:=directed_edge_owners A.diagram.normalized _ path
  have chosen (m : Fin C.count) (hm : C.owner m∈(A.middleFace s.1 s.2).val) : m=i ∨ m=k := by
    have h : C.owner m∈ownerSet (A.middleFace s.1 s.2):=Finset.mem_inter.mpr ⟨hm,C.owner_boundary _⟩
    rw [base] at h
    exact (Finset.mem_insert.mp h).imp (fun hm => C.owner_injective hm) (fun t=>C.owner_injective (Finset.mem_singleton.mp t))
  have ij : C.owner i≠C.owner j := C.neighbor_labels_ne (by omega) _
  have jk : C.owner j≠C.owner k := C.neighbor_labels_ne (by omega) _
  have ik : C.owner i≠C.owner k := by
    intro h
    have t : C.owner k=C.owner i := h.symm
    have hc:=E.val.card
    rw [ear] at hc
    change ({C.owner i,C.owner j,C.owner k}:Finset _).card=3 at hc
    simp [t, ij.symm] at hc
  have side:=(boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half i E.val
    (by rw [ear]; simp) (by rw [ear]; simp))
  have face:=(Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid A.diagram.normalized E.val) side
    (by rw [positiveTriangle_vertices,ear]; simp [k,j] : C.owner k∈(positiveTriangle E.val).vertices)
    ik.symm jk.symm).2
  have forward : a=i ∧ b=k := by
    rcases chosen a ha with ai|ak <;> rcases chosen b hb with bi|bk
    · exact (ab (congrArg C.owner (ai.trans bi.symm))).elim
    · exact ⟨ai,bk⟩
    · have p : (C.owner k,C.owner i)∈directedEdges (positiveTriangle (A.middleFace s.1 s.2)) := by
        change (C.owner a,C.owner b)∈_ at path
        simpa only [ak,bi] using path
      have he:=directed_edge_unique A.diagram.normalized _ _ _ p face
      exact (not_all A hQ s (he.symm ▸ E.property)).elim
    · exact (ab (congrArg C.owner (ak.trans bk.symm))).elim
  refine ⟨⟨i,s,ear,forward.1,forward.2,?_⟩⟩
  intro t ht
  let t' : ↥(available A s):=⟨t,Finset.mem_erase.mpr ⟨ht,Finset.mem_univ _⟩⟩
  obtain ⟨p,hp⟩:=order.surjective t'
  have eq:=congrArg Subtype.val hp
  have row:=read p
  change (order p).val=t at eq
  rw [eq] at row
  apply A.ownerAt_next_of_edge hQ t.1 t.2 p.val
  rw [←row]; exact Finset.inter_subset_left

theorem original_reading (hB : C.count=17 ∨ C.count=18) (hQ : originalBlock A.root=interiorSites d)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) : Nonempty (Reading A hQ E) := original_reading_any A (Or.inr hB) hQ E hE

namespace Reading
variable {A} {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Reading A hQ E)

def advances (i : Fin A.rim.size) : Nat := A.advance i+if i=T.cut.1 then 1 else 0

theorem step (s : Steps A) : A.ownerAt hQ s.1 s.2.succ=
    C.next^[if s=T.cut then 2 else 1] (A.ownerAt hQ s.1 s.2.castSucc) := by
  by_cases he : s=T.cut
  · subst s; simp [T.first,T.last,Function.iterate_succ_apply']
  · simpa only [ite_eq_right he,Function.iterate_one] using T.ordinary s he

def ownerPrefix (i : Fin A.rim.size) (l : Nat) : Nat := l+
  if i=T.cut.1 ∧ T.cut.2.val<l then 1 else 0

theorem step_eq (s t : Steps A) : s=t ↔ s.1=t.1 ∧ s.2.val=t.2.val := by
  rcases s with ⟨i,j⟩
  rcases t with ⟨u,v⟩
  constructor
  · intro eq
    cases eq
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩
    change i = u at h
    subst u
    exact congrArg (Sigma.mk i) (Fin.ext k)

theorem owner_at (i : Fin A.rim.size) (j : Fin (A.advance i+1)) :
    A.ownerAt hQ i j = C.next^[T.ownerPrefix i j.val] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) := by
  induction j using Fin.induction with
  | zero => simpa [ownerPrefix] using A.ownerAt_first hQ i
  | succ j ih =>
    have h:=T.step ⟨i,j⟩
    rw [h,ih,←Function.iterate_add_apply]
    congr 1
    simp only [ownerPrefix,Fin.val_succ,Fin.val_castSucc,step_eq]
    split_ifs <;> omega

theorem support_advance (i : Fin A.rim.size) :
    A.supportOwner i=C.next^[T.advances i] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) := by
  rw [←A.ownerAt_last hQ i,T.owner_at]
  congr 1
  by_cases h : i=T.cut.1
  · subst i; simp [ownerPrefix,advances,T.cut.2.isLt]
  · simp [ownerPrefix,advances,h]

theorem total (hE : Fintype.card (OwnerFace d)=1) : (∑ i,T.advances i)=C.count := by
  have h:=A.advance_sum hQ
  simpa [advances,Finset.sum_add_distrib,hE] using h
end Reading

end
end DiskCovering.N28.Lower.Classification.OuterEar
