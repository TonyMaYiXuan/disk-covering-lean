module

public import DiskCovering.N23.Lower.Classification.B15Caps
meta import DiskCovering.N23.Lower.Classification.B15Caps

@[expose] public section

/-! The fourteen vertices obtained by peeling one actual B15 outer ear.
All fifteen original circle anchors are retained elsewhere. This module
only describes the original noncap faces and the original owners in the
order 0,2,3,...,14 relative to the actual ear; it does not remove a disk
from the cover or create a new geometric triangulation. -/
namespace DiskCovering.N23.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

namespace PeeledFifteen

def advance (s j : Fin 15) : Fin 15 :=
  ⟨(s.val+j.val)%15,Nat.mod_lt _ (by decide)⟩

theorem advance_injective (s : Fin 15) : Function.Injective (advance s) := by
  have h : ∀ s : Fin 15,Function.Injective (advance s) := by native_decide
  exact h s

theorem advance_surjective (s : Fin 15) : Function.Surjective (advance s) := by
  have h : ∀ s : Fin 15,Function.Surjective (advance s) := by native_decide
  exact h s

theorem advance_next (s j : Fin 15) :
    advance s (finRotate 15 j)=finRotate 15 (advance s j) := by
  have h : ∀ s j : Fin 15,advance s (finRotate 15 j)=finRotate 15 (advance s j) := by
    native_decide
  exact h s j

def gamma (j : Fin 14) : Fin 15 :=
  if j=0 then 0 else ⟨j.val+1,by have hj:=j.isLt;omega⟩

theorem gamma_injective : Function.Injective gamma := by native_decide
theorem gamma_ne_tip (j : Fin 14) : gamma j≠1 := by fin_cases j <;> decide
theorem gamma_range (j : Fin 15) : j≠1 ↔ ∃ k : Fin 14,gamma k=j := by
  fin_cases j <;> decide

theorem gamma_next (j : Fin 14) : gamma (finRotate 14 j)=
    if j=0 then finRotate 15 (finRotate 15 (gamma j)) else finRotate 15 (gamma j) := by
  fin_cases j <;> decide

theorem nonbase_not_both_cap (j : Fin 14) (hj : j≠0) :
    ¬ (gamma j∈({0,1,2} : Finset (Fin 15)) ∧
      gamma (finRotate 14 j)∈({0,1,2} : Finset (Fin 15))) := by
  fin_cases j <;> first | exact (hj rfl).elim | decide

end PeeledFifteen

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

structure B15Ear where
  boundary : D.B=15
  cap_count : D.capCount=1
  start : Fin 15
  cap : D.Face
  vertices : cap.val={D.boundary.owner (Fin.cast boundary.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance start 0)),
    D.boundary.owner (Fin.cast boundary.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance start 1)),
    D.boundary.owner (Fin.cast boundary.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance start 2))}

namespace B15Ear
variable {D} (P : D.B15Ear)

def index (j : Fin 15) : Fin D.B := Fin.cast P.boundary.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance P.start j)
def original (j : Fin 15) : Fin D.m := D.boundary.owner (P.index j)
def owner (j : Fin 14) : Fin D.m := P.original (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma j)

theorem index_injective : Function.Injective P.index := by
  intro i j h
  apply DiskCovering.N23.Lower.Classification.PeeledFifteen.advance_injective P.start
  apply Fin.ext
  exact congrArg (fun x : Fin D.B => x.val) h

theorem original_injective : Function.Injective P.original :=
  D.owner_injective.comp P.index_injective

theorem owner_injective : Function.Injective P.owner :=
  P.original_injective.comp DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma_injective

theorem index_next (j : Fin 15) : P.index (finRotate 15 j)=finRotate D.B (P.index j) := by
  unfold index
  rw [DiskCovering.N23.Lower.Classification.PeeledFifteen.advance_next]
  apply Fin.ext
  simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,P.boundary]

theorem cap_vertices : P.cap.val={P.original 0,P.original 1,P.original 2} := P.vertices

theorem cap_outer : P.cap∈D.outerFaces := by
  apply (D.mem_outerFaces P.cap).mpr
  rw [P.cap_vertices]
  intro a ha
  rcases (show a=P.original 0 ∨ a=P.original 1 ∨ a=P.original 2 by simpa using ha)
    with rfl | rfl | rfl
  all_goals exact D.boundary.owner_boundary _

theorem outer_face_unique (f : D.Face) (hf : f∈D.outerFaces) : f=P.cap := by
  have hc : D.outerFaces.card≤1 := by
    change D.capCount≤1
    rw [P.cap_count]
  exact Finset.card_le_one.mp hc f hf P.cap P.cap_outer

theorem cap_at_start : P.cap.val={D.boundary.owner (P.index 0),
    D.boundary.owner (finRotate D.B (P.index 0)),
    D.boundary.owner (finRotate D.B (finRotate D.B (P.index 0)))} := by
  have h₀ := P.index_next 0
  have h₁ := P.index_next 1
  change P.index 1=finRotate D.B (P.index 0) at h₀
  change P.index 2=finRotate D.B (P.index 1) at h₁
  simpa only [original,h₁,h₀] using P.cap_vertices

theorem cap_base_direction : (P.original 2,P.original 0)∈
    directedEdges (positiveTriangle P.cap) := by
  have h₀ : P.original 0∈P.cap.val := by rw [P.cap_vertices];simp
  have h₁ : P.original 1∈P.cap.val := by rw [P.cap_vertices];simp
  have h₂ : P.original 2∈(positiveTriangle P.cap).vertices := by
    rw [positiveTriangle_vertices,P.cap_vertices];simp
  have hnext : P.index 1=D.boundary.next (P.index 0) := by
    rw [D.boundary.next_eq_finRotate]
    exact P.index_next 0
  have hd : (P.original 0,P.original 1)∈directedEdges (positiveTriangle P.cap) := by
    have h := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover
      D.rho_half (P.index 0) P.cap h₀ (by rw [← hnext];exact h₁)
    simpa only [← hnext,original] using h
  exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
    (positiveTriangle_valid D.normalizedCover P.cap) hd h₂
    (P.original_injective.ne (by decide)) (P.original_injective.ne (by decide))).2

theorem tip_no_inner_neighbor {a : Fin D.m} (ha : a∈D.interiorSites) :
    ¬ VoronoiAdjacent D.center (P.original 1) a := by
  have h₀ := P.index_next 0
  change P.index 1=finRotate D.B (P.index 0) at h₀
  change ¬ VoronoiAdjacent D.center (D.boundary.owner (P.index 1)) a
  rw [h₀]
  exact D.outer_ear_tip_no_inner_neighbor (P.index 0) P.cap P.cap_at_start ha

theorem base_second_exists :
    ∃ f : D.Face,f≠P.cap ∧ P.original 0∈f.val ∧ P.original 2∈f.val := by
  have h₀ : P.original 0∈P.cap.val := by rw [P.cap_vertices];simp
  have h₂ : P.original 2∈P.cap.val := by rw [P.cap_vertices];simp
  have hne : P.original 0≠P.original 2 := P.original_injective.ne (by decide)
  rcases DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second D.normalizedCover P.cap h₀ h₂ hne with hunit | hsecond
  · obtain ⟨p,hp,hp₀,hp₂⟩ := hunit
    have hidx : P.index 0≠P.index 2 := P.index_injective.ne (by decide)
    rcases D.boundary.shared_unit_indices_adjacent D.normalizedCover D.rho_half
      (P.index 0) (P.index 2) hidx hp hp₀ hp₂ with he | he
    · rw [D.boundary.next_eq_finRotate,← P.index_next] at he
      have hbad := P.index_injective he
      exact absurd hbad (by decide)
    · rw [D.boundary.next_eq_finRotate,← P.index_next] at he
      have hbad := P.index_injective he
      exact absurd hbad (by decide)
  · exact hsecond

def baseFace : D.Face := Classical.choose P.base_second_exists

theorem baseFace_spec :
    P.baseFace≠P.cap ∧ P.original 0∈P.baseFace.val ∧ P.original 2∈P.baseFace.val :=
  Classical.choose_spec P.base_second_exists

theorem noncap_base_direction (f : D.Face) (hf : f≠P.cap)
    (ha : P.original 0∈f.val) (hb : P.original 2∈f.val) :
    (P.original 0,P.original 2)∈directedEdges (positiveTriangle f) := by
  have hdir := (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover f)
    (P.original 0) (P.original 2)).mpr
    ⟨P.original_injective.ne (by decide),
      by rw [positiveTriangle_vertices];exact ha,
      by rw [positiveTriangle_vertices];exact hb⟩
  rcases hdir with hd | hd
  · exact hd
  · exact (hf (directed_edge_unique D.normalizedCover f P.cap _ hd P.cap_base_direction)).elim

theorem baseFace_direction : (P.original 0,P.original 2)∈
    directedEdges (positiveTriangle P.baseFace) :=
  P.noncap_base_direction P.baseFace P.baseFace_spec.1 P.baseFace_spec.2.1 P.baseFace_spec.2.2

theorem baseFace_unique (f : D.Face) (hf : f≠P.cap)
    (ha : P.original 0∈f.val) (hb : P.original 2∈f.val) : f=P.baseFace :=
  directed_edge_unique D.normalizedCover f P.baseFace _
    (P.noncap_base_direction f hf ha hb) P.baseFace_direction

def face (i : Fin 14) : D.Face :=
  if i=0 then P.baseFace else D.boundaryFace (P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma i))

theorem face_contains (i : Fin 14) :
    P.owner i∈(P.face i).val ∧ P.owner (finRotate 14 i)∈(P.face i).val := by
  by_cases hi : i=0
  · subst i
    have hg₀ : DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (0 : Fin 14) = 0 := by decide
    have hg₁ : DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 0) = 2 := by decide
    change P.original (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma 0) ∈ (if (0 : Fin 14) = 0 then P.baseFace else D.boundaryFace (P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma 0))).val ∧
      P.original (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 0)) ∈ (if (0 : Fin 14) = 0 then P.baseFace else D.boundaryFace (P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma 0))).val
    rw [ite_eq_left rfl, hg₀, hg₁]
    exact P.baseFace_spec.2
  · have hnext : P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 i))=
        D.boundary.next (P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma i)) := by
      rw [DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma_next,ite_eq_right hi,P.index_next,D.boundary.next_eq_finRotate]
    have h := D.boundaryFace_contains (P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma i))
    simpa only [face,ite_eq_right hi,owner,original,hnext] using h

theorem face_ne_cap (i : Fin 14) : P.face i≠P.cap := by
  by_cases hi : i=0
  · subst i
    exact P.baseFace_spec.1
  · intro he
    have h := P.face_contains i
    rw [he,P.cap_vertices] at h
    have hh : DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma i∈({0,1,2} : Finset (Fin 15)) ∧
        DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 i)∈({0,1,2} : Finset (Fin 15)) := by
      simpa only [owner,Finset.mem_insert,Finset.mem_singleton,P.original_injective.eq_iff] using h
    exact DiskCovering.N23.Lower.Classification.PeeledFifteen.nonbase_not_both_cap i hi hh

theorem face_direction (i : Fin 14) :
    (P.owner i,P.owner (finRotate 14 i))∈directedEdges (positiveTriangle (P.face i)) := by
  by_cases hi : i=0
  · subst i
    have hg₀ : DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (0 : Fin 14) = 0 := by decide
    have hg₁ : DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 0) = 2 := by decide
    change (P.original (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma 0), P.original (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 0))) ∈
      directedEdges (positiveTriangle (if (0 : Fin 14) = 0 then P.baseFace else _))
    rw [ite_eq_left rfl, hg₀, hg₁]
    exact P.baseFace_direction
  · have hnext : P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 i))=
        D.boundary.next (P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma i)) := by
      rw [DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma_next,ite_eq_right hi,P.index_next,D.boundary.next_eq_finRotate]
    simpa only [face,ite_eq_right hi,owner,original,hnext] using
      D.boundaryFace_direction (P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma i))

theorem face_unique (i : Fin 14) (f : D.Face) (hf : f≠P.cap)
    (ha : P.owner i∈f.val) (hb : P.owner (finRotate 14 i)∈f.val) : f=P.face i := by
  by_cases hi : i=0
  · subst i
    exact P.baseFace_unique f hf ha hb
  · have hnext : P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma (finRotate 14 i))=
        D.boundary.next (P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma i)) := by
      rw [DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma_next,ite_eq_right hi,P.index_next,D.boundary.next_eq_finRotate]
    rw [face,ite_eq_right hi]
    apply D.boundaryFace_unique _ f ha
    simpa only [owner,original,hnext] using hb

theorem face_not_outer (i : Fin 14) : P.face i∉D.outerFaces := by
  intro hf
  exact P.face_ne_cap i (P.outer_face_unique (P.face i) hf)

def third (i : Fin 14) : Fin D.m :=
  Classical.choose (face_exists_third_label (P.face i) (P.owner i)
    (P.owner (finRotate 14 i)))

theorem third_spec (i : Fin 14) : P.third i∈(P.face i).val ∧
    P.third i≠P.owner i ∧ P.third i≠P.owner (finRotate 14 i) :=
  Classical.choose_spec (face_exists_third_label (P.face i) (P.owner i)
    (P.owner (finRotate 14 i)))

theorem face_vertices (i : Fin 14) :
    (P.face i).val={P.owner i,P.owner (finRotate 14 i),P.third i} := by
  have hn : i≠finRotate 14 i := by fin_cases i <;> decide
  exact (P.face i).eq_three_members (P.owner_injective.ne hn)
    (P.third_spec i).2.1.symm (P.third_spec i).2.2.symm
    (P.face_contains i).1 (P.face_contains i).2 (P.third_spec i).1

theorem third_inner (i : Fin 14) : P.third i∈D.interiorSites := by
  apply DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr
  intro ht
  apply P.face_not_outer i
  apply (D.mem_outerFaces (P.face i)).mpr
  rw [P.face_vertices]
  intro a ha
  rcases (show a=P.owner i ∨ a=P.owner (finRotate 14 i) ∨ a=P.third i by simpa using ha)
    with rfl | rfl | rfl
  · exact D.boundary.owner_boundary _
  · exact D.boundary.owner_boundary _
  · exact ht

end B15Ear

theorem b15_ear_exists (hB : D.B=15) (hc : D.capCount=1) : Nonempty D.B15Ear := by
  have hshort := (D.b15_one_cap_consecutive hB hc).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [hshort];omega : 0<D.shortEarStarts.card)
  obtain ⟨f,hf⟩ := D.short_ear_vertices hi
  have hi' : f.val={D.boundary.owner i,D.boundary.owner (finRotate D.B i),
      D.boundary.owner (finRotate D.B (finRotate D.B i))} := by
    simpa only [DiskCovering.N23.Lower.Classification.B15ShortEars.advance,Function.iterate_succ_apply',Function.iterate_zero_apply] using hf
  let s : Fin 15 := Fin.cast hB i
  have h₀ : Fin.cast hB.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance s 0)=i := by
    apply Fin.ext
    simp only [DiskCovering.N23.Lower.Classification.PeeledFifteen.advance,Fin.val_cast,Fin.val_zero,add_zero]
    exact Nat.mod_eq_of_lt s.isLt
  have hnext (j : Fin 15) :
      Fin.cast hB.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance s (finRotate 15 j))=
        finRotate D.B (Fin.cast hB.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance s j)) := by
    rw [DiskCovering.N23.Lower.Classification.PeeledFifteen.advance_next]
    apply Fin.ext
    simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hB]
  have hr₀ : finRotate 15 (0 : Fin 15) = 1 := by decide
  have hr₁ : finRotate 15 (1 : Fin 15) = 2 := by decide
  have h₁ : Fin.cast hB.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance s 1)=finRotate D.B i := by
    simpa only [hr₀,h₀] using hnext 0
  have h₂ : Fin.cast hB.symm (DiskCovering.N23.Lower.Classification.PeeledFifteen.advance s 2)=
      finRotate D.B (finRotate D.B i) := by
    simpa only [hr₁,h₁] using hnext 1
  exact ⟨{boundary:=hB,cap_count:=hc,start:=s,cap:=f,vertices:=by rw [h₀,h₁,h₂];exact hi'}⟩

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
