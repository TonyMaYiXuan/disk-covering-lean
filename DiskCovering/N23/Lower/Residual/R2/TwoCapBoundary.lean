module

public import DiskCovering.N23.Lower.Residual.R2.TwoUnitCapStructure
public import DiskCovering.N23.Lower.Classification.B15PeeledBoundary
meta import DiskCovering.N23.Lower.Residual.R2.TwoUnitCapStructure

@[expose] public section

/-! Two actual consecutive short ears, retaining all fifteen original
owners. The thirteen-cycle skips exactly their two tips. Its faces are
original faces, and its direction is inherited from the original cover. -/
namespace DiskCovering.N23.Lower.Residual.R2
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.B15ShortEars
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

namespace TwoCapCycle

def vertex (j : Fin 2) (k : Fin 3) : Fin 15 :=
  ⟨2*j.val+k.val,by have hj:=j.isLt;have hk:=k.isLt;omega⟩

def gamma (i : Fin 13) : Fin 15 :=
  if i=0 then 0 else if i=1 then 2 else ⟨i.val+2,by have hi:=i.isLt;omega⟩

def base (j : Fin 2) : Fin 13 := ⟨j.val,by have h:=j.isLt;omega⟩

theorem gamma_injective : Function.Injective gamma := by native_decide

theorem gamma_range (j : Fin 15) :
    (j≠vertex 0 1 ∧ j≠vertex 1 1) ↔ ∃ i : Fin 13,gamma i=j := by
  fin_cases j <;> decide

theorem gamma_base (j : Fin 2) : gamma (base j)=vertex j 0 := by fin_cases j <;> decide

theorem gamma_base_next (j : Fin 2) : gamma (finRotate 13 (base j))=vertex j 2 := by
  fin_cases j <;> decide

theorem gamma_nonbase (i : Fin 13) (hi : ¬i.val<2) :
    gamma (finRotate 13 i)=finRotate 15 (gamma i) := by
  fin_cases i <;> norm_num [gamma,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at *

theorem vertex_next (j : Fin 2) (k : Fin 2) :
    vertex j k.succ=finRotate 15 (vertex j k.castSucc) := by
  fin_cases j <;> fin_cases k <;> decide

theorem vertex_injective (j : Fin 2) : Function.Injective (vertex j) := by
  have h : ∀ j : Fin 2,Function.Injective (vertex j) := by native_decide
  exact h j

theorem base_pair_cap (i : Fin 13) (j : Fin 2)
    (h : gamma i∈({vertex j 0,vertex j 1,vertex j 2} : Finset (Fin 15)) ∧
      gamma (finRotate 13 i)∈({vertex j 0,vertex j 1,vertex j 2} : Finset (Fin 15))) :
    i=base j := by
  have hh : ∀ i : Fin 13,∀ j : Fin 2,
      gamma i∈({vertex j 0,vertex j 1,vertex j 2} : Finset (Fin 15)) →
      gamma (finRotate 13 i)∈({vertex j 0,vertex j 1,vertex j 2} : Finset (Fin 15)) →
      i=base j := by native_decide
  exact hh i j h.1 h.2

theorem endpoint_nonadjacent (j : Fin 2) :
    vertex j 0≠finRotate 15 (vertex j 2) ∧ vertex j 2≠finRotate 15 (vertex j 0) := by
  fin_cases j <;> decide

theorem intersection_starts : ∀ b : Fin 16,b.val=15 → ∀ a c : Fin b.val,
    (window a∩window c).card=1 → c=advance a 2 ∨ a=advance c 2 := by native_decide

end TwoCapCycle

structure TwoCapBoundary (D : StrictVoronoiCover) where
  boundary : D.B=15
  cap_count : D.capCount=2
  start : Fin 15
  cap : Fin 2 → D.Face
  vertices : ∀ j : Fin 2,(cap j).val=
    {D.boundary.owner (Fin.cast boundary.symm
        (Classification.PeeledFifteen.advance start (TwoCapCycle.vertex j 0))),
      D.boundary.owner (Fin.cast boundary.symm
        (Classification.PeeledFifteen.advance start (TwoCapCycle.vertex j 1))),
      D.boundary.owner (Fin.cast boundary.symm
        (Classification.PeeledFifteen.advance start (TwoCapCycle.vertex j 2)))}
  starts : ∀ j : Fin 2,Fin.cast boundary.symm
    (Classification.PeeledFifteen.advance start (TwoCapCycle.vertex j 0))∈D.shortEarStarts
  deriving DecidableEq

namespace TwoCapBoundary
variable {D : StrictVoronoiCover} (P : TwoCapBoundary D)

def index (j : Fin 15) : Fin D.B := Fin.cast P.boundary.symm (Classification.PeeledFifteen.advance P.start j)
def original (j : Fin 15) : Fin D.m := D.boundary.owner (P.index j)
def owner (j : Fin 13) : Fin D.m := P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma j)

theorem index_injective : Function.Injective P.index := by
  intro i j h
  apply Classification.PeeledFifteen.advance_injective P.start
  exact Fin.ext (congrArg (fun o : Fin D.B => o.val) h)

theorem original_injective : Function.Injective P.original := D.owner_injective.comp P.index_injective

theorem owner_injective : Function.Injective P.owner :=
  P.original_injective.comp DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_injective

theorem index_next (j : Fin 15) : P.index (finRotate 15 j)=finRotate D.B (P.index j) := by
  unfold index
  rw [Classification.PeeledFifteen.advance_next]
  apply Fin.ext
  simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,P.boundary]

theorem cap_vertices (j : Fin 2) : (P.cap j).val=
    {P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0),P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1),
      P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2)} := P.vertices j

theorem cap_outer (j : Fin 2) : P.cap j∈D.outerFaces := by
  apply (D.mem_outerFaces (P.cap j)).mpr
  rw [P.cap_vertices]
  intro a ha
  rcases (show a=P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0) ∨
      a=P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1) ∨ a=P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2) by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using ha) with rfl | rfl | rfl
  all_goals exact D.boundary.owner_boundary _

theorem cap_injective : Function.Injective P.cap := by
  intro i j he
  by_contra hn
  have hm : P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex i 1)∈(P.cap j).val := by
    rw [←he,P.cap_vertices];simp
  rw [P.cap_vertices] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton,P.original_injective.eq_iff] at hm
  fin_cases i <;> fin_cases j <;> norm_num [DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex] at *

theorem outer_face_complete (f : D.Face) (hf : f∈D.outerFaces) : ∃ j : Fin 2,f=P.cap j := by
  have hi : Finset.univ.image P.cap=D.outerFaces := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hg
      exact P.cap_outer j
    · rw [Finset.card_image_of_injective _ P.cap_injective,Finset.card_univ,Fintype.card_fin]
      change D.capCount≤2
      rw [P.cap_count]
  rw [←hi] at hf
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hf
  exact ⟨j,hj.symm⟩

theorem cap_base_direction (j : Fin 2) :
    (P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2),P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0))∈
      directedEdges (positiveTriangle (P.cap j)) := by
  have h₀ : P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)∈(P.cap j).val := by rw [P.cap_vertices];simp
  have h₁ : P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1)∈(P.cap j).val := by rw [P.cap_vertices];simp
  have h₂ : P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2)∈(positiveTriangle (P.cap j)).vertices := by
    rw [positiveTriangle_vertices,P.cap_vertices];simp
  have hnext : P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1)=D.boundary.next (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)) := by
    rw [D.boundary.next_eq_finRotate,←P.index_next]
    exact congrArg P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex_next j 0)
  have hd : (P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0),P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1))∈
      directedEdges (positiveTriangle (P.cap j)) := by
    have h:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover
      D.rho_half (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)) (P.cap j) h₀ (by rw [←hnext];exact h₁)
    simpa only [←hnext,original] using h
  exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
    (positiveTriangle_valid D.normalizedCover (P.cap j)) hd h₂
    (P.original_injective.ne ((DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex_injective j).ne (by decide : (2 : Fin 3) ≠ 0)))
    (P.original_injective.ne ((DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex_injective j).ne (by decide : (2 : Fin 3) ≠ 1)))).2

theorem base_second_exists (j : Fin 2) : ∃ f : D.Face,f≠P.cap j ∧
    P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)∈f.val ∧ P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2)∈f.val := by
  have h₀ : P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)∈(P.cap j).val := by rw [P.cap_vertices];simp
  have h₂ : P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2)∈(P.cap j).val := by rw [P.cap_vertices];simp
  have hn : DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0≠DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2 :=
    (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex_injective j).ne (by decide)
  rcases face_pair_boundary_or_second D.normalizedCover (P.cap j) h₀ h₂
    (P.original_injective.ne hn) with hunit | hsecond
  · obtain ⟨p,hp,hp₀,hp₂⟩:=hunit
    rcases D.boundary.shared_unit_indices_adjacent D.normalizedCover D.rho_half _ _
      (P.index_injective.ne hn) hp hp₀ hp₂ with he | he
    · rw [D.boundary.next_eq_finRotate,←P.index_next] at he
      exact ((DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.endpoint_nonadjacent j).2 (P.index_injective he).symm).elim
    · rw [D.boundary.next_eq_finRotate,←P.index_next] at he
      exact ((DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.endpoint_nonadjacent j).1 (P.index_injective he).symm).elim
  · exact hsecond

def baseFace (j : Fin 2) : D.Face := Classical.choose (P.base_second_exists j)

theorem baseFace_spec (j : Fin 2) : P.baseFace j≠P.cap j ∧
    P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)∈(P.baseFace j).val ∧
    P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2)∈(P.baseFace j).val :=
  Classical.choose_spec (P.base_second_exists j)

theorem baseFace_direction (j : Fin 2) :
    (P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0),P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2))∈
      directedEdges (positiveTriangle (P.baseFace j)) := by
  rcases (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover (P.baseFace j))
    _ _).mpr ⟨P.original_injective.ne ((DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex_injective j).ne (by decide : (0 : Fin 3) ≠ 2)),
      by rw [positiveTriangle_vertices];exact (P.baseFace_spec j).2.1,
      by rw [positiveTriangle_vertices];exact (P.baseFace_spec j).2.2⟩ with h | h
  · exact h
  · exact ((P.baseFace_spec j).1 (directed_edge_unique D.normalizedCover _ _ _ h
      (P.cap_base_direction j))).elim

def face (i : Fin 13) : D.Face :=
  if hi : i.val<2 then P.baseFace ⟨i.val,hi⟩ else D.boundaryFace (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma i))

theorem face_base (j : Fin 2) : P.face (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.base j)=P.baseFace j := by
  unfold face
  rw [dite_eq_left (show (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.base j).val < 2 from j.isLt)]
  rfl

theorem face_contains (i : Fin 13) : P.owner i∈(P.face i).val ∧
    P.owner (finRotate 13 i)∈(P.face i).val := by
  by_cases hi : i.val<2
  · let j : Fin 2:=⟨i.val,hi⟩
    have he : i=DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.base j := rfl
    rw [he,P.face_base]
    simpa only [owner,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_base,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_base_next] using (P.baseFace_spec j).2
  · have hn : P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma (finRotate 13 i))=
        D.boundary.next (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma i)) := by
      rw [DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_nonbase i hi,P.index_next,D.boundary.next_eq_finRotate]
    simpa only [face,dite_eq_right hi,owner,original,hn] using
      D.boundaryFace_contains (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma i))

theorem face_ne_cap (i : Fin 13) (j : Fin 2) : P.face i≠P.cap j := by
  intro he
  have hm:=P.face_contains i
  rw [he,P.cap_vertices] at hm
  have hh : DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma i∈({DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1,
      DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2} : Finset (Fin 15)) ∧
      DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma (finRotate 13 i)∈({DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1,
        DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2} : Finset (Fin 15)) := by
    simpa only [owner,Finset.mem_insert,Finset.mem_singleton,P.original_injective.eq_iff] using hm
  rw [DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.base_pair_cap i j hh,P.face_base] at he
  exact (P.baseFace_spec j).1 he

theorem face_not_outer (i : Fin 13) : P.face i∉D.outerFaces := by
  intro hf
  obtain ⟨j,hj⟩:=P.outer_face_complete (P.face i) hf
  exact P.face_ne_cap i j hj

theorem face_direction (i : Fin 13) :
    (P.owner i,P.owner (finRotate 13 i))∈directedEdges (positiveTriangle (P.face i)) := by
  by_cases hi : i.val<2
  · let j : Fin 2:=⟨i.val,hi⟩
    have he : i=DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.base j := rfl
    rw [he,P.face_base]
    simpa only [owner,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_base,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_base_next] using P.baseFace_direction j
  · have hn : P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma (finRotate 13 i))=
        D.boundary.next (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma i)) := by
      rw [DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_nonbase i hi,P.index_next,D.boundary.next_eq_finRotate]
    simpa only [face,dite_eq_right hi,owner,original,hn] using
      D.boundaryFace_direction (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma i))

def third (i : Fin 13) : Fin D.m :=
  Classical.choose (face_exists_third_label (P.face i) (P.owner i) (P.owner (finRotate 13 i)))

theorem third_spec (i : Fin 13) : P.third i∈(P.face i).val ∧
    P.third i≠P.owner i ∧ P.third i≠P.owner (finRotate 13 i) :=
  Classical.choose_spec (face_exists_third_label (P.face i) (P.owner i) (P.owner (finRotate 13 i)))

theorem face_vertices (i : Fin 13) :
    (P.face i).val={P.owner i,P.owner (finRotate 13 i),P.third i} := by
  have hn : i≠finRotate 13 i := by fin_cases i <;> decide
  exact (P.face i).eq_three_members (P.owner_injective.ne hn)
    (P.third_spec i).2.1.symm (P.third_spec i).2.2.symm
    (P.face_contains i).1 (P.face_contains i).2 (P.third_spec i).1

theorem third_inner (i : Fin 13) : P.third i∈D.interiorSites := by
  apply mem_interiorSites.mpr
  intro ht
  apply P.face_not_outer i
  apply (D.mem_outerFaces (P.face i)).mpr
  rw [P.face_vertices]
  intro a ha
  rcases (show a=P.owner i ∨ a=P.owner (finRotate 13 i) ∨ a=P.third i by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using ha) with rfl | rfl | rfl
  · exact D.boundary.owner_boundary _
  · exact D.boundary.owner_boundary _
  · exact ht

end TwoCapBoundary

theorem two_cap_boundary_exists (D : StrictVoronoiCover) (hB : D.B=15)
    (hc : D.capCount=2) : Nonempty (TwoCapBoundary D) := by
  obtain ⟨a,b,ha,hb,hab,_⟩:=two_cap_adjacent_unit_bases D hB hc
  have hm:=cap_intersection_one D hB ha hb hab
  have hf:=TwoCapCycle.intersection_starts
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a b hm
  obtain ⟨a,ha,hb⟩ : ∃ a : Fin D.B,a∈D.shortEarStarts ∧ advance a 2∈D.shortEarStarts := by
    rcases hf with h | h
    · exact ⟨a,ha,h ▸ hb⟩
    · exact ⟨b,hb,h ▸ ha⟩
  obtain ⟨f,hf⟩:=D.short_ear_vertices ha
  obtain ⟨g,hg⟩:=D.short_ear_vertices hb
  let s : Fin 15:=Fin.cast hB a
  let idx (j : Fin 15) : Fin D.B:=Fin.cast hB.symm (Classification.PeeledFifteen.advance s j)
  have hz : idx 0=a := by
    apply Fin.ext
    change (a.val+0)%15=a.val
    simpa only [add_zero] using Nat.mod_eq_of_lt (by simpa only [hB] using a.isLt)
  have hn (j : Fin 15) : idx (finRotate 15 j)=finRotate D.B (idx j) := by
    dsimp only [idx]
    rw [Classification.PeeledFifteen.advance_next]
    apply Fin.ext
    simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hB]
  have ha2 : idx 2=advance a 2 := by
    have h₁:=hn 0
    have h₂:=hn 1
    change idx 1=finRotate D.B (idx 0) at h₁
    change idx 2=finRotate D.B (idx 1) at h₂
    rw [h₂,h₁,hz]
    rfl
  refine ⟨{boundary:=hB,cap_count:=hc,start:=s,cap:=fun j=>if j=0 then f else g,vertices:=?_,starts:=?_}⟩
  · intro j
    fin_cases j
    · change f.val={D.boundary.owner (idx 0),D.boundary.owner (idx 1),D.boundary.owner (idx 2)}
      rw [ha2]
      have h₁ : idx 1=advance a 1 := by
        have h := hn 0
        change idx 1 = finRotate D.B (idx 0) at h
        rw [hz] at h
        exact h
      rw [hz,h₁]
      exact hf
    · change g.val={D.boundary.owner (idx 2),D.boundary.owner (idx 3),D.boundary.owner (idx 4)}
      have h₃ : idx 3=advance (advance a 2) 1 := by
        have h := hn 2
        change idx 3 = finRotate D.B (idx 2) at h
        rw [ha2] at h
        exact h
      have h₄ : idx 4=advance (advance a 2) 2 := by
        have h:=hn 3
        change idx 4=finRotate D.B (idx 3) at h
        rw [h,h₃]
        rfl
      rw [ha2,h₃,h₄]
      exact hg
  
  · intro j
    fin_cases j
    · change idx 0∈D.shortEarStarts
      simpa only [hz] using ha
    · change idx 2∈D.shortEarStarts
      simpa only [ha2] using hb

end
end DiskCovering.N23.Lower.Residual.R2
