module

public import DiskCovering.N25.Lower.B15.K9.Exterior.FaceProgram

@[expose] public section

/-! An external owner cannot simultaneously see both ends of a true
internal shell chord. The two inner face slots of that chord are full. -/
namespace DiskCovering.N25.B15.NineExterior.CommonSupport

open Classification CentralPatchBoundary CentralPatchIncidence UnitDiskVoronoi TwoLayerBoundaryCount
open SupportOrder
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem rim_of_shared {a b : NineCore.Vertex} {o : Fin C.m} (outside : o∈unitBoundaryCells C.center)
    (edge : NineCore.Actual.graph C D P a b)
    (left : VoronoiAdjacent C.center o (NineCore.Actual.label C D P a))
    (right : VoronoiAdjacent C.center o (NineCore.Actual.label C D P b)) : NineCore.rimEdge a b := by
  classical
  by_contra internal
  let x := NineCore.Actual.label C D P a
  let y := NineCore.Actual.label C D P b
  let inside := pairFaces C.center C.centralBlock x y
  let all := pairFaces C.center Finset.univ x y
  have two : inside.card=2 := by
    let g := NineCore.Actual.coreParameters C P
    have hp := InducedTriangleIncidence.common_neighbors_card C.normalizedCover C.private_points
      C.centralBlock (NineCore.Actual.label C D P) (NineCore.Actual.label_image C D P) edge
    have count := GeneralCentralCoreActual.graph_face_incidence C D g a b edge
    change (Finset.univ.filter (fun v : NineCore.Vertex =>
      NineCore.Actual.graph C D P a v ∧ NineCore.Actual.graph C D P b v)).card =
      if NineCore.rimEdge a b then 1 else 2 at count
    rw [ite_eq_right internal] at count
    exact hp.symm.trans count
  let f : VoronoiFace C.center := ⟨{x,y,o},VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    C.normalizedCover C.private_points edge right.symm left⟩
  have member : f∈all := mem_pairFaces.mpr ⟨Finset.subset_univ _,by simp [f],by simp [f]⟩
  have absent : f∉inside := by
    intro hf
    exact owner_not_block C outside ((mem_pairFaces.mp hf).1 (by simp [f] : o∈f.val))
  have cover : insert f inside⊆all := by
    intro v hv
    rcases Finset.mem_insert.mp hv with e|e
    · simpa only [e] using member
    · have data := mem_pairFaces.mp e
      exact mem_pairFaces.mpr ⟨Finset.subset_univ _,data.2⟩
  have hc := Finset.card_le_card cover
  rw [Finset.card_insert_of_notMem absent,two] at hc
  dsimp only [all,x,y,NineCore.Actual.label] at hc
  have max := pair_card_le_two C.normalizedCover (Finset.univ : Finset (Fin C.m)) edge.1
  omega

def seesEnd (w : Word) (o : Fin 15) (i : Fin 9) : Bool :=
  (fanEnd w i==o) || (fanEnd w (prevShell i)==o)

def compatible (w : Word) (M : Finset NineCore.Edge) (N : Finset Nat) : Bool :=
  (List.finRange 15).all fun o => (List.finRange 9).all fun i => (List.finRange 9).all fun j =>
    decide ((seesEnd w o i=true ∧ seesEnd w o j=true ∧
      NineCore.Adj M N (NineCore.shellVertex i) (NineCore.shellVertex j)) →
      NineCore.rimEdge (NineCore.shellVertex i) (NineCore.shellVertex j))

private theorem spoke (rev : Bool) (o : Fin 15) (j : Fin 9)
    (h : seesEnd (PhysicalWord.word (PhysicalWord.supporter C D P hB) rev) o j=true) :
    let m := PhysicalWord.order (PhysicalWord.supporter C D P hB) rev
    VoronoiAdjacent C.center (C.boundary.owner (PhysicalWord.owner C hB m o))
      (NineCore.Actual.label C D P (NineCore.shellVertex j)) := by
  let s := PhysicalWord.supporter C D P hB
  let m := PhysicalWord.order s rev
  have endpoint (i : Fin 9) (hi : fanEnd (PhysicalWord.word s rev) i=o) :
      PhysicalWord.owner C hB m o=C.centralSupporter D (PhysicalWord.edge C D P i) := by
    apply Fin.ext
    change m.index o.val=(s i).val
    rw [←hi]
    exact PhysicalWord.original_end s rev i
  have previous (i : Fin 9) : nextShell (prevShell i)=i := by
    apply Fin.ext
    have hv := i.isLt
    change ((i.val+8)%9+1)%9=i.val
    omega
  simp only [seesEnd,Bool.or_eq_true_iff,beq_iff_eq] at h
  change VoronoiAdjacent C.center (C.boundary.owner (PhysicalWord.owner C hB m o)) _
  rw [NineCore.Actual.label_shell]
  change VoronoiAdjacent C.center _ (D.vertex (PhysicalWord.edge C D P j))
  rcases h with right|left
  · rw [endpoint j right,C.centralSupporter_owner]
    exact C.central_support_left_adj D _
  · rw [endpoint _ left,C.centralSupporter_owner]
    have adj := C.central_support_right_adj D (PhysicalWord.edge C D P (prevShell j))
    rwa [←PhysicalWord.edge_next,previous] at adj

theorem original (rev : Bool) :
    compatible (PhysicalWord.word (PhysicalWord.supporter C D P hB) rev)
      (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)=true := by
  let s := PhysicalWord.supporter C D P hB
  apply List.all_eq_true.mpr
  intro o _
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  apply decide_eq_true
  rintro ⟨a,b,edge⟩
  let k := PhysicalWord.owner C hB (PhysicalWord.order s rev) o
  have outside := (C.boundary.owner_range (C.boundary.owner k)).mpr ⟨k,rfl⟩
  exact rim_of_shared C D P outside ((NineCore.Actual.actual_adjacency C D P _ _).mp edge)
    (spoke C D P hB rev o i a) (spoke C D P hB rev o j b)

end
end DiskCovering.N25.B15.NineExterior.CommonSupport
