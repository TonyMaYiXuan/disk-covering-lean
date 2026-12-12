module

public import DiskCovering.N25.Lower.B15.K9.Exterior.FaceProgram

@[expose] public section

/-! An external owner cannot simultaneously see both ends of a true
internal shell chord. The two inner face slots of that chord are full. -/
namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CommonSupport
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open SupportOrder.NineExterior
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem rim_of_shared {a b : Core.NineCore.Vertex} {o : Fin C.m} (outside : o∈unitBoundaryCells C.center)
    (edge : Core.NineCore.Actual.graph C D P a b)
    (left : VoronoiAdjacent C.center o (Core.NineCore.Actual.label C D P a))
    (right : VoronoiAdjacent C.center o (Core.NineCore.Actual.label C D P b)) : Core.NineCore.rimEdge a b := by
  classical
  by_contra internal
  let x := Core.NineCore.Actual.label C D P a
  let y := Core.NineCore.Actual.label C D P b
  let inside := pairFaces C.center C.centralBlock x y
  let all := pairFaces C.center Finset.univ x y
  have two : inside.card=2 := by
    let g := Core.NineCore.Actual.coreParameters C P
    have hp := DiskCovering.Geometry.Rod.InducedTriangleIncidence.common_neighbors_card C.normalizedCover C.private_points
      C.centralBlock (Core.NineCore.Actual.label C D P) (Core.NineCore.Actual.label_image C D P) edge
    have count := Classification.GeneralCentralCoreActual.graph_face_incidence C D g a b edge
    change (Finset.univ.filter (fun v : Core.NineCore.Vertex =>
      Core.NineCore.Actual.graph C D P a v ∧ Core.NineCore.Actual.graph C D P b v)).card =
      if Core.NineCore.rimEdge a b then 1 else 2 at count
    rw [ite_eq_right internal] at count
    exact hp.symm.trans count
  let f : VoronoiFace C.center := ⟨{x,y,o},DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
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
  dsimp only [all,x,y,Core.NineCore.Actual.label] at hc
  have max := pair_card_le_two C.normalizedCover (Finset.univ : Finset (Fin C.m)) edge.1
  omega

def seesEnd (w : Word) (o : Fin 15) (i : Fin 9) : Bool :=
  (fanEnd w i==o) || (fanEnd w (prevShell i)==o)

def compatible (w : Word) (M : Finset Core.NineCore.Edge) (N : Finset Nat) : Bool :=
  (List.finRange 15).all fun o => (List.finRange 9).all fun i => (List.finRange 9).all fun j =>
    decide ((seesEnd w o i=true ∧ seesEnd w o j=true ∧
      Core.NineCore.Adj M N (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j)) →
      Core.NineCore.rimEdge (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j))

private theorem spoke (rev : Bool) (o : Fin 15) (j : Fin 9)
    (h : seesEnd (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev) o j=true) :
    let m := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev
    VoronoiAdjacent C.center (C.boundary.owner (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.owner C hB m o))
      (Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex j)) := by
  let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  let m := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev
  have endpoint (i : Fin 9) (hi : fanEnd (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev) i=o) :
      DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.owner C hB m o=C.centralSupporter D (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P i) := by
    apply Fin.ext
    change m.index o.val=(s i).val
    rw [←hi]
    exact DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.original_end s rev i
  have previous (i : Fin 9) : nextShell (prevShell i)=i := by
    apply Fin.ext
    have hv := i.isLt
    change ((i.val+8)%9+1)%9=i.val
    omega
  simp only [seesEnd,Bool.or_eq_true_iff,beq_iff_eq] at h
  change VoronoiAdjacent C.center (C.boundary.owner (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.owner C hB m o)) _
  rw [Core.NineCore.Actual.label_shell]
  change VoronoiAdjacent C.center _ (D.vertex (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P j))
  rcases h with right|left
  · rw [endpoint j right,C.centralSupporter_owner]
    exact C.central_support_left_adj D _
  · rw [endpoint _ left,C.centralSupporter_owner]
    have adj := C.central_support_right_adj D (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P (prevShell j))
    rwa [←DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge_next,previous] at adj

theorem original (rev : Bool) :
    compatible (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev)
      (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P)=true := by
  let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  apply List.all_eq_true.mpr
  intro o _
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  apply decide_eq_true
  rintro ⟨a,b,edge⟩
  let k := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.owner C hB (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev) o
  have outside := (C.boundary.owner_range (C.boundary.owner k)).mpr ⟨k,rfl⟩
  exact rim_of_shared C D P outside ((Core.NineCore.Actual.actual_adjacency C D P _ _).mp edge)
    (spoke C D P hB rev o i a) (spoke C D P hB rev o j b)

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CommonSupport
