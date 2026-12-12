module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelFaces
meta import DiskCovering.N25.Lower.B15.K9.Exterior.WheelFaces

@[expose] public section

/-! A single relative dihedral map aligns the 97-core classification with
the canonical outer word. Its orientation and shift are fixed before any
inner incidence or angular row is tested. -/
namespace DiskCovering.N25.Lower.B15.NonWheel
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi K9.Exterior.NineExterior K9.Core.NineCore
open scoped Classical
noncomputable section

structure Core where
  number : Fin 97
  frame : K9.Core.NineCore.Frame
  deriving Inhabited

def Core.edge (t : Core) (a b : K9.Core.NineCore.Vertex) : Prop :=
  K9.Core.NineCore.Adj (K9.Core.NineCore.graph t.number).1 (K9.Core.NineCore.graph t.number).2
    (K9.Core.NineCore.Frame.vertex t.frame a) (K9.Core.NineCore.Frame.vertex t.frame b)

instance (t : Core) (a b : K9.Core.NineCore.Vertex) : Decidable (t.edge a b) :=
  inferInstanceAs (Decidable (K9.Core.NineCore.Adj _ _ _ _))

def Core.faces (t : Core) : Finset (Finset Nat) :=
  (K9.Core.NineCore.trianglePool.filter (fun f=>
    let a := Fin.ofNat 10 f.1
    let b := Fin.ofNat 10 f.2.1
    let c := Fin.ofNat 10 f.2.2
    t.edge a b ∧ t.edge b c ∧ t.edge c a)).image K9.Core.NineCore.faceVertices

def liftFrame (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) : K9.Core.NineCore.Frame := (m.shift,m.reversed)

def composed (a b : K9.Core.NineCore.Frame) : K9.Core.NineCore.Frame :=
  (⟨K9.Core.NineCore.Frame.turn a b.1.val,by
     have := a.1.isLt; have := b.1.isLt
     simp [K9.Core.NineCore.Frame.turn,b.1.isLt]; split_ifs <;> omega⟩,
    if a.2 then !b.2 else b.2)

theorem composed_vertex (a b : K9.Core.NineCore.Frame) (i : K9.Core.NineCore.Vertex) :
    K9.Core.NineCore.Frame.vertex (composed a b) i=K9.Core.NineCore.Frame.vertex a (K9.Core.NineCore.Frame.vertex b i) := by
  by_cases small : i.val<9
  · have := a.1.isLt; have := b.1.isLt; have := i.isLt
    apply Fin.ext
    cases ha : a.2 <;> cases hb : b.2 <;>
      simp [K9.Core.NineCore.Frame.vertex,composed,K9.Core.NineCore.Frame.turn,small,b.1.isLt,ha,hb]
      <;> split_ifs <;> omega
  · apply Fin.ext
    simp [K9.Core.NineCore.Frame.vertex,K9.Core.NineCore.Frame.turn,small]

theorem center_index (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (v : K9.Core.NineCore.Vertex) :
    K9.Core.NineCore.Frame.vertex (liftFrame m) v=K9.Exterior.NineExterior.Relabel.centerIndex m v := by
  by_cases small : v.val<9
  · apply Fin.ext
    cases hr : m.reversed <;>
      simp [K9.Core.NineCore.Frame.vertex,K9.Core.NineCore.Frame.turn,liftFrame,K9.Exterior.NineExterior.Relabel.centerIndex,K9.Exterior.NineExterior.Relabel.rim,
        DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,K9.Core.NineCore.shellVertex,small,hr]
  · apply Fin.ext; simp [K9.Core.NineCore.Frame.vertex,K9.Core.NineCore.Frame.turn,K9.Exterior.NineExterior.Relabel.centerIndex,small]

private theorem valid : (List.finRange 97).all (fun k=>
    decide ((K9.Core.NineCore.graph k).1⊆K9.Core.NineCore.chordPool ∧ (K9.Core.NineCore.graph k).2⊆Finset.range 9))=true := by
  native_decide

def Matches {ρ : ℝ} {C : Prepared25 ρ} {w : Word} (T : SparseOriginal C w) (t : Core) : Prop :=
  ∀a b : K9.Core.NineCore.Vertex,t.edge a b ↔ VoronoiAdjacent C.center (T.site (inner a)) (T.site (inner b))

theorem matching {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : K9.Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (rev : Bool) :
    ∃t,Matches (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev) t := by
  let T := K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev
  let F := K9.Core.NineCore.Actual.chords C D P
  let N := K9.Core.NineCore.Actual.neighbors C D P
  let r := K9.Exterior.NineExterior.CanonicalWord.orientation m rev
  let K := K9.Exterior.NineExterior.Relabel.labels C D P hB _ (K9.Exterior.NineExterior.PhysicalWord.order (K9.Exterior.NineExterior.Relabel.supports C D P hB m) r) m
    (K9.Exterior.NineExterior.Relabel.matches_word C D P hB m r)
  obtain ⟨k,a,b,rows,spokes⟩ := K9.Core.NineCore.Actual.actual_catalog C D P
  let q := composed (K9.Core.NineCore.Frame.inv b) (composed a (liftFrame m))
  refine ⟨⟨k,q⟩,?_⟩
  intro i j
  have ok := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_finRange _))
  have undo (v : K9.Core.NineCore.Vertex) :
      K9.Core.NineCore.Frame.vertex b (K9.Core.NineCore.Frame.vertex q v)=K9.Core.NineCore.Frame.vertex a (K9.Exterior.NineExterior.Relabel.centerIndex m v) := by
    simp only [q,composed_vertex,center_index]
    apply Fin.ext
    have inv : K9.Core.NineCore.Frame.inv (K9.Core.NineCore.Frame.inv b)=b := by
      rcases b with ⟨b,v⟩
      cases v <;> apply Prod.ext
      all_goals simp [K9.Core.NineCore.Frame.inv]
      apply Fin.ext
      simp
      omega
    have h := K9.Core.NineCore.Frame.turn_inverse (K9.Core.NineCore.Frame.inv b)
      (K9.Core.NineCore.Frame.turn a (K9.Exterior.NineExterior.Relabel.centerIndex m v).val)
    rw [inv] at h
    exact h
  have toActual := K9.Core.NineCore.Frame.adj_iff a (K9.Core.NineCore.Actual.chords_subset C D P)
    (K9.Core.NineCore.Actual.neighbors_subset C D P) (K9.Exterior.NineExterior.Relabel.centerIndex m i) (K9.Exterior.NineExterior.Relabel.centerIndex m j)
  have toCatalog := K9.Core.NineCore.Frame.adj_iff b ok.1 ok.2 (K9.Core.NineCore.Frame.vertex q i) (K9.Core.NineCore.Frame.vertex q j)
  rw [undo,undo] at toCatalog
  rw [rows,spokes] at toActual
  have ident : ∀v,T.site (inner v)=K9.Core.NineCore.Actual.label C D P (K9.Exterior.NineExterior.Relabel.centerIndex m v) := K.binding
  change K9.Core.NineCore.Adj (K9.Core.NineCore.graph k).1 (K9.Core.NineCore.graph k).2 _ _ ↔
    VoronoiAdjacent C.center (T.site (inner i)) (T.site (inner j))
  rw [ident,ident]
  exact (toCatalog.symm.trans toActual).trans (K9.Core.NineCore.Actual.actual_adjacency C D P _ _)

end
end DiskCovering.N25.Lower.B15.NonWheel
