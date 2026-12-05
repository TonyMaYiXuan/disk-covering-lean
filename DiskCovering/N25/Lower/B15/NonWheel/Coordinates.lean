module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelFaces
meta import DiskCovering.N25.Lower.B15.K9.Exterior.WheelFaces

@[expose] public section

/-! A single relative dihedral map aligns the 97-core classification with
the canonical outer word. Its orientation and shift are fixed before any
inner incidence or angular row is tested. -/
namespace DiskCovering.N25.B15.NonWheel
open Classification CentralPatchBoundary UnitDiskVoronoi NineExterior NineCore
open scoped Classical
noncomputable section

structure Core where
  number : Fin 97
  frame : NineCore.Frame
  deriving Inhabited

def Core.edge (t : Core) (a b : NineCore.Vertex) : Prop :=
  NineCore.Adj (NineCore.graph t.number).1 (NineCore.graph t.number).2
    (NineCore.Frame.vertex t.frame a) (NineCore.Frame.vertex t.frame b)

instance (t : Core) (a b : NineCore.Vertex) : Decidable (t.edge a b) :=
  inferInstanceAs (Decidable (NineCore.Adj _ _ _ _))

def Core.faces (t : Core) : Finset (Finset Nat) :=
  (NineCore.trianglePool.filter (fun f=>
    let a := Fin.ofNat 10 f.1
    let b := Fin.ofNat 10 f.2.1
    let c := Fin.ofNat 10 f.2.2
    t.edge a b ∧ t.edge b c ∧ t.edge c a)).image NineCore.faceVertices

def liftFrame (m : BoundaryPhase.CyclicMap 9) : NineCore.Frame := (m.shift,m.reversed)

def composed (a b : NineCore.Frame) : NineCore.Frame :=
  (⟨NineCore.Frame.turn a b.1.val,by
     have := a.1.isLt; have := b.1.isLt
     simp [NineCore.Frame.turn,b.1.isLt]; split_ifs <;> omega⟩,
    if a.2 then !b.2 else b.2)

theorem composed_vertex (a b : NineCore.Frame) (i : NineCore.Vertex) :
    NineCore.Frame.vertex (composed a b) i=NineCore.Frame.vertex a (NineCore.Frame.vertex b i) := by
  by_cases small : i.val<9
  · have := a.1.isLt; have := b.1.isLt; have := i.isLt
    apply Fin.ext
    cases ha : a.2 <;> cases hb : b.2 <;>
      simp [NineCore.Frame.vertex,composed,NineCore.Frame.turn,small,b.1.isLt,ha,hb]
      <;> split_ifs <;> omega
  · apply Fin.ext
    simp [NineCore.Frame.vertex,NineCore.Frame.turn,small]

theorem center_index (m : BoundaryPhase.CyclicMap 9) (v : NineCore.Vertex) :
    NineCore.Frame.vertex (liftFrame m) v=Relabel.centerIndex m v := by
  by_cases small : v.val<9
  · apply Fin.ext
    cases hr : m.reversed <;>
      simp [NineCore.Frame.vertex,NineCore.Frame.turn,liftFrame,Relabel.centerIndex,Relabel.rim,
        BoundaryPhase.CyclicMap.index,NineCore.shellVertex,small,hr]
  · apply Fin.ext; simp [NineCore.Frame.vertex,NineCore.Frame.turn,Relabel.centerIndex,small]

private theorem valid : (List.finRange 97).all (fun k=>
    decide ((NineCore.graph k).1⊆NineCore.chordPool ∧ (NineCore.graph k).2⊆Finset.range 9))=true := by
  native_decide

def Matches {ρ : ℝ} {C : Prepared25 ρ} {w : Word} (T : SparseOriginal C w) (t : Core) : Prop :=
  ∀a b : NineCore.Vertex,t.edge a b ↔ VoronoiAdjacent C.center (T.site (inner a)) (T.site (inner b))

theorem matching {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : BoundaryPhase.CyclicMap 9) (rev : Bool) :
    ∃t,Matches (FanBook.actualBook C D P hB m rev) t := by
  let T := FanBook.actualBook C D P hB m rev
  let F := NineCore.Actual.chords C D P
  let N := NineCore.Actual.neighbors C D P
  let r := CanonicalWord.orientation m rev
  let K := Relabel.labels C D P hB _ (PhysicalWord.order (Relabel.supports C D P hB m) r) m
    (Relabel.matches_word C D P hB m r)
  obtain ⟨k,a,b,rows,spokes⟩ := NineCore.Actual.actual_catalog C D P
  let q := composed (NineCore.Frame.inv b) (composed a (liftFrame m))
  refine ⟨⟨k,q⟩,?_⟩
  intro i j
  have ok := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_finRange _))
  have undo (v : NineCore.Vertex) :
      NineCore.Frame.vertex b (NineCore.Frame.vertex q v)=NineCore.Frame.vertex a (Relabel.centerIndex m v) := by
    simp only [q,composed_vertex,center_index]
    apply Fin.ext
    have inv : NineCore.Frame.inv (NineCore.Frame.inv b)=b := by
      rcases b with ⟨b,v⟩
      cases v <;> apply Prod.ext
      all_goals simp [NineCore.Frame.inv]
      apply Fin.ext
      simp
      omega
    have h := NineCore.Frame.turn_inverse (NineCore.Frame.inv b)
      (NineCore.Frame.turn a (Relabel.centerIndex m v).val)
    rw [inv] at h
    exact h
  have toActual := NineCore.Frame.adj_iff a (NineCore.Actual.chords_subset C D P)
    (NineCore.Actual.neighbors_subset C D P) (Relabel.centerIndex m i) (Relabel.centerIndex m j)
  have toCatalog := NineCore.Frame.adj_iff b ok.1 ok.2 (NineCore.Frame.vertex q i) (NineCore.Frame.vertex q j)
  rw [undo,undo] at toCatalog
  rw [rows,spokes] at toActual
  have ident : ∀v,T.site (inner v)=NineCore.Actual.label C D P (Relabel.centerIndex m v) := K.binding
  change NineCore.Adj (NineCore.graph k).1 (NineCore.graph k).2 _ _ ↔
    VoronoiAdjacent C.center (T.site (inner i)) (T.site (inner j))
  rw [ident,ident]
  exact (toCatalog.symm.trans toActual).trans (NineCore.Actual.actual_adjacency C D P _ _)

end
end DiskCovering.N25.B15.NonWheel
