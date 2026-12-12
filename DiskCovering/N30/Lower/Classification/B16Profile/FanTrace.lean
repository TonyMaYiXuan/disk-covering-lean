module

public import DiskCovering.N30.Lower.Classification.B16Profile.Runs

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)
variable {r : ℕ} (T : Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) r)

def Run (v : Fin M.diagram.m) (k : ℕ) : Prop :=
  ∃ b : Fin r,∀ i,W.apex (index T (rotateAt b i))=v ↔ i.val<k

structure TriangleTrace (t : M.diagram.Face) : Prop where
  runs : ∀ w∈deepSites M.diagram.center,Run M P W T w ((neighbors M.diagram.center w).card-3)
  junction : ∀ i,W.apex (index T i)≠W.apex (index T (finRotate r i)) → ∃ f : M.diagram.Face,
    f.val={W.apex (index T i),W.apex (index T (finRotate r i)),P.vertex (T.site (finRotate r i))}
  center : t.val=deepSites M.diagram.center

structure PathTrace (x y z : Fin M.diagram.m) : Prop where
  left : Run M P W T x ((neighbors M.diagram.center x).card-2)
  right : Run M P W T z ((neighbors M.diagram.center z).card-2)
  middle : (fiber M P W y).card+4=(neighbors M.diagram.center y).card
  leftPort : ∀ i∈border W T x,∃ f : M.diagram.Face,f.val={x,y,P.vertex (T.site (finRotate r i))}
  rightPort : ∀ i∈border W T z,∃ f : M.diagram.Face,f.val={z,y,P.vertex (T.site (finRotate r i))}
  inside : residue M P W=pair M.diagram x y∪pair M.diagram y z

theorem triangle_trace (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (size : r=9 ∨ r=10)
    (t : M.diagram.Face) (deep : t.val=deepSites M.diagram.center) : TriangleTrace M P W T t := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨x,y,z,xy,xz,yz,lab⟩:=Finset.card_eq_three.mp t.card
  have ds:=deep.symm.trans lab
  obtain ⟨K⟩:=B17Profile.Marked.SeventeenProfile.patch D xy xz yz ds t lab
  refine ⟨?_,?_,deep⟩
  · intro w dw
    have how:=triangle_frequency M P W hn hb whole hk xy xz yz ds K dw
    have lo:=DiskCovering.N30.Lower.Classification.FourStar.five_le D dw hn (Or.inl hb) hU
    have hi:=DiskCovering.N30.Lower.Classification.OwnerTriangle.deep_degree_all D hn (Or.inl hb) hU dw
    dsimp only [D] at lo hi
    have out:=interval W T size w (triangle_borders W T t deep w dw) (by omega) (by omega)
    have freq : (fiber M P W w).card=(neighbors D.center w).card-3:=by dsimp only [D]; omega
    exact freq ▸ out
  · intro i diff
    let j:=finRotate r i
    have a:=direction W T i
    have b:=direction W T j
    have edge:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t diff (deep.symm ▸ W.depth _) (deep.symm ▸ W.depth _)
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points
      edge b.1 a.2.symm

theorem path_trace (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (size : r=9 ∨ r=10) {x y z : Fin M.diagram.m}
    (dx : x∈deepSites M.diagram.center) (dy : y∈deepSites M.diagram.center) (dz : z∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z) : PathTrace M P W T x y z := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨split,_,_,_⟩:=path M P W hn hb whole hk dx dy dz xy yz xz no
  obtain ⟨xl,mid,zl⟩:=path_frequency M P W hn hb whole hk dx dy dz xy yz xz no
  obtain ⟨lc,ls⟩:=path_leaf W T dx dy xy xz no split
  have side (f : D.Face) (hf : f∈residue M P W) (zf : z∈f.val) : y∈f.val:=by
    rw [split,Finset.mem_union] at hf
    exact hf.elim (fun h=>(Finset.mem_filter.mp h).2.2) (fun h=>(Finset.mem_filter.mp h).2.1)
  obtain ⟨rc,rs⟩:=leaf_borders W T dz dy yz.symm side
  have run {w : Fin D.m} (dw : w∈deepSites D.center) (c : (border W T w).card≤2)
      (count : (fiber M P W w).card+2=(neighbors D.center w).card) :
      Run M P W T w ((neighbors D.center w).card-2):=by
    have lo:=DiskCovering.N30.Lower.Classification.FourStar.five_le D dw hn (Or.inl hb) hU
    have hi:=DiskCovering.N30.Lower.Classification.OwnerTriangle.deep_degree_all D hn (Or.inl hb) hU dw
    have out:=interval W T size w c (by omega) (by omega)
    have freq : (fiber M P W w).card=(neighbors D.center w).card-2:=by omega
    exact freq ▸ out
  exact ⟨run dx lc xl,run dz rc zl,mid,ls,rs,split⟩

/-- Every remaining original K10d3 model has a marked 9- or 10-site cycle.
In the triangle all three colour bands have exactly their actual valency
minus three edges. In the path each leaf is a single band of valency minus
two; its two ends subscribe to the actual shared DDS edge. -/
theorem installed (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    ∃ (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)
      (T : Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) (10-(shellTriangles M.diagram).card)),
      (∃ t : M.diagram.Face,TriangleTrace M P W T t) ∨
      (∃ x y z : Fin M.diagram.m,deepSites M.diagram.center={x,y,z} ∧ PathTrace M P W T x y z) := by
  obtain ⟨P,_,whole,hk,_,_,_⟩:=ten_three M hn hb
  obtain ⟨W⟩:=exists_word M P hn hb whole hk
  obtain ⟨T⟩:=tour M P hn hb whole hk
  obtain ⟨x,y,z,G⟩:=three_graph M hn hb
  have ears:=at_most_one_shell M hn hb
  have size : 10-(shellTriangles M.diagram).card=9 ∨ 10-(shellTriangles M.diagram).card=10:=by omega
  refine ⟨P,W,T,?_⟩
  by_cases three : edgeCount M.diagram x y z=3
  · obtain ⟨f,h⟩:=G.triangle three
    exact Or.inl ⟨f,triangle_trace M P W T hn hb whole hk size f h⟩
  right
  have link:=G.links
  have le3 : edgeCount M.diagram x y z≤3:=by unfold edgeCount; split_ifs <;> decide
  have edge2 : edgeCount M.diagram x y z=2:=le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le3 three)) link
  have names {a b c : Fin M.diagram.m} (lab : deepSites M.diagram.center={a,b,c})
      (ac : a≠c) (ab : VoronoiAdjacent M.diagram.center a b) (bc : VoronoiAdjacent M.diagram.center b c)
      (no : ¬VoronoiAdjacent M.diagram.center a c) :
      ∃ a b c : Fin M.diagram.m,deepSites M.diagram.center={a,b,c} ∧ PathTrace M P W T a b c :=
    ⟨a,b,c,lab,path_trace M P W T hn hb whole hk size
      (by rw [lab]; exact Finset.mem_insert_self a {b,c})
      (by rw [lab]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))
      (by rw [lab]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
      ab bc ac no⟩
  dsimp only [edgeCount] at edge2
  by_cases xy : VoronoiAdjacent M.diagram.center x y <;>
    by_cases xz : VoronoiAdjacent M.diagram.center x z <;>
    by_cases yz : VoronoiAdjacent M.diagram.center y z
  · simp only [xy, xz, yz, ite_true] at edge2; exact absurd edge2 (by decide)
  · exact names (G.deep.trans (Finset.insert_comm x y {z})) G.distinct.2.2 xy.symm xz yz
  · exact names G.deep G.distinct.2.1 xy yz xz
  · simp only [xy, xz, yz, ite_true, ite_false] at edge2; exact absurd edge2 (by decide)
  · exact names (G.deep.trans (congrArg (insert x) (Finset.insert_comm y z ∅))) G.distinct.1 xz yz.symm xy
  · simp only [xy, xz, yz, ite_true, ite_false] at edge2; exact absurd edge2 (by decide)
  · simp only [xy, xz, yz, ite_true, ite_false] at edge2; exact absurd edge2 (by decide)
  · simp only [xy, xz, yz, ite_false] at edge2; exact absurd edge2 (by decide)

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
