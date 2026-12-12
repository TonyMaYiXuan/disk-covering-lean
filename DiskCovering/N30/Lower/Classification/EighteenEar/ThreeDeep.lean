module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Core

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- On the nine-shell disk, all four original complementary faces belong to
the deep graph. A single true deep edge can only supply two of the four. -/
theorem graph (hn : M.diagram.m=30) (hb : M.diagram.B=18) (size : P.size=9)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites M.diagram.center={x,y,z}) :
    (edgeCount M.diagram x y z=2 ∧
      (neighbors M.diagram.center x).card+(neighbors M.diagram.center y).card+(neighbors M.diagram.center z).card=17) ∨
    (edgeCount M.diagram x y z=3 ∧
      (neighbors M.diagram.center x).card+(neighbors M.diagram.center y).card+(neighbors M.diagram.center z).card=18 ∧
      ∃ f : M.diagram.Face,f.val=deepSites M.diagram.center) := by
  let D:=M.diagram
  let I:=residual M P
  let meet:=fun i j : Fin D.m=>Finset.univ.filter (fun f : D.Face=>i∈f.val ∧ j∈f.val)
  have inc (f : D.Face) (a b : Fin D.m) : f∈meet a b ↔ a∈f.val ∧ b∈f.val:=by simp [meet]
  have total:=owner_partition D
  rw [←whole] at total
  have count : (originalBlock M.root).card=12:=by dsimp only [D] at total; omega
  have four:=residual_four M P size hb.le whole count
  have sub : I⊆meet x y∪meet x z∪meet y z:=by
    intro f hf
    obtain ⟨u,hu,v,hv,uv⟩:=two_deep_labels M P size hb.le whole hf
    obtain ⟨uf,ud⟩:=Finset.mem_inter.mp hu
    obtain ⟨vf,vd⟩:=Finset.mem_inter.mp hv
    simp only [Finset.mem_union,inc]
    rw [deep,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ud vd
    rcases ud with rfl|rfl|rfl <;> rcases vd with rfl|rfl|rfl <;> tauto
  have faces:=Finset.card_le_card sub
  have top:=Finset.card_union_le (meet x y∪meet x z) (meet y z)
  have bottom:=Finset.card_union_le (meet x y) (meet x z)
  have pay (u v : Fin D.m) (du : u∈deepSites D.center) (uv : u≠v) :
      (meet u v).card=if VoronoiAdjacent D.center u v then 2 else 0:=by
    by_cases edge : VoronoiAdjacent D.center u v
    · rw [ite_eq_left edge]
      exact interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp du).1) edge
    · rw [ite_eq_right edge]
      apply Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro f h
      exact edge (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f uv ((inc f u v).mp h).1 ((inc f u v).mp h).2)
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have a:=pay x y dx xy
  have b:=pay x z dx xz
  have c:=pay y z dy yz
  have cuts:=triple_census D xy xz yz deep
  have cnt:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep
    (show deepSites D.center⊆originalBlock M.root by rw [whole]; exact Finset.sdiff_subset) (by omega) P
  have fc : (layer D (interiorSites D.center) 3).card=13:=by rw [core_card,←whole]; omega
  rw [no_shell_face M P size hb.le whole,Finset.card_empty,zero_add,fc] at cuts
  change I.card=4 at four
  unfold edgeCount at cuts ⊢
  by_cases p : VoronoiAdjacent D.center x y <;> by_cases q : VoronoiAdjacent D.center x z <;>
    by_cases s : VoronoiAdjacent D.center y z
  all_goals dsimp only [D] at p q s a b c cuts; simp only [p,q,s,ite_true,ite_false] at a b c cuts ⊢; norm_num at cuts ⊢
  all_goals try omega
  obtain ⟨f,lab⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points p s q.symm
  exact ⟨cuts,by rw [←lab.trans deep.symm];exact f.2⟩

end
end DiskCovering.N30.Lower.Classification.EighteenEar
