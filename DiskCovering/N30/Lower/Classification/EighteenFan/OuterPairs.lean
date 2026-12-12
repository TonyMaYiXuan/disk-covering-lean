module

public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Core

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.ShortCaps
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {u : ℝ} (D : RadialStrictVoronoiCover n u)

def family : Finset D.Face := layer D (Q D) 0 ∪ layer D (Q D) 1

theorem count {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (whole : originalBlock M.root=interiorSites M.diagram.center) : (family M.diagram).card=M.diagram.B := by
  let G:=M.diagram
  have partition:=layers G (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at partition
  have faceCount : (layer G (Q G) 0).card+(layer G (Q G) 1).card+
      (layer G (Q G) 2).card+(layer G (Q G) 3).card=G.faces.card := by
    rw [←show Fintype.card G.Face=G.faces.card from Fintype.card_coe _]
    exact_mod_cast partition
  have core:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count G.normalizedCover M.root M.deep
    (show deepSites G.center⊆originalBlock M.root by rw [whole];exact Finset.sdiff_subset)
    ((by decide : 3≤11).trans M.block_size) P
  have two : (layer G (Q G) 2).card=P.size:=by
    change (layer G (interiorSites G.center) 2).card=_
    rw [←whole];exact two_count M P whole
  have three : (layer G (Q G) 3).card=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets G.center (originalBlock M.root)).card:=by
    rw [core_card,whole]
  have sites:=owner_partition G
  have globalCount:=(diagram_faces G).2
  have dis : Disjoint (layer G (Q G) 0) (layer G (Q G) 1):=by
    apply Finset.disjoint_left.mpr
    intro f a b
    have A:=(Finset.mem_filter.mp a).2
    have B:=(Finset.mem_filter.mp b).2
    omega
  change (family G).card=G.B
  rw [family,Finset.card_union_of_disjoint dis]
  have blockSites : (originalBlock M.root).card=(interiorSites G.center).card:=congrArg Finset.card whole
  omega

def Near (i j : Fin D.B) := N D i=j ∨ N D j=i ∨ N D (N D i)=j ∨ N D (N D j)=i

theorem of_triple {i j k : Fin D.B} (ij : i≠j)
    (a : i=k ∨ i=N D k ∨ i=N D (N D k)) (b : j=k ∨ j=N D k ∨ j=N D (N D k)) : Near D i j := by
  rcases a with h|h|h <;> rcases b with e|e|e <;> simp_all [Near]

theorem family_of_owners {f : D.Face} {i j : Fin D.B} (ne : i≠j)
    (a : O D i∈f.val) (b : O D j∈f.val) : f∈family D := by
  have S : ({O D i,O D j}:Finset _)⊆f.val\Q D:=by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_sdiff.mpr ⟨a,out D _⟩,Finset.mem_sdiff.mpr ⟨b,out D _⟩⟩
  have H:=Finset.card_le_card S
  rw [Finset.card_pair (D.boundary.owner_injective.ne ne)] at H
  have sum:=Finset.card_sdiff_add_card_inter f.val (Q D)
  have cf:=f.card
  apply Finset.mem_union.mpr
  rcases (show (f.val∩Q D).card=0 ∨ (f.val∩Q D).card=1 by omega) with t|t
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)

theorem next_inj : Function.Injective (N D) := by
  intro i j h
  apply (finRotate D.B).injective
  simpa only [N,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.next_eq_rotate] using h

theorem next_ne (i : Fin D.B) : i≠N D i := fun h=>(boundary_labels D i).2.2 (congrArg (O D) h)

theorem boundary_mem (i : Fin D.B) : face D i∈family D :=
  family_of_owners D (next_ne D i) (boundary_labels D i).1 (boundary_labels D i).2.1

private theorem adjacent_repeat {i j : Fin D.B} (ne : i≠j) (eq : face D i=face D j) :
    N D i=j ∨ N D j=i := by
  by_contra! nope
  obtain ⟨a,b,ab⟩:=boundary_labels D i
  obtain ⟨c,d,cd⟩:=boundary_labels D j
  rw [←eq] at c d
  obtain ⟨t,tf,_,_,_,bt,at',_⟩:=directed_edge_owners D.normalizedCover (face D i) (directed D i)
  have labels:=face_vertices_of_three D.normalizedCover (face D i) ab at' bt a b tf
  rw [labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at c d
  have unit : Function.Injective (O D):=D.boundary.owner_injective
  exact cd (((c.resolve_left (unit.ne ne.symm)).resolve_left (unit.ne nope.1.symm)).trans
    (((d.resolve_left (unit.ne nope.2)).resolve_left (unit.ne (fun h=>ne ((next_inj D h).symm)))).symm))

theorem triple {i : Fin D.B} (eq : face D i=face D (N D i)) :
    (face D i).val={O D i,O D (N D i),O D (N D (N D i))} := by
  have four : 4≤D.B:=by have H:=D.boundary.seven_le_count D.normalizedCover D.rho_half;change 7≤D.B at H;omega
  have step : path D i 2=N D (N D i):=by rw [path_step D i 1,path_step D i 0];rfl
  have ne : i≠N D (N D i):=by
    intro h
    have opposite : path D i 0=path D i 2:=by rw [step];exact h
    exact (by decide : 0≠2) (path_injOn D i (k:=4) four (by decide) (by decide) opposite)
  exact face_vertices_of_three D.normalizedCover _ (boundary_labels D i).2.2
    (D.boundary.owner_injective.ne ne) (boundary_labels D (N D i)).2.2
    (boundary_labels D i).1 (boundary_labels D i).2.1 (eq.symm ▸ (boundary_labels D (N D i)).2.1)

theorem index_in_triple {k : Fin D.B} (T : (face D k).val={O D k,O D (N D k),O D (N D (N D k))})
    {j : Fin D.B} (mem : O D j∈(face D k).val) : j=k ∨ j=N D k ∨ j=N D (N D k) := by
  rw [T,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
  exact mem.imp (fun h=>D.boundary.owner_injective h)
    (fun h=>h.imp (fun h=>D.boundary.owner_injective h) (fun h=>D.boundary.owner_injective h))

theorem repeat_indices {k : Fin D.B} (T : (face D k).val={O D k,O D (N D k),O D (N D (N D k))})
    {j : Fin D.B} (h : face D j=face D k) : j=k ∨ j=N D k := by
  have a:=index_in_triple D T (h ▸ (boundary_labels D j).1)
  have b:=index_in_triple D T (h ▸ (boundary_labels D j).2.1)
  rcases a with a|a|a
  · exact Or.inl a
  · exact Or.inr a
  subst j
  have four : 4≤D.B:=by have H:=D.boundary.seven_le_count D.normalizedCover D.rho_half;change 7≤D.B at H;omega
  have s1 : path D k 1=N D k:=path_step D k 0
  have s2 : path D k 2=N D (N D k):=by rw [path_step D k 1,s1]
  have s3 : path D k 3=N D (N D (N D k)):=by rw [path_step D k 2,s2]
  have inj:=path_injOn D k (k:=4) four
  rcases b with x|x|x
  · exact ((by decide : 3≠0) (inj (by decide) (by decide) (s3.trans (show N D (N D (N D k))=path D k 0 from x)))).elim
  · exact ((by decide : 3≠1) (inj (by decide) (by decide) (s3.trans (x.trans s1.symm)))).elim
  · exact ((by decide : 3≠2) (inj (by decide) (by decide) (s3.trans (x.trans s2.symm)))).elim

theorem duplicate {i j : Fin D.B} (ne : i≠j) (eq : face D i=face D j) :
    ∃ k,face D i=face D k ∧ (face D k).val={O D k,O D (N D k),O D (N D (N D k))} := by
  rcases adjacent_repeat D ne eq with a|a
  · subst j;exact ⟨i,rfl,triple D eq⟩
  · subst i;exact ⟨j,eq,triple D eq.symm⟩

theorem triangle_pure {k : Fin D.B} (T : (face D k).val={O D k,O D (N D k),O D (N D (N D k))}) :
    face D k∈layer D (Q D) 0 := by
  apply (pure_iff D _).mp
  rw [IsOwnerFace,T]
  exact Finset.insert_subset_iff.mpr ⟨D.boundary.owner_boundary _,Finset.insert_subset_iff.mpr
    ⟨D.boundary.owner_boundary _,Finset.singleton_subset_iff.mpr (D.boundary.owner_boundary _)⟩⟩

end
end DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
