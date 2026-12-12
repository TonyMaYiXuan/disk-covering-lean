module

public import DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
import DiskCovering.N30.Lower.Geometry.RadialBoundaryIncidence

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.ShortCaps
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section
variable {n : ℕ} {u : ℝ} (D : RadialStrictVoronoiCover n u)

private theorem long_missing {f : D.Face} {i j : Fin D.B} (ij : i≠j) (far : ¬Near D i j)
    (mix : ¬IsOwnerFace D f) (a : O D i∈f.val) (b : O D j∈f.val) (k : Fin D.B) : face D k≠f := by
  rintro rfl
  have lay:= (Finset.mem_union.mp (boundary_mem D k)).resolve_left (fun h=>mix ((pure_iff D _).mpr h))
  have way:=owner_pairs D lay (boundary_labels D k).2.2 (boundary_labels D k).1
    (boundary_labels D k).2.1 (out D _) (out D _)
  have index {s : Fin D.B} (hs : O D s∈(face D k).val) : s=k ∨ s=N D k:=by
    have h : O D s∈(face D k).val\Q D:=Finset.mem_sdiff.mpr ⟨hs,out D s⟩
    rw [way,Finset.mem_insert,Finset.mem_singleton] at h
    exact h.imp (fun e => D.boundary.owner_injective e) (fun e => D.boundary.owner_injective e)
  rcases index a with h|h <;> rcases index b with t|t <;> simp_all [Near]

/-- A nonconsecutive owner pair has two actual faces. A point of the unit
circle belonging to both Voronoi cells would be their common boundary switch. -/
private theorem second {f : D.Face} {i j : Fin D.B} (ij : i≠j) (far : ¬Near D i j)
    (a : O D i∈f.val) (b : O D j∈f.val) :
    ∃ g : D.Face,g≠f ∧ O D i∈g.val ∧ O D j∈g.val := by
  rcases DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second D.normalizedCover f a b
    (D.boundary.owner_injective.ne ij) with ⟨p,unit,hi,hj⟩|h
  · rcases DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.shared_unit_indices_adjacent D.boundary D.normalizedCover D.rho_half i j ij unit hi hj with h|h
    · exact (far (Or.inl h)).elim
    · exact (far (Or.inr (Or.inl h))).elim
  · exact h

/-- If a whole interior block has at most one pure owner face, every OO edge
of every original mixed face spans at most two edges on the actual owner cycle.
All counts and both faces of every proposed long chord are taken in the full diagram. -/
theorem mixed_span {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (few : ears M.diagram≤1) : MixedSpan M.diagram := by
  let G:=M.diagram
  intro f mixedF i j ai bj neq
  have ij : i≠j:=fun h=>neq (congrArg (O G) h)
  have H : Near G i j := by
    by_contra far
    let I : Finset G.Face:=Finset.univ.image (face G)
    have into : I⊆family G:=by
      intro h hh
      obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hh
      exact boundary_mem G k
    have small : (layer G (Q G) 0).card≤1:=few
    have same {v w : G.Face} (hv : v∈layer G (Q G) 0) (hw : w∈layer G (Q G) 0) : v=w:=
      Finset.card_le_one.mp small v hv w hw
    have noF : f∉I:=by
      intro h
      obtain ⟨l,_,hl⟩:=Finset.mem_image.mp h
      exact long_missing G ij far mixedF ai bj l hl
    have strict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset into).mpr
      ⟨f,family_of_owners G ij ai bj,noF⟩)
    have bound:=count M P whole
    change (family G).card = G.B at bound
    have failure : ¬Function.Injective (face G):=by
      intro inj
      have eq : I.card=G.B:=by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨v,w,eq,vw⟩ : ∃ v w : Fin G.B,face G v=face G w ∧ v≠w := by
      by_contra! none
      exact failure (fun _ _ he=>none _ _ he)
    obtain ⟨k,_,T⟩:=duplicate G vw eq
    have pure:=triangle_pure G T
    have mixOfLong (g : G.Face) (aa : O G i∈g.val) (bb : O G j∈g.val) : ¬IsOwnerFace G g:=by
      intro yes
      have e:=same ((pure_iff G _).mp yes) pure
      exact far (of_triple G ij (index_in_triple G T (e ▸ aa)) (index_in_triple G T (e ▸ bb)))
    obtain ⟨g,gf,ag,bg⟩:=second G ij far ai bj
    have noG : g∉I:=by
      intro h
      obtain ⟨l,_,hl⟩:=Finset.mem_image.mp h
      exact long_missing G ij far (mixOfLong g ag bg) ag bg l hl
    let S:=(Finset.univ : Finset (Fin G.B)).erase k
    have injective : Set.InjOn (face G) S:=by
      intro a ha b hb ab
      by_contra diff
      obtain ⟨t,at',top⟩:=duplicate G diff ab
      have tk:=same (triangle_pure G top) pure
      have ak:=at'.trans tk
      have bk:=ab.symm.trans ak
      have A:=(repeat_indices G T ak).resolve_left (Finset.mem_erase.mp ha).1
      have B:=(repeat_indices G T bk).resolve_left (Finset.mem_erase.mp hb).1
      exact diff (A.trans B.symm)
    have sized : (S.image (face G)).card=G.B-1:=by
      rw [Finset.card_image_of_injOn injective,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]
    have contained : S.image (face G)⊆I:=Finset.image_subset_image (Finset.subset_univ _)
    have budget : insert f (insert g I)⊆family G:=Finset.insert_subset_iff.mpr
      ⟨family_of_owners G ij ai bj,Finset.insert_subset_iff.mpr ⟨family_of_owners G ij ag bg,into⟩⟩
    have pay:=Finset.card_le_card budget
    have saved:=Finset.card_le_card contained
    rw [Finset.card_insert_of_notMem (by simp [gf.symm,noF]),Finset.card_insert_of_notMem noG] at pay
    omega
  have one (v : Fin G.B) : path G v 1=N G v:=by rw [path_step G v 0]; rfl
  have two (v : Fin G.B) : path G v 2=N G (N G v):=by rw [path_step G v 1,one]
  change path G i 1 = j ∨ path G j 1 = i ∨ path G i 2 = j ∨ path G j 2 = i
  simpa only [one,two,Near] using H

end
end DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
