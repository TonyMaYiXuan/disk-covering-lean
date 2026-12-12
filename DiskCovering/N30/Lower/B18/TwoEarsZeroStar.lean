module

public import DiskCovering.N30.Lower.B18.TwoEarsZeroFace

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem split_angle (whole : originalBlock M.root=Q M.diagram) {span : MixedSpan M.diagram}
    (A : TwoCuts M.diagram span) (z : Fin M.diagram.B) (touch : Touch M.diagram A z)
    (empty : (spokes M P z).card=0) :
    (∑ f∈(Finset.univ : Finset M.diagram.Face)\layer M.diagram (Q M.diagram) 0,angleAt (O M.diagram z) f)=
      angleAt (O M.diagram z) A.x.val+angleAt (O M.diagram z) A.y.val:=by
  let D:=M.diagram
  let U:=(Finset.univ : Finset D.Face)\layer D (Q D) 0
  let pair:=({A.x.val,A.y.val}:Finset D.Face)
  let C:=O D z
  have H:=account M P whole A z touch
  have hp (f : Subscribers D) : f.val∈U:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hx
    have a:=(Finset.mem_filter.mp hx).2;have b:=(Finset.mem_filter.mp f.property).2;omega
  have sub : pair⊆U:=Finset.insert_subset (hp A.x) (Finset.singleton_subset_iff.mpr (hp A.y))
  have cut (f : D.Face) (hf : f∈U) (miss : f∉pair) : angleAt C f=0:=by
    have away : C∉f.val:=by
      intro member
      have k:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))).trans f.card.le
      have inStar : f∈B16.StarFaceGeometry.star D.center C:=(mem_star _ _).mpr member
      rcases (show (f.val∩Q D).card=0 ∨ (f.val∩Q D).card=1 ∨ (f.val∩Q D).card=2 ∨ (f.val∩Q D).card=3 by omega) with h|h|h|h
      · exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      · apply miss;dsimp only [pair,D,C];rw [←H.cutFaces];exact Finset.mem_inter.mpr ⟨inStar,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      · have hit : f∈B16.StarFaceGeometry.star D.center C∩layer D (Q D) 2:=Finset.mem_inter.mpr ⟨inStar,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
        rw [H.shellFaces,Finset.card_eq_zero.mp empty,Finset.image_empty] at hit
        exact Finset.notMem_empty _ hit
      · exact Finset.disjoint_left.mp H.noCore inStar (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [angleAt,away]
  have eq:=Finset.sum_subset sub cut
  change (∑f∈U,angleAt C f)=_
  rw [←eq,show pair={A.x.val,A.y.val} from rfl,Finset.sum_pair (show A.x.val≠A.y.val from fun e=>A.diff (Subtype.ext e))]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def swap {span : MixedSpan D} (A : TwoCuts D span) : TwoCuts D span:=
  ⟨A.y,A.x,A.j,A.i,A.diff.symm,A.second,A.first,A.original.trans (Finset.pair_comm _ _),A.distinct.symm,A.ly,A.lx⟩

theorem two_ordinary_ends_at (v : Fin D.B→ℝ) (nonneg : ∀k,0≤v k) (hb : D.B=18) {span : MixedSpan D} (A : TwoCuts D span)
    (touch : N D (N D A.i)=A.j) :
    v A.i+v (N D (N D A.j))≤∑j∈Finset.univ\slots D A.i A.j,(v j+v (N D j)):=by
  let E:=(Finset.univ : Finset (Fin D.B))\slots D A.i A.j
  obtain ⟨i,j,_,im,jm,ls,rs⟩:=neighbor_edges D A hb
  have start : N D i=A.i:=ls.resolve_left (fun h=>im (by rw [h,touch];simp [slots]))
  have finish : j=N D (N D A.j):=rs.resolve_right (fun h=>jm (by rw [D.boundary.next_injective (h.trans touch.symm)];simp [slots]))
  have ie : i∈E:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,im⟩
  have je : j∈E:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,jm⟩
  have priceL:=Finset.single_le_sum (f:=fun k=>v (N D k)) (fun k _=>nonneg _) ie
  have priceR:=Finset.single_le_sum (f:=v) (fun k _=>nonneg _) je
  rw [start] at priceL
  rw [finish] at priceR
  change v A.i+v (N D (N D A.j))≤∑k∈E,(v k+v (N D k))
  rw [Finset.sum_add_distrib]
  linarith only [priceL,priceR]

theorem two_ordinary_ends (hb : D.B=18) {span : MixedSpan D} (A : TwoCuts D span)
    (touch : N D (N D A.i)=A.j) :
    let v:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value D
    v A.i+v (N D (N D A.j))≤∑j∈Finset.univ\slots D A.i A.j,(v j+v (N D j)):=by
  exact two_ordinary_ends_at D (DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value D) (fun _=>DiskCovering.N30.Lower.B18.TwoEars.Endpoints.nonneg DiskCovering.N30.Lower.B18.TwoEars.Endpoints.thresholds _) hb A touch

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
