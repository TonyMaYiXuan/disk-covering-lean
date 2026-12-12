module

public import DiskCovering.N30.Lower.Classification.B16Profile.TwinBudget

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

/-- Two actual SSS triangles force two true shell ears and a five-valent deep
star, with mutually disjoint incident faces. Their joint bill is impossible. -/
theorem at_most_one_shell (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    (shellTriangles M.diagram).card≤1 := by
  let D:=M.diagram
  obtain ⟨P,_,whole,size,_,_,le⟩:=ten_three M hn hb
  obtain ⟨x,y,z,G⟩:=three_graph M hn hb
  by_contra! many
  have two : (shellTriangles D).card=2:=by dsimp only [D]; omega
  obtain ⟨w,dw,five⟩:=G.two_forces_five two
  have lower:=(Finset.card_le_card (actual_shell_count M hn hb P whole size).1).trans Finset.card_image_le
  obtain ⟨T,sub,ct⟩:=Finset.exists_subset_card_eq (show 2≤(tips M P).card by omega)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  let Y:=T.image P.vertex
  have count : Y.card=2:=by rw [Finset.card_image_of_injective T P.vertex.injective,ct]
  have inQ (i : Fin P.size) : P.vertex i∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
  have yq : Y⊆Q D:=by
    intro x h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact inQ i
  have ind (f : D.Face) (x : Fin D.m) (hx : x∈f.val∩Y) (y : Fin D.m) (hy : y∈f.val∩Y) : x=y:=by
    obtain ⟨xx,xy⟩:=Finset.mem_inter.mp hx
    obtain ⟨yy,yx⟩:=Finset.mem_inter.mp hy
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp xy
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp yx
    exact congrArg P.vertex (separate M P whole (Or.inl size) (sub hi) (sub hj) f xx yy)
  have exterior : (Finset.univ.filter fun i : Fin D.B=>receives D Y (face D i))⊆T.biUnion (fun j=>ports D (P.vertex j)):=by
    intro i hi
    obtain ⟨x,hx⟩:=(Finset.mem_filter.mp hi).2
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_inter.mp hx).1⟩⟩
  let V:=fun j : Fin P.size=>(otherFaces D).filter (fun f=>P.vertex j∈f.val)
  have interior : ((otherFaces D).filter (receives D Y))⊆T.biUnion V:=by
    intro f hf
    obtain ⟨out,x,hx⟩:=Finset.mem_filter.mp hf
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨out,(Finset.mem_inter.mp hx).1⟩⟩
  have a:=(Finset.card_le_card exterior).trans (Finset.card_biUnion_le_card_mul T _ 2
    (fun j _=>ports_le_two D (inQ j) hn hb hU))
  have b:=(Finset.card_le_card interior).trans (Finset.card_biUnion_le_card_mul T V 3
    (fun j hj=>inner_ports M P whole (sub hj)))
  have apart (f : D.Face) (hit : w∈f.val) : ¬receives D Y f:=by
    rintro ⟨v,hv⟩
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hv).2
    have lab:=labels M P whole (Or.inl size) (sub hi) f ((core_iff D f).mp (at_deep D dw hit)) (Finset.mem_inter.mp hv).1
    have iw : w∈(tripleVertices P.size i).image P.vertex:=lab.symm ▸ hit
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp iw
    exact (Finset.mem_sdiff.mp dw).2 (eq ▸ (Finset.mem_inter.mp (P.vertex_mem j)).2)
  exact Twin.incompatible D M.root hn hb hU Y yq count w dw five ind apart (by omega) (by omega)

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
