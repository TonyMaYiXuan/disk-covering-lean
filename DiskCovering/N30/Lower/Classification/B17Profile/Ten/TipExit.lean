module

public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Receivers
public import DiskCovering.N30.Lower.Classification.B17Profile.TipPrice

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (physical)
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.B16.StarFaceGeometry B16Profile.SixteenProfile.Shell
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- The two actual SSS tips cannot both be five-valent. -/
theorem large_tip (hn : M.diagram.m=29) (hb : M.diagram.B=17) (hk : P.size=10) :
    ∃ j∈tips M P,3≤(receipts M P j).card := by
  let D:=M.diagram
  let T:=tips M P
  let Y:=T.image P.vertex
  have H:=two_tips M P hn hb hk
  have whole:=(physical M hn hb).1
  obtain ⟨S,nine|ten⟩:=Outer.SeventeenProfile.classified M hn hb
  · have eq:=P.size_eq_shell_card.trans S.size_eq_shell_card.symm
    have sz:=nine.1; omega
  have no:=ten.2.2.1
  have u:=D.rho_lt.trans radius_lt_upperRadius
  have injection:=DiskCovering.N30.Lower.Classification.ThreeEdge.no_ears_injective D no
  have singles:=DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_empty D hn hb no u
  have count : Y.card=2:=by rw [Finset.card_image_of_injective T P.vertex.injective,H.count]
  have sub : Y⊆interiorSites D.center:=by
    intro x h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact whole ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
  have ind (f : D.Face) (x : Fin D.m) (hx : x∈f.val∩Y) (y : Fin D.m) (hy : y∈f.val∩Y) : x=y:=by
    obtain ⟨fx,sy⟩:=Finset.mem_inter.mp hx
    obtain ⟨fy,ty⟩:=Finset.mem_inter.mp hy
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp sy
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ty
    exact congrArg P.vertex (H.separate_faces i hi j hj f fx fy)
  by_contra! bad
  let A:=Finset.univ.filter (fun i : Fin D.B=>DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice.receives D Y (face D i))
  have subset : A.image (face D)⊆T.biUnion (receipts M P):=by
    intro f hf
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨x,hx⟩:=(Finset.mem_filter.mp hv).2
    obtain ⟨fmem,ymem⟩:=Finset.mem_inter.mp hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ymem
    apply Finset.mem_biUnion.mpr
    refine ⟨j,hj,Finset.mem_inter.mpr ⟨(mem_star _ _).mpr fmem,?_⟩⟩
    rw [←singles]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have four:=(Finset.card_le_card subset).trans (Finset.card_biUnion_le_card_mul T (receipts M P) 2
    (fun j hj=>Nat.le_of_lt_succ (bad j hj)))
  rw [Finset.card_image_of_injective _ injection,H.count] at four
  let V:=fun j : Fin P.size=>(DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice.otherFaces D).filter (fun f=>P.vertex j∈f.val)
  have interior : ((DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice.otherFaces D).filter (DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice.receives D Y))⊆T.biUnion V:=by
    intro f hf
    obtain ⟨out,x,hx⟩:=Finset.mem_filter.mp hf
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨out,(Finset.mem_inter.mp hx).1⟩⟩
  have six:=(Finset.card_le_card interior).trans (Finset.card_biUnion_le_card_mul T V 3
    (fun j hj=>inner_ports M P whole hj))
  rw [H.count] at six
  change (Finset.univ.filter (fun i : Fin D.B=>DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice.receives D Y (face D i))).card≤2*2 at four
  rcases DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice.pair D hn hb no u Y sub count ind with large|large <;> omega

theorem six_valent_tip (hn : M.diagram.m=29) (hb : M.diagram.B=17) (hk : P.size=10) :
    ∃ j∈tips M P,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center (P.vertex j)).card=6 := by
  obtain ⟨j,hj,big⟩:=large_tip M P hn hb hk
  have small:=receipts_le_three M P hn hb hk j
  have add:=(two_tips M P hn hb hk).total_receipts j hj
  exact ⟨j,hj,by omega⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
