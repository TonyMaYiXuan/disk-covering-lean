module

public import DiskCovering.N30.Lower.Classification.B16Profile.ShellPorts
public import DiskCovering.N30.Lower.Classification.B17Profile.InnerEdge

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

def tripleVertices (k : ℕ) (i : Fin k) : Finset (Fin k) :=
  {(finRotate k).symm i,i,finRotate k i}

private theorem cyclic (k : ℕ) (hk : k=10 ∨ k=11) :
    (∀ i : Fin k,(tripleVertices k i).card=3) ∧ Function.Injective (tripleVertices k) := by
  rcases hk with rfl|rfl <;> decide +kernel

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- The rim labels incident to at most one actual triangle entirely inside the
nonowner block. Each has the inside faces of its two rim rods, so it has exactly one. -/
def tips : Finset (Fin P.size) := Finset.univ.filter (fun i=>
  ((DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i))∩layer M.diagram (Q M.diagram) 3).card≤1)

theorem rim_inside (i : Fin P.size) :
    P.vertex i∈(P.insideFace i).val ∧ P.vertex (finRotate P.size i)∈(P.insideFace i).val := by
  obtain ⟨_,_,a,b,_⟩:=directed_edge_owners M.diagram.normalizedCover _ (P.inside_edge i)
  exact ⟨a,b⟩

theorem unique_inside {i : Fin P.size} (hi : i∈tips M P) {f g : M.diagram.Face}
    (hf : f.val⊆Q M.diagram) (hg : g.val⊆Q M.diagram) (x : P.vertex i∈f.val) (y : P.vertex i∈g.val) : f=g :=
  Finset.card_le_one.mp (Finset.mem_filter.mp hi).2 f
    (Finset.mem_inter.mpr ⟨(mem_star _ _).mpr x,(core_iff _ _).mpr hf⟩) g
    (Finset.mem_inter.mpr ⟨(mem_star _ _).mpr y,(core_iff _ _).mpr hg⟩)

theorem labels (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10 ∨ P.size=11)
    {i : Fin P.size} (hi : i∈tips M P) (f : M.diagram.Face) (inside : f.val⊆Q M.diagram)
    (touch : P.vertex i∈f.val) : (tripleVertices P.size i).image P.vertex=f.val := by
  let prev:=(finRotate P.size).symm i
  have eq : finRotate P.size prev=i:=(finRotate P.size).apply_symm_apply i
  have A:=rim_inside M P i
  have B:=rim_inside M P prev
  rw [eq] at B
  have L:=unique_inside M P hi (whole ▸ P.inside_subset prev) inside B.2 touch
  have R:=unique_inside M P hi (whole ▸ P.inside_subset i) inside A.1 touch
  have sub : (tripleVertices P.size i).image P.vertex⊆f.val:=by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    rcases (show j=prev ∨ j=i ∨ j=finRotate P.size i by simpa [tripleVertices,prev] using hj) with rfl|rfl|rfl
    · exact L ▸ B.1
    · exact touch
    · exact R ▸ A.2
  apply Finset.eq_of_subset_of_card_le sub
  rw [Finset.card_image_of_injective _ P.vertex.injective,(cyclic P.size hk).1 i,f.card]

theorem separate (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10 ∨ P.size=11)
    {i j : Fin P.size} (hi : i∈tips M P) (hj : j∈tips M P)
    (f : M.diagram.Face) (x : P.vertex i∈f.val) (y : P.vertex j∈f.val) : i=j := by
  by_contra ne
  have xy:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent M.diagram f (P.vertex.injective.ne ne) x y
  obtain ⟨g,gx,gy,S⟩:=DiskCovering.N30.Lower.Classification.TwoFanSatellite.original_edge_has_face_via_filling M.diagram.normalizedCover M.root M.deep
    (DiskCovering.N30.Lower.Classification.TwoFanSatellite.fills M) ((by decide : 3≤11).trans M.block_size)
    (Finset.mem_inter.mp (P.vertex_mem i)).1 (Finset.mem_inter.mp (P.vertex_mem j)).1 xy
  have shell := (labels M P whole hk hi g (whole ▸ S) gx).trans (labels M P whole hk hj g (whole ▸ S) gy).symm
  exact ne ((cyclic P.size hk).2 (Finset.image_injective P.vertex.injective shell))

theorem inner_ports (whole : originalBlock M.root=Q M.diagram) {i : Fin P.size} (hi : i∈tips M P) :
    ((otherFaces M.diagram).filter (fun f=>P.vertex i∈f.val)).card≤3 := by
  let D:=M.diagram
  let prev:=(finRotate P.size).symm i
  let V : Finset D.Face:={P.insideFace i,P.outsideFace i,P.outsideFace prev}
  have sub : ((otherFaces D).filter (fun f=>P.vertex i∈f.val))⊆V:=by
    intro f hv
    obtain ⟨out,mem⟩:=Finset.mem_filter.mp hv
    have xq : P.vertex i∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
    have card:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))).trans f.card.le
    have pos:=Finset.card_pos.mpr (show (f.val∩Q D).Nonempty from ⟨P.vertex i,Finset.mem_inter.mpr ⟨mem,xq⟩⟩)
    have n : (f.val∩Q D).card≠1:=fun h=>(Finset.mem_sdiff.mp out).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rcases (show (f.val∩Q D).card=2 ∨ (f.val∩Q D).card=3 by omega) with two|three
    · obtain ⟨j,rfl⟩:=(two_iff_rim M P whole f).mp (whole.symm ▸ two)
      rw [P.outside_vertices] at mem
      rcases (Finset.mem_insert.mp mem) with e|e
      · have eq:=P.vertex.injective e
        rw [←eq]; simp [V]
      rcases (Finset.mem_insert.mp e) with e|e
      · have ej : j=prev:=(finRotate P.size).injective ((P.vertex.injective e).symm.trans
          ((finRotate P.size).apply_symm_apply i).symm)
        rw [ej]; simp [V]
      · have eq:=Finset.mem_singleton.mp e
        exact (mem_interiorSites.mp xq (eq.symm ▸ P.support_outer j)).elim
    · have inside:=(core_iff D f).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,three⟩)
      have e:=unique_inside M P hi inside (whole ▸ P.inside_subset i) mem (rim_inside M P i).1
      rw [e]; simp [V]
  exact (Finset.card_le_card sub).trans (Finset.card_le_three)

/-- At B=16 and N=29, the actual block has at most two single-face shell tips.
The two outer edges of each tip are bounded using the original three-step cap.
All other original faces are counted once on their own normalized areas. -/
theorem at_most_two (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10 ∨ P.size=11) :
    (tips M P).card≤2 := by
  let D:=M.diagram
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  by_contra! many
  obtain ⟨T,sub,ct⟩:=Finset.exists_subset_card_eq (show 3≤(tips M P).card by omega)
  let Y:=T.image P.vertex
  have count : Y.card=3:=by rw [Finset.card_image_of_injective T P.vertex.injective,ct]
  have inQ (i : Fin P.size) : P.vertex i∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
  have yq : Y⊆Q D:=by
    intro x h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact inQ i
  have ind (f : D.Face) (x : Fin D.m) (hx : x∈f.val∩Y) (y : Fin D.m) (hy : y∈f.val∩Y) : x=y:=by
    obtain ⟨xx,xy⟩:=Finset.mem_inter.mp hx
    obtain ⟨yy,yx⟩:=Finset.mem_inter.mp hy
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp xy
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp yx
    exact congrArg P.vertex (separate M P whole hk (sub hi) (sub hj) f xx yy)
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
  rcases triple D M.root hn hb hU Y yq count ind with seven|ten <;> omega

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
