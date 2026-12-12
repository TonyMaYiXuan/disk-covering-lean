module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarOne

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedTurn
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Basic.VectorAngle
open scoped Classical
noncomputable section

/-- Two different interior rays split the same oriented corner, including a reflex corner. -/
theorem split (l s r o:Point) (rs:0<cross r s) (sl:0<cross s l) (ro:0<cross r o) (ol:0<cross o l):
    angle s l+angle r s=angle o l+angle o r:=by
  rw [angle_symm o r]
  have a:=angle_pos_lt_pi_of_cross_pos rs;have b:=angle_pos_lt_pi_of_cross_pos sl
  have c:=angle_pos_lt_pi_of_cross_pos ro;have d:=angle_pos_lt_pi_of_cross_pos ol
  apply lift_mod (by linarith only [a.1,b.1]) (by linarith only [a.2,b.2])
    (by linarith only [c.1,d.1]) (by linarith only [c.2,d.2])
  rw [Real.Angle.coe_add,Real.Angle.coe_add,positive_mod rs,positive_mod sl,positive_mod ro,positive_mod ol]
  abel

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram

private theorem third (f:M.diagram.Face) {a b s:Fin M.diagram.m} (edge:(a,b)∈directedEdges (positiveTriangle f))
    (on:s∈f.val) (as':a≠s) (bs:b≠s):
    0<orient (M.diagram.center a) (M.diagram.center b) (M.diagram.center s):=by
  obtain ⟨d,hd,ha,hb,ab,bd,ad,sg⟩:=directed_edge_owners M.diagram.normalizedCover f edge
  rw [face_vertices_of_three M.diagram.normalizedCover f ab as' bs ha hb on] at hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rwa [(hd.resolve_left ad.symm).resolve_left bd.symm] at sg

theorem joined {l x r:Fin M.diagram.B} (s:Fin M.diagram.m) (inner:s∈Q D) (f g:M.diagram.Face)
    (left:(O D l,O D x)∈directedEdges (positiveTriangle f)) (right:(O D x,O D r)∈directedEdges (positiveTriangle g))
    (sf:s∈f.val) (sg:s∈g.val) (lx:0<cross (M.diagram.center (O D l)) (M.diagram.center (O D x)))
    (xr:0<cross (M.diagram.center (O D x)) (M.diagram.center (O D r))):
    angleAt (O D x) f+angleAt (O D x) g=eta D x l+eta D x r:=by
  have ne (j:Fin M.diagram.B):O D j≠s:=fun e=>out D j (by rw [e];exact inner)
  obtain ⟨_,_,lf,xf,ln,_⟩:=directed_edge_owners M.diagram.normalizedCover f left
  obtain ⟨_,_,xg,rg,rn,_⟩:=directed_edge_owners M.diagram.normalizedCover g right
  have fl:=third M f left sf (ne l) (ne x);have gr:=third M g right sg (ne x) (ne r)
  let c:=M.diagram.center (O D x);let L:=vsub (M.diagram.center (O D l)) c;let R:=vsub (M.diagram.center (O D r)) c
  let S:=vsub (M.diagram.center s) c;let O':=vsub (0,0) c
  have sl:0<cross S L:=by dsimp only [S,L,c,cross,vsub,orient] at *;linarith only [fl]
  have rs:0<cross R S:=gr
  have ro:0<cross R O':=by dsimp only [R,O',c,cross,vsub] at *;linarith only [xr]
  have ol:0<cross O' L:=by dsimp only [O',L,c,cross,vsub] at *;linarith only [lx]
  rw [named_angle xf sf lf (ne x) ln.symm (ne l).symm,named_angle xg rg sg rn (ne x) (ne r)]
  exact split L S R O' rs sl ro ol

variable (P:Data M.diagram.center (originalBlock M.root)) (whole:originalBlock M.root=Q M.diagram)

theorem across (few:ears D≤1) (s:Fin P.size) (j:Fin (B15.PositiveCells.ShellFan.width M P whole s)):
    0<cross (M.diagram.center (O D (left M P whole s j))) (M.diagram.center (O D (right M P whole s j))):=by
  rcases jump_shape M P whole few s j with ⟨_,r,_⟩|⟨_,r,e⟩
  · rw [r];exact Classification.OwnerEdgeGeometry.owner_gap_positive D _
  · rw [r];exact positive_cut D (M.diagram.rho_lt.trans radius_lt_upperRadius) (f:=⟨_,(atom_incidence M P whole s j).2.1⟩) e

/-- Every internal port of a shell run is the same marked real owner in its two SOO faces. -/
theorem original (few:ears D≤1) (s:Fin P.size) (t:ℕ) (h:t+1<B15.PositiveCells.ShellFan.width M P whole s):
    let a:Fin _:=⟨t,by omega⟩;let b:Fin _:=⟨t+1,h⟩;let x:=right M P whole s a
    angleAt (O D x) (atom M P whole s a)+angleAt (O D x) (atom M P whole s b)=
      eta D x (left M P whole s a)+eta D x (right M P whole s b):=by
  let a:Fin (B15.PositiveCells.ShellFan.width M P whole s):=⟨t,by omega⟩
  let b:Fin (B15.PositiveCells.ShellFan.width M P whole s):=⟨t+1,h⟩
  have i:=atom_incidence M P whole s a;have j:=atom_incidence M P whole s b
  have own:P.vertex s∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1
  exact joined M (P.vertex s) own _ _ i.2.2 j.2.2 (by rw [i.1];simp) (by rw [j.1];simp)
    (across M P whole few s a) (across M P whole few s b)

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedTurn
