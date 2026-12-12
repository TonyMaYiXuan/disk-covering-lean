module

public import DiskCovering.N30.Lower.Classification.B16Profile.DeepRing
public import DiskCovering.N30.Lower.Classification.FourStar.Payment

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

structure ThreeGraph (x y z : Fin M.diagram.m) : Prop where
  deep : deepSites M.diagram.center={x,y,z}
  distinct : x≠y ∧ x≠z ∧ y≠z
  links : 2≤edgeCount M.diagram x y z
  degrees : ∀ w∈deepSites M.diagram.center,5≤(neighbors M.diagram.center w).card ∧ (neighbors M.diagram.center w).card≤8
  census : (shellTriangles M.diagram).card+(neighbors M.diagram.center x).card+
    (neighbors M.diagram.center y).card+(neighbors M.diagram.center z).card+
    (if edgeCount M.diagram x y z=3 then 1 else 0)=14+2*edgeCount M.diagram x y z
  triangle : edgeCount M.diagram x y z=3 → ∃ f : M.diagram.Face,f.val=deepSites M.diagram.center
  two_forces_five : (shellTriangles M.diagram).card=2 → ∃ w∈deepSites M.diagram.center,(neighbors M.diagram.center w).card=5

/-- The remaining three deep sites span a true path or a filled triangle.
Two actual shell ears force a five-valent deep site in either graph. -/
theorem three_graph (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    ∃ x y z : Fin M.diagram.m,ThreeGraph M x y z := by
  let D:=M.diagram
  obtain ⟨P,S,whole,size,ds,small,ears⟩:=ten_three M hn hb
  obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp ds
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have dz : z∈deepSites D.center:=by rw [deep]; simp
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have deg (w : Fin D.m) (hw : w∈deepSites D.center) : 5≤(neighbors D.center w).card ∧ (neighbors D.center w).card≤8 :=
    ⟨DiskCovering.N30.Lower.Classification.FourStar.five_le D hw hn (Or.inl hb) hU, DiskCovering.N30.Lower.Classification.OwnerTriangle.deep_degree_all D hn (Or.inl hb) hU hw⟩
  have own:=owner_partition D
  change D.B+(Q D).card=D.m at own
  rw [←whole] at own
  have faces:=S.faces
  have core : (layer D (Q D) 3).card=14:=by rw [core_card,←whole]; dsimp only [D] at own ⊢; omega
  have count:=triple_census D xy xz yz deep
  rw [core] at count
  have atX:=deg x dx; have atY:=deg y dy; have atZ:=deg z dz
  let E:=edgeCount D x y z
  change _+(if E=3 then 1 else 0)=14+2*E at count
  have limit : E≤3:=by dsimp [E,edgeCount]; split_ifs <;> decide
  have links : 2≤E:=by
    by_contra! bad
    have lonely : ∀ w∈deepSites D.center,(∀ v∈deepSites D.center,¬VoronoiAdjacent D.center w v) →
        8≤(neighbors D.center w).card:=fun w hw hh=>lonely_degree M P hn hb whole size hw hh
    have lead : ∃ w∈deepSites D.center,∀ v∈deepSites D.center,¬VoronoiAdjacent D.center w v:=by
      dsimp [E,edgeCount] at bad
      by_cases a : VoronoiAdjacent D.center x y <;> by_cases b : VoronoiAdjacent D.center x z <;>
        by_cases c : VoronoiAdjacent D.center y z
      · simp only [a,b,c,ite_true] at bad; omega
      · simp only [a,b,c,ite_true,ite_false] at bad; omega
      · simp only [a,b,c,ite_true,ite_false] at bad; omega
      · exact ⟨z,dz,fun v hv ev=>by
          rw [deep] at hv
          rcases (show v=x ∨ v=y ∨ v=z by simpa only [Finset.mem_insert,Finset.mem_singleton] using hv) with h|h|h
          all_goals rw [h] at ev
          · exact b ev.symm
          · exact c ev.symm
          · exact ev.1 rfl⟩
      · simp only [a,b,c,ite_true,ite_false] at bad; omega
      · exact ⟨y,dy,fun v hv ev=>by
          rw [deep] at hv
          rcases (show v=x ∨ v=y ∨ v=z by simpa only [Finset.mem_insert,Finset.mem_singleton] using hv) with h|h|h
          all_goals rw [h] at ev
          · exact a ev.symm
          · exact ev.1 rfl
          · exact c ev⟩
      · exact ⟨x,dx,fun v hv ev=>by
          rw [deep] at hv
          rcases (show v=x ∨ v=y ∨ v=z by simpa only [Finset.mem_insert,Finset.mem_singleton] using hv) with h|h|h
          all_goals rw [h] at ev
          · exact ev.1 rfl
          · exact a ev
          · exact b ev⟩
      · exact ⟨x,dx,fun v hv ev=>by
          rw [deep] at hv
          rcases (show v=x ∨ v=y ∨ v=z by simpa only [Finset.mem_insert,Finset.mem_singleton] using hv) with h|h|h
          all_goals rw [h] at ev
          · exact ev.1 rfl
          · exact a ev
          · exact b ev⟩
    obtain ⟨v,hv,alone⟩:=lead
    have eight:=lonely v hv alone
    rw [deep] at hv
    rcases (show v=x ∨ v=y ∨ v=z by simpa only [Finset.mem_insert,Finset.mem_singleton] using hv)
      with rfl|rfl|rfl <;> omega
  refine ⟨x,y,z,deep,⟨xy,xz,yz⟩,links,deg,count,?_,?_⟩
  · intro tri
    have adj : VoronoiAdjacent D.center x y ∧ VoronoiAdjacent D.center x z ∧ VoronoiAdjacent D.center y z:=by
      dsimp [edgeCount] at tri
      split_ifs at tri <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
    obtain ⟨f,h⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points
      adj.1 adj.2.2 adj.2.1.symm
    exact ⟨f,h.trans deep.symm⟩
  · intro two
    by_contra! all
    have lx:=all x dx; have ly:=all y dy; have lz:=all z dz
    by_cases e : E=3 <;> simp only [e,ite_true,ite_false] at count <;>
      dsimp only [D] at atX atY atZ count <;> omega

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
