module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Prices
public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Exit
public import DiskCovering.N30.Lower.Classification.EighteenFan.Seven.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile Classification.B16Profile.SixteenProfile.LabelDispatch
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem billed (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) (i : Fin 5)
    (dx : (neighbors M.diagram.center x).card=(row i).nx+2) (dy : (neighbors M.diagram.center y).card=(row i).ny+4)
    (dz : (neighbors M.diagram.center z).card=(row i).nz+2) : False:=by
  let D:=M.diagram;let r:=row i
  let w:=pick x y (r.wx:ℝ) (r.wy:ℝ) (r.wz:ℝ)
  let A:=pick x y (r.ax:ℝ) (r.ay:ℝ) (r.az:ℝ)
  obtain ⟨px,py,pz⟩:=pairs i
  obtain ⟨p₁,p₂,strict⟩:=rates i
  obtain ⟨h₁,h₂⟩:=checked_faces i
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have joint (v : Fin D.m) (fv : v∈deepSites D.center) : PairPaid (w v) (A v):=by
    rw [Z,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at fv
    rcases fv with rfl|rfl|rfl
    · simpa [w,A,pick,r] using px
    · simpa [w,A,pick,r,xy.1.symm] using py
    · simpa [w,A,pick,r,xz.symm,yz.1.symm] using pz
  have cap:=path_price M P hm hb whole hk Z xz xy yz no w A r.dxy r.dyz joint
    (by intro f a b;simpa [w,pick,xy.1.symm] using local_face p₁ h₁ D hU xy.1 f a b)
    (by intro f a b;simpa [w,pick,xy.1.symm,xz.symm,yz.1.symm] using local_face p₂ h₂ D hU yz.1 f a b)
  have low:=need M P hm hb two whole w
  simp only [dx,dy,dz,Nat.add_sub_cancel,A,pick,↓reduceIte,ite_eq_right xy.1.symm,ite_eq_right xz.symm,ite_eq_right yz.1.symm] at cap
  simp [w,Z,pick,xy.1,xy.1.symm,xz,xz.symm,yz.1,yz.1.symm] at low
  linarith only [low,cap,strict]

private theorem key : ∀ X Y Z : ℕ,(X=4→Y=8→¬Z=5)→(X=4→Y=7→¬Z=6)→(X=5→Y=7→¬Z=5)→(X=5→Y=6→¬Z=6)→
    (X=6→Y=5→¬Z=6)→(Z=4→Y=8→¬X=5)→(Z=4→Y=7→¬X=6)→(Z=5→Y=6→¬X=6)→X+Y+Z=17→X≤6→Z≤6→Y≤8→
    4≤X→4≤Y→4≤Z→False:=by
  intro X Y Z a b c e f a' b' e' sum hx hz hy x0 y0 z0
  interval_cases X <;> interval_cases Z <;> omega

/-- Every nine-shell original path with two exterior ears is excluded,
including the two placements of the middle fan around its single DSS edge. -/
theorem no_path (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) : False:=by
  let D:=M.diagram;let d:=fun v=>(neighbors D.center v).card
  have dx : x∈deepSites D.center:=by rw [Z];simp
  have dy : y∈deepSites D.center:=by rw [Z];simp
  have dz : z∈deepSites D.center:=by rw [Z];simp
  have degree (v : Fin D.m) (hv : v∈deepSites D.center) : 4≤d v:=interior_degree_at_least_four D.normalizedCover
    D.prepared.private_points v (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (Finset.mem_sdiff.mp hv).1)
  have x0:=degree x dx;have y0:=degree y dy;have z0:=degree z dz
  have rev : ¬VoronoiAdjacent D.center z x:=fun h=>no h.symm
  have first:=Classification.EighteenFan.Five.leaf_six M P hk hb hm whole dx dy dz xy yz xz no
  have last:=Classification.EighteenFan.Five.leaf_six M P hk hb hm whole dz dy dx yz.symm xy.symm xz.symm rev
  have mid:=Classification.EighteenFan.Seven.deep_degree M P hk hb hm whole y dy
  have model:=Classification.EighteenEar.graph M P hm hb hk whole xy.1 xz yz.1 Z
  have edge : edgeCount M.diagram x y z=2:=by simp [edgeCount,xy,yz,no]
  rcases model with ⟨_,sum⟩|⟨three,_⟩
  · have back : deepSites D.center={z,y,x}:=by rw [Z];ext k;simp [or_comm,or_left_comm]
    have L (i : Fin 5) : ¬(d x=(row i).nx+2 ∧ d y=(row i).ny+4 ∧ d z=(row i).nz+2):=
      fun h=>billed M P hm hb two whole hk Z xz xy yz no i h.1 h.2.1 h.2.2
    have R (i : Fin 5) : ¬(d z=(row i).nx+2 ∧ d y=(row i).ny+4 ∧ d x=(row i).nz+2):=
      fun h=>billed M P hm hb two whole hk back xz.symm yz.symm xy.symm rev i h.1 h.2.1 h.2.2
    have a:=L 0;have b:=L 1;have c:=L 2;have e:=L 3;have f:=L 4
    have a':=R 0;have b':=R 1;have e':=R 3
    norm_num [row] at a b c e f a' b' e'
    change d x+d y+d z=17 at sum
    change d x≤6 at first;change d z≤6 at last;change d y≤8 at mid
    exact key _ _ _ a b c e f a' b' e' sum first last mid x0 y0 z0
  · exact absurd (edge.symm.trans three) (by decide)

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
