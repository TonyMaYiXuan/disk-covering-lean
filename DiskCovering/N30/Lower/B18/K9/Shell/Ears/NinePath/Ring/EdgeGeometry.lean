module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.RetainedLedger

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi Classification.OwnerEdgeGeometry
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.Geometry.Basic.VectorAngle
noncomputable section
variable {n : ℕ} {b : ℝ} (D : RadialStrictVoronoiCover n b)

def outerRadius (i : Fin D.B):=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i
def turn (i j : Fin D.B):=angle (D.center (O D i)) (D.center (O D j))
def square (i j : Fin D.B):=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (O D j) (O D i)/4
structure Edge (cut : Bool) (g a b V d x y : ℝ) : Prop where
  angles : g+a+b=Real.pi
  short : g≤ if cut then 0.5654 else 0.44
  xrange : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤x ∧ x≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  yrange : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤y ∧ y≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  footprint : ∃u v : ℝ,TwoEars.Fan.Single.Foot x u ∧ TwoEars.Fan.Single.Foot y v ∧ g≤u+v+(if cut then 0.44 else 0)
  located : ∃ S : CutAngles g a V,S.x=x ∧ S.y=y ∧ S.rod^2=4*d ∧
    S.rod^2=(x-y)^2+4*x*y*(Real.sin (g/2))^2

theorem Edge.mirror {cut : Bool} {g a b V d x y : ℝ} (e : Edge cut g a b V d x y) :
    Edge cut g b a V d y x:=by
  obtain ⟨S,X,Y,R,rod⟩:=e.located
  have t : b=Real.pi-(g+a):=by linarith only [e.angles]
  have h : g+b=Real.pi-a:=by linarith only [e.angles]
  have sa : Real.sin b=Real.sin (g+a):=by rw [t,Real.sin_pi_sub]
  have sb : Real.sin (g+b)=Real.sin a:=by rw [h,Real.sin_pi_sub]
  let T : CutAngles g b V:=
    ⟨S.y,S.x,S.rod,S.tx,S.tu,by linarith only [S.sum,e.angles],by linarith only [S.ax,e.angles],
      S.flr,S.flo,S.rod_pos,S.rod_hi,by rw [sa];exact S.atE,by rw [sb];exact S.atC,
      by rw [mul_comm S.y S.x];exact S.measured⟩
  obtain ⟨u,v,F,G,H⟩:=e.footprint
  exact ⟨by linarith only [e.angles],e.short,e.yrange,e.xrange,
    ⟨v,u,G,F,by linarith only [H]⟩,⟨T,Y,X,R,by change S.rod^2=_;rw [rod];ring⟩⟩

private theorem edge_of {cut : Bool} (hU : D.rho<upperRadius) (i j : Fin D.B)
    (crossed : 0<cross (D.center (O D i)) (D.center (O D j)))
    (short : turn D i j≤ if cut then 0.5654 else 0.44)
    (foot : ∃a b : ℝ,TwoEars.Fan.Single.Foot (outerRadius D i) a ∧ TwoEars.Fan.Single.Foot (outerRadius D j) b ∧
      turn D i j≤a+b+(if cut then 0.44 else 0))
    (rod : length (vsub (D.center (O D j)) (D.center (O D i)))≤2*upperRadius) :
    Edge cut (turn D i j) (eta D i j) (eta D j i) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D i j) (square D i j)
      (outerRadius D i) (outerRadius D j):=by
  let c:=D.center (O D i);let b:=D.center (O D j)
  have xr:=TwoEars.Fan.Double.region D hU i;have yr:=TwoEars.Fan.Double.region D hU j
  have wide : turn D i j≤0.5654:=by cases cut <;> norm_num at short ⊢ <;> linarith only [short]
  have minRad : (floorR:ℝ)≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1:=by norm_num [floorR,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  obtain ⟨S,X,Y,B⟩:=located_angles c b crossed.ne' wide (minRad.trans xr.1) (minRad.trans yr.1) rod
  have original:=TwoEars.Fan.Double.original_square c b S X Y B
  have origin (v : Point) : vsub v (0,0)=v:=by ext <;> simp [vsub]
  have det : cross (vsub c (0,0)) (vsub b (0,0))≠0:=by rw [origin,origin];exact crossed.ne'
  have angles:=DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum det
  rw [origin,origin,angle_symm (vsub b c) (vsub (0,0) c)] at angles
  refine ⟨?_,short,xr,yr,foot,?_⟩
  · change angle c b+angle (vsub (0,0) c) (vsub b c)+angle (vsub (0,0) b) (vsub c b)=Real.pi
    linarith only [angles]
  · have V : |cross c b|/(2*upperRadius^2)=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D i j:=by dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge];rw [abs_of_pos crossed]
    rw [←V]
    refine ⟨S,X,Y,?_,?_⟩
    · dsimp only [square,DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq];rw [B];ring
    · rw [X,Y] at original
      exact original

theorem ordinary_edge (hU : D.rho<upperRadius) (i : Fin D.B) :
    Edge false (edgeTurn D i) (eta D i (N D i)) (eta D (N D i) i) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D i (N D i))
      (square D i (N D i)) (outerRadius D i) (outerRadius D (N D i)):=by
  let j:=N D i
  have det:=owner_gap_positive D i
  have g : edgeTurn D i=turn D i j:=ite_eq_left det.le
  obtain ⟨a,b,width,ax,bx,ac,bc,F,G⟩:=switch_phases D hU i
  change edgeTurn D i=b-a at width
  rw [g] at width ⊢
  have compact : turn D i j≤0.44:=by linarith only [width,(abs_le.mp ac).1,(abs_le.mp bc).2]
  have footprints : turn D i j≤|a|+|b|+0:=by linarith only [width,neg_le_abs a,le_abs_self b]
  have labels:=boundary_labels D i
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods (Classification.BoundaryFacePrices.face D i) labels.2.1) (D.witness_rods (Classification.BoundaryFacePrices.face D i) labels.1)
  exact edge_of D hU i j det compact
    ⟨|a|,|b|,TwoEars.Fan.Single.foot_of_phase D i a ax (by norm_num; exact ac) F,TwoEars.Fan.Single.foot_of_phase D _ b bx (by norm_num; exact bc) G,footprints⟩
    (rod.trans (by linarith only [hU]))

theorem cut_edge (hU : D.rho<upperRadius) {i : Fin D.B} {f : Subscribers D} (e : Ear D f.val i) :
    let j:=N D (N D i)
    Edge true (edgeTurn D i+edgeTurn D (N D i)) (eta D i j) (eta D j i) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D i j)
      (square D i j) (outerRadius D i) (outerRadius D j):=by
  let j:=N D (N D i)
  have g : edgeTurn D i+edgeTurn D (N D i)=turn D i j:=Classification.OwnerTriangle.double_angle D i hU
  have cap:=(DiskCovering.N30.Lower.B18.OriginalEars.ear_geometry D hU f.property e).t1
  have feet:=TwoEars.Fan.Single.footprints D hU i
  change edgeTurn D i+edgeTurn D (N D i)≤0.5654 at cap
  rw [g] at cap feet ⊢
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods f.val e.endpoints.2) (D.witness_rods f.val e.endpoints.1)
  exact edge_of D hU _ _ (positive_cut D hU e) cap feet (rod.trans (by linarith only [hU]))

/-- The endpoint data on this exact SOO face use the same directed owner
pair as the two-centre wedge and squared half-edge. -/
def Ports {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (whole : originalBlock M.root=Q M.diagram) : Prop:=
  ∀s j,let D:=M.diagram
       let l:=Classification.EighteenFan.OuterPairs.left M P whole s j
       let r:=Classification.EighteenFan.OuterPairs.right M P whole s j
       Edge (decide (Classification.EighteenFan.OuterPairs.jump M P whole s j=2)) (turn D l r) (eta D l r) (eta D r l)
         (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.wedge D l r) (square D l r) (outerRadius D l) (outerRadius D r)

theorem ports {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (whole : originalBlock M.root=Q M.diagram) (span : MixedSpan M.diagram) : Ports M P whole:=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  intro s j
  let l:=Classification.EighteenFan.OuterPairs.left M P whole s j
  rcases Classification.EighteenFan.OuterPairs.jump_shape_of_span M P whole span s j with ⟨one,adv,_⟩|⟨two,adv,ear⟩
  · simp only [one,adv];change Edge false (turn D l (N D l)) _ _ _ _ _ _
    have g : edgeTurn D l=turn D l (N D l):=ite_eq_left (owner_gap_positive D l).le
    rw [←g];exact ordinary_edge D hU l
  · simp only [two,adv];change Edge true (turn D l (N D (N D l))) _ _ _ _ _ _
    have g : edgeTurn D l+edgeTurn D (N D l)=turn D l (N D (N D l)):=Classification.OwnerTriangle.double_angle D l hU
    rw [←g]
    exact cut_edge D hU (f:=⟨_,(Classification.EighteenFan.OuterPairs.atom_incidence M P whole s j).2.1⟩) ear

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
