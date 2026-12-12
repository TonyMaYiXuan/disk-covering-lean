module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.Angular
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.Angular

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile Classification.B16Profile.SixteenProfile.LabelDispatch
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.LabelLedger Classification.B16Profile.SixteenProfile.Rim DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open scoped BigOperators
noncomputable section

theorem side_checks :
    DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree 0.72 0.48 0 0 2.6332 36 true 0 3.1416 0 3.1416=true ∧
    DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree 0.72 0 0 0.045 2.2761 36 true 0 3.1416 0 3.1416=true ∧
    DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree 0.48 0 0 0.06375 2.0271 36 true 0 3.1416 0 3.1416=true:=by native_decide

private theorem jointX : PairPaid 0.72 2.8336:=by
  simpa only [Rat.cast_ofScientific] using paid 0.72 2.8336 (by native_decide) (by native_decide)
private theorem jointY : PairPaid 0.48 2.5776:=by
  simpa only [Rat.cast_ofScientific] using paid 0.48 2.5776 (by native_decide) (by native_decide)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem excluded (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) {x y z : Fin M.diagram.m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z})
    (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=6)
    (dz : (neighbors M.diagram.center z).card=7) : False:=by
  let D:=M.diagram
  obtain ⟨t,ct⟩:=central_face M P hm hb two whole hk xy xz yz deep
  obtain ⟨K⟩:=Classification.B17Profile.Marked.SeventeenProfile.patch D xy xz yz deep t (ct.trans deep)
  have xt : x∈K.t.val:=by rw [K.central];simp
  have yt : y∈K.t.val:=by rw [K.central];simp
  have zt : z∈K.t.val:=by rw [K.central];simp
  have tk:=K.central.trans deep.symm
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  let w:=pick x y 0.72 0.48 0
  let c:=core D w
  let A:=pick x y 2.8336 2.5776 2.0986
  have forms (f : D.Face) : c f=area f upperRadius+0.72*angleAt x f+0.48*angleAt y f:=by
    dsimp only [c,core,w,pick]
    rw [show deepSites D.center={x,y,z} from deep,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz]
    simp [xy.symm,xz.symm,yz.symm,add_assoc]
  have left:=face 0.72 0.48 2.6332 (by norm_num) side_checks.1 D hU xy K.l K.left.1 K.left.2.1
  have mid:=side D 0.72 0.045 2.2761 (by norm_num) (by norm_num) side_checks.2.1 hU K.m xz K.middle.1 K.middle.2.1
  have right:=side D 0.48 0.06375 2.0271 (by norm_num) (by norm_num) side_checks.2.2 hU K.r yz K.right.1 K.right.2.1
  have coreCost:=center D hU K.t xt yt zt xy xz yz
  have swap : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D x z=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D z x:=by unfold DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq;rw [length_vsub_swap]
  rw [swap] at coreCost
  have absentY : angleAt y K.m=0:=by simp [angleAt,K.middle.2.2]
  have absentX : angleAt x K.r=0:=by simp [angleAt,K.right.2.2]
  norm_num only [Rat.cast_ofScientific] at left mid right
  have cap : c K.t+c K.l+c K.m+c K.r≤2.2697+2.6332+2.2761+2.0271:=by
    rw [forms,forms,forms,forms,absentY,absentX]
    linarith only [coreCost,left,mid,right]
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let W:=R.W
  have hm' : D.m = 30 := hm
  have hb' : D.B = 18 := hb
  have sites : D.B+(originalBlock M.root).card=D.m:=by rw [whole];exact owner_partition D
  have counts:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep
    (show deepSites D.center⊆originalBlock M.root by rw [whole];exact Finset.sdiff_subset) (by omega) P
  have fc : (layer D (Q D) 3).card=13:=by rw [core_card,←whole];omega
  obtain ⟨rest,tl,tm,tr,lm,lr,mr⟩:=Classification.B17Profile.Marked.SeventeenProfile.outside_rim M P xy xz yz deep K whole free fc hk
  have group (v : Fin D.m) (vh : v∈deepSites D.center) : PairPaid (w v) (A v):=by
    rw [deep,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at vh
    rcases vh with rfl|rfl|rfl
    · simpa only [w,A,pick,ite_true] using jointX
    · simpa only [w,A,pick,ite_eq_right xy.symm,ite_true] using jointY
    · simpa only [w,A,pick,ite_eq_right xz.symm,ite_eq_right yz.symm] using (show PairPaid 0 2.0986 from fun _ lo hi=>by
        simpa only [show (0.5 : ℝ) = 1 / 2 by norm_num] using unweighted_pair lo hi)
  have high:=price M P hk hb whole R w A group
  have a:=Classification.EighteenFan.triangle_charge M P hk hb hm whole K.t tk x xt R
  have b:=Classification.EighteenFan.triangle_charge M P hk hb hm whole K.t tk y yt R
  have d:=Classification.EighteenFan.triangle_charge M P hk hb hm whole K.t tk z zt R
  have nx : (fiber M P W x).card=2:=by dsimp only [W]; omega
  have ny : (fiber M P W y).card=3:=by dsimp only [W]; omega
  have nz : (fiber M P W z).card=4:=by dsimp only [W]; omega
  have rset : residue M P W={K.t,K.l,K.m,K.r}:=by rw [Classification.EighteenFan.residue_eq R free];exact rest
  rw [group_sum M P W A deep xy xz yz,nx,ny,nz,rset,Finset.sum_insert (by simp [tl,tm,tr]),
    Finset.sum_insert (by simp [lm,lr]),Finset.sum_pair mr] at high
  have low:=need_of M P whole w 20.328 (Path.NinePath.Neighbor.boundary D hU M.root hb two (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1)
  simp [w,deep,pick,xy,xz,yz,xy.symm,xz.symm,yz.symm] at low
  simp only [A,pick,ite_true,ite_eq_right xy.symm,ite_eq_right xz.symm,ite_eq_right yz.symm,Nat.cast_ofNat] at high
  dsimp only [c,w] at cap high
  linarith only [low,high,cap,Real.pi_gt_d6]

/-- With two true exterior ears all three original deep sites have degree six. -/
theorem six (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) (v : Fin M.diagram.m) (vt : v∈t.val) :
    (neighbors M.diagram.center v).card=6:=by
  let D:=M.diagram;let d:=fun i=>(neighbors D.center i).card
  obtain ⟨x,y,z,xy,xz,yz,e⟩:=Finset.card_eq_three.mp t.card
  have deep:=center.symm.trans e
  have X : x∈t.val:=by rw [e];simp
  have Y : y∈t.val:=by rw [e];simp
  have Z : z∈t.val:=by rw [e];simp
  have lo (i : Fin D.m) (h : i∈t.val) : 5≤d i:=triangle_five M P hm hb two whole hk t center i h
  have hi (i : Fin D.m) (h : i∈t.val) : d i≤7:=Classification.EighteenFan.Five.triangle_seven M P hk hb hm whole t center i h
  have aa:=lo x X;have bb:=lo y Y;have cc:=lo z Z
  have a:=hi x X;have b:=hi y Y;have c:=hi z Z
  have census:=Classification.EighteenEar.graph M P hm hb hk whole xy xz yz deep
  have edges : edgeCount D x y z=3:=by simp [edgeCount,Classification.NineShellEars.face_adjacent D t xy X Y,
    Classification.NineShellEars.face_adjacent D t xz X Z,Classification.NineShellEars.face_adjacent D t yz Y Z]
  have sum : d x+d y+d z=18:=by
    rcases census with ⟨bad,_⟩|⟨_,ok,_⟩
    · exact absurd edges (by change edgeCount M.diagram x y z=3 at edges; omega)
    · exact ok
  have ban {i j k : Fin D.m} (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (labels : deepSites D.center={i,j,k}) : ¬(d i=5 ∧ d j=6 ∧ d k=7):=
    fun h=>excluded M P hm hb two whole hk ij ik jk labels h.1 h.2.1 h.2.2
  have perm (i j k : Fin D.m) (eq : ({x,y,z}:Finset _)={i,j,k}) : deepSites D.center={i,j,k}:=deep.trans eq
  have p0:=ban xy xz yz deep
  have p1:=ban xz xy yz.symm (perm x z y (by ext u;simp [or_comm]))
  have p2:=ban xy.symm yz xz (perm y x z (by ext u;simp [or_left_comm]))
  have p3:=ban yz xy.symm xz.symm (perm y z x (by ext u;simp [or_comm,or_left_comm]))
  have p4:=ban xz.symm yz.symm xy (perm z x y (by ext u;simp [or_comm,or_left_comm]))
  have p5:=ban yz.symm xz.symm xy.symm (perm z y x (by ext u;simp [or_comm,or_left_comm]))
  change d v=6
  rw [e,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at vt
  rcases vt with rfl|rfl|rfl <;> omega

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal
