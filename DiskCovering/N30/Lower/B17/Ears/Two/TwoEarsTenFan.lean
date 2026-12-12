module

public import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenFlux
public import DiskCovering.N30.Lower.Classification.B16Profile.TrianglePrices
meta import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenFlux
meta import DiskCovering.N30.Lower.Classification.B16Profile.TrianglePrices

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Census DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.AngleSupport
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open B16.StarFaceGeometry B16.StarAngleSupport
open scoped BigOperators
noncomputable section

/-- Coupled support on the two physical faces sharing an SS side. -/
theorem joint (w cap : ℚ) (lo : 0≤w+0.54) (hi : w+0.54≤2)
    (reflex : 2-(w+0.54)+piBill w≤cap)
    (accepted : check ((w-0.54)/2) (cap/2) 18 0 3.142=true) {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity (w:ℝ) d+chordCapacity (-0.54) d≤(cap:ℝ):=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=0.54) (by norm_num) d0 d1
  · intro x hx
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=(w-0.54)/2) (C:=cap/2) (by push_cast; ring) (by push_cast; ring) accepted hx
  · intro x x0 _
    have bound : 2-((w:ℝ)+0.54)+(piBill w:ℝ)≤(cap:ℝ):=by
      have h':=(Rat.cast_le (K:=ℝ)).mpr reflex; push_cast at h'; exact h'
    have h0 : 0≤(w:ℝ)+0.54:=by
      have h':=(Rat.cast_le (K:=ℝ)).mpr lo; push_cast at h'; exact h'
    have h2 : (w:ℝ)+0.54≤2:=by
      have h':=(Rat.cast_le (K:=ℝ)).mpr hi; push_cast at h'; exact h'
    have wp:=pi_bound w
    by_cases h : x≤1
    · nlinarith only [Real.sin_le x0,bound,wp,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2)]
    · nlinarith only [Real.sin_le_one x,bound,wp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) h0]

theorem path_pair_checked : check ((0.3-0.54)/2) (2.353/2) 18 0 3.142=true:=by native_decide
theorem path_shell_checked : check (-0.3) 1.003 18 0 3.142=true:=by native_decide

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- No choice of cyclic order of the two end fans can realize a deep path.
Ten actual DSS/SSO pairs pay at their common edge. Each remaining triangle
has a vertex outside the deep set, so it pays the negative shell-angle rate. -/
theorem no_path (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P)
    (two : ears M.diagram=2) {x y z : Fin M.diagram.m} (C : TenCensus M.diagram x y z)
    (path : edgeCount M.diagram x y z=2) : False:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let I:=Finset.univ.image P.insideFace
  let Z:=deepSites D.center
  let c:=fun f : D.Face=>area f upperRadius+0.3*sector D Z f
  let d:=outer D
  have high:=(DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Deep.high M P hm hb hk whole shape two).2
  have free : shellTriangles D=∅:=by
    rcases C.alternatives with ⟨v,dv,hv⟩|⟨_,h,_⟩|⟨h,_⟩
    · have := high v dv;omega
    · exact h
    · omega
  have pair (i : Fin P.size) : c (P.insideFace i)+d (P.outsideFace i)≤2.353:=by
    have h:=Classification.B17Profile.Path.SeventeenProfile.rim_price_at_angles M P 0.54 0.3 2.353
      (fun d d0 d1=>by
        simpa only [Rat.cast_ofScientific] using
          joint 0.3 2.353 (by norm_num) (by norm_num) (by norm_num [piBill]) path_pair_checked (d:=d) d0 d1)
      whole free i
    dsimp only at h
    have eq : Finset.univ\originalBlock M.root=Finset.univ\Q M.diagram:=congrArg (Finset.univ \ ·) whole
    rw [eq] at h
    exact h
  have count:=owner_partition M.diagram
  have block : (originalBlock M.root).card=13:=by
    rw [whole];change (interiorSites M.diagram.center).card=13;omega
  have shapeFaces:=shape.faces
  have fc : F.card=14:=by
    dsimp only [F,D];rw [core_card,show Q M.diagram=originalBlock M.root from whole.symm];omega
  have ic : I.card=10:=by dsimp only [I]; rw [Finset.card_image_of_injective _ (Classification.B17Profile.Path.SeventeenProfile.inside_injective M P whole free)];simpa using hk
  have sub : I⊆F:=by
    intro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (by dsimp only [D]; change ↑(P.insideFace i)⊆Q M.diagram; rw [←whole]; exact P.inside_subset i)
  have diff : (F\I).card=4:=by rw [Finset.card_sdiff_of_subset sub];omega
  have pairs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pair i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at pairs
  have inside : (∑i,c (P.insideFace i))=∑f∈I,c f:=(Finset.sum_image (Classification.B17Profile.Path.SeventeenProfile.inside_injective M P whole free).injOn).symm
  have outside : (∑i,d (P.outsideFace i))=∑f∈G,d f:=by
    have go:=Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    rw [show layer M.diagram (originalBlock M.root) 2=layer M.diagram (Q M.diagram) 2 by rw [whole]] at go
    rw [show G=Finset.univ.image P.outsideFace from go.symm,Finset.sum_image (rim_faces_injective M P).injOn]
  rw [inside,outside,hk] at pairs
  have support (u : ℝ) (hu : u∈Set.Icc 0 Real.pi) : faceSupport u-0.3*u≤1.003:=by
    linarith only [Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.3) (C:=1.003) (s:=-0.3) (cap:=1.003)
      (by norm_num) (by norm_num) path_shell_checked hu]
  have other (f : D.Face) (_ : f∈F\I) : c f≤1.003+0.3*Real.pi:=by
    obtain ⟨s,sf,ns⟩:=Classification.B17Profile.Path.SeventeenProfile.other_vertex D C.distinct.1 C.distinct.2.1 C.distinct.2.2 C.deep path f
    exact Classification.B17Profile.Path.SeventeenProfile.residual_at D 0.3 1.003 (by norm_num) support (D.rho_lt.trans radius_lt_upperRadius).le f sf ns
  have rest:=Finset.sum_le_sum other
  rw [Finset.sum_const,diff] at rest
  have split:=Finset.sum_sdiff (f:=c) sub
  let w:=fun _ : Fin M.diagram.m=>(0.3:ℝ)
  have prod (f : M.diagram.Face) : core M.diagram w f=c f:=by simp only [core,w,c,sector,Z,D,Finset.mul_sum]
  have floor:=need M P hm.le hb two whole w
  simp_rw [prod] at floor
  have deepCount : Z.card=3:=by
    dsimp only [Z]
    rw [C.deep,Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨C.distinct.1,C.distinct.2.1⟩),Finset.card_pair C.distinct.2.2]
  change 25.685+(∑v∈Z,w v)*(2*Real.pi)≤(∑f∈F,c f)+∑f∈G,d f at floor
  simp only [w,Finset.sum_const,deepCount,nsmul_eq_mul,Nat.cast_ofNat] at floor
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat] at rest pairs
  linarith only [floor,pairs,rest,split,Real.pi_gt_d6]

theorem triangle (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P) (two : ears M.diagram=2) :
    ∃f : M.diagram.Face,f.val=deepSites M.diagram.center:=by
  obtain ⟨x,y,z,C⟩:=ten_census M P whole hm hb hk shape two
  have lo:=C.graph
  have hi : edgeCount M.diagram x y z≤3:=by unfold edgeCount;split_ifs <;> decide
  have np:=no_path M P hm hb hk whole shape two C
  exact C.filled (Nat.le_antisymm hi (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne lo fun h=>np h.symm)))

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High
open DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Census DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels
open Classification.B16Profile.SixteenProfile.Rim DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry B16.StarAngleSupport
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem plain_triangle (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P) (two : ears M.diagram=2)
    (free : shellTriangles M.diagram=∅)
    {x y z : Fin M.diagram.m} (Z : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (K : Classification.B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z) (w A : Fin M.diagram.m→ℝ) (ab bc ca tri : ℝ)
    (joint : ∀v∈deepSites M.diagram.center,∀d : ℝ,0≤d → d≤1 → chordCapacity (w v) d+chordCapacity (-0.54) d≤A v)
    (left : Double M.diagram w x y ab) (right : Double M.diagram w y z bc)
    (last : Double M.diagram w z x ca) (central : Triple M.diagram w x y z tri) :
    25.685+(∑v∈deepSites M.diagram.center,w v)*(2*Real.pi)≤triangleBill M.diagram A x y z ab bc ca tri:=by
  let D:=M.diagram
  have tips:=Classification.EighteenFan.tips_empty M P whole free
  choose v dv lab using Classification.B17Profile.Path.SeventeenProfile.third M P whole free
  let W : Word M P:=⟨fun i=>P.insideFace i.val,fun i=>v i.val,fun i=>dv i.val,
    fun i=>by simpa [finish,tips] using lab i.val,fun _ _=>rfl⟩
  have size : Fintype.card (Index M P)=10:=by
    change Fintype.card {j : Fin P.size // j∉Classification.B16Profile.SixteenProfile.Shell.tips M P}=10
    rw [Fintype.card_subtype_compl (fun j=>j∈Classification.B16Profile.SixteenProfile.Shell.tips M P),tips,Fintype.card_coe,Finset.card_empty,Fintype.card_fin,Nat.sub_zero,hk]
  have num:=owner_partition M.diagram
  have count : (originalBlock M.root).card=13:=by
    rw [whole];change (interiorSites M.diagram.center).card=13;omega
  have shapeFaces:=shape.faces
  have F : (layer D (Q D) 3).card=14:=by
    dsimp only [D];rw [core_card,show Q M.diagram=originalBlock M.root from whole.symm];omega
  have r4 : (residue M P W).card=4:=by
    have sub:=used_subset M P W
    rw [residue,Finset.card_sdiff_of_subset sub,free,Finset.empty_union,fans,
      Finset.card_image_of_injective _ (inner_injective M P W hk),Finset.card_univ,size,F]
  have tight:=triangle_price_of_four M P W r4 hk Z xy xz yz K w A ab bc ca tri left right last central
  have per (i : Index M P) : core D w (W.inner i)+outer D (P.outsideFace i.val)≤A (W.apex i):=by
    have reg : W.inner i=P.insideFace i.val:=rfl
    have cnt : ((P.insideFace i.val).val∩deepSites D.center).card=1:=by
      rw [←reg,inner_deep M P W i,Finset.card_singleton]
    have off (j : Fin P.size) : P.vertex j∉deepSites D.center:=
      fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem j)).2
    rw [single_value M P W w i,reg]
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i.val _ (p:=0.54) (q:=w (W.apex i))
      (off _) (off _) cnt (joint _ (W.depth i))
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
  rw [Finset.sum_add_distrib] at paid
  have image : Finset.univ.image (Subtype.val : Index M P→Fin P.size)=Finset.univ:=by
    ext j;simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
    exact ⟨⟨j,by rw [tips];simp⟩,rfl⟩
  have out : (∑i : Index M P,outer D (P.outsideFace i.val))=∑f∈layer D (Q D) 2,outer D f:=by
    have go:=Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    rw [show layer M.diagram (originalBlock M.root) 2=layer M.diagram (Q M.diagram) 2 by rw [whole]] at go
    rw [←go,Finset.sum_image (rim_faces_injective M P).injOn]
    conv_rhs => rw [←image,Finset.sum_image Subtype.val_injective.injOn]
  rw [out] at paid
  have floor:=need M P hm.le hb two whole w
  rw [core_sum M P W hk,free,Finset.sum_empty,add_zero] at floor
  linarith only [tight,paid,floor]

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Census DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.AngleSupport
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry B16.StarAngleSupport B18.TwoEars.Fan
open scoped BigOperators
noncomputable section

theorem seven_pair_checked : check ((-0.284-0.54)/2) (1.7993/2) 18 0 3.142=true:=by native_decide
theorem six_pair_checked : check ((0.147-0.54)/2) (2.2015/2) 18 0 3.142=true:=by native_decide
theorem mixed_checked : B18.TwoEars.Fan.Zero.faceTree 0.147 (-0.284) 0 0 1.1838 36 true 0 3.1416 0 3.1416=true:=by native_decide
theorem equal_checked : B18.TwoEars.Fan.Zero.faceTree 0.147 0.147 0 0 1.6115 36 true 0 3.1416 0 3.1416=true:=by native_decide
theorem deep_checked : check (-0.431) 0.8828 18 0 3.142=true:=by native_decide

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem no_seven (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P) (two : ears M.diagram=2)
    (free : shellTriangles M.diagram=∅) {x y z : Fin M.diagram.m} (Z : deepSites M.diagram.center={x,y,z})
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (gx : (neighbors M.diagram.center x).card=7) (gy : (neighbors M.diagram.center y).card=6)
    (gz : (neighbors M.diagram.center z).card=6) : False:=by
  let D:=M.diagram
  obtain ⟨t,dt⟩:=triangle M P hm hb hk whole shape two
  obtain ⟨K⟩:=Classification.B17Profile.Marked.SeventeenProfile.patch D xy xz yz Z t (dt.trans Z)
  let w:=fun v : Fin D.m=>if v=x then (-0.284:ℝ) else 0.147
  let A:=fun v : Fin D.m=>if v=x then (1.7993:ℝ) else 2.2015
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have pair (v : Fin D.m) (_ : v∈deepSites D.center) (d : ℝ) (lo : 0≤d) (hi : d≤1) :
      chordCapacity (w v) d+chordCapacity (-0.54) d≤A v:=by
    by_cases eq : v=x
    · simpa [w,A,eq] using joint (-0.284) 1.7993 (by norm_num) (by norm_num) (by norm_num [piBill]) seven_pair_checked lo hi
    · simpa [w,A,eq] using joint 0.147 2.2015 (by norm_num) (by norm_num) (by norm_num [piBill]) six_pair_checked lo hi
  have left : Double D w x y 1.1838:=by
    intro f fx fy
    have h:=DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.AngleSupport.face 0.147 (-0.284) 1.1838 (by norm_num) mixed_checked D hU xy.symm f fy fx
    norm_num [w,xy.symm] at h ⊢; linarith only [h]
  have last : Double D w z x 1.1838:=by
    intro f fz fx
    have h:=DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.AngleSupport.face 0.147 (-0.284) 1.1838 (by norm_num) mixed_checked D hU xz.symm f fz fx
    simpa [w,xz.symm] using h
  have right : Double D w y z 1.6115:=by
    intro f fy fz
    have h:=DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.AngleSupport.face 0.147 0.147 1.6115 (by norm_num) equal_checked D hU yz f fy fz
    simpa [w,xy.symm,xz.symm] using h
  have total : Triple D w x y z 1.3447:=by
    intro f fx fy fz
    have c:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.431) (C:=0.8828) (s:=-0.431) (cap:=0.8828)
      (by norm_num) (by norm_num) deep_checked (angle_domain fx)
    have all:=Classification.B16Profile.SixteenProfile.TrianglePrices.face_sum D xy xz yz fx fy fz
    simp only [w,ite_eq_left rfl,ite_eq_right xy.symm,ite_eq_right xz.symm]
    linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f fx,c,all,Real.pi_lt_d6]
  have bill:=plain_triangle M P hm hb hk whole shape two free Z xy xz yz K w A 1.1838 1.6115 1.1838 1.3447
    pair left right last total
  rw [triangleBill,gx,gy,gz,Z] at bill
  norm_num [w,A,xy,xz,yz,xy.symm,xz.symm] at bill
  linarith only [bill,Real.pi_gt_d6]

/-- With two external ears the original central patch must have exactly one
shell-only face, and every true deep vertex has degree six. -/
theorem one_shell_face (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P) (two : ears M.diagram=2) :
    (shellTriangles M.diagram).card=1 ∧ ∀v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card=6:=by
  let D:=M.diagram
  have high:=(DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Deep.high M P hm hb hk whole shape two).2
  obtain ⟨x,y,z,C⟩:=ten_census M P whole hm hb hk shape two
  rcases C.alternatives with ⟨v,dv,h⟩|⟨path,_⟩|⟨_,all⟩
  · have :=high v dv;omega
  · exact (no_path M P hm hb hk whole shape two C path).elim
  rcases all with yes|⟨free,degs⟩
  · exact yes
  obtain ⟨xy,xz,yz⟩:=C.distinct
  have X:=high x (by rw [C.deep];simp)
  have Y:=high y (by rw [C.deep];simp)
  have Z:=high z (by rw [C.deep];simp)
  exfalso
  by_cases seven : (neighbors M.diagram.center x).card=7
  · exact no_seven M P hm hb hk whole shape two free C.deep xy xz yz seven (by omega) (by omega)
  by_cases second : (neighbors M.diagram.center y).card=7
  · have eq : deepSites D.center={y,x,z}:=by rw [C.deep];ext v;simp [or_left_comm]
    exact no_seven M P hm hb hk whole shape two free eq xy.symm yz xz second (by omega) (by omega)
  have eq : deepSites D.center={z,x,y}:=by rw [C.deep];ext v;simp [or_left_comm,or_comm]
  exact no_seven M P hm hb hk whole shape two free eq xz.symm yz.symm xy (by omega) (by omega) (by omega)

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High
