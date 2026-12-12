module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Root

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedFaces
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_sq sqNorm vsub)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.TwoEars.Fan TwoEars.Fan
open B16.StarFaceGeometry Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanOriginal K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedEdges DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance
open scoped Classical BigOperators
noncomputable section

structure Leg (c : Bool) (A B : Point) (g fee : ℝ) : Prop where
  polar : Polar A B g
  ax : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length A ∧ length A≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  bx : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length B ∧ length B≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  gap : 0≤g ∧ g≤ if c then 0.5654 else 0.44
  footprint : ∃u v,Foot (length A) u ∧ Foot (length B) v ∧ g≤u+v+(if c then 0.44 else 0)
  rod : sqDist A B≤4
  paid : fee≤chordCapacity (9/20) (Real.sqrt (sqDist A B/4))

theorem len_reflect (A : Point) : length (reflect A)=length A:=by
  apply congrArg Real.sqrt;dsimp [reflect,sqNorm];ring

theorem Leg.backwards {c : Bool} {A B : Point} {g fee : ℝ} (E : Leg c A B g fee) :
    Leg c (reflect B) (reflect A) g fee:=by
  obtain ⟨u,v,uf,vf,H⟩:=E.footprint
  refine ⟨E.polar.reversed,by simpa only [len_reflect] using E.bx,by simpa only [len_reflect] using E.ax,E.gap,?_,
    by simpa only [DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedEdges.dist] using E.rod,by simpa only [DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedEdges.dist] using E.paid⟩
  rw [len_reflect,len_reflect]
  exact ⟨v,u,vf,uf,by linarith only [H]⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

def gap (k : Nat) := turn D (idx M P whole s k) (idx M P whole s (k+1))
def cost (k : Nat) := areaAt M P whole s k+0.45*theta M P whole s k

theorem physical (few : ears D≤1) (k : Nat) (inWidth:k<w) :
    Leg (decide (jump M P whole s ⟨k,inWidth⟩=2)) (DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.center M P whole s k)
      (DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.center M P whole s (k+1)) (gap M P whole s k) (cost M P whole s k):=by
  let j : Fin w:=⟨k,inWidth⟩
  let l:=left M P whole s j
  let r:=right M P whole s j
  let f:=atom M P whole s j
  let p:=M.diagram.center (O D l)
  let q:=M.diagram.center (O D r)
  let c:=decide (jump M P whole s j=2)
  let g:=turn D l r
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have U:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have i0 : idx M P whole s k=l:=idx_at M P whole s inWidth.le
  have i1 : idx M P whole s (k+1)=r:=idx_at M P whole s inWidth
  have pc:=ports M P whole (mixed_span M P whole few) s j
  have inc:=atom_incidence M P whole s j
  obtain ⟨_,_,af,bf,ab,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners M.diagram.normalizedCover f inc.2.2
  have positive : 0<cross p q:=by
    rcases jump_shape M P whole few s j with ⟨_,adv,_⟩|⟨_,adv,ear⟩
    · change 0<cross (M.diagram.center (O D l)) (M.diagram.center (O D r))
      change r=N D l at adv;rw [adv];exact Classification.OwnerEdgeGeometry.owner_gap_positive D l
    · change 0<cross (M.diagram.center (O D l)) (M.diagram.center (O D r))
      change r=N D (N D l) at adv;rw [adv];exact positive_cut D hU (f:=⟨f,inc.2.1⟩) ear
  have ag : DiskCovering.Geometry.Basic.SignedAngle.value p q=g:=ite_eq_left positive.le
  have e : Polar (norm p) (norm q) g:=by
    refine ⟨?_,?_⟩
    · rw [scale_cross,scale_length,scale_length,←ag,DiskCovering.Geometry.Basic.SignedAngle.cross_value];ring
    · rw [scale_dot,scale_length,scale_length,←ag,DiskCovering.Geometry.Basic.SignedAngle.gram_value];ring
  have rx:length (norm p)=outerRadius D l:=scale_length p
  have ry:length (norm q)=outerRadius D r:=scale_length q
  have fs : ∃u v,Foot (length (norm p)) u ∧ Foot (length (norm q)) v ∧ g≤u+v+(if c then 0.44 else 0):=by
    rw [rx,ry]
    rcases jump_shape M P whole few s j with ⟨o,adv,_⟩|⟨t,adv,ear⟩
    · change r=N D l at adv
      have gapPos:=Classification.OwnerEdgeGeometry.owner_gap_positive D l
      have angle : edgeTurn D l=turn D l (N D l):=ite_eq_left gapPos.le
      have hc : c=false:=by simp [c,o]
      rw [hc];simpa only [g,adv,Bool.false_eq_true,ite_false,add_zero,←angle] using original_ordinary D hU l
    · change r=N D (N D l) at adv
      have angle : edgeTurn D l+edgeTurn D (N D l)=
          DiskCovering.Geometry.Basic.VectorAngle.angle (M.diagram.center (O D l)) (M.diagram.center (O D (N D (N D l)))):=
        Classification.OwnerTriangle.double_angle D l hU
      have hc : c=true:=by simp [c,t]
      rw [hc];dsimp only [g,turn];rw [adv,←angle];simpa only [ite_true] using original_cut D hU l
  have ht:sqDist (norm p) (norm q)=4*square D l r:=by
    rw [scale_dist];dsimp only [square,TwoEars.Fan.Zero.sideSq,p,q];rw [div_pow,length_sq];dsimp [sqDist,sqNorm,vsub];ring
  obtain ⟨B,_,_,rod,_⟩:=pc.located
  have small:sqDist (norm p) (norm q)≤4:=by nlinarith only [ht,rod,pow_le_pow_left₀ B.rod_pos.le B.rod_hi 2]
  have chord:=chord_of_pair D (Finset.mem_filter.mp inc.2.1).2 ab af bf (out D _) (out D _) upperRadius
  have len : Real.sqrt (sqDist (norm p) (norm q)/4)=normalizedChord D upperRadius (Q D) f:=by
    rw [ht,show 4*square D l r/4=square D l r by ring]
    exact (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.half D l r).trans chord.symm
  have fmem : P.vertex s∈f.val:=by rw [show f.val=_ from inc.1];simp
  have ins : P.vertex s∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1
  have inter : f.val∩Q D={P.vertex s}:=by
    symm;apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨fmem,ins⟩))
    rw [show (f.val∩Q D).card=1 from (Finset.mem_filter.mp inc.2.1).2,Finset.card_singleton]
  have sectorEq:sector D (Q D) f=angleAt (P.vertex s) f:=by rw [sector_on,inter,Finset.sum_singleton]
  have pay:=one_face D (9/20) U hU.le inc.2.1
  change area f upperRadius+(9/20)*sector D (Q D) f≤_ at pay
  rw [sectorEq,←len] at pay
  change Leg c (norm (loc M P whole s k)) (norm (loc M P whole s (k+1))) (gap M P whole s k) _
  simp only [loc,gap,i0,i1]
  dsimp only [p] at rx;dsimp only [q] at ry
  refine ⟨e,by simpa only [rx,l] using pc.xrange,by simpa only [ry,r] using pc.yrange,⟨(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,pc.short⟩,fs,small,?_⟩
  dsimp only [cost,areaAt,theta]
  simp only [dite_eq_left inWidth]
  dsimp only [f,j,p,q] at pay
  rw [show (0.45:ℝ)=9/20 by norm_num]
  exact pay

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedFaces
