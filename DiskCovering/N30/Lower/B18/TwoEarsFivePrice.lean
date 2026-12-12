module

public import DiskCovering.N30.Lower.B18.TwoEarsShape
public import DiskCovering.N30.Lower.Classification.B16Profile.TrianglePrices
meta import DiskCovering.N30.Lower.B18.TwoEarsShape
meta import DiskCovering.N30.Lower.Classification.B16Profile.TrianglePrices

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.N30.Lower.B18.OriginalEars B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
noncomputable section

private theorem five_pair {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0.58 d+chordCapacity (-(1/2)) d≤2.695:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (by norm_num) d0 d1
  · intro a h
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.04) (C:=1.3475) (by norm_num) (by norm_num) (by native_decide) h
  · intro a ha hi
    by_cases low : a≤0.94
    · linarith only [low,Real.sin_le ha,Real.pi_lt_d6]
    by_cases high : 1.072≤a
    · linarith only [high,Real.sin_le_one a,Real.pi_lt_d6]
    have inc:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤a by linarith only [ha,Real.pi_pos])
      (show 1.072≤Real.pi/2 by linarith only [Real.pi_gt_d2]) (le_of_not_ge high)
    have ok : Exact.Interval.RationalTrig.checkSinRadian (1072/1000) (-1) (879/1000)=true:=by native_decide
    have val:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ ok).2
    norm_num only [Rat.cast_ofNat,Rat.cast_div] at val
    linarith only [inc,val,le_of_not_ge low,Real.pi_lt_d6]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def weightedFace (x y : Fin D.m) (f : D.Face) :=
  area f upperRadius+0.58*angleAt x f+(-0.08)*angleAt y f

def baseFace (x y : Fin D.m) (f : D.Face) : ℝ :=
  1.2995+(if f∈B16.StarFaceGeometry.star D.center x then 0.676 else 0)+(if f∈B16.StarFaceGeometry.star D.center y then -0.0828 else 0)+
    (if f∈bothDeep D x y then 0.0195 else 0)

theorem base_price (hU : D.rho≤upperRadius) (x y : Fin D.m) (f : D.Face) :
    weightedFace D x y f≤baseFace D x y f:=by
  by_cases hx : x∈f.val <;> by_cases hy : y∈f.val
  · have paid:=Classification.B16Profile.SixteenProfile.TrianglePrices.positive_negative D hU x y f hx hy
    simpa [weightedFace,baseFace,bothDeep,hx,hy] using (show weightedFace D x y f≤1.2995+0.676+(-0.0828)+0.0195 by
      dsimp only [weightedFace];linarith only [paid])
  · have ay : angleAt y f=0:=by simp [angleAt,hy]
    have c:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.58) (C:=1.9755) (s:=0.58) (cap:=1.9755)
      (by norm_num) (by norm_num) (by native_decide) (angle_domain hx)
    simp [baseFace,weightedFace,bothDeep,hx,hy,ay]
    linarith only [c,Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU f hx]
  · have ax : angleAt x f=0:=by simp [angleAt,hx]
    have c:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.08) (C:=1.2167) (s:=-0.08) (cap:=1.2167)
      (by norm_num) (by norm_num) (by native_decide) (angle_domain hy)
    simp [baseFace,weightedFace,bothDeep,hx,hy,ax]
    linarith only [c,Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU f hy]
  · have ax : angleAt x f=0:=by simp [angleAt,hx]
    have ay : angleAt y f=0:=by simp [angleAt,hy]
    simp [baseFace,weightedFace,bothDeep,hx,hy,ax,ay]
    linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU f (f.labels_mem 0),(ten_supports (angle_domain (f.labels_mem 0))).1]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem marked_pair (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size) {x y : Fin M.diagram.m}
    (dx : x∈deepSites M.diagram.center) (hit : x∈(P.insideFace i).val) (away : y∉(P.insideFace i).val) :
    weightedFace M.diagram x y (P.insideFace i)+collarDue M.diagram (P.outsideFace i)≤2.695:=by
  let D:=M.diagram
  have endpt (j : Fin P.size) : P.vertex j∉({x}:Finset (Fin D.m)):=by
    intro h
    have e:=Finset.mem_singleton.mp h
    exact (Finset.mem_sdiff.mp dx).2 (e ▸ (Finset.mem_inter.mp (P.vertex_mem j)).2)
  have count : ((P.insideFace i).val∩{x}).card=1:=by rw [Finset.inter_singleton_of_mem hit,Finset.card_singleton]
  have pair:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i {x} (p:=1/2) (q:=0.58)
    (endpt i) (endpt _) count (fun _=>five_pair)
  have none : angleAt y (P.insideFace i)=0:=by simp [angleAt,away]
  simpa only [weightedFace,collarDue,sector,Finset.sum_singleton,none,mul_zero,add_zero] using pair

end
end DiskCovering.N30.Lower.B18.TwoEars
