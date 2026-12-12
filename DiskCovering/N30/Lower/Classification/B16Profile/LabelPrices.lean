module

public import DiskCovering.N30.Lower.Classification.B16Profile.LabelArc
public import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Caps
meta import DiskCovering.N30.Lower.Classification.B16Profile.LabelArc
meta import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Caps

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelPrices
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile
noncomputable section

/-- An original triangle charged at two specified, distinct vertices. -/
def FacePaid (u v c : ℝ) : Prop :=
  ∀ {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R), D.rho≤upperRadius →
  ∀ {x y : Fin D.m}, x≠y → (f : D.Face) → x∈f.val → y∈f.val →
    area f upperRadius+u*angleAt x f+v*angleAt y f≤c

/-- The endpoints contribute degree minus two paired DSS faces each. The middle
site contributes degree minus four. Each deep edge pays its two original DDS. -/
structure Row (kx ky kz : ℕ) where
  wx : ℝ
  wy : ℝ
  wz : ℝ
  ax : ℝ
  ay : ℝ
  az : ℝ
  dxy : ℝ
  dyz : ℝ
  px : PairPaid wx ax
  py : PairPaid wy ay
  pz : PairPaid wz az
  xy : FacePaid wx wy dxy
  yz : FacePaid wy wz dyz
  strict : 16*2.59+((kx:ℝ)-2)*ax+((ky:ℝ)-4)*ay+((kz:ℝ)-2)*az+2*(dxy+dyz) <
    2*Real.pi*(9.79+0.664+wx+wy+wz)

theorem arc {s cap : ℝ} (w c : ℚ) (hw : (w:ℝ)=s) (hc : (c:ℝ)=cap)
    (a : check ((w-0.664)/2) (c/2) 18 0 3.142=true)
    (b : obtuseCheck w c 18 0 1.571=true) : PairPaid s cap := hw ▸ hc ▸ paid w c a b

private theorem plain {s cap : ℝ} {q C : ℚ} (hs : (q:ℝ)=s) (hc : (C:ℝ)=cap)
    (yes : check q C 18 0 3.142=true) {a : ℝ} (mem : a∈Set.Icc 0 Real.pi) :
    faceSupport a+s*a≤cap := B17Profile.Ten.SeventeenProfile.ChordPrices.scalar hs hc yes mem

theorem single_left {u c : ℝ} {q C : ℚ} (hs : (q:ℝ)=u) (hc : (C:ℝ)=c)
    (yes : check q C 18 0 3.142=true) : FacePaid u 0 c := by
  intro n R D hU x y xy f hx hy
  linarith only [B17Profile.Marked.SeventeenProfile.scaled_face D hU f hx,plain hs hc yes (angle_domain hx)]

theorem swap {u v c : ℝ} (p : FacePaid u v c) : FacePaid v u c := by
  intro n R D hU x y xy f hx hy
  linarith only [p D hU (Ne.symm xy) f hy hx]

theorem left567 : FacePaid 0.772 0.191 2.447 := by
  intro n R D hU x y xy f hx hy
  obtain ⟨z,hz,sum⟩:=remaining D.normalizedCover hx hy xy
  have px:=plain (s:=0.664) (cap:=2.087) (q:=0.664) (C:=2.087)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain hx)
  have pz:=plain (s:=-1.528) (cap:=0.140) (q:=-1.528) (C:=0.140)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain hz)
  linarith only [px,pz,B17Profile.Marked.SeventeenProfile.scaled_face D hU f hx,B17Profile.Marked.SeventeenProfile.scaled_face D hU f hz,sum,Real.pi_lt_d6]

theorem right567 : FacePaid 0.191 (-0.193) 1.330 := by
  intro n R D hU x y xy f hx hy
  have px:=plain (s:=0.382) (cap:=1.729) (q:=0.382) (C:=1.729)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain hx)
  have py:=plain (s:=-0.386) (cap:=0.924) (q:=-0.386) (C:=0.924)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain hy)
  linarith only [px,py,B17Profile.Marked.SeventeenProfile.scaled_face D hU f hx,B17Profile.Marked.SeventeenProfile.scaled_face D hU f hy]

theorem left657 : FacePaid 0.650 0.657 2.752 := by
  intro n R D hU x y xy f hx hy
  obtain ⟨z,hz,sum⟩:=remaining D.normalizedCover hx hy xy
  have py:=plain (s:=7/12) (cap:=1.981) (q:=7/12) (C:=1.981)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain hy)
  have pz:=plain (s:=-(25/38)) (cap:=0.692) (q:=-(25/38)) (C:=0.692)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain hz)
  linarith only [py,pz,B17Profile.Marked.SeventeenProfile.scaled_face D hU f hy,B17Profile.Marked.SeventeenProfile.scaled_face D hU f hz,sum,Real.pi_lt_d6]

noncomputable def row567 : Row 5 6 7 where
  wx := 0.772
  wy := 0.191
  wz := -0.193
  ax := 2.717
  ay := 2.128
  az := 1.773
  dxy := 2.447
  dyz := 1.330
  px := arc (0.772) 2.717 (by norm_num) (by norm_num) (by native_decide) (by native_decide)
  py := arc (0.191) 2.128 (by norm_num) (by norm_num) (by native_decide) (by native_decide)
  pz := arc (-0.193) 1.773 (by norm_num) (by norm_num) (by native_decide) (by native_decide)
  xy := left567
  yz := right567
  strict := by linarith only [Real.pi_gt_d6]

noncomputable def row576 : Row 5 7 6 where
  wx := 0.664
  wy := 0
  wz := 0.318
  ax := 2.600
  ay := 1.946
  az := 2.250
  dxy := 2.090
  dyz := 1.656
  px := arc (0.664) 2.600 (by norm_num) (by norm_num) (by native_decide) (by native_decide)
  py := fun _ lo hi => DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.ear_pair lo hi
  pz := arc (0.318) 2.250 (by norm_num) (by norm_num) (by native_decide) (by native_decide)
  xy := single_left (q:=0.664) (C:=2.090) (by norm_num) (by norm_num) (by native_decide)
  yz := swap (single_left (q:=0.318) (C:=1.656) (by norm_num) (by norm_num) (by native_decide))
  strict := by linarith only [Real.pi_gt_d6]

noncomputable def row657 : Row 6 5 7 where
  wx := 0.650
  wy := 0.657
  wz := 0
  ax := 2.586
  ay := 2.593
  az := 1.946
  dxy := 2.752
  dyz := 2.080
  px := arc (0.650) 2.586 (by norm_num) (by norm_num) (by native_decide) (by native_decide)
  py := arc (0.657) 2.593 (by norm_num) (by norm_num) (by native_decide) (by native_decide)
  pz := fun _ lo hi => DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.ear_pair lo hi
  xy := left657
  yz := single_left (q:=0.657) (C:=2.080) (by norm_num) (by norm_num) (by native_decide)
  strict := by linarith only [Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelPrices
