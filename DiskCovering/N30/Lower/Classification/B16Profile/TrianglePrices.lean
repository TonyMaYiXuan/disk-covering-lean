module

public import DiskCovering.N30.Lower.Classification.B16Profile.LabelArc
public import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Caps
meta import DiskCovering.N30.Lower.Classification.B16Profile.LabelArc
meta import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Caps

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.TrianglePrices
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelPrices
noncomputable section

def Supports (q c : ℝ) := ∀ a∈Set.Icc 0 Real.pi,faceSupport a+q*a≤c

private theorem support (q c : ℚ) (ok : check q c 18 0 3.142=true) : Supports q c :=
  fun _ hx=>B17Profile.Ten.SeventeenProfile.ChordPrices.scalar rfl rfl ok hx

theorem pair58 : PairPaid 0.58 2.5112 := by simpa using paid 0.58 2.5112 (by native_decide) (by native_decide)
theorem pairNeg : PairPaid (-0.08) 1.8715 := by simpa using paid (-0.08) 1.8715 (by native_decide) (by native_decide)
theorem pair64 : PairPaid 0.64 2.5734 := by simpa using paid 0.64 2.5734 (by native_decide) (by native_decide)
theorem pair39 : PairPaid 0.39 2.3186 := by simpa using paid 0.39 2.3186 (by native_decide) (by native_decide)

theorem s64 : Supports 0.64 2.0542 := by simpa using support 0.64 2.0542 (by native_decide)
theorem s39 : Supports 0.39 1.7381 := by simpa using support 0.39 1.7381 (by native_decide)
theorem s0 : Supports 0 1.2991 := by simpa using support 0 1.2991 (by native_decide)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def Two (v w cap : ℝ) (x y : Fin D.m) := ∀ f : D.Face,x∈f.val → y∈f.val →
  area f upperRadius+v*angleAt x f+w*angleAt y f≤cap

def Three (a b c cap : ℝ) (x y z : Fin D.m) := ∀ f : D.Face,x∈f.val → y∈f.val → z∈f.val →
  area f upperRadius+a*angleAt x f+b*angleAt y f+c*angleAt z f≤cap

theorem face_sum {x y z : Fin D.m} {f : D.Face} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (fx : x∈f.val) (fy : y∈f.val) (fz : z∈f.val) :
    angleAt x f+angleAt y f+angleAt z f=Real.pi := by
  have e:=face_vertices_of_three D.normalizedCover f xy xz yz fx fy fz
  have s:=face_angles D f
  rw [e] at s
  simpa [xy,xz,yz,add_assoc] using s

theorem swap {a b C : ℝ} {x y : Fin D.m} (T : Two D a b C x y) : Two D b a C y x := by
  intro f ymem xmem
  linarith only [T f xmem ymem]

theorem positive_negative (hU : D.rho≤upperRadius) (x y : Fin D.m) : Two D 0.58 (-0.08) 1.9122 x y := by
  intro f xmem ymem
  have xcap:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=58/89) (C:=2.0697) (s:=58/89) (cap:=2.0697)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain xmem)
  have ycap:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-8/11) (C:=0.6362) (s:=-8/11) (cap:=0.6362)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain ymem)
  linarith only [B17Profile.Marked.SeventeenProfile.scaled_face D hU f xmem,B17Profile.Marked.SeventeenProfile.scaled_face D hU f ymem,xcap,ycap]

theorem two_negative (hU : D.rho≤upperRadius) {x y : Fin D.m} (xy : x≠y) : Two D (-0.08) (-0.08) 1.133 x y := by
  intro f xmem ymem
  obtain ⟨z,hz,total⟩:=remaining D.normalizedCover xmem ymem xy
  have cap:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.08) (C:=1.3842) (s:=0.08) (cap:=1.3842)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain hz)
  linarith only [cap,B17Profile.Marked.SeventeenProfile.scaled_face D hU f hz,total,Real.pi_gt_d6]

theorem center577 (hU : D.rho≤upperRadius) {x y z : Fin D.m} (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    Three D 0.58 (-0.08) (-0.08) 1.8296 x y z := by
  intro f fx fy fz
  have cap:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.66) (C:=2.0808) (s:=0.66) (cap:=2.0808)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain fx)
  linarith only [cap,B17Profile.Marked.SeventeenProfile.scaled_face D hU f fx,face_sum D xy xz yz fx fy fz,Real.pi_gt_d6]

theorem positive_pair (hU : D.rho≤upperRadius) {x y : Fin D.m} (xy : x≠y) : Two D 0.64 0.39 2.4574 x y := by
  intro f xmem ymem
  obtain ⟨z,hz,total⟩:=remaining D.normalizedCover xmem ymem xy
  have capx:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=25/42) (C:=1.9953) (s:=25/42) (cap:=1.9953)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain xmem)
  have capz:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-39/58) (C:=0.6794) (s:=-39/58) (cap:=0.6794)
    (by norm_num) (by norm_num) (by native_decide) (angle_domain hz)
  linarith only [total,capx,capz,B17Profile.Marked.SeventeenProfile.scaled_face D hU f xmem,B17Profile.Marked.SeventeenProfile.scaled_face D hU f hz,Real.pi_lt_d6]

theorem with_zero (hU : D.rho≤upperRadius) {a C : ℝ} (S : Supports a C) (x y : Fin D.m) :
    Two D a 0 C x y := by
  intro f fx fy
  linarith only [S _ (angle_domain fx),B17Profile.Marked.SeventeenProfile.scaled_face D hU f fx]

theorem center567 (hU : D.rho≤upperRadius) {x y z : Fin D.m} (xy : x≠y) :
    Three D 0.64 0.39 0 2.4574 x y z := by
  intro f hx hy _
  linarith only [positive_pair D hU xy f hx hy]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.TrianglePrices
