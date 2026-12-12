module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.BoundGeometry
public import DiskCovering.N30.Lower.B18.Fans.Three.Feet
public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Sites
meta import DiskCovering.N30.Lower.B18.K10.ShellGeometry.BoundGeometry
meta import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Sites

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddle
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars
open K9.Shell.Ears.TwoEars.Fan TwoEars.Fan Fans.Three.B18Actual.ThreeFanOriginal Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanFeet Fans.Three.B18Actual.ThreeFanBounds ShellGeometry.B18Actual.TenShellProjection
open scoped BigOperators

abbrev Index:=Fin 114
def lo (i : Index):ℚ:=3.585+i.val/200
def hi (r : ℚ) (i : Index):=min (lo i+0.005) (r+2)
def bill (r : ℚ) (i k : Index):ℚ:=
  let a:=foot (root (hi r i*hi r k))
  2*a+min (2*a) (ShellGeometry.B18Actual.TenShellShadow.upper (r+1) (lo i)+ShellGeometry.B18Actual.TenShellShadow.upper (r+1) (lo k))
def book (r budget : ℚ) : Bool:=decide (∀i k : Index,lo i≤r+2→lo k≤r+2→bill r i k≤budget)
theorem book_spec {r budget : ℚ} (h : book r budget = true) {i k : Index}
    (hi : lo i ≤ r + 2) (hk : lo k ≤ r + 2) : bill r i k ≤ budget := by
  unfold book at h
  exact of_decide_eq_true h i k hi hk
set_option maxRecDepth 30000 in
theorem paid : book 2.05 0.668=true ∧ book 2.15 0.715=true:=by native_decide

noncomputable section
theorem interval {x : ℝ} {r : ℚ} (bot:3.585≤x) (radius:x≤(r:ℝ)+2) (lim:r≤2.15) :
    ∃j : Index,(lo j:ℝ)≤x ∧ x≤(hi r j:ℝ):=by
  let i:=⌊200*(x-3.585)⌋₊
  have left:(i:ℝ)≤200*(x-3.585):=Nat.floor_le (by linarith)
  have right:200*(x-3.585)<(i:ℝ)+1:=Nat.lt_floor_add_one _
  have rmax:(r:ℝ)≤2.15:=(Rat.cast_le.mpr lim).trans (by norm_num)
  have h:(i:ℝ)<114:=by linarith only [left,radius,rmax]
  refine ⟨⟨i,by exact_mod_cast h⟩,?_,?_⟩
  · dsimp [lo];push_cast;linarith only [left]
  · rw [hi,Rat.cast_min];apply le_min _ (by simpa using radius)
    dsimp [lo];push_cast;linarith only [right]

theorem bound {r q : ℚ} (quotes : book r q=true) (lim:r≤2.15) {x y t u v : ℝ}
    (xlo:3.585≤x) (ylo:3.585≤y) (xhi:x≤(r:ℝ)+2) (yhi:y≤(r:ℝ)+2)
    (a : K9.Shell.Ears.TwoEars.Fan.Single.Foot (Real.sqrt (x*y)) u) (b : K9.Shell.Ears.TwoEars.Fan.Single.Foot (Real.sqrt (x*y)) v)
    (small : t≤2*v) (middle:t≤Proof.Obstruction.TwoCircleObstruction.halfAngle ((r:ℝ)+1) x+Proof.Obstruction.TwoCircleObstruction.halfAngle ((r:ℝ)+1) y) :
    2*u+t≤(q:ℝ):=by
  obtain ⟨i,il,ih⟩:=interval xlo xhi lim
  obtain ⟨k,kl,kh⟩:=interval ylo yhi lim
  have maxMean:Real.sqrt (x*y)≤(root (hi r i*hi r k):ℝ):=by
    apply root_upper;push_cast;exact mul_le_mul ih kh (by linarith only [ylo]) (by linarith only [xlo,ih])
  have il' : lo i ≤ r + 2 := Rat.cast_le.mp (show ((lo i : ℚ) : ℝ) ≤ ((r + 2 : ℚ) : ℝ) by rw [Rat.cast_add]; norm_num; exact il.trans xhi)
  have kl' : lo k ≤ r + 2 := Rat.cast_le.mp (show ((lo k : ℚ) : ℝ) ≤ ((r + 2 : ℚ) : ℝ) by rw [Rat.cast_add]; norm_num; exact kl.trans yhi)
  have price:=book_spec quotes il' kl'
  have aa:=toe a maxMean
  have bb:=toe b maxMean
  have M:=middle.trans (add_le_add (by simpa using (ShellGeometry.B18Actual.TenShellShadow.bound (w:=r+1) il))
                                 (by simpa using (ShellGeometry.B18Actual.TenShellShadow.bound (w:=r+1) kl)))
  have C : t≤(min (2*foot (root (hi r i*hi r k))) (ShellGeometry.B18Actual.TenShellShadow.upper (r+1) (lo i)+ShellGeometry.B18Actual.TenShellShadow.upper (r+1) (lo k)):ℚ):=by
    rw [Rat.cast_min];refine le_min ?_ (by exact_mod_cast M);push_cast;linarith only [bb,small]
  have total:((bill r i k):ℝ)≤q:=by exact_mod_cast price
  dsimp only [bill] at total
  push_cast at total C
  linarith only [aa,C,total]

variable {n : Nat} (D : RadialStrictVoronoiCover n radius)
theorem true_turn (i : Fin D.B) :
    let A:=point D i 0;let B:=point D i 1;let C:=point D i 2;let E:=point D i 3
    ∃ e u v : ℝ,K9.Shell.Ears.TwoEars.Fan.Single.Foot (meanRadius A E) e ∧ K9.Shell.Ears.TwoEars.Fan.Single.Foot (meanRadius B C) u ∧ K9.Shell.Ears.TwoEars.Fan.Single.Foot (meanRadius B C) v ∧
      DiskCovering.Geometry.Basic.SignedAngle.value B C≤2*v ∧ DiskCovering.Geometry.Basic.SignedAngle.value A B+DiskCovering.Geometry.Basic.SignedAngle.value B C+DiskCovering.Geometry.Basic.SignedAngle.value C E≤2*e+2*u+DiskCovering.Geometry.Basic.SignedAngle.value B C:=by
  have U:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨a,b,one,ap,bp,ac,bc,af,bf⟩:=chart D i 0 U
  obtain ⟨c,d,two,cp,dp,cc,dc,cf,df⟩:=chart D i 1 U
  obtain ⟨e,f,three,ep,fp,ec,fc,ef,ff⟩:=chart D i 2 U
  refine ⟨|(f-a)/2|,|(e-b)/2|,|(d-c)/2|,paired ap fp (by convert ac using 1; norm_num) (by convert fc using 1; norm_num) af ff,
    paired bp ep (by convert bc using 1; norm_num) (by convert ec using 1; norm_num) bf ef,paired cp dp (by convert cc using 1; norm_num) (by convert dc using 1; norm_num) cf df,?_,?_⟩
  · rw [two];linarith only [le_abs_self ((d-c)/2)]
  · rw [one,two,three];linarith only [le_abs_self ((f-a)/2),neg_le_abs ((e-b)/2)]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddle
