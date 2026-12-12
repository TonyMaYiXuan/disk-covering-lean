module

public import DiskCovering.N30.Lower.B18.Planar.Radial.BandData
public import DiskCovering.N30.Lower.B18.Lenses.Disk
meta import DiskCovering.N30.Lower.B18.Planar.Radial.BandData
meta import DiskCovering.N30.Lower.B18.Lenses.Disk

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialSite
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Lenses.B18Actual.LensCells DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialBand DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

/-- The primary endpoints have three real legs to the same shell, and
the outer endpoints have five. Their integer lifts specify the real anchor order. -/
structure Four where
  site : Nat
  left : End
  first : End
  last : End
  right : End

def within (M : Matrix) (i j : End) := decide (upper M i j<500000 ∧ upper M j i<500000)
def aligns (M : Matrix) (f : Four) :=
  within M f.first f.left && within M f.first f.last && within M f.first f.right
def paid (M : Matrix) (f : Four) (q : Nat × Nat) :=
  let x : ℤ:=1000*q.1
  let y : ℤ:=1000*q.2
  decide (2*x<lower M f.first f.last ∨ 2*y<lower M f.left f.right ∨
    x+y<lower M f.left f.last ∨ x+y<lower M f.first f.right)

def checkAt (fs : List (List Nat)) (M : Matrix) (f : Four) :=
  let three:=K8.B18Actual.EightPath.reaches fs f.site 3
  let five:=K8.B18Actual.EightPath.reaches fs f.site 5
  decide (f.first.pin.val∈three ∧ f.last.pin.val∈three ∧ f.left.pin.val∈five ∧ f.right.pin.val∈five) &&
    (aligns M f && maxima.toList.all (paid M f))

def original (fs : List (List Nat)) (f : Four) := checkAt fs (Lenses.B18Actual.LensWindows.closed fs) f

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n Root.radius} {fs : List (List Nat)}

private theorem covered_bin (z q : Point) (unit : sqNorm q=1) (bound : length (vsub z q)≤3*upperRadius) :
    ∃i : Fin 336,(DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialBand.radius (i.val+88):ℝ)≤length z ∧ length z≤(DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialBand.radius (i.val+88+1):ℝ) := by
  have norm : length q=1:=by unfold length;rw [unit,Real.sqrt_one]
  have hi:=length_vsub_triangle z q (0,0)
  have lo:=length_vsub_triangle q z (0,0)
  rw [length_vsub_zero,length_vsub_zero,norm] at hi lo
  rw [length_vsub_swap q z] at lo
  let k : Nat:=⌊256*length z⌋₊
  have kl : (k:ℝ)≤256*length z:=Nat.floor_le (mul_nonneg (by norm_num) (length_nonneg z))
  have kh : 256*length z<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have root : upperRadius=(218039432/1000000000:ℝ):=by norm_num [upperRadius,upperRadiusQ]
  rw [root] at bound
  have A : (88:ℝ)≤k:=by
    by_contra h
    have hk : k<88:=by exact_mod_cast lt_of_not_ge h
    have hk' : (k:ℝ)≤87:=by exact_mod_cast Nat.le_pred_of_lt hk
    linarith
  have B : (k:ℝ)<424:=by linarith
  have a : 88≤k:=by exact_mod_cast A
  have b : k<424:=by exact_mod_cast B
  refine ⟨⟨k-88,by omega⟩,?_⟩
  change (DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialBand.radius (k-88+88):ℝ)≤length z ∧ length z≤(DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialBand.radius (k-88+88+1):ℝ)
  rw [Nat.sub_add_cancel a]
  push_cast [DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialBand.radius]
  constructor <;> linarith

theorem excludes_at (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (M : Matrix)
    (limits : ∀i j : Fin 18,(F.phase j-F.phase i)*1000000≤(Exact.Root.IntegerDifferenceClosure.matrixGet Lenses.B18Actual.LensWindows.scale M i j:ℝ))
    (f : Four) (ok : checkAt fs M f=true) : False := by
  let z:=F.measure.point f.site
  let phase (e : End) := F.phase e.pin+(e.turns:ℝ)
  obtain ⟨rods,angles⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨align,negative⟩:=Bool.and_eq_true_iff.mp angles
  obtain ⟨nearL,nearR,farL,farR⟩:=of_decide_eq_true rods
  have pin (e : End) : F.measure.point e.pin.val=boundaryPoint (phase e):=by
    dsimp only [phase]; rw [boundaryPoint_int_shift, F.pins]
  have dist (e : End) (k : Nat) (path : e.pin.val∈K8.B18Actual.EightPath.reaches fs f.site k) :
      length (vsub z (boundaryPoint (phase e)))≤(k:ℝ)*upperRadius := by
    rw [←pin]
    exact (K8.B18Actual.EightPath.distance F.measure V.radius_nonneg _ _ _ path).trans
      (mul_le_mul_of_nonneg_left (V.rho_lt.trans radius_lt_upperRadius).le (by positivity))
  have charge (e : End) (k : Nat) (path : e.pin.val∈K8.B18Actual.EightPath.reaches fs f.site k) :
      sqDist z (boundaryPoint (phase e))≤((k:ℝ)*upperRadius)^2 := by
    change sqNorm (vsub z _)≤_
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) (dist e k path) _
  obtain ⟨j,bandHere⟩:=covered_bin z _ (boundaryPoint_sqNorm _) (dist f.first 3 nearL)
  let p:=bands.getD j.val (0,0)
  obtain ⟨both,found⟩:=Bool.and_eq_true_iff.mp (complete j)
  obtain ⟨narrow,wide⟩:=Bool.and_eq_true_iff.mp both
  obtain ⟨q,on,wider⟩:=List.any_eq_true.mp found
  have quoted : p.1≤q.1 ∧ p.2≤q.2 ∧ q.1+q.2<500:=of_decide_eq_true wider
  obtain ⟨i,ref⟩:=ray _ _ _ narrow z bandHere _ (charge _ 3 nearL)
  obtain ⟨k,r⟩:=ray _ _ _ narrow z bandHere _ (charge _ 3 nearR)
  obtain ⟨l,a⟩:=ray _ _ _ wide z bandHere _ (charge _ 5 farL)
  obtain ⟨h,b⟩:=ray _ _ _ wide z bandHere _ (charge _ 5 farR)
  have scal (t : Nat) : (angle t:ℝ)=(t:ℝ)/1000:=by simp [angle]
  simp only [scal] at ref r a b
  have qa : (p.1:ℝ)≤q.1:=by exact_mod_cast quoted.1
  have qb : (p.2:ℝ)≤q.2:=by exact_mod_cast quoted.2.1
  have small : (q.1:ℝ)+q.2<500:=by exact_mod_cast quoted.2.2
  have order : p.1≤p.2:=by
    have catalog : ∀e : Fin 336,(bands.getD e.val (0,0)).1≤(bands.getD e.val (0,0)).2:=by native_decide
    exact catalog j
  have orderR : (p.1:ℝ)≤p.2:=by exact_mod_cast order
  have half : (p.1:ℝ)/1000+p.2/1000<1/2:=by linarith
  have cap (a b : End) : 1000000*(phase b-phase a)≤(upper M a b:ℝ):=by
    have w:=limits a.pin b.pin
    dsimp [phase,upper]
    push_cast
    linarith only [w]
  have equal (a : End) (cut : within M f.first a=true) : |phase a-phase f.first|<1/2:=by
    obtain ⟨m,n⟩:=of_decide_eq_true cut
    have x : (upper M f.first a:ℝ)<500000:=by exact_mod_cast m
    have y : (upper M a f.first:ℝ)<500000:=by exact_mod_cast n
    exact abs_lt.mpr ⟨by linarith only [y,cap a f.first],by linarith only [x,cap f.first a]⟩
  obtain ⟨lr,last⟩:=Bool.and_eq_true_iff.mp align
  obtain ⟨first,middle⟩:=Bool.and_eq_true_iff.mp lr
  have ik:=common_lift ref r (by linarith : (p.1:ℝ)/1000+p.1/1000<1/2) (equal _ middle)
  have il:=common_lift ref a half (equal _ first)
  have ih:=common_lift ref b half (equal _ last)
  rw [←ik] at r
  rw [←il] at a
  rw [←ih] at b
  obtain ⟨o1,o2⟩:=abs_le.mp ref
  obtain ⟨r1,r2⟩:=abs_le.mp r
  obtain ⟨a1,a2⟩:=abs_le.mp a
  obtain ⟨b1,b2⟩:=abs_le.mp b
  have under (a b : End) : (lower M a b:ℝ)≤1000000*(phase b-phase a):=by
    simp only [lower,Int.cast_neg];linarith only [cap b a]
  have reject:=of_decide_eq_true (List.all_eq_true.mp negative q on)
  change 2*((1000:ℤ)*q.1)<_ ∨ 2*((1000:ℤ)*q.2)<_ ∨ (1000:ℤ)*q.1+1000*q.2<_ ∨ (1000:ℤ)*q.1+1000*q.2<_ at reject
  rcases reject with e|e|e|e
  · have x : 2*(1000*(q.1:ℝ))<(lower M f.first f.last:ℝ):=by exact_mod_cast e
    linarith only [x,under f.first f.last,o1,r2,qa]
  · have x : 2*(1000*(q.2:ℝ))<(lower M f.left f.right:ℝ):=by exact_mod_cast e
    linarith only [x,under f.left f.right,a1,b2,qb]
  · have x : 1000*(q.1:ℝ)+1000*q.2<(lower M f.left f.last:ℝ):=by exact_mod_cast e
    linarith only [x,under f.left f.last,a1,r2,qa,qb]
  · have x : 1000*(q.1:ℝ)+1000*q.2<(lower M f.first f.right:ℝ):=by exact_mod_cast e
    linarith only [x,under f.first f.right,o1,b2,qa,qb]

theorem excludes (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (f : Four) (ok : original fs f=true) : False :=
  excludes_at F (Lenses.B18Actual.LensWindows.closed fs) (Lenses.B18Actual.LensWindows.frame_bounds (V:=V) F) f ok

end
end DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialSite
