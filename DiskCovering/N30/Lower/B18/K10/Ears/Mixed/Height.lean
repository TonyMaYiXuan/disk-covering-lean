module

public import DiskCovering.N30.Lower.B18.Fans.Three.Metric
public import DiskCovering.N30.Lower.B18.Fans.Three.Witness

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedHeight
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)
open Fans.Three.B18Actual.ThreeFanFrame Fans.Three.B18Actual.ThreeFanWitness
noncomputable section

private theorem projection (e U V : Point) (unit : sqNorm e=1) :
    (coords e U).2-(coords e V).2≤length (vsub U V):=by
  let d:=vsub U V
  have z : ((coords e d).1)^2+((coords e d).2)^2=(length d)^2:=by
    rw [length_sq,←norm_coords e unit d];rfl
  by_cases p : 0≤(coords e d).2
  · have lim: (coords e d).2≤length d:=(sq_le_sq₀ p (length_nonneg _)).mp (by nlinarith only [z,sq_nonneg (coords e d).1])
    dsimp only [d] at lim; rw [sub_coords] at lim; exact lim
  · have lim : (coords e d).2≤length d:=(le_of_not_ge p).trans (length_nonneg _)
    dsimp only [d] at lim; rw [sub_coords] at lim; exact lim

/-- The actual three unit rods of a face control the projection along every
unit direction. The two adjacent SOO faces may have different witnesses. -/
theorem projected {D E S W : Point} (e : Point) (unit : sqNorm e=1)
    (wd : sqDist W D≤1) (we : sqDist W E≤1) (ws : sqDist W S≤1) :
    (coords e S).2-(coords e (middle D E)).2≤1+Real.sqrt (1-sqDist D E/4):=by
  have a:=projection e S W unit
  have b:=projection e W (middle D E) unit
  have left:length (vsub S W)≤1:=by
    apply (sq_le_sq₀ (length_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
    rw [length_sq,one_pow]
    calc
      sqNorm (vsub S W)=sqDist W S:=by dsimp [sqNorm,vsub,sqDist];ring
      _≤1:=ws
  have rods:=(endpoint (U:=1) (by simpa using wd) (by simpa using we)).1
  have h:(length (vsub W (middle D E)))^2≤1-sqDist D E/4:=by
    dsimp only [offset,legSq] at rods;nlinarith only [rods]
  have right : length (vsub W (middle D E))≤Real.sqrt (1-sqDist D E/4):=by
    apply (sq_le_sq₀ (length_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt ((sq_nonneg _).trans h)]
  linarith only [a,b,left,right]

theorem shared {A B C S X Y : Point} (F : Frame A C S)
    (xa : sqDist X A≤1) (xb : sqDist X B≤1) (xs : sqDist X S≤1)
    (yb : sqDist Y B≤1) (yc : sqDist Y C≤1) (ys : sqDist Y S≤1) :
    let hB:=(coords F.e B).2+F.c
    2*F.a*hB=cross A C-cross A B-cross B C ∧
      F.h≤1+hB/2+min (Real.sqrt (1-sqDist A B/4)) (Real.sqrt (1-sqDist B C/4)):=by
  have mid (U V : Point) : (coords F.e (middle U V)).2=((coords F.e U).2+(coords F.e V).2)/2:=by
    dsimp [coords,cross,middle];ring
  have x:=projected F.e F.unit xa xb xs
  have y:=projected F.e F.unit yb yc ys
  rw [mid,F.left,F.shell] at x
  rw [mid,F.right,F.shell] at y
  dsimp only at x y ⊢
  refine ⟨?_,?_⟩
  · rw [←cross_coords F.e F.unit A C,←cross_coords F.e F.unit A B,←cross_coords F.e F.unit B C,
      F.left,F.right]
    dsimp [cross];ring
  · rcases le_total (Real.sqrt (1-sqDist A B/4)) (Real.sqrt (1-sqDist B C/4)) with a|b
    · rw [min_eq_left a];linarith only [x]
    · rw [min_eq_right b];linarith only [y]

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedHeight
