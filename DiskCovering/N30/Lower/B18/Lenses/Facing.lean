module

public import DiskCovering.N30.Lower.B18.Lenses.Pair.Angles
public import DiskCovering.Geometry.Radial.BoundaryTurn

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens
open Pair.B18Actual.PairLens (Inside Quote cosine flip_y localPoint separation sine)
open Root (radius)
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi

noncomputable section

theorem local_shift (m : ℝ) (n : Int) (z : Point) : localPoint (m+n) z=localPoint m z := by
  have periodic:=boundaryPoint_int_shift (-m) (-n)
  have same : boundaryPoint (-(m+n))=boundaryPoint (-m):=by
    rw [show -(m+(n:ℝ))= -m+((-n:Int):ℝ) by push_cast;ring]
    exact periodic
  have c:=congrArg Prod.fst same
  have s:=congrArg Prod.snd same
  dsimp only [boundaryPoint] at c s
  simp only [localPoint,rotatePoint,c,s]

def At (z : Point) (m t r : ℝ) :=
  Inside (localPoint m z).1 (localPoint m z).2 (cosine t) (sine t) r

private theorem facing (l r : Quote) (lok : l.check=true) (rok : r.check=true)
    (z w : Point) (a b t u : ℝ) (left : At z a t l.probe.radius)
    (right : At w b u r.probe.radius) (tl : (l.aperture:ℝ)≤t) (th : t≤1/4)
    (ul : (r.aperture:ℝ)≤u) (uh : u≤1/4) (dl : 2*(l.direction:ℝ)≤b-a)
    (dr : 2*(r.direction:ℝ)≤b-a) (half : b-a≤1/2) (cost : ℝ)
    (path : length (vsub w z)≤cost) (margin : cost<(l.probe.lower:ℝ)+r.probe.lower) : False := by
  let d:=(b-a)/2
  let m:=(a+b)/2
  have one : m-d=a:=by dsimp [m,d];ring
  have two : m+d=b:=by dsimp [m,d];ring
  refine separation m d z w (lo:=(l.probe.lower:ℝ)) (hi:=(r.probe.lower:ℝ)) ?_ ?_ path margin
  · rw [one]
    exact l.sound lok tl th (show (l.direction:ℝ)≤d by dsimp [d];linarith) (by dsimp [d];linarith) (flip_y left)
  · rw [two]
    exact r.sound rok ul uh (show (r.direction:ℝ)≤d by dsimp [d];linarith) (by dsimp [d];linarith) right

/-- Both possible orders on the circle use the same lower projections.
The integer removes the common wrap in the measured difference of midpoints. -/
theorem facing_wrapped (l r : Quote) (lok : l.check=true) (rok : r.check=true)
    (z w : Point) (a b t u : ℝ) (left : At z a t l.probe.radius)
    (right : At w b u r.probe.radius) (tl : (l.aperture:ℝ)≤t) (th : t≤1/4)
    (ul : (r.aperture:ℝ)≤u) (uh : u≤1/4) (n : Int)
    (dl : 2*(l.direction:ℝ)≤b-a-n) (dr : 2*(r.direction:ℝ)≤b-a-n)
    (el : 2*(l.direction:ℝ)≤1-(b-a-n)) (er : 2*(r.direction:ℝ)≤1-(b-a-n))
    (cost : ℝ) (path : length (vsub w z)≤cost) (margin : cost<(l.probe.lower:ℝ)+r.probe.lower) : False := by
  have R : At w (b+((-n:Int):ℝ)) u r.probe.radius:=by simpa only [At,local_shift] using right
  by_cases short : b-a-n≤1/2
  · exact facing l r lok rok z w a (b+((-n:Int):ℝ)) t u left R tl th ul uh
      (by push_cast;linarith) (by push_cast;linarith) (by push_cast;linarith) cost path margin
  · have L : At z (a+((1:Int):ℝ)) t l.probe.radius:=by simpa only [At,local_shift] using left
    exact facing r l rok lok w z (b+((-n:Int):ℝ)) (a+((1:Int):ℝ)) u t R L ul uh tl th
      (by push_cast;linarith) (by push_cast;linarith) (by push_cast;linarith) cost
      (by rw [length_vsub_swap];exact path) (by linarith only [margin])

end
end DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens
