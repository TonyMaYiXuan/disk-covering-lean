module

public import DiskCovering.N30.Lower.B17.Mothers.OneEarFaces
public import DiskCovering.N30.Lower.B18.Lenses.Pair.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarMirror
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
noncomputable section

def along (a w z : Point) : ℝ := (a.1-w.1)*(z.1-a.1)+(a.2-w.2)*(z.2-a.2)
def perpendicular (a w z : Point) : ℝ := (a.1-w.1)*(z.2-a.2)-(a.2-w.2)*(z.1-a.1)

/-- Reflection in the line joining a true switch to its face witness. -/
def image (a w z : Point) : Point :=
  let c:=2*perpendicular a w z/sqDist a w
  (z.1+c*(a.2-w.2),z.2-c*(a.1-w.1))

theorem basis (a w z : Point) : (along a w z)^2+(perpendicular a w z)^2=sqDist a w*sqDist z a := by
  unfold along perpendicular sqDist;ring

private theorem first (a w z : Point) :
    (a.1-w.1)*along a w z-(a.2-w.2)*perpendicular a w z=sqDist a w*(z.1-a.1) := by
  unfold along perpendicular sqDist;ring

private theorem second (a w z : Point) :
    (a.2-w.2)*along a w z+(a.1-w.1)*perpendicular a w z=sqDist a w*(z.2-a.2) := by
  unfold along perpendicular sqDist;ring

theorem preserves (a w u v : Point) (nz : sqDist a w≠0) : sqDist (image a w u) (image a w v)=sqDist u v := by
  unfold image
  dsimp only
  unfold sqDist perpendicular at *
  field_simp [nz]
  ring

theorem exchanges (a w x o : Point) (nz : sqDist a w≠0) (distinct : x≠o)
    (equalAtSwitch : sqDist a x=sqDist a o) (equalAtWitness : sqDist w x=sqDist w o) :
    image a w x=o := by
  have ax:along a w x=along a w o:=by
    unfold along sqDist at *;nlinarith only [equalAtSwitch,equalAtWitness]
  have radii:sqDist x a=sqDist o a:=by unfold sqDist at equalAtSwitch ⊢;nlinarith only [equalAtSwitch]
  have signed:(perpendicular a w x)^2=(perpendicular a w o)^2:=by
    have p:=basis a w x;rw [radii,ax] at p;linarith only [p,basis a w o]
  have notSame : perpendicular a w x≠perpendicular a w o:=by
    intro h
    apply distinct
    apply Prod.ext
    · have lx:=first a w x;rw [ax,h] at lx
      have e:=mul_left_cancel₀ nz (lx.symm.trans (first a w o));linarith only [e]
    · have ly:=second a w x;rw [ax,h] at ly
      have e:=mul_left_cancel₀ nz (ly.symm.trans (second a w o));linarith only [e]
  have neg:perpendicular a w x= -perpendicular a w o:=by
    have h:(perpendicular a w x-perpendicular a w o)*(perpendicular a w x+perpendicular a w o)=0:=by
      nlinarith only [signed]
    have n:perpendicular a w x+perpendicular a w o=0:=(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr notSame)
    linarith only [n]
  have opposite : perpendicular a w x+perpendicular a w o=0:=by linarith only [neg]
  apply Prod.ext
  · change x.1+(2*perpendicular a w x/sqDist a w)*(a.2-w.2)=o.1
    field_simp [nz]
    linear_combination -(first a w x) + (first a w o) +
      (a.1-w.1)*ax + (a.2-w.2)*opposite
  · change x.2-(2*perpendicular a w x/sqDist a w)*(a.1-w.1)=o.2
    field_simp [nz]
    linear_combination -(second a w x) + (second a w o) +
      (a.2-w.2)*ax - (a.1-w.1)*opposite

theorem original {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (i : Fin D.B) (f : D.Face)
    (left : O D i∈f.val) (right : O D (N D i)∈f.val)
    (nz : sqDist (D.boundary.switch i) (D.witness f)≠0) (q : Point) :
    sqDist (image (D.boundary.switch i) (D.witness f) q) (D.center (O D (N D i)))=
      sqDist q (D.center (O D i)) := by
  let A:=D.boundary.switch i
  let W:=D.witness f
  have sw:=exchanges A W (D.center (O D i)) (D.center (O D (N D i))) nz
    (D.distinct.ne (boundary_labels D i).2.2) (D.boundary.switch_equidistant i) (D.witness_equal_distance f left right)
  rw [←sw]
  exact preserves A W q _ nz

end
end DiskCovering.N30.Lower.B17.Ears.EarMirror
