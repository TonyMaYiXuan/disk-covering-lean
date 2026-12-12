module

public import DiskCovering.N29.Lower.Classification.AnnularScale
public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
public import DiskCovering.N29.Lower.Classification.OriginalFaces
public import DiskCovering.Geometry.Basic.TriangleChordAngles

@[expose] public section

/-! The common-circle angle parametrization used in each of the twelve
original central prices and ten SSO prices. The physical covering supplies
one radius for the three sides of the same nondegenerate triangle. -/
namespace DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle
open Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap sqNorm vsmul vsub)
open Geometry.UnitDiskVoronoi Geometry.Basic.VectorAngle Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot

noncomputable def corner (a b c : Point) := angle (vsub b a) (vsub c a)

private theorem sum_two_sines (a b : ℝ) :
    Real.sin (2*a)+Real.sin (2*b)=2*Real.sin (a+b)*Real.cos (a-b) := by
  rw [show 2*a=(a+b)+(a-b) by ring, show 2*b=(a+b)-(a-b) by ring]
  simp only [Real.sin_add, Real.sin_sub]
  ring

theorem sine_identity {a b c : ℝ} (sum : a+b+c=Real.pi) :
    Real.sin (2*a)+Real.sin (2*b)+Real.sin (2*c)=4*Real.sin a*Real.sin b*Real.sin c := by
  have C : c=Real.pi-(a+b) := by linarith only [sum]
  rw [sum_two_sines,Real.sin_two_mul,C,Real.sin_pi_sub,Real.cos_pi_sub,Real.cos_sub,Real.cos_add]
  ring

def Chart (a b c : Point) : Prop :=
  let A := corner a b c
  let B := corner b c a
  let C := corner c a b
  A+B+C=Real.pi ∧ ∃ R : ℝ, 0≤R ∧ R≤1 ∧
    sqDist b c=4*R^2*(Real.sin A)^2 ∧ sqDist c a=4*R^2*(Real.sin B)^2 ∧
    sqDist a b=4*R^2*(Real.sin C)^2 ∧
    triangleArea a b c=R^2*(Real.sin (2*A)+Real.sin (2*B)+Real.sin (2*C))/2

theorem of_circle {a b c o : Point} {R : ℝ} (lo : 0≤R) (hi : R≤1)
    (ha : sqDist a o=R^2) (hb : sqDist b o=R^2) (hc : sqDist c o=R^2)
    (nz : cross (vsub b a) (vsub c a)≠0) : Chart a b c := by
  have rotate (x y z : Point) : cross (vsub z y) (vsub x y)=cross (vsub y x) (vsub z x) := by dsimp [cross,vsub];ring
  have nzB : cross (vsub c b) (vsub a b)≠0 := by rwa [rotate a b c]
  have nzC : cross (vsub a c) (vsub b c)≠0 := by rwa [rotate b c a]
  have sum : corner a b c+corner b c a+corner c a b=Real.pi := Geometry.Basic.TriangleChordAngles.triangle_angle_sum nz
  have side {x y z : Point} (hx : sqDist x o=R^2) (hy : sqDist y o=R^2) (hz : sqDist z o=R^2)
      (non : cross (vsub y x) (vsub z x)≠0) : length (vsub y z)=2*R*Real.sin (corner x y z) :=
    Geometry.Basic.TriangleChordAngles.actual_sine lo hx hy hz non
  have A := side ha hb hc nz
  have B := side hb hc ha nzB
  have C := side hc ha hb nzC
  have sq {x y : Point} {t : ℝ} (e : length (vsub x y)=2*R*Real.sin t) :
      sqDist x y=4*R^2*(Real.sin t)^2 := by
    change sqNorm (vsub x y)=_
    rw [←length_sq,e];ring
  refine ⟨sum,R,lo,hi,sq A,sq B,sq C,?_⟩
  have hA := angle_mem_Icc (vsub b a) (vsub c a)
  have ar := triangleArea_eq_of_gram hA.1 hA.2 (Geometry.Basic.VectorAngle.gram _ _)
  change triangleArea a b c=length (vsub b a)*length (vsub c a)*Real.sin (corner a b c)/2 at ar
  rw [length_vsub_swap b a,C,B] at ar
  rw [ar,sine_identity sum];ring

/-- All equal-radius equations, the radius bound and nondegeneracy follow from
the stabilized original Voronoi face and the attained covering itself. -/
theorem actual_scaled {M n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    (L : CappedMinimum M n r d) (freq : Recurs d mark r K) {kappa : ℝ} (qp : 0<kappa) (smallRadius : kappa*r≤1)
    {f : Finset (Fin n)} (hf : f∈K.1) {i j k : Fin n} (hi : i∈f) (hj : j∈f) (hk : k∈f)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Chart (vsmul kappa (d i)) (vsmul kappa (d j)) (vsmul kappa (d k)) := by
  obtain ⟨o,_,_,ab,ac,radius,non⟩ := freq.physical_triangle L hf hi hj hk ij ik jk
  let R := length (vsub o (d i))
  have sr : sqDist o (d i)=R^2 := by
    change sqNorm (vsub o (d i))=(length (vsub o (d i)))^2
    exact (length_sq _).symm
  have small : R≤r := (sq_le_sq₀ (length_nonneg _) L.covering.1).mp (sr ▸ radius)
  have scaled (x : Point) (eq : sqDist o x=sqDist o (d i)) :
      sqDist (vsmul kappa x) (vsmul kappa o)=(kappa*R)^2 := by
    have sc : sqDist (vsmul kappa x) (vsmul kappa o)=kappa^2*sqDist o x := by dsimp [sqDist,vsmul];ring
    rw [sc,eq,sr];ring
  apply of_circle (o:=vsmul kappa o) (mul_nonneg qp.le (length_nonneg _))
    ((mul_le_mul_of_nonneg_left small qp.le).trans smallRadius)
    (scaled _ rfl) (scaled _ ab.symm) (scaled _ ac.symm)
  have sc : cross (vsub (vsmul kappa (d j)) (vsmul kappa (d i)))
      (vsub (vsmul kappa (d k)) (vsmul kappa (d i)))=kappa^2*cross (vsub (d j) (d i)) (vsub (d k) (d i)) := by
    dsimp [cross,vsub,vsmul];ring
  rw [sc]
  exact mul_ne_zero (pow_ne_zero _ qp.ne') non

theorem actual {M n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    (L : CappedMinimum M n r d) (freq : Recurs d mark r K) (cap : r≤(Root.cap:ℝ))
    {f : Finset (Fin n)} (hf : f∈K.1) {i j k : Fin n} (hi : i∈f) (hj : j∈f) (hk : k∈f)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Chart (vsmul (q:ℝ) (d i)) (vsmul (q:ℝ) (d j)) (vsmul (q:ℝ) (d k)) := by
  apply actual_scaled L freq (by norm_num [q]) _ hf hi hj hk ij ik jk
  exact (mul_le_mul_of_nonneg_left cap (by norm_num [q] : (0:ℝ)≤q)).trans (by norm_num [q,Root.cap])

end DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle

namespace DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter
open Geometry.Basic (vsub)
open DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle Geometry.Wheel.WheelTriangleGeometry

/-- One true radius and the actual shell apex control the entire face area.
The bound holds regardless of the sign of the chosen shoelace triangle. -/
theorem apex_bound {a b c : Point} (h : Chart a b c) :
    ∃ R, 0≤R ∧ R≤1 ∧ sqDist b c=4*R^2*(Real.sin (corner a b c))^2 ∧
      triangleArea a b c≤R^2*(Real.sin (2*corner a b c)/2+Real.sin (corner a b c)) := by
  obtain ⟨sum,R,lo,hi,bc,_,_,ar⟩ := h
  let A := corner a b c
  let B := corner b c a
  let C := corner c a b
  have total : B+C=Real.pi-A := by linarith only [sum]
  have s := Real.sin_nonneg_of_nonneg_of_le_pi (Geometry.Basic.VectorAngle.angle_mem_Icc (vsub b a) (vsub c a)).1
    (Geometry.Basic.VectorAngle.angle_mem_Icc (vsub b a) (vsub c a)).2
  have bound : Real.sin (2*B)+Real.sin (2*C)≤2*Real.sin A := by
    rw [sum_two_sines,total,Real.sin_pi_sub]
    exact mul_le_of_le_one_right (show 0≤2*Real.sin A by dsimp [A,corner];linarith only [s]) (Real.cos_le_one _)
  refine ⟨R,lo,hi,bc,?_⟩
  rw [ar]
  change R^2*(Real.sin (2*A)+Real.sin (2*B)+Real.sin (2*C))/2 ≤ R^2*_
  nlinarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg R)]

end DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter
