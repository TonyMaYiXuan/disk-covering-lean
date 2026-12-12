module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Acute
public import DiskCovering.N30.Lower.B18.K10.Bare.Circles.Bounds
public import DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellProjection
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Basic.VectorAngle Energy.SupportCapacity.SupportCapacityGeometry Bare.Circles.B18Actual.TenBareCircleBounds DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

theorem radial (A W : Point) (wire : sqDist W A≤1) : length A≤length W+1:=by
  have rod : length (vsub A W)≤1:=length_le_of_sq_le (by norm_num) (by
    change sqDist A W≤1^2
    simpa only [sqDist_swap A W,one_pow] using wire)
  have h:=length_vsub_triangle A W (0,0)
  rw [length_vsub_zero,length_vsub_zero] at h
  linarith only [h,rod]

/-- Push the common triangle witness out to its maximum admissible
radius. The right endpoint is valid because the owner is outside the unit
circle about every smaller positive radius on this ray. -/
theorem angle_bound (A W : Point) {w : ℝ} (w0 : 0<w) (wlo : 1<length A)
    (maximum : length W≤w) (outside : 1+w^2≤(length A)^2)
    (wire : sqDist W A≤1) : angle A W≤Proof.Obstruction.TwoCircleObstruction.halfAngle w (length A):=by
  let x:=length A
  let t:=length W
  have a0 : 0<x:=by dsimp [x];linarith only [wlo]
  have near:=radial A W wire
  have t0 : 0<t:=by dsimp [t];linarith only [near,wlo]
  have law : sqDist W A=x^2+t^2-2*x*t*Real.cos (angle A W):=by
    rw [show 2*x*t*Real.cos (angle A W)=2*dot A W by
      rw [gram A W];dsimp [x,t];ring]
    dsimp [x,t];rw [length_sq,length_sq];dsimp [sqDist,sqNorm,dot];ring
  have d : t≤w:=maximum
  have wt:=mul_le_mul_of_nonneg_left d w0.le
  have inc : 0≤(w-t)*(x^2-1-w*t):=mul_nonneg (sub_nonneg.mpr d)
    (by dsimp only [x] at *;nlinarith only [outside,wt])
  have left:=mul_le_mul_of_nonneg_left (law.symm.trans_le wire) w0.le
  have drop : t*(x^2+w^2-1)≤t*(2*x*w*Real.cos (angle A W)):=by nlinarith only [inc,left]
  have cosBound : (x^2+w^2-1)/(2*x*w)≤Real.cos (angle A W):=
    (div_le_iff₀ (by positivity)).mpr (by
      have h:=(mul_le_mul_iff_right₀ t0).mp drop
      linarith only [h])
  have actual:=angle_mem_Icc A W
  rw [Proof.Obstruction.TwoCircleObstruction.halfAngle,Proof.Obstruction.TwoCircleObstruction.cosine,←Real.arccos_cos actual.1 actual.2]
  exact Real.arccos_le_arccos cosBound

theorem angle_pair (A B W : Point) {w : ℝ} (w0 : 0<w) (a : 1<length A) (b : 1<length B)
    (hi : length W≤w) (x : 1+w^2≤(length A)^2) (y : 1+w^2≤(length B)^2)
    (wa : sqDist W A≤1) (wb : sqDist W B≤1) :
    angle A B≤Proof.Obstruction.TwoCircleObstruction.halfAngle w (length A)+Proof.Obstruction.TwoCircleObstruction.halfAngle w (length B):=by
  have triangle : angle A B≤angle A W+angle W B:=by
    simpa only [Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner] using InnerProductGeometry.angle_le_angle_add_angle
      (DiskCovering.Geometry.Basic.AngleIncrement.pointComplex A) (DiskCovering.Geometry.Basic.AngleIncrement.pointComplex W) (DiskCovering.Geometry.Basic.AngleIncrement.pointComplex B)
  rw [angle_symm W B] at triangle
  exact triangle.trans (add_le_add (angle_bound A W w0 a hi x wa) (angle_bound B W w0 b hi y wb))

def halfSide (A B : Point) := edgeLength A B/2
def height (A B : Point) := Real.sqrt (1-(halfSide A B)^2)

theorem mid (A B W : Point) (wa : sqDist W A≤1) (wb : sqDist W B≤1) :
    (height A B)^2=1-(halfSide A B)^2 ∧ length (edgeMidpoint A B)≤length W+height A B:=by
  have h:=midpoint_lens_square (r:=1) (by simpa only [one_pow] using wa) (by simpa only [one_pow] using wb)
  have n : 0≤sqDist W (edgeMidpoint A B):=by unfold sqDist;positivity
  have left : 0≤1-(halfSide A B)^2:=by dsimp only [halfSide];norm_num at h;linarith only [h,n]
  have hs : (height A B)^2=1-(halfSide A B)^2:=Real.sq_sqrt left
  have ls : (length (vsub W (edgeMidpoint A B)))^2=sqDist W (edgeMidpoint A B):=length_sq _
  have close : length (vsub W (edgeMidpoint A B))≤height A B:=by
    apply (sq_le_sq₀ (length_nonneg _) (Real.sqrt_nonneg _)).mp
    change sqDist W (edgeMidpoint A B)+(halfSide A B)^2≤1^2 at h
    dsimp only [height] at hs
    linarith only [ls,hs,h]
  have lt:=length_vsub_triangle (edgeMidpoint A B) W (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (edgeMidpoint A B) W] at lt
  exact ⟨hs,by linarith only [lt,close]⟩

theorem cut_height (A B W : Point) {q w : ℝ} (qlo : 1≤q) (w0 : 0<w)
    (a : q-1≤length A) (b : q-1≤length B) (wh : length W≤w)
    (wa : sqDist W A≤1) (wb : sqDist W B≤1) :
    ((q-1)^2-1-w^2)/(2*w)≤height A B:=by
  obtain ⟨sq,cap⟩:=mid A B W wa wb
  have m : length (edgeMidpoint A B)≤w+height A B:=by linarith only [cap, wh]
  have bound:=pow_le_pow_left₀ (length_nonneg _) m 2
  have ar:=pow_le_pow_left₀ (sub_nonneg.mpr qlo) a 2
  have br:=pow_le_pow_left₀ (sub_nonneg.mpr qlo) b 2
  have id:=midpoint_parallelogram A B
  change (length A)^2+(length B)^2=2*((length (edgeMidpoint A B))^2+(halfSide A B)^2) at id
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [sq,id,bound,ar,br]

theorem plain_height (A B W P : Point) {q w : ℝ} (qeq : length P=q) (wh : length W≤w)
    (wa : sqDist W A≤1) (wb : sqDist W B≤1) (pa : sqDist P A≤1) (pb : sqDist P B≤1) :
    (q-w)/2≤height A B:=by
  have h:=(mid A B W wa wb).2
  have z:=midpoint_lens_square (r:=1) (by simpa only [one_pow] using pa) (by simpa only [one_pow] using pb)
  have sq:=(mid A B P pa pb).1
  have d : length (vsub P (edgeMidpoint A B))≤height A B:=by
    apply (sq_le_sq₀ (length_nonneg _) (Real.sqrt_nonneg _)).mp
    change sqDist P (edgeMidpoint A B)+(halfSide A B)^2≤1^2 at z
    dsimp only [height] at sq
    rw [length_sq,sq];change sqDist P (edgeMidpoint A B)≤_
    linarith only [z]
  have normal:=length_vsub_triangle P (edgeMidpoint A B) (0,0)
  rw [length_vsub_zero,length_vsub_zero,qeq] at normal
  linarith only [d,h,wh,normal]

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellProjection
