module

public import DiskCovering.N30.Lower.B18.Fans.Three.Witness

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanProjection
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsub)
open DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness
noncomputable section

theorem perpendicular {A S W : Point} (same : sqDist W A=sqDist W S) :
    dot (offset W A S) (vsub A S)=0:=by
  dsimp [sqDist] at same
  dsimp [offset,middle,dot,vsub]
  nlinarith only [same]

/-- Squaring the perpendicular projection eliminates the unknown direction
of the true circumcentre on the bisector of the endpoint and the shell. -/
theorem orthogonal {A S W : Point} (same : sqDist W A=sqDist W S) :
    (dot (offset W A S) S)^2*legSq A S=(length (offset W A S))^2*(cross A S)^2:=by
  let V:=offset W A S
  let u:=vsub A S
  have orth : dot V u=0:=perpendicular same
  have identity :
      (dot V S)^2*sqNorm u-sqNorm V*(cross S u)^2 =
      dot V u*(2*dot V S*dot S u-sqNorm S*dot V u):=by
    dsimp [dot,sqNorm,cross];ring
  have cross_ : cross S u= - cross A S:=by dsimp [cross,u,vsub];ring
  rw [orth,zero_mul,cross_,neg_sq] at identity
  rw [length_sq]
  change (dot V S)^2*sqNorm u=sqNorm V*(cross A S)^2
  linarith only [identity]

theorem endpoint {A S W : Point} {l : ℝ} (l0 : 0<l) (fit : l^2≤legSq A S) (same : sqDist W A=sqDist W S) :
    l*dot (offset W A S) S ≤ length (offset W A S)*|cross A S|:=by
  let V:=offset W A S
  have eq:=orthogonal same
  have positive : 0≤length V*|cross A S|:=mul_nonneg (length_nonneg _) (abs_nonneg _)
  have ab : l*|dot V S|≤length V*|cross A S|:=by
    apply (sq_le_sq₀ (mul_nonneg l0.le (abs_nonneg _)) positive).mp
    rw [mul_pow,mul_pow,sq_abs,sq_abs]
    calc
      _ ≤ (dot V S)^2*legSq A S:=by nlinarith only [mul_le_mul_of_nonneg_left fit (sq_nonneg (dot V S))]
      _ = _:=eq
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) l0.le).trans ab

theorem pair {A B C E S X Y : Point} (xa : sqDist X A≤1) (xb : sqDist X B≤1) (xs : sqDist X S≤1)
    (ye : sqDist Y E≤1) (yc : sqDist Y C≤1) (ys : sqDist Y S≤1)
    (x_eq : sqDist X A=sqDist X S) (y_eq : sqDist Y E=sqDist Y S)
    {l P : ℝ} (l0 : 0<l) (P0 : 0≤P) (ax : l^2≤legSq A S) (ex : l^2≤legSq E S)
    (det : (cross A S)^2+(cross E S)^2≤2*P^2*l^2) :
    let L:=(legSq A S+legSq E S)/2
    let V:=1+dot (middle A E) S+P*Real.sqrt (4-L)
    0≤V ∧ Real.sqrt (length B*length C)≤1+Real.sqrt V:=by
  let U:=offset X A S
  let V:=offset Y E S
  let p:=length U
  let q:=length V
  let a:=|cross A S|
  let b:=|cross E S|
  let L:=(legSq A S+legSq E S)/2
  let H:=Real.sqrt (4-L)
  have bx:=(DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness.endpoint (U:=1) (by simpa using xa) (by simpa using xs)).1
  have by_ :=(DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness.endpoint (U:=1) (by simpa using ye) (by simpa using ys)).1
  have left : 2*(p^2+q^2)≤4-L:=by dsimp only [L,p,q,U,V];linarith only [bx,by_]
  have H0 : 0≤4-L:=(by positivity : 0≤2*(p^2+q^2)).trans left
  have H2 : H^2=4-L:=Real.sq_sqrt H0
  have det' : a^2+b^2≤2*P^2*l^2:=by simpa only [a,b,sq_abs] using det
  have d:=mul_le_mul det' left (by positivity : 0≤2*(p^2+q^2)) (by positivity : 0≤2*P^2*l^2)
  have ab : (p*a+q*b)^2≤(P*l*H)^2:=by
    rw [mul_pow,mul_pow,H2]
    nlinarith only [d,sq_nonneg (p*b-q*a)]
  have linear : p*a+q*b≤P*l*H:=((sq_le_sq₀
      (add_nonneg (mul_nonneg (length_nonneg _) (abs_nonneg _)) (mul_nonneg (length_nonneg _) (abs_nonneg _)))
      (by dsimp only [H];positivity)).mp ab)
  have u1:=endpoint l0 ax x_eq
  have v1:=endpoint l0 ex y_eq
  have radialSum : dot U S+dot V S≤P*H:=by
    apply (mul_le_mul_iff_right₀ l0).mp
    change l*(dot U S+dot V S)≤l*(P*H)
    linarith only [linear,u1,v1]
  have e (Z A : Point) : (length Z)^2=sqDist Z S+dot A S+2*dot (offset Z A S) S:=by
    rw [length_sq];dsimp [offset,middle,sqNorm,sqDist,dot,vsub];ring
  have mixed : dot (middle A E) S=(dot A S+dot E S)/2:=by dsimp [middle,dot];ring
  let K:=1+dot (middle A E) S+P*H
  have total : ((length X)^2+(length Y)^2)/2≤K:=by
    dsimp only [K];rw [mixed]
    linarith only [xs,ys,e X A,e Y E,radialSum]
  have K0 : 0≤K:=(by positivity : 0≤((length X)^2+(length Y)^2)/2).trans total
  have avg : (length X+length Y)/2≤Real.sqrt K:=by
    apply (sq_le_sq₀ (div_nonneg (add_nonneg (length_nonneg _) (length_nonneg _)) (by norm_num)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt K0];nlinarith only [total,sq_nonneg (length X-length Y)]
  have rB:=radial (U:=1) (by norm_num) (by simpa using xb)
  have rC:=radial (U:=1) (by norm_num) (by simpa using yc)
  exact ⟨K0,by linarith only [rB,rC,avg,mean_le (length B) (length C) (length_nonneg _) (length_nonneg _)]⟩

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanProjection
