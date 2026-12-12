module

public import DiskCovering.N24.Lower.B16.RadialMiddle
public import DiskCovering.N24.Lower.B13.Degree

@[expose] public section

namespace DiskCovering.N24.Lower.B16.OriginalRadialProduct
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length length_sq)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitCircleFootprint Minimality.B13OwnerArea
noncomputable section

def root (r t : ℝ) := Real.cos t-Real.sqrt (r^2-(Real.sin t)^2)

private theorem ordered_chord {r l k a b : ℝ} (hr : 0<r) (small : r≤16/65)
    (kmin : 1-r≤k) (lk : k≤l) (wall : l^2≤1-r^2)
    (aa : a∈Set.Icc (0:ℝ) (Real.pi/2)) (bb : b∈Set.Icc (0:ℝ) (Real.pi/2))
    (la : 2*l*Real.cos a=l^2+1-r^2) (kb : 2*k*Real.cos b=k^2+1-r^2) :
    ∃ z : ℝ,0≤z ∧ z^2=l*k-(9/4)*(l-k)^2 ∧ z^2-2*z*Real.cos ((a+b)/2)+1≤r^2 := by
  let L:=1-r
  have Lpos : 0<L := by dsimp [L]; linarith
  let q:=(1+r)/L
  have qdef : q*L=1+r := div_mul_cancel₀ _ Lpos.ne'
  have qone : (q+1)*L=2 := by dsimp only [L] at *;linarith only [qdef]
  have qq : q*L^2=1-r^2 := by rw [pow_two,←mul_assoc,qdef];dsimp [L];ring
  have qgt : 1<q := (lt_div_iff₀ Lpos).mpr (by dsimp [L];linarith)
  have qlo : 0≤q := by linarith
  have qhi : q≤81/49 := (div_le_iff₀ Lpos).mpr (by dsimp [L];linarith only [small])
  let h:=Real.sqrt q-1
  have sqr := Real.sq_sqrt qlo
  have nn := Real.sqrt_nonneg q
  have hs : 0<h := by
    dsimp [h]
    suffices 1<Real.sqrt q by linarith
    exact (sq_lt_sq₀ zero_le_one nn).mp (by nlinarith only [sqr,qgt])
  have hhi : h≤2/7 := by
    have H : Real.sqrt q≤9/7 := (sq_le_sq₀ nn (by norm_num)).mp (by nlinarith only [sqr,qhi])
    dsimp [h];linarith
  have plus : 1+h=Real.sqrt q := by dsimp [h];ring
  have qqh : (1+h)^2=q := by rw [plus,sqr]
  let u:=l/L
  let v:=k/L
  have vsmall : 1≤v := (le_div_iff₀ Lpos).mpr (by simpa [L] using kmin)
  have ord : v≤u := div_le_div_of_nonneg_right lk Lpos.le
  have kl : 0≤k := Lpos.le.trans kmin
  have ll : 0≤l := kl.trans lk
  have upper : u≤1+h := by
    rw [plus]
    apply (div_le_iff₀ Lpos).mpr
    apply (sq_le_sq₀ ll (mul_nonneg nn Lpos.le)).mp
    rw [mul_pow,sqr,qq]
    exact wall
  have ul : u*L=l := div_mul_cancel₀ _ Lpos.ne'
  have vl : v*L=k := div_mul_cancel₀ _ Lpos.ne'
  have angle {s z β : ℝ} (e : s*L=z) (c : 2*z*Real.cos β=z^2+1-r^2) :
      ((1+h)^2+1)*s*Real.cos β=(1+h)^2+s^2 := by
    rw [qqh]
    apply (mul_left_cancel₀ (pow_ne_zero 2 Lpos.ne'))
    calc
      L^2*((q+1)*s*Real.cos β)=((q+1)*L)*(s*L)*Real.cos β := by ring
      _ = z^2+1-r^2 := by rw [qone,e,c]
      _ = L^2*(q+s^2) := by rw [←e];nlinarith only [qq]
  have proj:=DiskCovering.N24.Lower.B16.RadialMiddle.sector hs hhi vsmall ord upper aa bb (angle ul la) (angle vl kb)
  rw [qqh] at proj
  let m:=DiskCovering.N24.Lower.B16.RadialVariance.middle u v/4
  have mh : 0≤m := by have:=DiskCovering.N24.Lower.B16.RadialMiddle.middle_ge vsmall ord upper hhi;dsimp [m];linarith
  let z:=L*Real.sqrt m
  have zz : z^2=l*k-(9/4)*(l-k)^2 := by
    rw [show z^2=L^2*m by dsimp [z];rw [mul_pow,Real.sq_sqrt mh],←ul,←vl]
    dsimp [m,DiskCovering.N24.Lower.B16.RadialVariance.middle];ring
  refine ⟨z,mul_nonneg Lpos.le (Real.sqrt_nonneg _),zz,?_⟩
  change q+m≤(q+1)*Real.sqrt m*Real.cos ((a+b)/2) at proj
  have w:=mul_le_mul_of_nonneg_right proj (sq_nonneg L)
  have term : (q+1)*Real.sqrt m*Real.cos ((a+b)/2)*L^2=2*z*Real.cos ((a+b)/2) := by
    dsimp [z];linear_combination Real.sqrt m*Real.cos ((a+b)/2)*L*qone
  have zsq : z^2=L^2*m := by dsimp [z];rw [mul_pow,Real.sq_sqrt mh]
  rw [term,add_mul,qq] at w
  rw [zsq]
  linarith only [w]

theorem chord {r l k a b : ℝ} (hr : 0<r) (small : r≤16/65)
    (kl : 1-r≤k) (ll : 1-r≤l) (lw : l^2≤1-r^2) (kw : k^2≤1-r^2)
    (aa : a∈Set.Icc (0:ℝ) (Real.pi/2)) (bb : b∈Set.Icc (0:ℝ) (Real.pi/2))
    (la : 2*l*Real.cos a=l^2+1-r^2) (kb : 2*k*Real.cos b=k^2+1-r^2) :
    ∃ z : ℝ,0≤z ∧ z^2=l*k-(9/4)*(l-k)^2 ∧ z^2-2*z*Real.cos ((a+b)/2)+1≤r^2 := by
  rcases le_total k l with ord|ord
  · exact ordered_chord hr small kl ord lw aa bb la kb
  · obtain ⟨z,nn,zz,angle⟩:=ordered_chord hr small ll ord kw bb aa kb la
    refine ⟨z,nn,by nlinarith only [zz],?_⟩
    rwa [add_comm a b]

theorem smaller_angle {r U l k a b γ : ℝ} (hr : 0≤r) (hU : r≤U) (u1 : U≤1)
    (ha : a∈Set.Icc (0:ℝ) (Real.pi/2)) (hb : b∈Set.Icc (0:ℝ) (Real.pi/2))
    (g : γ∈Set.Icc (0:ℝ) ((a+b)/2))
    (h : ∃ z : ℝ,0≤z ∧ z^2=l*k-(9/4)*(l-k)^2 ∧ z^2-2*z*Real.cos ((a+b)/2)+1≤r^2) :
    0≤U^2-(Real.sin γ)^2 ∧ (root U γ)^2+(9/4)*(l-k)^2≤l*k := by
  obtain ⟨z,nn,zz,ineq⟩:=h
  have endPos : (a+b)/2≤Real.pi/2 := by linarith only [ha.2,hb.2]
  have cosAngle:=Real.cos_le_cos_of_nonneg_of_le_pi g.1 (by linarith [endPos,Real.pi_pos]) g.2
  have sum:=Real.sin_sq_add_cos_sq γ
  have sq: r^2≤U^2 := (sq_le_sq₀ hr (hr.trans hU)).mpr hU
  have budget : (Real.cos γ-z)^2≤U^2-(Real.sin γ)^2 := by
    nlinarith only [ineq,sq,sum,mul_le_mul_of_nonneg_left cosAngle nn]
  have rad : 0≤U^2-(Real.sin γ)^2 := (sq_nonneg _).trans budget
  have cosPos : 0≤Real.cos γ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [g.1,Real.pi_pos],g.2.trans endPos⟩
  have sqr:=Real.sq_sqrt rad
  have un : U^2≤1 := by nlinarith only [(sq_le_sq₀ (hr.trans hU) zero_le_one).mpr u1]
  have lb : 0≤root U γ := sub_nonneg.mpr ((sq_le_sq₀ (Real.sqrt_nonneg _) cosPos).mp
    (by nlinarith only [sqr,un,sum]))
  have wt : Real.cos γ-z≤Real.sqrt (U^2-(Real.sin γ)^2) :=
    (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [sq_abs,sqr]))
  have rt : root U γ≤z := by unfold root;linarith only [wt]
  exact ⟨rad,by nlinarith only [(sq_le_sq₀ lb nn).mpr rt,zz]⟩

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem owner_equation (i : Fin D.B) :
    2*length (p D i)*Real.cos (a D i)=(length (p D i))^2+1-D.rho^2 := by
  have low:=Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary i)
  change 1-D.rho≤length (p D i) at low
  have pos : 0<length (p D i) := by linarith only [low,D.rho_half]
  have upper : length (p D i)≤1 := (sq_le_sq₀ pos.le zero_le_one).mp (by
    rw [length_sq];nlinarith only [D.radial_wall (D.boundary.owner i),sq_nonneg D.rho])
  have near : |length (p D i)-1|≤D.rho := abs_le.mpr ⟨by linarith only [low],by linarith only [upper,D.radius_nonneg]⟩
  have c:=cosine_bounds D.radius_nonneg (by linarith [D.rho_half]) pos near
  unfold a halfAngle
  rw [Real.cos_arccos (by linarith [c.1]) c.2]
  dsimp [cosine]
  field_simp [pos.ne']

/-- The same two original owners pay both the inward radial chart and the
nine-quarters correction. The angle may be any lower bound on their mean
half-footprint. This covers ordinary edges as well as endpoints of a cap. -/
theorem actual (hR : R≤comparisonRadius) (i j : Fin D.B) {γ : ℝ}
    (ang : γ∈Set.Icc (0:ℝ) ((a D i+a D j)/2)) :
    0≤comparisonRadius^2-(Real.sin γ)^2 ∧
      (root comparisonRadius γ)^2+(9/4)*(length (p D i)-length (p D j))^2≤
        length (p D i)*length (p D j) := by
  have hr:=B13.Degree.positive_radius D
  have hu:=D.rho_lt.le.trans hR
  have small : D.rho≤16/65 := hu.trans (by norm_num [comparisonRadius,comparisonQ])
  have ab (k : Fin D.B) : a D k∈Set.Icc (0:ℝ) (Real.pi/2) := by
    obtain ⟨lo,hi⟩:=angle_bounds D hR k
    exact ⟨lo,by linarith only [hi,Real.pi_gt_three]⟩
  have minrad (k : Fin D.B) : 1-D.rho≤length (p D k) :=
    Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary k)
  have wall (k : Fin D.B) : (length (p D k))^2≤1-D.rho^2 := by
    rw [length_sq];exact (D.radial_wall _).le
  exact smaller_angle hr.le hu (by norm_num [comparisonRadius,comparisonQ]) (ab i) (ab j) ang
    (chord hr small (minrad j) (minrad i) (wall i) (wall j) (ab i) (ab j)
      (owner_equation D i) (owner_equation D j))

end
end DiskCovering.N24.Lower.B16.OriginalRadialProduct
