module

public import DiskCovering.Geometry.Rod.Triangulation
public import DiskCovering.Geometry.Basic.TriangleChordAngles
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TriangleRadialAngles
open Geometry.Rod (orient)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap sqNorm vsub)
open Geometry.Basic.VectorAngle Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

theorem skew_equations {u v L χ ψ δ : ℝ} (δ0 : 0<δ) (δπ : δ<Real.pi) (sum : χ+ψ+δ=Real.pi)
    (base₁ : L*Real.cos χ=u-v*Real.cos δ) (base₂ : L*Real.cos ψ=v-u*Real.cos δ) :
    let t:=(χ-ψ)/2
    L*Real.sin t=(v-u)*Real.cos (δ/2) ∧ L*Real.cos t=(u+v)*Real.sin (δ/2) := by
  let t:=(χ-ψ)/2;let m:=Real.pi/2-δ/2;let y:=δ/2
  have eqχ : χ=m+t:=by dsimp [m,t];linarith only [sum]
  have eqψ : ψ=m-t:=by dsimp [m,t];linarith only [sum]
  have cm : Real.cos m=Real.sin y:=Real.cos_pi_div_two_sub _
  have sm : Real.sin m=Real.cos y:=Real.sin_pi_div_two_sub _
  have eqδ : Real.cos δ=2*(Real.cos y)^2-1:=by rw [show δ=2*y by dsimp [y];ring,Real.cos_two_mul]
  rw [eqχ,Real.cos_add,cm,sm,eqδ] at base₁
  rw [eqψ,Real.cos_sub,cm,sm,eqδ] at base₂
  have cy : 0<Real.cos y:=Real.cos_pos_of_mem_Ioo ⟨by dsimp [y];linarith only [δ0,Real.pi_pos],by dsimp [y];linarith only [δπ]⟩
  have sy : 0<Real.sin y:=Real.sin_pos_of_pos_of_lt_pi (by dsimp [y];linarith only [δ0]) (by dsimp [y];linarith only [δπ,Real.pi_pos])
  constructor
  · apply mul_left_cancel₀ cy.ne'
    nlinarith only [base₁,base₂]
  · change L * Real.cos t = (u + v) * Real.sin y
    apply mul_left_cancel₀ sy.ne'
    have P:=Real.sin_sq_add_cos_sq y
    linear_combination (norm := ring_nf) base₁ / 2 + base₂ / 2 - (u + v) * P

/-- A one-sided bound for either endpoint of the (origin, a, b) triangle.
The expression is in the same three variables as the exact rectangular
checker: radial product, radial difference squared, and forward angle. -/
def imbalance (P V t : ℝ) := Real.sqrt (V/(4*P+V))*(1+Real.cos t)/Real.sin t

theorem skew_bound {u v L χ ψ δ : ℝ} (up : 0<u) (vp : 0<v) (lp : 0≤L)
    (δ0 : 0<δ) (δπ : δ<Real.pi) (sum : χ+ψ+δ=Real.pi) (χ0 : 0≤χ) (ψ0 : 0≤ψ)
    (a : L*Real.cos χ=u-v*Real.cos δ) (b : L*Real.cos ψ=v-u*Real.cos δ) :
    (Real.pi-δ)/2-imbalance (u*v) ((u-v)^2) δ≤χ ∧ (Real.pi-δ)/2-imbalance (u*v) ((u-v)^2) δ≤ψ := by
  let t:=(χ-ψ)/2
  let y:=δ/2
  have ypos : 0<y:=by dsimp [y];linarith only [δ0]
  have ytop : y<Real.pi/2:=by dsimp [y];linarith only [δπ]
  have sy :=Real.sin_pos_of_pos_of_lt_pi ypos (by linarith only [ytop,Real.pi_pos])
  have cy :=Real.cos_pos_of_mem_Ioo (show y∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith only [ypos,Real.pi_pos],ytop⟩)
  have sd:=Real.sin_pos_of_pos_of_lt_pi δ0 δπ
  have z:=skew_equations δ0 δπ sum a b
  change L*Real.sin t=(v-u)*Real.cos y ∧ L*Real.cos t=(u+v)*Real.sin y at z
  have lim : |t|≤Real.pi/2:=by
    apply abs_le.mpr;dsimp only [t];constructor <;> linarith only [χ0,ψ0,δ0,sum]
  have tangent (w : ℝ) (lo : 0≤w) (hi : w≤Real.pi/2) : w*Real.cos w≤Real.sin w:=by
    have raw:=Geometry.Wheel.FiniteWheelArea.sin_le_tangent (a:=w) (x:=0) ⟨lo,by linarith only [hi,Real.pi_pos]⟩ ⟨le_rfl,Real.pi_pos.le⟩
    rw [Real.sin_zero] at raw;linarith only [raw]
  have tanBound : |t| *Real.cos t≤|Real.sin t|:=by
    by_cases s : 0≤t
    · rw [abs_of_nonneg s] at lim ⊢
      have sn:=Real.sin_nonneg_of_nonneg_of_le_pi s (by linarith only [lim,Real.pi_pos])
      rw [abs_of_nonneg sn];exact tangent t s lim
    · have h:=neg_nonneg.mpr (le_of_not_ge s)
      rw [abs_of_neg (lt_of_not_ge s)] at lim ⊢
      have raw:=tangent (-t) h lim
      have sn:=Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith only [lim,Real.pi_pos])
      rw [Real.sin_neg] at sn
      rw [abs_of_nonpos (by linarith only [sn] : Real.sin t≤0)]
      simpa only [Real.cos_neg,Real.sin_neg] using raw
  have positive:=mul_pos (add_pos up vp) sy
  have absSin :=congrArg abs z.1
  rw [abs_mul,abs_mul,abs_of_nonneg lp,abs_of_pos cy] at absSin
  have cl : |t|≤|v-u| *Real.cos y/((u+v)*Real.sin y):=by
    apply (le_div_iff₀ positive).mpr
    calc
      |t| *((u+v)*Real.sin y)=(|t| *Real.cos t)*L:=by rw [←z.2];ring
      _ ≤ |Real.sin t| *L:=mul_le_mul_of_nonneg_right tanBound lp
      _ = _:=by linarith only [absSin]
  have sqrtEq : Real.sqrt ((u-v)^2/(4*(u*v)+(u-v)^2))=|v-u|/(u+v):=by
    rw [show 4*(u*v)+(u-v)^2=(u+v)^2 by ring,←div_pow,Real.sqrt_sq_eq_abs,abs_div,abs_of_pos (add_pos up vp),abs_sub_comm u v]
  have twice : δ=2*y:=by dsimp [y];ring
  have half : (1+Real.cos δ)/Real.sin δ=Real.cos y/Real.sin y := by
    field_simp [sd.ne',sy.ne']
    rw [twice,Real.cos_two_mul,Real.sin_two_mul];ring
  have eq : imbalance (u*v) ((u-v)^2) δ=|v-u| *Real.cos y/((u+v)*Real.sin y) := by
    unfold imbalance
    rw [sqrtEq,show |v-u|/(u+v)*(1+Real.cos δ)/Real.sin δ=|v-u|/(u+v)*((1+Real.cos δ)/Real.sin δ) by ring,half]
    field_simp [sy.ne', (add_pos up vp).ne']
  rw [←eq] at cl
  have both:=abs_le.mp cl
  dsimp only [t] at both
  constructor <;> linarith only [both.1,both.2,sum]

def atOriginEdge (a b : Point) := angle (vsub b a) (vsub (0,0) a)

theorem endpoints {x y : Point} (pos : 0<cross x y) :
    let δ:=angle x y;let H:=max 0 ((Real.pi-δ)/2-imbalance (length x*length y) ((length x-length y)^2) δ)
    H≤atOriginEdge x y ∧ H≤atOriginEdge y x := by
  let δ:=angle x y;let χ:=atOriginEdge x y;let ψ:=atOriginEdge y x;let L:=length (vsub x y)
  have xp:=(lengths_pos_of_cross_pos pos).1
  have yp:=(lengths_pos_of_cross_pos pos).2
  have range:=angle_pos_lt_pi_of_cross_pos pos
  have zero (z : Point) : vsub z (0,0)=z:=by apply Prod.ext <;> simp [vsub]
  have turn : 0<orient (0,0) x y:=by simpa only [orient,zero] using pos
  have sum:=Geometry.Basic.TriangleChordAngles.triangle_angle_sum turn.ne'
  simp only [zero] at sum
  rw [angle_symm (vsub (0,0) y) (vsub x y)] at sum
  have angleSum : χ+ψ+δ=Real.pi:=by
    change angle x y+atOriginEdge x y+atOriginEdge y x=Real.pi at sum
    linarith only [sum]
  have cosδ:=Geometry.Basic.VectorAngle.gram x y
  have ca:=Geometry.Basic.VectorAngle.gram (vsub y x) (vsub (0,0) x)
  have cb:=Geometry.Basic.VectorAngle.gram (vsub x y) (vsub (0,0) y)
  have da : dot (vsub y x) (vsub (0,0) x)=sqNorm x-dot x y:=by dsimp [dot,sqNorm,vsub];ring
  have db : dot (vsub x y) (vsub (0,0) y)=sqNorm y-dot x y:=by dsimp [dot,sqNorm,vsub];ring
  rw [da,←length_sq,cosδ,length_vsub_swap y x,length_zero_vsub] at ca
  rw [db,←length_sq,cosδ,length_zero_vsub] at cb
  change length x^2-length x*length y*Real.cos δ=L*length x*Real.cos χ at ca
  change length y^2-length x*length y*Real.cos δ=L*length y*Real.cos ψ at cb
  have A : L*Real.cos χ=length x-length y*Real.cos δ:=by apply mul_left_cancel₀ xp.ne';nlinarith only [ca]
  have B : L*Real.cos ψ=length y-length x*Real.cos δ:=by apply mul_left_cancel₀ yp.ne';nlinarith only [cb]
  have χ0 : 0≤χ:=(angle_mem_Icc _ _).1
  have ψ0 : 0≤ψ:=(angle_mem_Icc _ _).1
  have bound:=skew_bound xp yp (length_nonneg _) range.1 range.2 angleSum χ0 ψ0 A B
  exact ⟨max_le χ0 bound.1,max_le ψ0 bound.2⟩

end
end DiskCovering.N29.Lower.Classification.TriangleRadialAngles
