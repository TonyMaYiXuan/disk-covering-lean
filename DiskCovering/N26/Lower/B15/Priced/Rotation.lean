module

public import DiskCovering.N26.Lower.B15.Priced.Atlas
public import DiskCovering.Exact.Interval.ShiftedTrigBounds

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.Geometry.Basic (cross sqNorm vsub)
open DiskCovering.N26.Lower.Candidate Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

/-- A price on the squared distance of two switches after a rounded rational rotation. -/
structure Rotation where
  left : ℚ
  right : ℚ
  x : ℚ
  y : ℚ
  cosineFloor : ℚ
  shift : Fin 5

def epsilon : ℚ := 1/1000000
def Rotation.mid (p : Rotation) : ℚ := (p.left+p.right)/2
def Rotation.halfWidth (p : Rotation) : ℚ := (p.right-p.left)/2
def Rotation.upper (p : Rotation) : ℚ := 2-2*p.cosineFloor+9*epsilon
def Rotation.valid (p : Rotation) : Bool :=
  decide (0≤p.halfWidth ∧ p.halfWidth≤1/2) &&
    DiskCovering.Exact.Interval.ShiftedTrig.checkCosTurn p.mid p.shift (p.x-epsilon) (p.x+epsilon) &&
    DiskCovering.Exact.Interval.ShiftedTrig.checkSinTurn p.mid p.shift (p.y-epsilon) (p.y+epsilon) &&
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn p.halfWidth p.cosineFloor 2

def Rotation.terms {n : ℕ} (p : Rotation) (i j : Fin n) : Terms n :=
  [(p.x^2+p.y^2-p.x,.norm i),(1-p.x,.norm j),(p.x,.rod i j),(-2*p.y,.cross i j)]

noncomputable section

private theorem rounded (p : Rotation) (ok : p.valid=true) {d : ℝ}
    (hd : (p.left:ℝ)≤d ∧ d≤(p.right:ℝ)) :
    1+(p.x:ℝ)^2+(p.y:ℝ)^2-2*((p.x:ℝ)*Real.cos (2*Real.pi*d)+(p.y:ℝ)*Real.sin (2*Real.pi*d)) ≤
      (p.upper:ℝ) := by
  have checks : (0≤p.halfWidth ∧ p.halfWidth≤1/2) ∧
      DiskCovering.Exact.Interval.ShiftedTrig.checkCosTurn p.mid p.shift (p.x-epsilon) (p.x+epsilon)=true ∧
      DiskCovering.Exact.Interval.ShiftedTrig.checkSinTurn p.mid p.shift (p.y-epsilon) (p.y+epsilon)=true ∧
      DiskCovering.Exact.Interval.RationalTrig.checkCosTurn p.halfWidth p.cosineFloor 2=true := by
    simpa only [DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced.Rotation.valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
  let m := 2*Real.pi*(p.mid:ℝ)
  let t := 2*Real.pi*d
  let h := 2*Real.pi*(p.halfWidth:ℝ)
  let e : ℝ := epsilon
  have cx := DiskCovering.Exact.Interval.ShiftedTrig.cos_sound _ _ _ _ checks.2.1
  have cy := DiskCovering.Exact.Interval.ShiftedTrig.sin_sound _ _ _ _ checks.2.2.1
  have ch := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ checks.2.2.2).1
  have errx : |(p.x:ℝ)-Real.cos m|≤e := by
    apply abs_le.mpr; dsimp [m,e]; push_cast at cx; exact ⟨by linarith [cx.2],by linarith [cx.1]⟩
  have erry : |(p.y:ℝ)-Real.sin m|≤e := by
    apply abs_le.mpr; dsimp [m,e]; push_cast at cy; exact ⟨by linarith [cy.2],by linarith [cy.1]⟩
  have hlim : h≤Real.pi := by
    have hh : (p.halfWidth:ℝ)≤1/2 := by
      have cast := (Rat.cast_le (K:=ℝ)).2 checks.1.2
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cast
    dsimp [h]; nlinarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have phase : |t-m|≤h := by
    apply abs_le.mpr
    dsimp [t,m,h,DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced.Rotation.mid,DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced.Rotation.halfWidth]
    push_cast
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hd.1 Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hd.2 Real.pi_pos.le]
  have exactCos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t-m)) hlim phase
  rw [Real.cos_abs] at exactCos
  have hfloor : (p.cosineFloor:ℝ)≤Real.cos (t-m) := ch.trans exactCos
  have errors {u v : ℝ} (hu : |u|≤e) (hv : |v|≤2) : u^2+2*u*v≤e^2+4*e := by
    have mul := mul_le_mul hu hv (abs_nonneg v) (by dsimp [e,epsilon]; norm_num)
    rw [←abs_mul] at mul
    have upper := (le_abs_self (u*v)).trans mul
    have squared := mul_self_le_mul_self (abs_nonneg u) hu
    have square : u^2≤e^2 := by simpa only [←sq,sq_abs] using squared
    nlinarith only [upper,square]
  have cxv : |Real.cos m-Real.cos t|≤2 := abs_le.mpr ⟨by linarith [Real.neg_one_le_cos m,Real.cos_le_one t],
    by linarith [Real.cos_le_one m,Real.neg_one_le_cos t]⟩
  have syv : |Real.sin m-Real.sin t|≤2 := abs_le.mpr ⟨by linarith [Real.neg_one_le_sin m,Real.sin_le_one t],
    by linarith [Real.sin_le_one m,Real.neg_one_le_sin t]⟩
  have he : 2*e^2≤e := by norm_num [e,epsilon]
  have ex := errors errx cxv
  have ey := errors erry syv
  rw [Real.cos_sub] at hfloor
  change 1+_+_-2*((p.x:ℝ)*Real.cos t+(p.y:ℝ)*Real.sin t)≤_
  unfold DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced.Rotation.upper
  push_cast
  change _≤2-2*(p.cosineFloor:ℝ)+9*e
  nlinarith only [ex,ey,he,hfloor,Real.sin_sq_add_cos_sq m]

theorem Rotation.sound {n : ℕ} (p : Rotation) (z : Fin n → Point) (i j : Fin n)
    (a b : ℝ) (hi : z i=unitAt a) (hj : z j=unitAt b) (good : p.valid=true)
    (domain : (p.left:ℝ)≤(b-a)/(2*Real.pi) ∧ (b-a)/(2*Real.pi)≤(p.right:ℝ)) :
    eval z (p.terms i j) ≤ (p.upper:ℝ) := by
  let d := (b-a)/(2*Real.pi)
  have h := rounded p good domain
  have arg : 2*Real.pi*((b-a)/(2*Real.pi))=b-a := by field_simp
  rw [arg] at h
  simp only [DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced.Rotation.terms,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,hi,hj,unitAt_norm]
  push_cast
  rw [Real.cos_sub,Real.sin_sub] at h
  dsimp [unitAt,cross,sqDist,vsub,sqNorm]
  nlinarith only [h,Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq b,
    congrArg (fun x : ℝ => (p.x:ℝ)*x) (Real.sin_sq_add_cos_sq a),
    congrArg (fun x : ℝ => (p.x:ℝ)*x) (Real.sin_sq_add_cos_sq b)]

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
