module

public import DiskCovering.N29.Configuration
public import DiskCovering.N29.Lower.Candidate.FlowVariance
public import DiskCovering.N29.Lower.Candidate.FlowRootData
meta import DiskCovering.N29.Configuration
meta import DiskCovering.N29.Lower.Candidate.FlowVariance
meta import DiskCovering.N29.Lower.Candidate.FlowRootData

@[expose] public section

/-! The multiplier of each actual contact is its root-orbit multiplier divided
by its true orbit size. Its spokes split it into circumcenter barycentrics or
the two seam reaction shares. All interval checks use the very same KKT box. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot

open Root Root.Contraction Root.Contraction.Jets Exact.Interval DiskCovering.N29.Lower.Candidate.FlowRootData DiskCovering.N29.Lower.Candidate.FlowVariance
open scoped BigOperators

abbrev Edge := DiskCovering.N29.Lower.Candidate.FlowVariance.Edge
abbrev JetExpr := Root.Contraction.Jets.Expr
abbrev EP := JetExpr × JetExpr

def pointExpr (i : Fin 29) : EP := (slotExpr (slots i).1,slotExpr (slots i).2)
def difference (p q : EP) : EP := (p.1-q.1,p.2-q.2)
def area (p q : EP) : JetExpr := p.1*q.2-p.2*q.1
def norm (p : EP) : JetExpr := p.1*p.1+p.2*p.2

def circumcenter (a b d : EP) : EP :=
  let u := difference b a
  let v := difference d a
  let den := 2*area u v
  (a.1+(norm u*v.2-norm v*u.2)/den, a.2+(norm v*u.1-norm u*v.1)/den)

def seamPoint (a b : EP) : EP :=
  let u := difference b a
  let d := norm u
  let h := (norm b-norm a)/2
  let s := (d-h*h).sqrt
  ((h*u.1+s*u.2)/d,(h*u.2-s*u.1)/d)

def contactId (e : Edge) : Fin 41 :=
  if h : e.val < 72 then ⟨e.val/3,by omega⟩ else ⟨24+(e.val-72)/2,by omega⟩

def witnessExpr (f : Fin 41) : EP :=
  match contact f with
  | .triangle a b d => circumcenter (pointExpr a) (pointExpr b) (pointExpr d)
  | .seam a b => seamPoint (pointExpr a) (pointExpr b)

/-- Two independent coordinates per contact. A triangle has the complementary
third barycentric, a seam has just one free split and its complement. -/
def reaction (f : Fin 41) : EP :=
  let h := witnessExpr f
  match contact f with
  | .triangle a b d =>
    let u := pointExpr a
    let v := pointExpr b
    let w := pointExpr d
    let den := area (difference v u) (difference w u)
    (area (difference v h) (difference w h)/den, area (difference w h) (difference u h)/den)
  | .seam a b =>
    let x := area h (pointExpr a)
    let y := area h (pointExpr b)
    (-y/(x-y),0)

/-- Columns express (beta0,beta1,1-beta0-beta1) or (beta0,1-beta0)
as a common affine combination. -/
def splitCoeffs (e : Edge) : Int × Int × Int :=
  if e.val < 72 then
    if e.val%3 = 0 then (0,1,0) else if e.val%3 = 1 then (0,0,1) else (1,-1,-1)
  else if (e.val-72)%2 = 0 then (0,1,0) else (1,-1,0)

def coeff (c : Int) (v : JetExpr) : JetExpr :=
  if c = 0 then 0 else if c = 1 then v else .lit c * v

def splitExpr (e : Edge) : JetExpr :=
  let a := splitCoeffs e
  let uv := reaction (contactId e)
  Expr.plus (Expr.plus (.lit a.1) (coeff a.2.1 uv.1)) (coeff a.2.2 uv.2)

def lambdaExpr (f : Fin 41) : JetExpr :=
  (.input (weightIndex (orbit f)) : JetExpr) / .lit (orbitSize (orbit f))

def massExpr (e : Edge) : JetExpr := lambdaExpr (contactId e)*splitExpr e

noncomputable def mass (e : Edge) : ℝ := (massExpr e).val exactRoot

def roundedWeight (e : Edge) : ℚ := (rodField e 2 : ℚ)/2^64
def roundedRadiusSq : ℚ := (DiskCovering.N29.Lower.Candidate.FlowBlockData.squaredRadiusNumerator : ℚ)/2^64
def weightError : ℚ := 1/10^18

def checkMass (e : Edge) : Bool :=
  match (massExpr e).replay coordBox 29 with
  | none => false
  | some v => decide (0 < v.v.lo ∧ absUpper (subBounds v.v (pointBounds (roundedWeight e))) ≤ weightError)

def checkSq : Bool := decide (absUpper (subBounds (mulBounds (coordBox 29) (coordBox 29))
  (pointBounds roundedRadiusSq)) ≤ weightError ∧ 1/25 < (coordBox 29).lo^2 ∧
  1/25 < roundedRadiusSq ∧ 0 < (coordBox 29).lo)

theorem actual_weight_boxes : (∀ e, checkMass e = true) ∧ checkSq = true := by native_decide

theorem mass_positive_close (e : Edge) :
    0 < mass e ∧ |mass e-(roundedWeight e : ℝ)| ≤ (weightError : ℝ) := by
  have h := actual_weight_boxes.1 e
  cases he : (massExpr e).replay coordBox 29 with
  | none => simp [checkMass,he] at h
  | some jet =>
    have hc : 0 < jet.v.lo ∧ absUpper (subBounds jet.v (pointBounds (roundedWeight e))) ≤ weightError := by
      simpa [checkMass,he] using h
    have hv : Contains jet.v (mass e) := (Expr.replay_sound coordBox exactRoot_spec.1 29 _ he).1
    exact ⟨lt_of_lt_of_le (Rat.cast_pos.mpr hc.1) hv.1,
      (absUpper_sound (subBounds_contains hv (pointBounds_contains (roundedWeight e)))).trans
        (Rat.cast_le.mpr hc.2)⟩

theorem radius_close :
    |radius^2-(roundedRadiusSq : ℝ)| ≤ (weightError : ℝ) ∧
    (1/25 : ℝ) ≤ radius^2 ∧ (1/25 : ℝ) ≤ roundedRadiusSq := by
  have checked := actual_weight_boxes.2
  unfold checkSq at checked
  have hc := of_decide_eq_true checked
  have hz : Contains (coordBox 29) radius := exactRoot_spec.1 29
  have h2 := mulBounds_contains hz hz
  have hh := (absUpper_sound (subBounds_contains h2 (pointBounds_contains roundedRadiusSq))).trans
    (Rat.cast_le.mpr hc.1)
  have hlo : ((coordBox 29).lo : ℝ) ≥ 0 := (Rat.cast_pos.mpr hc.2.2.2).le
  have hr := pow_le_pow_left₀ hlo hz.1 2
  have hq : ((1/25:ℚ):ℝ) < (((coordBox 29).lo^2 : ℚ):ℝ) := Rat.cast_lt.mpr hc.2.1
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] at hq
  have hb : ((1/25:ℚ):ℝ) ≤ (roundedRadiusSq:ℝ) := Rat.cast_le.mpr hc.2.2.1.le
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hb
  exact ⟨by simpa [pow_two] using hh, hq.le.trans hr, hb⟩

def splitMask (f : Fin 41) (e : Edge) (j : Fin 3) : Int :=
  if contactId e = f then
    if j=0 then (splitCoeffs e).1 else if j=1 then (splitCoeffs e).2.1 else (splitCoeffs e).2.2
  else 0

def orbitCoeff (f : Fin 41) (j : Fin 22) : ℚ :=
  if orbit f = j then (orbitSize j : ℚ)⁻¹ else 0

theorem actual_partition :
    (∀ f j, ∑ e, splitMask f e j = if j=0 then 1 else 0) ∧
    (∀ j, ∑ f, orbitCoeff f j = 1) ∧
    (∀ j, orbit (representative j) = j ∧ 0 < orbitSize j) := by native_decide

private theorem eval_coeff (c : Int) (v : JetExpr) (z : State) :
    (coeff c v).val z = (c:ℝ)*v.val z := by
  by_cases h : c=0
  · simp [h,coeff,val_nat]
  · by_cases h' : c=1
    · simp [h',coeff]
    · simp only [coeff,h,h',ite_false,val_mul,Expr.val,Rat.cast_intCast]

private theorem fiber (z : State) (f : Fin 41) :
    (∑ e, if contactId e=f then (splitExpr e).val z else 0) = 1 := by
  have hm (j : Fin 3) : (∑ e, (splitMask f e j : ℝ)) = if j=0 then 1 else 0 := by
    by_cases hj : j=0
    · subst j
      simp only []
      exact_mod_cast (by simpa using actual_partition.1 f (0:Fin 3) :
        ∑ e, splitMask f e 0 = 1)
    · simpa only [hj,ite_false] using (show (∑ e, (splitMask f e j : ℝ)) = 0 by
        exact_mod_cast (by simpa only [hj,ite_false] using actual_partition.1 f j :
          ∑ e, splitMask f e j = 0))
  have he (e : Edge) : (if contactId e=f then (splitExpr e).val z else 0) =
      (splitMask f e 0:ℝ)+(splitMask f e 1:ℝ)*((reaction f).1.val z)+
        (splitMask f e 2:ℝ)*((reaction f).2.val z) := by
    by_cases h : contactId e=f <;>
      simp [h,splitExpr,splitMask,eval_coeff,Expr.val]
  simp_rw [he,Finset.sum_add_distrib,← Finset.sum_mul,hm]
  norm_num [show (2 : Fin 3) ≠ 0 by decide +kernel]

private theorem eval_lambda (z : State) (f : Fin 41) :
    (lambdaExpr f).val z = ∑ j, (orbitCoeff f j : ℝ)*z (weightIndex j) := by
  simp [lambdaExpr,val_div,Expr.val,orbitCoeff,apply_ite,Finset.sum_ite_eq,
    div_eq_mul_inv,mul_comm]

theorem mass_sum : ∑ e, mass e = 1 := by
  have he (e : Edge) : mass e = ∑ f : Fin 41, (lambdaExpr f).val exactRoot *
      (if contactId e = f then (splitExpr e).val exactRoot else 0) := by
    simp [mass,massExpr,val_mul,mul_ite]
  calc
    _ = ∑ f : Fin 41, ∑ e, (lambdaExpr f).val exactRoot *
        (if contactId e=f then (splitExpr e).val exactRoot else 0) := by
      simp_rw [he]
      exact Finset.sum_comm
    _ = ∑ f : Fin 41, (lambdaExpr f).val exactRoot := by
      simp only [← Finset.mul_sum,fiber,mul_one]
    _ = ∑ j : Fin 22, (∑ f, (orbitCoeff f j : ℝ))*exactRoot (weightIndex j) := by
      simp_rw [eval_lambda]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = 1 := by
      have hs (j : Fin 22) : (∑ f, (orbitCoeff f j : ℝ)) = 1 := by
        exact_mod_cast actual_partition.2.1 j
      simp only [hs,one_mul]
      exact exactRoot_spec.2.2.2

end DiskCovering.N29.Lower.Candidate.FlowRoot
