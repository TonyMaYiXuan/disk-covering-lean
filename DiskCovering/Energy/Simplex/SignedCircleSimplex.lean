module

public import DiskCovering.Energy.Simplex.SignedCircleCertificate
public import DiskCovering.Energy.Simplex.SimplexCopositive

@[expose] public section

/-!
# Whole capped-circle bounds from one scaled Bernstein comparison

If n*h>1, write lambda_k=(h-g_k)/(n*h-1). The ORIGINAL gap vector is the
barycentre of the n full-box vertices. This includes the closing gap.
The entire Taylor polynomial, including its nonzero gradient, becomes a
quadratic in the SAME nonnegative lambda vector. Positive off-diagonal
coefficients are retained as nonnegative; only negative coefficients need
scaled diagonal-dominance payment. A fixed scale can serve a whole family.

All transcendental enclosures are the maintained RationalTrig bounds.
No Gram, stationary-point premise or angle subdivision is introduced.
-/

namespace DiskCovering.Energy.Simplex.SignedCircleSimplex

open scoped BigOperators
open DiskCovering.Energy.Simplex.SignedCircleCertificate

def slack {n p : Nat} (c : Certificate n p) : ℚ := (n : ℚ)*c.gapCap-1

def vertexGap {n p : Nat} (c : Certificate n p) (k j : Fin n) : ℚ :=
  c.gapCap-slack c*(if k=j then 1 else 0)

def displacement {n p : Nat} (c : Certificate n p) (k i : Fin n) : ℚ :=
  (∑ j ∈ prefixSet i, vertexGap c k j)-c.anchor i

def pairDisplacement {n p : Nat} (c : Certificate n p) (e : Fin p) (k : Fin n) : ℚ :=
  displacement c k (c.pairs e).right-displacement c k (c.pairs e).left

def linearAt {n p : Nat} (c : Certificate n p) (k : Fin n) : ℚ :=
  ∑ i, gradientMid c i*displacement c k i

def quadraticAt {n p : Nat} (c : Certificate n p) (k l : Fin n) : ℚ :=
  ∑ e, curvature c e*pairDisplacement c e k*pairDisplacement c e l

def errorBudget {n p : Nat} (c : Certificate n p) : ℚ :=
  ∑ i, gradientError c i*pointRadius c i

def piProductLower (v : ℚ) : ℚ := (if 0≤v then piLower else piUpper)*v
def piSquareProductLower (v : ℚ) : ℚ :=
  (if 0≤v then piLower^2 else piUpper^2)*v

/-- Lower Bernstein coefficients after subtracting the desired lower bound.
The rational pi enclosure is chosen separately for each coefficient sign. -/
def matrix {n p : Nat} (c : Certificate n p) (lower : ℚ) :
    Graph.JointQuadraticForm.QMatrix n := fun k l =>
  anchorLower c-4*piUpper*errorBudget c-lower+
    2*piProductLower (linearAt c k+linearAt c l)+
    4*piSquareProductLower (quadraticAt c k l)

def checkCore {n p : Nat} (c : Certificate n p) (w : Fin n → ℚ) (lower : ℚ) : Bool :=
  decide (0<slack c) && DiskCovering.Energy.Simplex.SimplexCopositive.check (matrix c lower) w

/-- Materialize displacements and coefficients before assembling the matrix.
Every pair displacement is reused for all Bernstein entries. -/
def matrixTable {n p : Nat} (c : Certificate n p) (lower : ℚ) : Array (Array ℚ) :=
  let constant := anchorLower c - 4*piUpper*errorBudget c - lower
  let displacementTable := Array.ofFn fun k : Fin n => Array.ofFn (displacement c k)
  let shift (k i : Fin n) := (displacementTable.getD k.val #[]).getD i.val 0
  let pairShifts := Array.ofFn fun k : Fin n => Array.ofFn fun e : Fin p =>
    shift k (c.pairs e).right - shift k (c.pairs e).left
  let curvatureTable := Array.ofFn (curvature c)
  let gradientTable := Array.ofFn (gradientMid c)
  let linear := Array.ofFn fun k : Fin n =>
    ∑ i : Fin n, gradientTable.getD i.val 0 * shift k i
  Array.ofFn fun k : Fin n => Array.ofFn fun l : Fin n =>
    let left := pairShifts.getD k.val #[]
    let right := pairShifts.getD l.val #[]
    let quadratic := ∑ e : Fin p,
      curvatureTable.getD e.val 0 * left.getD e.val 0 * right.getD e.val 0
    constant + 2*piProductLower (linear.getD k.val 0 + linear.getD l.val 0) +
      4*piSquareProductLower quadratic

def tableView {n : Nat} (a : Array (Array ℚ)) : Graph.JointQuadraticForm.QMatrix n :=
  fun i j => (a.getD i.val #[]).getD j.val 0

theorem matrixTable_eq {n p : Nat} (c : Certificate n p) (lower : ℚ) :
    tableView (matrixTable c lower)=matrix c lower := by
  funext i j
  simp [tableView, matrixTable, matrix, linearAt, quadraticAt, pairDisplacement]

def checkCoreTable {n p : Nat} (c : Certificate n p) (w : Fin n → ℚ) (lower : ℚ) : Bool :=
  decide (0<slack c) && DiskCovering.Energy.Simplex.SimplexCopositive.check (tableView (matrixTable c lower)) w

@[csimp] theorem checkCore_eq_checkCoreTable : @checkCore = @checkCoreTable := by
  funext n p c w lower
  simp only [checkCoreTable,checkCore,matrixTable_eq]

def check {n p : Nat} (c : Certificate n p) (w : Fin n → ℚ) (lower : ℚ) : Bool :=
  baseCheck c && checkCore c w lower

noncomputable section

def barycentric {n p : Nat} (c : Certificate n p) (g : Fin n → ℝ) (k : Fin n) : ℝ :=
  ((c.gapCap : ℝ)-g k)/(slack c : ℝ)

theorem barycentric_nonnegative {n p : Nat} (c : Certificate n p)
    (hslack : 0<slack c) (g u : Fin n → ℝ) (hg : CappedTurns c g u) (k : Fin n) :
    0≤barycentric c g k := by
  apply div_nonneg (sub_nonneg.mpr (hg.capped k))
  exact_mod_cast hslack.le

theorem barycentric_total {n p : Nat} (c : Certificate n p)
    (hslack : 0<slack c) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    (∑ k, barycentric c g k)=1 := by
  have hn : (slack c : ℝ)≠0 := ne_of_gt (by exact_mod_cast hslack)
  simp only [barycentric,←Finset.sum_div,Finset.sum_sub_distrib,hg.total]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hs : (slack c : ℝ)=(n : ℝ)*(c.gapCap : ℝ)-1 := by
    simp [slack]
  rw [←hs]
  exact div_self hn

theorem barycentric_gap {n p : Nat} (c : Certificate n p)
    (hslack : 0<slack c) (g u : Fin n → ℝ) (hg : CappedTurns c g u) (j : Fin n) :
    (∑ k, barycentric c g k*(vertexGap c k j : ℝ))=g j := by
  have htotal := barycentric_total c hslack g u hg
  have hn : (slack c : ℝ)≠0 := ne_of_gt (by exact_mod_cast hslack)
  simp only [vertexGap,Rat.cast_sub,Rat.cast_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,htotal]
  have hi : (∑ k, barycentric c g k*((slack c : ℝ)*
      ((if k=j then (1 : ℚ) else 0 : ℚ) : ℝ)))=
      barycentric c g j*(slack c : ℝ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · simp
  rw [hi]
  simp only [barycentric]
  field_simp
  ring

theorem barycentric_displacement {n p : Nat} (c : Certificate n p)
    (hslack : 0<slack c) (g u : Fin n → ℝ) (hg : CappedTurns c g u) (i : Fin n) :
    (∑ k, barycentric c g k*(displacement c k i : ℝ))=u i-(c.anchor i : ℝ) := by
  have htotal := barycentric_total c hslack g u hg
  simp only [displacement,Rat.cast_sub,Rat.cast_sum,mul_sub,Finset.mul_sum]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,htotal]
  rw [Finset.sum_comm]
  simp_rw [barycentric_gap c hslack g u hg]
  rw [←hg.prefix i]
  ring

theorem barycentric_pair {n p : Nat} (c : Certificate n p)
    (hslack : 0<slack c) (g u : Fin n → ℝ) (hg : CappedTurns c g u) (e : Fin p) :
    (∑ k, barycentric c g k*(pairDisplacement c e k : ℝ))=
      (u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ) := by
  simp only [pairDisplacement,Rat.cast_sub,mul_sub,Finset.sum_sub_distrib]
  rw [barycentric_displacement c hslack g u hg,
    barycentric_displacement c hslack g u hg]
  simp only [anchorDifference,Rat.cast_sub]
  ring

theorem barycentric_linear {n p : Nat} (c : Certificate n p)
    (hslack : 0<slack c) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    (∑ k, barycentric c g k*(linearAt c k : ℝ))=
      ∑ i, (gradientMid c i : ℝ)*(u i-(c.anchor i : ℝ)) := by
  simp only [linearAt,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (gradientMid c i : ℝ)*∑ k, barycentric c g k*(displacement c k i : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [barycentric_displacement c hslack g u hg]

theorem piProductLower_sound (v : ℚ) :
    (piProductLower v : ℝ)≤Real.pi*(v : ℝ) := by
  by_cases hv : 0≤v
  · simp only [piProductLower,hv,ite_true,Rat.cast_mul]
    exact mul_le_mul_of_nonneg_right pi_bounds.1 (by exact_mod_cast hv)
  · simp only [piProductLower,hv,ite_false,Rat.cast_mul]
    exact mul_le_mul_of_nonpos_right pi_bounds.2 (by exact_mod_cast le_of_not_ge hv)

theorem piSquareProductLower_sound (v : ℚ) :
    (piSquareProductLower v : ℝ)≤Real.pi^2*(v : ℝ) := by
  have hpi0 : (0 : ℝ)≤(piLower : ℝ) := by norm_num [piLower]
  have hlo : (piLower : ℝ)^2≤Real.pi^2 :=
    (sq_le_sq₀ hpi0 Real.pi_pos.le).2 pi_bounds.1
  have hhi : Real.pi^2≤(piUpper : ℝ)^2 :=
    (sq_le_sq₀ Real.pi_pos.le (Real.pi_pos.le.trans pi_bounds.2)).2 pi_bounds.2
  by_cases hv : 0≤v
  · simp only [piSquareProductLower,hv,ite_true,Rat.cast_mul,Rat.cast_pow]
    exact mul_le_mul_of_nonneg_right hlo (by exact_mod_cast hv)
  · simp only [piSquareProductLower,hv,ite_false,Rat.cast_mul,Rat.cast_pow]
    exact mul_le_mul_of_nonpos_right hhi (by exact_mod_cast le_of_not_ge hv)

def realMatrix {n p : Nat} (c : Certificate n p) (lower : ℚ) (k l : Fin n) : ℝ :=
  (anchorLower c : ℝ)-4*(piUpper : ℝ)*(errorBudget c : ℝ)-(lower : ℝ)+
    2*Real.pi*((linearAt c k : ℝ)+(linearAt c l : ℝ))+
    4*Real.pi^2*(quadraticAt c k l : ℝ)

theorem matrix_lower {n p : Nat} (c : Certificate n p) (lower : ℚ) (k l : Fin n) :
    (matrix c lower k l : ℝ)≤realMatrix c lower k l := by
  have hlin:=piProductLower_sound (linearAt c k+linearAt c l)
  have hquad:=piSquareProductLower_sound (quadraticAt c k l)
  simp only [Rat.cast_add] at hlin
  simp only [matrix,realMatrix,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  linarith

/-- Pure finite polynomial identity; all vertices refer to one lambda. -/
theorem quadratic_sum_identity {n p : Nat} (m : Fin p → ℝ)
    (v : Fin p → Fin n → ℝ) (a : Fin n → ℝ) :
    (∑ k, ∑ l, (∑ e, m e*v e k*v e l)*a k*a l)=
      ∑ e, m e*(∑ k, a k*v e k)^2 := by
  calc
    _ = ∑ k, ∑ l, ∑ e, m e*(a k*v e k)*(a l*v e l) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = ∑ e, ∑ k, ∑ l, m e*(a k*v e k)*(a l*v e l) := by
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring

theorem matrix_identity {n p : Nat} (c : Certificate n p) (lower : ℚ)
    (hslack : 0<slack c) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    Graph.RationalGramRemainder.realQuad (realMatrix c lower) (barycentric c g)=
      (anchorLower c : ℝ)-4*(piUpper : ℝ)*(errorBudget c : ℝ)-(lower : ℝ)+
      4*Real.pi*(∑ i, (gradientMid c i : ℝ)*(u i-(c.anchor i : ℝ)))+
      4*Real.pi^2*(∑ e, (curvature c e : ℝ)*
        ((u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ))^2) := by
  let a:=barycentric c g
  have ha : (∑ k, a k)=1 := barycentric_total c hslack g u hg
  have hlin := barycentric_linear c hslack g u hg
  have hpair (e : Fin p) :
      (∑ k, a k*(pairDisplacement c e k : ℝ)) =
        (u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ) :=
    barycentric_pair c hslack g u hg e
  have hquad : (∑ k, ∑ l, (quadraticAt c k l : ℝ)*a k*a l) =
      ∑ e, (curvature c e : ℝ) *
        ((u (c.pairs e).right-u (c.pairs e).left)-(anchorDifference c e : ℝ))^2 := by
    simp only [quadraticAt,Rat.cast_sum,Rat.cast_mul]
    rw [quadratic_sum_identity]
    simp_rw [hpair]
  unfold Graph.RationalGramRemainder.realQuad realMatrix
  simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hconst (b : ℝ) : (∑ k, ∑ l, b*a k*a l)=b := by
    simp only [←Finset.mul_sum,ha,mul_one]
  have hleft : (∑ k, ∑ l,
      (2*Real.pi*((linearAt c k : ℝ)+(linearAt c l : ℝ)))*a k*a l)=
      4*Real.pi*(∑ k, a k*(linearAt c k : ℝ)) := by
    simp only [mul_add,add_mul,Finset.sum_add_distrib]
    have h1 : (∑ k, ∑ l, 2*Real.pi*(linearAt c k : ℝ)*a k*a l)=
        2*Real.pi*∑ k, a k*(linearAt c k : ℝ) := by
      calc
        _ = ∑ k, (2*Real.pi*(linearAt c k : ℝ)*a k)*(∑ l, a l) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
        _ = ∑ k, 2*Real.pi*(linearAt c k : ℝ)*a k := by rw [ha]; simp
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    have h2 : (∑ k, ∑ l, 2*Real.pi*(linearAt c l : ℝ)*a k*a l)=
        2*Real.pi*∑ k, a k*(linearAt c k : ℝ) := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ k, ∑ l, 2*Real.pi*(linearAt c k : ℝ)*a k*a l := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          ring
        _ = _ := h1
    rw [h1,h2]
    ring
  have hq : (∑ k, ∑ l, 4*Real.pi^2*(quadraticAt c k l : ℝ)*a k*a l)=
      4*Real.pi^2*(∑ k, ∑ l, (quadraticAt c k l : ℝ)*a k*a l) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hconst,hconst,hconst,hleft,hq,hquad,hlin]

theorem gradient_error_payment {n p : Nat} (c : Certificate n p)
    (hc : baseCheck c=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    (∑ i, (gradientMid c i : ℝ)*(u i-(c.anchor i : ℝ)))-(errorBudget c : ℝ)≤
      ∑ i, gradient c i*(u i-(c.anchor i : ℝ)) := by
  have hi (i : Fin n) :
      (gradientMid c i : ℝ)*(u i-(c.anchor i : ℝ))-
        (gradientError c i : ℝ)*(pointRadius c i : ℝ)≤
        gradient c i*(u i-(c.anchor i : ℝ)) := by
    have he:=gradient_error c hc i
    have hd:=point_displacement c g u hg i
    have he0 : (0 : ℝ)≤(gradientError c i : ℝ):=(abs_nonneg _).trans he
    have hm : |(gradient c i-(gradientMid c i : ℝ))*(u i-(c.anchor i : ℝ))|≤
        (gradientError c i : ℝ)*(pointRadius c i : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul he hd (abs_nonneg _) he0
    have hh:=(abs_le.mp hm).1
    nlinarith
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hi i)
  simpa only [errorBudget,Rat.cast_sum,Rat.cast_mul,Finset.sum_sub_distrib] using hh

theorem check_sound {n p : Nat} (c : Certificate n p) (w : Fin n → ℚ) (lower : ℚ)
    (hc : check c w lower=true) (g u : Fin n → ℝ) (hg : CappedTurns c g u) :
    (lower : ℝ)≤energy c u := by
  obtain ⟨hbase,hcore⟩:=Bool.and_eq_true_iff.mp hc
  obtain ⟨hslack,hmatrix⟩:=Bool.and_eq_true_iff.mp hcore
  have hslack' : 0<slack c := of_decide_eq_true hslack
  have hnonneg:=DiskCovering.Energy.Simplex.SimplexCopositive.check_sound (matrix c lower) w hmatrix
    (barycentric c g) (barycentric_nonnegative c hslack' g u hg)
  have hcomparison:=DiskCovering.Energy.Simplex.SimplexCopositive.entrywise_lower (matrix c lower)
    (realMatrix c lower) (matrix_lower c lower) (barycentric c g)
    (barycentric_nonnegative c hslack' g u hg)
  have hpoly:=hnonneg.trans hcomparison
  rw [matrix_identity c lower hslack' g u hg] at hpoly
  have ha (e : Fin p) : (anchorDifference c e : ℝ)∈
      Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ) := by
    have he:=(base_conditions_of_check c hbase).2 e
    exact ⟨by exact_mod_cast he.2.1,by exact_mod_cast he.2.2.1⟩
  have hx (e : Fin p) : u (c.pairs e).right-u (c.pairs e).left∈
      Set.Icc (pairLower c e : ℝ) (pairUpper c e : ℝ) := pair_bounds c hbase g u hg e
  have ht:=Analytic.SignedCircleTangent.pair_sum_lower
    (fun e=>((c.pairs e).weight : ℝ)) (fun e=>(pairLower c e : ℝ))
    (fun e=>(pairUpper c e : ℝ)) (fun e=>(anchorDifference c e : ℝ))
    (fun e=>u (c.pairs e).right-u (c.pairs e).left) (fun e=>(curvature c e : ℝ))
    ha hx (fun e _ hy=>curvature_sound c hbase e hy)
  rw [linear_identity] at ht
  have hanchor:=anchor_lower_sound c hbase
  have he:=gradient_error_payment c hbase g u hg
  have herror0 : (0 : ℝ)≤(errorBudget c : ℝ) := by
    simp only [errorBudget,Rat.cast_sum,Rat.cast_mul]
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg ((abs_nonneg _).trans (gradient_error c hbase i))
      ((abs_nonneg _).trans (point_displacement c g u hg i))
  have hpi:=mul_le_mul_of_nonneg_right pi_bounds.2 herror0
  have he':=mul_le_mul_of_nonneg_left he (show 0≤4*Real.pi by positivity)
  change _≤energy c u at ht
  linarith

end
end DiskCovering.Energy.Simplex.SignedCircleSimplex
