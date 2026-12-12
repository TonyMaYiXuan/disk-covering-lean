module

public import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Energy.Graph.JointQuadraticForm
public import DiskCovering.Exact.Matrix.RationalLDL
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.Energy.Analytic.CircleAnchorArea
meta import DiskCovering.Energy.Graph.JointQuadraticForm
meta import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

/-! CircleAnchorAreaBranch.lean.in with the fourteen actual switches and their
two owner rods. The single rational Gram test contains no orbit enumeration. -/

namespace DiskCovering.N25.Lower.Classification.B14Budget
open Geometry.Basic (cross sqNorm)

open Energy.Graph.JointQuadraticForm
open scoped BigOperators

abbrev Index := Fin 14
abbrev Site := Fin 28
abbrev Coordinate := Fin 56
abbrev Form := QMatrix 56

def basis (k : Coordinate) (j : Coordinate) : ℚ := if j=k then 1 else 0

def difference (k h : Coordinate) (j : Coordinate) : ℚ := basis k j - basis h j

def xIndex (i : Site) : Coordinate := Fin.castAdd 28 i
def yIndex (i : Site) : Coordinate := Fin.natAdd 28 i
def anchor (i : Index) : Site := Fin.castAdd 14 i
def owner (i : Index) : Site := Fin.natAdd 14 i

def normForm (a : Site) : Form := fun i j =>
  outer (basis (xIndex a)) (basis (xIndex a)) i j +
  outer (basis (yIndex a)) (basis (yIndex a)) i j

def crossForm (a b : Site) : Form := fun i j =>
  symOuter (basis (xIndex a)) (basis (yIndex b)) i j -
  symOuter (basis (yIndex a)) (basis (xIndex b)) i j

def distForm (a b : Site) : Form := fun i j =>
  outer (difference (xIndex a) (xIndex b)) (difference (xIndex a) (xIndex b)) i j +
  outer (difference (yIndex a) (yIndex b)) (difference (yIndex a) (yIndex b)) i j

def rodPrice : ℚ := 47163/50000
def areaPrice : ℚ := 6963/8000
def unitPrice : ℚ := 1/100000

def localForm (k : Index) : Form := fun i j =>
  rodPrice * (distForm (anchor k) (owner k) i j + distForm (anchor k) (owner (k+1)) i j) +
  (areaPrice/2) * crossForm (owner k) (owner (k+1)) i j +
  unitPrice * normForm (anchor k) i j -
  (1/2) * crossForm (anchor k) (anchor (k+1)) i j -
  (1/5) * distForm (anchor k) (anchor (k+1)) i j

def matrix : Form := fun i j => ∑ k : Index, localForm k i j

private def gram : Energy.Graph.GramDomination.Certificate 56 56 :=
  let s := Exact.Matrix.RationalLDL.final matrix
  ⟨fun k i => s.lower i k,s.pivots⟩

private theorem gram_gate : Energy.Graph.GramDomination.check matrix gram = true := by native_decide

private theorem basis_dot (k : Coordinate) (u : Coordinate → ℝ) :
    Energy.Graph.JointQuadraticForm.dot (basis k) u = u k := by
  unfold Energy.Graph.JointQuadraticForm.dot basis
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem difference_dot (k h : Coordinate) (u : Coordinate → ℝ) :
    Energy.Graph.JointQuadraticForm.dot (difference k h) u = u k-u h := by
  simp only [Energy.Graph.JointQuadraticForm.dot,difference,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  exact congrArg₂ (·-·) (basis_dot k u) (basis_dot h u)

noncomputable def packedPoint (u : Coordinate → ℝ) (i : Site) : Point :=
  (u (xIndex i),u (yIndex i))

private theorem norm_eval (a : Site) (u : Coordinate → ℝ) :
    qEval (normForm a) u = sqNorm (packedPoint u a) := by
  unfold normForm
  rw [eval_add, eval_outer_self, eval_outer_self]
  simp only [basis_dot, sqNorm, packedPoint]

private theorem cross_eval (a b : Site) (u : Coordinate → ℝ) :
    qEval (crossForm a b) u = cross (packedPoint u a) (packedPoint u b) := by
  unfold crossForm
  rw [eval_sub, eval_symOuter, eval_symOuter]
  simp only [basis_dot, cross, packedPoint]

private theorem dist_eval (a b : Site) (u : Coordinate → ℝ) :
    qEval (distForm a b) u = sqDist (packedPoint u a) (packedPoint u b) := by
  unfold distForm
  rw [eval_add, eval_outer_self, eval_outer_self]
  simp only [difference_dot, sqDist, packedPoint]

private noncomputable def packedCoordinates (z o : Index → Point) (i : Coordinate) : ℝ :=
  let p (j : Site) := Fin.addCases (motive := fun _ => Point) z o j
  Fin.addCases (motive := fun _ => ℝ) (fun j => (p j).1) (fun j => (p j).2) i

private theorem packedCoordinates_eval (z o : Index → Point) (i : Site) :
    packedPoint (packedCoordinates z o) i = Fin.addCases (motive := fun _ => Point) z o i := by
  simp only [packedPoint, packedCoordinates, xIndex, yIndex, Fin.addCases_left, Fin.addCases_right,
    Prod.mk.eta]

private theorem localForm_eval (k : Index) (u : Coordinate → ℝ) :
    qEval (localForm k) u =
      (rodPrice : ℝ) * (sqDist (packedPoint u (anchor k)) (packedPoint u (owner k)) +
        sqDist (packedPoint u (anchor k)) (packedPoint u (owner (k+1)))) +
      (areaPrice : ℝ) / 2 * cross (packedPoint u (owner k)) (packedPoint u (owner (k+1))) +
      (unitPrice : ℝ) * sqNorm (packedPoint u (anchor k)) -
      cross (packedPoint u (anchor k)) (packedPoint u (anchor (k+1))) / 2 -
      sqDist (packedPoint u (anchor k)) (packedPoint u (anchor (k+1))) / 5 := by
  unfold localForm
  rw [eval_sub, eval_sub, eval_add, eval_add, eval_smul, eval_smul, eval_smul, eval_smul, eval_smul,
    eval_add]
  simp only [dist_eval, cross_eval, norm_eval, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

/-- Ordered physical budget with both rods of each switch and just one copy
of each signed owner/anchor edge, including the seam. -/
theorem signed_budget (z o : Index → Point) :
    ∑ i, (cross (z i) (z (i+1))/2 + sqDist (z i) (z (i+1))/5) ≤
    (rodPrice : ℝ) * ∑ i, (sqDist (z i) (o i) + sqDist (z i) (o (i+1))) +
    (areaPrice : ℝ) * Energy.Analytic.CircleAnchorArea.area (fun i : Index => i+1) o +
    (unitPrice : ℝ) * ∑ i, sqNorm (z i) := by
  let u := packedCoordinates z o
  have hz (i : Index) : packedPoint u (anchor i) = z i :=
    (packedCoordinates_eval z o (anchor i)).trans (Fin.addCases_left i)
  have ho (i : Index) : packedPoint u (owner i) = o i :=
    (packedCoordinates_eval z o (owner i)).trans (Fin.addCases_right i)
  have hp : 0 ≤ qEval matrix u := Energy.Graph.GramDomination.check_sound matrix gram gram_gate u
  rw [show qEval matrix u = ∑ k, qEval (localForm k) u from eval_sum localForm u] at hp
  simp only [localForm_eval, ho, hz, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div] at hp
  simp only [Energy.Analytic.CircleAnchorArea.area, Finset.sum_add_distrib, ← Finset.sum_div]
  norm_num [rodPrice,areaPrice,unitPrice] at hp ⊢
  linarith only [hp]

theorem signed_budget_of_count {n : ℕ} (hn : n=14) (step : Fin n → Fin n)
    (hstep : ∀ i, (step i).val = (i.val+1)%n) (z o : Fin n → Point) :
    ∑ i, (cross (z i) (z (step i))/2 + sqDist (z i) (z (step i))/5) ≤
    (rodPrice : ℝ) * ∑ i, (sqDist (z i) (o i) + sqDist (z i) (o (step i))) +
    (areaPrice : ℝ) * Energy.Analytic.CircleAnchorArea.area step o +
    (unitPrice : ℝ) * ∑ i, sqNorm (z i) := by
  subst n
  have he : step = (fun i : Index => i+1) := funext (fun i => Fin.ext (hstep i))
  rw [he]
  exact signed_budget z o

/-- Taylor lower bounds on the whole closed responsibility interval. -/
theorem arc_energy_lower {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 121/250) :
    x/2+(1557/10000)*x^2 ≤ Real.sin x/2 + 4/5*(Real.sin (x/2))^2 := by
  have hsin := Real.sin_ge_sub_cube h0
  have hhalf := Real.sin_ge_sub_cube (show 0 ≤ x/2 by linarith)
  have hsq : 0 ≤ x^2 := sq_nonneg _
  have hx2 := mul_self_le_mul_self h0 h1
  have hac : 0 ≤ x/2-(x/2)^3/6 := by
    have hh : 0 ≤ (1-x^2/24) := by nlinarith only [hx2]
    nlinarith only [mul_nonneg h0 hh]
  have hss := mul_self_le_mul_self hac hhalf
  have hx3 := mul_le_mul_of_nonneg_right h1 hsq
  have hx4 := mul_le_mul_of_nonneg_right hx2 hsq
  nlinarith only [hsin,hss,hx3,hx4,sq_nonneg (x^3),hsq]

theorem ring_energy_lower {n : ℕ} (hn : n=14) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 121/250) (ht : ∑ i, g i=2*Real.pi) :
    (179/50 : ℝ) < ∑ i, (Real.sin (g i)/2 + 4/5*(Real.sin (g i/2))^2) := by
  subst n
  have variance := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 14)))
    (fun i _ => sq_nonneg (g i-Real.pi/7))
  have hterm (i : Fin 14) : (g i-Real.pi/7)^2 =
      (g i)^2-(2*Real.pi/7)*g i+(Real.pi/7)^2 := by ring
  simp_rw [hterm] at variance
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ht] at variance
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at variance
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 14)))
    (fun i _ => arc_energy_lower (hg i).1 (hg i).2)
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,ht] at hsum
  have hpi : (314159/100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hs := mul_self_le_mul_self (by norm_num : (0:ℝ)≤314159/100000) hpi.le
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  nlinarith only [hpi,hs,hsum,variance]

def price (q : Array Int) (k : Nat) : ℚ := (q.getD k 0 : ℚ)/100000
def radiusSq : ℚ := (239147/1000000)^2
def faceCap : ℚ := 3*(17321/10000)/4*radiusSq

def chordTerm (q : Array Int) (k : Index) : Form := fun i j =>
  price q (2*k.val) * distForm (anchor k) (owner k) i j +
  price q (2*k.val+1) * distForm (anchor k) (owner (k+1)) i j +
  (price q 42/2) * crossForm (owner k) (owner (k+1)) i j +
  price q (28+k.val) * normForm (anchor k) i j -
  (1/2) * crossForm (anchor k) (anchor (k+1)) i j -
  (1/5) * distForm (anchor k) (anchor (k+1)) i j

def chordMatrix (q : Array Int) : Form := fun i j =>
  (∑ k : Index, chordTerm q k i j) + price q 43 * distForm (owner 0) (owner 2) i j

private theorem chordTerm_eval (q : Array Int) (k : Index) (u : Coordinate → ℝ) :
    qEval (chordTerm q k) u =
      (price q (2*k.val) : ℝ) * sqDist (packedPoint u (anchor k)) (packedPoint u (owner k)) +
      (price q (2*k.val+1) : ℝ) * sqDist (packedPoint u (anchor k)) (packedPoint u (owner (k+1))) +
      (price q 42 : ℝ) / 2 * cross (packedPoint u (owner k)) (packedPoint u (owner (k+1))) +
      (price q (28+k.val) : ℝ) * sqNorm (packedPoint u (anchor k)) -
      cross (packedPoint u (anchor k)) (packedPoint u (anchor (k+1))) / 2 -
      sqDist (packedPoint u (anchor k)) (packedPoint u (anchor (k+1))) / 5 := by
  unfold chordTerm
  rw [eval_sub, eval_sub, eval_add, eval_add, eval_add, eval_smul, eval_smul, eval_smul, eval_smul,
    eval_smul, eval_smul]
  simp only [dist_eval, cross_eval, norm_eval, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

def chordCost (q : Array Int) : ℚ :=
  (∑ k : Index, ((price q (2*k.val) + price q (2*k.val+1))*radiusSq + price q (28+k.val))) +
  price q 42*(34*faceCap) + price q 43*(4*radiusSq)

def chordGram (q : Array Int) : Energy.Graph.GramDomination.Certificate 56 56 :=
  let s := Exact.Matrix.RationalLDL.final (chordMatrix q)
  ⟨fun k i => s.lower i k,s.pivots⟩

def chordCheck (q : Array Int) : Bool :=
  decide (q.size=44 ∧ (∀ k : Index, 0 ≤ price q (2*k.val) ∧ 0 ≤ price q (2*k.val+1)) ∧
    0 ≤ price q 42 ∧ 0 ≤ price q 43 ∧ chordCost q < 359/100) &&
    Energy.Graph.GramDomination.check (chordMatrix q) (chordGram q)

/-- A single original edge from owner zero to owner two is incompatible
with the whole fourteen-owner boundary. All costs use the same original points. -/
theorem chordCheck_sound (q : Array Int) (h : chordCheck q = true) (z o : Index → Point)
    (hu : ∀ k, sqNorm (z k)=1)
    (hr : ∀ k, sqDist (z k) (o k) ≤ (radiusSq : ℝ) ∧ sqDist (z k) (o (k+1)) ≤ (radiusSq : ℝ))
    (ha : Energy.Analytic.CircleAnchorArea.area (fun k : Index => k+1) o ≤ 34*(faceCap : ℝ))
    (hs : (359/100 : ℝ) < ∑ i, (cross (z i) (z (i+1))/2 + sqDist (z i) (z (i+1))/5))
    (hc : sqDist (o 0) (o 2) ≤ 4*(radiusSq : ℝ)) : False := by
  have hboth := Bool.and_eq_true_iff.mp h
  have hw := of_decide_eq_true hboth.1
  have hcost : (chordCost q : ℝ) < 359/100 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hw.2.2.2.2
  have w0 (i : Index) : (0 : ℝ) ≤ price q (2*i.val) := by exact_mod_cast (hw.2.1 i).1
  have w1 (i : Index) : (0 : ℝ) ≤ price q (2*i.val+1) := by exact_mod_cast (hw.2.1 i).2
  have wa : (0 : ℝ) ≤ price q 42 := by exact_mod_cast hw.2.2.1
  have wc : (0 : ℝ) ≤ price q 43 := by exact_mod_cast hw.2.2.2.1
  let u := packedCoordinates z o
  have hz (i : Index) : packedPoint u (anchor i) = z i :=
    (packedCoordinates_eval z o (anchor i)).trans (Fin.addCases_left i)
  have ho (i : Index) : packedPoint u (owner i) = o i :=
    (packedCoordinates_eval z o (owner i)).trans (Fin.addCases_right i)
  have hp : 0 ≤ qEval (chordMatrix q) u :=
    Energy.Graph.GramDomination.check_sound (chordMatrix q) (chordGram q) hboth.2 u
  have bound : (∑ i : Index, ((price q (2*i.val) : ℝ)*sqDist (z i) (o i) +
      (price q (2*i.val+1) : ℝ)*sqDist (z i) (o (i+1)) + (price q (28+i.val) : ℝ))) ≤
      ∑ i : Index, (((price q (2*i.val) : ℝ)+(price q (2*i.val+1) : ℝ))*(radiusSq : ℝ) +
        (price q (28+i.val) : ℝ)) := by
    apply Finset.sum_le_sum
    intro i _
    rw [add_mul]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hr i).1 (w0 i))
      (mul_le_mul_of_nonneg_left (hr i).2 (w1 i))) le_rfl
  have hA := mul_le_mul_of_nonneg_left ha wa
  have hC := mul_le_mul_of_nonneg_left hc wc
  have hm : qEval (chordMatrix q) u = (∑ k, qEval (chordTerm q k) u) +
      (price q 43 : ℝ) * sqDist (o 0) (o 2) := by
    unfold chordMatrix
    rw [eval_add, eval_sum, eval_smul, dist_eval, ho, ho]
  rw [hm] at hp
  simp only [chordTerm_eval, ho, hz, hu, mul_one] at hp
  simp only [chordCost,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_ofNat] at hcost
  simp only [Energy.Analytic.CircleAnchorArea.area] at hA
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    div_eq_mul_inv,← Finset.sum_mul] at hp bound hs hcost hA
  linarith only [hp,bound,hs,hcost,hA,hC]

private noncomputable def anglePoly (x : ℝ) : ℝ := x/2+x^2/5-x^3/12-x^4/60
private noncomputable def middle : ℝ := 449/1000
private noncomputable def slope : ℝ := 1/2+2*middle/5-middle^2/4-middle^3/15

private theorem angle_tangent {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 121/250) :
    anglePoly middle+slope*(x-middle) ≤ Real.sin x/2+4/5*(Real.sin (x/2))^2 := by
  have hx := mul_self_le_mul_self h0 h1
  have h := Real.sin_ge_sub_cube h0
  have hhalf := Real.sin_ge_sub_cube (show 0 ≤ x/2 by linarith)
  have hlow : 0 ≤ x/2-(x/2)^3/6 := by
    have hh : 0 ≤ 1-x^2/24 := by nlinarith only [hx]
    nlinarith only [mul_nonneg h0 hh]
  have hs := mul_self_le_mul_self hlow hhalf
  have hpos : 0 ≤ 1/5-(x+2*middle)/12-(x^2+2*x*middle+3*middle^2)/60 := by
    dsimp [middle]
    nlinarith only [h1,hx]
  have hid : anglePoly x-anglePoly middle-slope*(x-middle) =
      (x-middle)^2*(1/5-(x+2*middle)/12-(x^2+2*x*middle+3*middle^2)/60) := by
    dsimp [anglePoly,slope]
    ring
  have htan : anglePoly middle+slope*(x-middle) ≤ anglePoly x := by
    linarith only [hid,mul_nonneg (sq_nonneg (x-middle)) hpos]
  dsimp [anglePoly] at htan ⊢
  nlinarith only [htan,h,hs,sq_nonneg (x^3)]

theorem ring_energy_lower_sharp {n : ℕ} (hn : n=14) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 121/250) (ht : ∑ i, g i=2*Real.pi) :
    (359/100 : ℝ) < ∑ i, (Real.sin (g i)/2 + 4/5*(Real.sin (g i/2))^2) := by
  subst n
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 14)))
    (fun i _ => angle_tangent (hg i).1 (hg i).2)
  calc
    (359/100 : ℝ) < ∑ i : Fin 14, (anglePoly middle+slope*(g i-middle)) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,ht]
      simp [anglePoly,middle,slope]
      linarith [Real.pi_gt_d20]
    _ ≤ _ := hsum

theorem ring_energy_lower_fifteen {n : ℕ} (hn : n=15) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 121/250) (ht : ∑ i, g i=2*Real.pi) :
    (3567/1000 : ℝ) < ∑ i, (Real.sin (g i)/2 + 4/5*(Real.sin (g i/2))^2) := by
  subst n
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 15)))
    (fun i _ => angle_tangent (hg i).1 (hg i).2)
  calc
    (3567/1000 : ℝ) < ∑ i : Fin 15, (anglePoly middle+slope*(g i-middle)) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,ht]
      simp [anglePoly,middle,slope]
      linarith [Real.pi_gt_d20]
    _ ≤ _ := hsum

/-- Cyclic translations transport the single checked two-step edge. -/
theorem chord_excludes_at {n : ℕ} (hn : n=14) (step : Fin n → Fin n)
    (hstep : ∀ i, (step i).val = (i.val+1)%n) (q : Array Int) (hq : chordCheck q = true)
    (z o : Fin n → Point) (hu : ∀ k, sqNorm (z k)=1)
    (hr : ∀ k, sqDist (z k) (o k) ≤ (radiusSq : ℝ) ∧ sqDist (z k) (o (step k)) ≤ (radiusSq : ℝ))
    (ha : Energy.Analytic.CircleAnchorArea.area step o ≤ 34*(faceCap : ℝ))
    (hs : (359/100 : ℝ) < ∑ i, (cross (z i) (z (step i))/2 + sqDist (z i) (z (step i))/5))
    (k : Fin n) (hc : sqDist (o k) (o (step (step k))) ≤ 4*(radiusSq : ℝ)) : False := by
  subst n
  have he : step = (fun i : Index => i+1) := funext (fun i => Fin.ext (hstep i))
  subst step
  let R := fun j : Index => k+j
  have hnext (j : Index) : R (j+1) = R j+1 := (add_assoc k j 1).symm
  have inj : Function.Injective R := fun _ _ h => add_left_cancel h
  have perm (f : Index → ℝ) : (∑ i, f (R i)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.ofBijective R ⟨inj,Finite.surjective_of_injective inj⟩) f
  apply chordCheck_sound q hq (fun j => z (R j)) (fun j => o (R j))
  · intro j
    exact hu (R j)
  · intro j
    rw [hnext]
    exact hr (R j)
  · dsimp only [Energy.Analytic.CircleAnchorArea.area]
    simp_rw [hnext]
    rw [perm (fun j => cross (o j) (o (j+1)))]
    exact ha
  · simp_rw [hnext]
    rw [perm (fun j => cross (z j) (z (j+1))/2 + sqDist (z j) (z (j+1))/5)]
    exact hs
  · have h2 : (2:Index) = 1+1 := by decide
    simpa [R,h2,add_assoc] using hc

end DiskCovering.N25.Lower.Classification.B14Budget
