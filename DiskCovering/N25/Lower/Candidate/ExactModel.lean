module

public import DiskCovering.N25.Lower.Candidate.Input
public import DiskCovering.N25.Upper.QuadraticPair
public import DiskCovering.N25.Root.ExactRoot
public import DiskCovering.Energy.Harmonic.HarmonicFourier
public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis
public import DiskCovering.Energy.Harmonic.TargetVarianceDifferential

@[expose] public section

/-! Exact response and same-root identities for the original 128-rod graph.
The finite gate checks rational pairs. The semantic theorems below translate
those identities to the single real response used by every later inequality.
No uniqueness or inverse-matrix premise is needed: a balanced test response
is sufficient for the harmonic-flow lower-bound theorem. -/

namespace DiskCovering.N25.Lower.Candidate
open Root (radius radius_sq)
open Energy.Graph (divergence scalarDivergence weightedForce)
open Geometry.Basic (dot sqNorm vsmul vsub)

open scoped BigOperators
open Upper.QuadraticPair

abbrev QTwo := Upper.QuadraticPair.Data
abbrev QPoint := QTwo × QTwo

structure ResponseCertificate where
  weights : Array QTwo
  response : Array QTwo
  contacts : Array QTwo
  deriving Repr, DecidableEq

def weightQ (c : ResponseCertificate) (e : Edge) : QTwo := c.weights[e.val]?.getD 0

def responseQ (c : ResponseCertificate) (v : Vertex) (i : Anchor) : QTwo :=
  c.response[v.val * 16 + i.val]?.getD 0

def contactQ (c : ResponseCertificate) (v : Vertex) : QPoint :=
  (c.contacts[2 * v.val]?.getD 0, c.contacts[2 * v.val + 1]?.getD 0)

def targetQ : QTwo := (1, -2/3)
def targetOverSixteenQ : QTwo := (1/16, -1/24)

def qDot (p q : QPoint) : QTwo :=
  Upper.QuadraticPair.mul 2 p.1 q.1 + Upper.QuadraticPair.mul 2 p.2 q.2

def qSub (p q : QPoint) : QPoint := (p.1-q.1, p.2-q.2)

def qScale (a : QTwo) (p : QPoint) : QPoint :=
  (Upper.QuadraticPair.mul 2 a p.1, Upper.QuadraticPair.mul 2 a p.2)

def differenceQ (c : ResponseCertificate) (e : Edge) (i : Anchor) : QTwo :=
  responseQ c (edges e).1 i - responseQ c (edges e).2 i

def balanceQ (c : ResponseCertificate) (v : Vertex) (i : Anchor) : QTwo :=
  (∑ e : Edge, if (edges e).1 = v then
    Upper.QuadraticPair.mul 2 (weightQ c e) (differenceQ c e i) else 0) -
  (∑ e : Edge, if (edges e).2 = v then
    Upper.QuadraticPair.mul 2 (weightQ c e) (differenceQ c e i) else 0)

def contactDivergenceQ (c : ResponseCertificate) (v : Vertex) : QPoint :=
  ((∑ e : Edge, if (edges e).1 = v then
      (qScale (weightQ c e) (qSub (contactQ c (edges e).1)
        (contactQ c (edges e).2))).1 else 0) -
    (∑ e : Edge, if (edges e).2 = v then
      (qScale (weightQ c e) (qSub (contactQ c (edges e).1)
        (contactQ c (edges e).2))).1 else 0),
   (∑ e : Edge, if (edges e).1 = v then
      (qScale (weightQ c e) (qSub (contactQ c (edges e).1)
        (contactQ c (edges e).2))).2 else 0) -
    (∑ e : Edge, if (edges e).2 = v then
      (qScale (weightQ c e) (qSub (contactQ c (edges e).1)
        (contactQ c (edges e).2))).2 else 0))

def ResponseIdentities (c : ResponseCertificate) : Prop :=
  c.weights.size = 128 ∧ c.response.size = 73*16 ∧ c.contacts.size = 73*2 ∧
  (∀ e : Edge, 0 < (Upper.QuadraticPair.bounds sqrtTwoBounds (weightQ c e)).lo) ∧
  (∑ e : Edge, weightQ c e) = rational 1 ∧
  (∀ i j : Anchor, responseQ c (Fin.castAdd 57 i) j =
    if i = j then rational 1 else 0) ∧
  (∀ v : Fin 57, ∀ i : Anchor, balanceQ c (Fin.natAdd 16 v) i = 0) ∧
  (∀ i : Anchor, qDot (contactQ c (Fin.castAdd 57 i))
    (contactQ c (Fin.castAdd 57 i)) = rational 1) ∧
  (∀ e : Edge, qDot (qSub (contactQ c (edges e).1) (contactQ c (edges e).2))
    (qSub (contactQ c (edges e).1) (contactQ c (edges e).2)) = targetQ) ∧
  (∀ v : Vertex,
    (∑ i : Anchor, Upper.QuadraticPair.mul 2 (responseQ c v i)
      (contactQ c (Fin.castAdd 57 i)).1) = (contactQ c v).1 ∧
    (∑ i : Anchor, Upper.QuadraticPair.mul 2 (responseQ c v i)
      (contactQ c (Fin.castAdd 57 i)).2) = (contactQ c v).2) ∧
  (∀ v : Vertex, contactDivergenceQ c v =
    if v.val < 16 then qScale targetOverSixteenQ (contactQ c v) else (0,0))

instance (c : ResponseCertificate) : Decidable (ResponseIdentities c) := by
  unfold ResponseIdentities
  infer_instance

def checkResponse (c : ResponseCertificate) : Bool := decide (ResponseIdentities c)

theorem responseIdentities_of_check (c : ResponseCertificate)
    (hc : checkResponse c = true) : ResponseIdentities c := of_decide_eq_true hc

noncomputable section

def pointValue (p : QPoint) : Point := (Upper.QuadraticPair.real p.1, Upper.QuadraticPair.real p.2)
def weight (c : ResponseCertificate) (e : Edge) : ℝ := Upper.QuadraticPair.real (weightQ c e)
def response (c : ResponseCertificate) (v : Vertex) (i : Anchor) : ℝ :=
  Upper.QuadraticPair.real (responseQ c v i)
def contact (c : ResponseCertificate) (v : Vertex) : Point := pointValue (contactQ c v)
def harmonic (c : ResponseCertificate) (θ : Angle) : Vertex → Point :=
  Energy.Harmonic.HarmonicFourier.realization (response c) θ

@[simp] theorem pointValue_qSub (p q : QPoint) :
    pointValue (qSub p q) = vsub (pointValue p) (pointValue q) := by
  apply Prod.ext <;> simp [pointValue, qSub, vsub]

@[simp] theorem pointValue_qScale (a : QTwo) (p : QPoint) :
    pointValue (qScale a p) = vsmul (Upper.QuadraticPair.real a) (pointValue p) := by
  apply Prod.ext <;> simp [pointValue, qScale, vsmul]

@[simp] theorem real_qDot (p q : QPoint) :
    Upper.QuadraticPair.real (qDot p q) = dot (pointValue p) (pointValue q) := by
  simp [qDot, pointValue, dot]

@[simp] theorem targetQ_real : Upper.QuadraticPair.real targetQ = radius^2 := by
  rw [radius_sq]
  norm_num [Upper.QuadraticPair.real, Upper.QuadraticPair.value, targetQ]
  ring

@[simp] theorem targetOverSixteenQ_real :
    Upper.QuadraticPair.real targetOverSixteenQ = radius^2 / 16 := by
  rw [radius_sq]
  norm_num [Upper.QuadraticPair.real, Upper.QuadraticPair.value, targetOverSixteenQ]
  ring

theorem response_weight_pos (c : ResponseCertificate) (hc : checkResponse c = true)
    (e : Edge) : 0 < weight c e := by
  have h := (responseIdentities_of_check c hc).2.2.2.1 e
  exact (Rat.cast_pos.mpr h).trans_le (Upper.QuadraticPair.real_bounds (weightQ c e)).1

theorem response_weight_sum (c : ResponseCertificate) (hc : checkResponse c = true) :
    ∑ e : Edge, weight c e = 1 := by
  have h := (responseIdentities_of_check c hc).2.2.2.2.1
  have he := congrArg Upper.QuadraticPair.real h
  simpa [weight] using he

theorem response_anchor_row (c : ResponseCertificate) (hc : checkResponse c = true)
    (i j : Anchor) : response c (Fin.castAdd 57 i) j = if i = j then 1 else 0 := by
  have h := (responseIdentities_of_check c hc).2.2.2.2.2.1 i j
  have he := congrArg Upper.QuadraticPair.real h
  by_cases hij : i = j <;> simpa [response, hij] using he

theorem harmonic_anchor (c : ResponseCertificate) (hc : checkResponse c = true)
    (θ : Angle) (i : Anchor) : harmonic c θ (Fin.castAdd 57 i) = circlePoint (θ i) := by
  apply Prod.ext <;>
    simp [harmonic, Energy.Harmonic.HarmonicFourier.realization, Energy.Harmonic.HarmonicFourier.point,
      circlePoint, response_anchor_row c hc]

theorem response_balance_row (c : ResponseCertificate) (hc : checkResponse c = true)
    (v : Fin 57) (i : Anchor) :
    scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
      (fun e => weight c e * (response c (edges e).1 i - response c (edges e).2 i))
      (Fin.natAdd 16 v) = 0 := by
  have h := (responseIdentities_of_check c hc).2.2.2.2.2.2.1 v i
  have he := congrArg Upper.QuadraticPair.real h
  simpa [balanceQ, differenceQ, weight, response, scalarDivergence, apply_ite] using he

theorem harmonic_balance (c : ResponseCertificate) (hc : checkResponse c = true)
    (θ : Angle) (v : Fin 57) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges (weight c) (harmonic c θ)) (Fin.natAdd 16 v) = (0,0) := by
  have hscalar (f : Anchor → ℝ) :
      scalarDivergence (fun e => (edges e).1) (fun e => (edges e).2)
        (fun e => weight c e *
          ((∑ i, response c (edges e).1 i * f i) -
           ∑ i, response c (edges e).2 i * f i)) (Fin.natAdd 16 v) = 0 := by
    have hswap (g : Edge → Anchor → ℝ) (p : Edge → Prop) [DecidablePred p] :
        (∑ e : Edge, if p e then ∑ i : Anchor, g e i else 0) =
          ∑ i : Anchor, ∑ e : Edge, if p e then g e i else 0 := by
      calc
        _ = ∑ e : Edge, ∑ i : Anchor, if p e then g e i else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases hp : p e <;> simp [hp]
        _ = _ := Finset.sum_comm
    have hedge (e : Edge) :
        weight c e * ((∑ i, response c (edges e).1 i * f i) -
          ∑ i, response c (edges e).2 i * f i) =
        ∑ i, (weight c e * (response c (edges e).1 i -
          response c (edges e).2 i)) * f i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hedge]
    unfold scalarDivergence
    rw [hswap, hswap, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have hi := congrArg (fun t : ℝ => t * f i) (response_balance_row c hc v i)
    simpa [scalarDivergence, sub_mul, Finset.sum_mul, ite_mul, mul_assoc] using hi
  exact Prod.ext (hscalar (fun i => Real.cos (θ i)))
    (hscalar (fun i => Real.sin (θ i)))

theorem contact_unit (c : ResponseCertificate) (hc : checkResponse c = true)
    (i : Anchor) : sqNorm (contact c (Fin.castAdd 57 i)) = 1 := by
  have h := (responseIdentities_of_check c hc).2.2.2.2.2.2.2.1 i
  have he := congrArg Upper.QuadraticPair.real h
  simpa [sqNorm, dot, contact, pow_two] using he

theorem contact_rods (c : ResponseCertificate) (hc : checkResponse c = true)
    (e : Edge) : sqDist (contact c (edges e).1) (contact c (edges e).2) = radius^2 := by
  have h := (responseIdentities_of_check c hc).2.2.2.2.2.2.2.2.1 e
  have he := congrArg Upper.QuadraticPair.real h
  simpa [contact, qSub, sqDist, dot, vsub, pointValue, pow_two] using he

theorem harmonic_reproduces (c : ResponseCertificate) (hc : checkResponse c = true)
    (θ : Angle) (hθ : ∀ i : Anchor, circlePoint (θ i) = contact c (Fin.castAdd 57 i)) :
    harmonic c θ = contact c := by
  funext v
  have h := (responseIdentities_of_check c hc).2.2.2.2.2.2.2.2.2.1 v
  have hx := congrArg Upper.QuadraticPair.real h.1
  have hy := congrArg Upper.QuadraticPair.real h.2
  have hcos (i : Anchor) : Real.cos (θ i) =
      Upper.QuadraticPair.real (contactQ c (Fin.castAdd 57 i)).1 := congrArg Prod.fst (hθ i)
  have hsin (i : Anchor) : Real.sin (θ i) =
      Upper.QuadraticPair.real (contactQ c (Fin.castAdd 57 i)).2 := congrArg Prod.snd (hθ i)
  apply Prod.ext
  · simpa [harmonic, Energy.Harmonic.HarmonicFourier.realization, Energy.Harmonic.HarmonicFourier.point,
      response, contact, pointValue, hcos] using hx
  · simpa [harmonic, Energy.Harmonic.HarmonicFourier.realization, Energy.Harmonic.HarmonicFourier.point,
      response, contact, pointValue, hsin] using hy

theorem contact_divergence (c : ResponseCertificate) (hc : checkResponse c = true)
    (v : Vertex) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges (weight c) (contact c)) v =
      if v.val < 16 then vsmul (radius^2/16) (contact c v) else (0,0) := by
  have h := (responseIdentities_of_check c hc).2.2.2.2.2.2.2.2.2.2 v
  have he := congrArg pointValue h
  by_cases hv : v.val < 16
  · simpa [hv, pointValue, contactDivergenceQ, qScale, qSub, contact,
      divergence, scalarDivergence, weightedForce, weight, vsmul, vsub,
      apply_ite] using he
  · simpa [hv, pointValue, contactDivergenceQ, qScale, qSub, contact,
      divergence, scalarDivergence, weightedForce, weight, vsmul, vsub,
      apply_ite] using he

end
end DiskCovering.N25.Lower.Candidate
