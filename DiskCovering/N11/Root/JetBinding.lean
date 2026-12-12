module

public import DiskCovering.N11.Root.JetContacts
public import DiskCovering.N11.Root.Certificate

@[expose] public section

/-!
The fixed Jet recipe's scalar part is exactly the old Parameters recipe.
This is structural equality, including inverse and positive-square-root
definitions; it never uses numerical closeness as equality.  The existing
actual root certificate then gives all eight Jet regularity conditions.

The formulas are unfolded explicitly by the existing Root/Certificate11 proofs.
-/

namespace DiskCovering.N11.Root.RootJet11
open Geometry.Basic (dot vsmul vsub)
open Geometry.Circle (circleDenominator mirror otherCirclePoint)

open Lower.Exact.DualNormClosure
noncomputable section

@[simp] private theorem jet_fst_two : (2 : Jet).fst = (2 : ℝ) := rfl
@[simp] private theorem jet_fst_one : (1 : Jet).fst = (1 : ℝ) := rfl

theorem value_sub (p q : JPoint) : value (sub p q) = vsub (value p) (value q) := by
  rfl

theorem value_scale (a : Jet) (p : JPoint) :
    value (scale a p) = vsmul a.fst (value p) := by
  rfl

theorem value_mirror (p : JPoint) :
    value (mirror p) = Geometry.Circle.mirror (value p) := by
  rfl

theorem denominator_fst (R : Jet) (q u : JPoint) :
    (R^2+1-2*dot q u).fst = circleDenominator R.fst (value q) (value u) := by
  simp only [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_pow,TrivSqZeroExt.fst_one,
    jet_fst_two,circleDenominator,Geometry.Basic.dot,
    Lower.Exact.QuadraticContact.dot,value]

/-- Projection commutes with total inverse even at zero, so this structural
identity does not ask for any unproved denominator premise. -/
theorem value_otherCirclePoint (R : Jet) (q u : JPoint) :
    value (otherCirclePoint R q u) =
      Geometry.Circle.otherCirclePoint R.fst (value q) (value u) := by
  rw [otherCirclePoint,value_sub,value_scale,value_sub,
    TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_inv,denominator_fst]
  simp [Geometry.Circle.otherCirclePoint, div_eq_mul_inv]

namespace Chart
open Geometry.Basic (vsmul)

def toScalar (z : Chart) : Parameters := ⟨z.x.fst,z.b.fst,z.R.fst⟩

theorem R_fst (z : Chart) : z.R.fst = z.toScalar.R := rfl

@[simp] theorem y_fst (z : Chart) : z.y.fst = z.toScalar.y := by
  simp [y, DiskCovering.N11.Root.Parameters.y, toScalar, sqrtJet]

@[simp] theorem e_fst (z : Chart) : z.e.fst = z.toScalar.e := by
  simp only [e,DiskCovering.N11.Root.Parameters.e,toScalar,div_eq_mul_inv,TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_one,TrivSqZeroExt.fst_pow,
    TrivSqZeroExt.fst_inv,jet_fst_two]

@[simp] theorem f_fst (z : Chart) : z.f.fst = z.toScalar.f := by
  simp [f, DiskCovering.N11.Root.Parameters.f, sqrtJet]

@[simp] theorem value_uMinus (z : Chart) : value z.uMinus = z.toScalar.uMinus := by
  apply Prod.ext <;> simp [uMinus,DiskCovering.N11.Root.Parameters.uMinus,value,toScalar]

@[simp] theorem value_uPlus (z : Chart) : value z.uPlus = z.toScalar.uPlus := by
  apply Prod.ext <;> simp [uPlus,DiskCovering.N11.Root.Parameters.uPlus,value,toScalar]

@[simp] theorem value_q0 (z : Chart) : value z.q0 = z.toScalar.q0 := by
  apply Prod.ext <;> simp [q0,DiskCovering.N11.Root.Parameters.q0,value,toScalar]

@[simp] theorem value_c3 (z : Chart) : value z.c3 = z.toScalar.c3 := by
  rw [c3,value_sub,value_q0,value_uMinus]
  rfl

@[simp] theorem value_q1 (z : Chart) : value z.q1 = z.toScalar.q1 := by
  rw [q1,value_otherCirclePoint,value_q0,value_uMinus]
  rfl

@[simp] theorem h_fst (z : Chart) : z.h.fst = z.toScalar.h := by
  have hc := congrArg Prod.fst (value_c3 z)
  have hq := congrArg Prod.fst (value_q1 z)
  simpa [h,DiskCovering.N11.Root.Parameters.h,value] using congrArg₂ (fun a b : ℝ => a-b) hc hq

@[simp] theorem d_fst (z : Chart) : z.d.fst = z.toScalar.d := by
  have hc := congrArg Prod.snd (value_c3 z)
  have hq := congrArg Prod.snd (value_q1 z)
  simpa [d,DiskCovering.N11.Root.Parameters.d,value] using congrArg₂ (fun a b : ℝ => a-b) hq hc

@[simp] theorem value_uLast (z : Chart) : value z.uLast = z.toScalar.uLast := by
  apply Prod.ext <;> simp [uLast,DiskCovering.N11.Root.Parameters.uLast,value]

@[simp] theorem value_c5 (z : Chart) : value z.c5 = z.toScalar.c5 := by
  rw [c5,value_sub,value_q1,value_uPlus]
  rfl

@[simp] theorem value_q2 (z : Chart) : value z.q2 = z.toScalar.q2 := by
  rw [q2,value_otherCirclePoint,value_q1,value_uPlus]
  rfl

@[simp] theorem value_c7 (z : Chart) : value z.c7 = z.toScalar.c7 := by
  rw [c7,value_sub,value_q2,value_uLast]
  rfl

@[simp] theorem value_q3 (z : Chart) : value z.q3 = z.toScalar.q3 := by
  rw [q3,value_otherCirclePoint,value_q2,value_uLast]
  rfl

@[simp] theorem a_fst (z : Chart) : z.a.fst = z.toScalar.a := by
  simp only [a,DiskCovering.N11.Root.Parameters.a,toScalar,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_mul,jet_fst_two]

@[simp] theorem c_fst (z : Chart) : z.c.fst = z.toScalar.c := by
  simp only [c,DiskCovering.N11.Root.Parameters.c,a_fst,h_fst,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_mul,jet_fst_two]

@[simp] theorem left_fst (z : Chart) : z.left.fst = z.toScalar.left := by
  simp only [left,DiskCovering.N11.Root.Parameters.left,c_fst,TrivSqZeroExt.fst_sub,
    jet_fst_one]

@[simp] theorem g_fst (z : Chart) : z.g.fst = z.toScalar.g := by
  simp only [g,DiskCovering.N11.Root.Parameters.g,div_eq_mul_inv,TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_inv,jet_fst_two]
  rw [left_fst]
  rw [R_fst]

@[simp] theorem v_fst (z : Chart) : z.v.fst = z.toScalar.v := by
  have hqx := congrArg Prod.fst (value_q3 z)
  have hqy := congrArg Prod.snd (value_q3 z)
  change z.q3.1.fst = z.toScalar.q3.1 at hqx
  change z.q3.2.fst = z.toScalar.q3.2 at hqy
  simp [v,DiskCovering.N11.Root.Parameters.v,hqx,hqy,toScalar,div_eq_mul_inv]

@[simp] theorem closure_fst (z : Chart) : z.closure.fst = z.toScalar.closure := by
  have hqx := congrArg Prod.fst (value_q3 z)
  change z.q3.1.fst = z.toScalar.q3.1 at hqx
  simp only [closure,DiskCovering.N11.Root.Parameters.closure,hqx,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow,
    jet_fst_two,jet_fst_one]
  rw [left_fst]
  rfl

@[simp] theorem value_c0 (z : Chart) : value z.c0 = z.toScalar.c0 := by
  apply Prod.ext <;> simp [c0,DiskCovering.N11.Root.Parameters.c0,value]

@[simp] theorem value_c1 (z : Chart) : value z.c1 = z.toScalar.c1 := by
  apply Prod.ext <;> simp [c1,DiskCovering.N11.Root.Parameters.c1,value,toScalar]

@[simp] theorem value_c2 (z : Chart) : value z.c2 = z.toScalar.c2 := by
  apply Prod.ext <;> simp [c2,DiskCovering.N11.Root.Parameters.c2,value]

@[simp] theorem value_c9 (z : Chart) : value z.c9 = z.toScalar.c9 := by
  apply Prod.ext <;> simp [c9,DiskCovering.N11.Root.Parameters.c9,value]

@[simp] theorem value_p0 (z : Chart) : value z.p0 = z.toScalar.p0 := by
  apply Prod.ext <;> simp [p0,DiskCovering.N11.Root.Parameters.p0,value,toScalar]

@[simp] theorem value_p2 (z : Chart) : value z.p2 = z.toScalar.p2 := by
  apply Prod.ext <;> simp [p2,DiskCovering.N11.Root.Parameters.p2,value]

@[simp] theorem value_p4 (z : Chart) : value z.p4 = z.toScalar.p4 := by
  apply Prod.ext <;> simp [p4,DiskCovering.N11.Root.Parameters.p4,value]

@[simp] theorem value_p6 (z : Chart) : value z.p6 = z.toScalar.p6 := by
  apply Prod.ext <;> simp [p6,DiskCovering.N11.Root.Parameters.p6,value]

@[simp] theorem value_p8 (z : Chart) : value z.p8 = z.toScalar.p8 := by
  apply Prod.ext <;> simp [p8,DiskCovering.N11.Root.Parameters.p8,value]

/-- The remaining nodes use only the already matched unit vectors and
reflection outputs; finite indexing is the original 29-node order. -/
theorem value_nodes (z : Chart) (v : Lower.Candidate.Node) :
    value (z.nodes v) = z.toScalar.nodes v := by
  fin_cases v <;>
    simp [nodes,DiskCovering.N11.Root.Parameters.nodes,value_mirror]
  rfl

theorem value_normalizedNodes (z : Chart) (v : Lower.Candidate.Node) :
    value (z.normalizedNodes v) = vsmul (1/z.toScalar.R) (z.toScalar.nodes v) := by
  rw [normalizedNodes,value_scale,value_nodes]
  simp [toScalar,one_div]

theorem regular_of_scalar (z : Chart) (h : z.toScalar.Regular)
    (hy : 0 < 1-z.toScalar.x^2) (hf : 0 < 1-z.toScalar.e^2) : z.Regular := by
  constructor
  · exact h.1
  · simpa [toScalar] using hy
  · exact h.2.2.1
  · simpa only [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_one,
      TrivSqZeroExt.fst_pow,e_fst] using hf
  · rw [denominator_fst,value_q0,value_uMinus]
    exact h.2.2.2.2.1
  · rw [denominator_fst,value_q1,value_uPlus]
    exact h.2.2.2.2.2.1
  · rw [denominator_fst,value_q2,value_uLast]
    exact h.2.2.2.2.2.2.1
  · have hq := congrArg Prod.snd (value_q3 z)
    change z.q3.2.fst = z.toScalar.q3.2 at hq
    rw [hq]
    exact h.2.2.2.2.2.2.2

end Chart

@[simp] theorem actual_toScalar (direction : Fin 2) :
    (actual direction).toScalar = candidateParameters := by
  rfl

theorem actual_node_binding : ScalarNodeBindingGoal := by
  intro direction v
  rw [Chart.value_normalizedNodes,actual_toScalar]
  rfl

/-- No new interval certificate: the old actual checker already bounds
x in (.815,.816), e in (.08,.09), all three circle denominators, and q3.y. -/
theorem actual_regularity : ActualRegularityGoal := by
  have hp := DiskCovering.N11.Root.RootCertificate11.primaryEnclosures_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have hr := DiskCovering.N11.Root.RootCertificate11.candidateParameters_regular_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have hy : 0 < 1-candidateParameters.x^2 := by
    have ht : 0 < (1-candidateParameters.x)*(1+candidateParameters.x) :=
      mul_pos (by linarith [hp.x_bounds.2]) (by linarith [hp.x_bounds.1])
    nlinarith only [ht]
  have hf : 0 < 1-candidateParameters.e^2 := by
    have ht : 0 < (1-candidateParameters.e)*(1+candidateParameters.e) :=
      mul_pos (by linarith [hp.e_bounds.2]) (by linarith [hp.e_bounds.1])
    nlinarith only [ht]
  intro direction
  apply Chart.regular_of_scalar
  · simpa only [actual_toScalar] using hr
  · simpa only [actual_toScalar] using hy
  · simpa only [actual_toScalar] using hf

theorem actual_contacts_of_dual_closure (hG : DualClosureGoal) : ContactJetGoal :=
  contacts_of_dual_closure actual_regularity hG

theorem scalar_closure_of_dual_closure (hG : DualClosureGoal) : ScalarClosureGoal := by
  have h := congrArg TrivSqZeroExt.fst (hG 0)
  change candidateParameters.closure = 0
  simpa only [Chart.closure_fst,actual_toScalar,TrivSqZeroExt.fst_zero] using h

end
end DiskCovering.N11.Root.RootJet11
