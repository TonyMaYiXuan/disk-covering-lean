module

public import DiskCovering.N14.Lower.Candidate.Fourier
public import DiskCovering.N14.Root.AngleDomain
public import DiskCovering.Energy.Graph.Stationarity
public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis

@[expose] public section

/-! The root used by the lower certificate is the root used by the covering.
The only normalization is one common rotation. The original 116 polynomial
identities yield the actual 44-rod equilibrium; ordinary real derivatives
then yield the stationary point of the true Fourier function. -/
namespace DiskCovering.N14.Lower.Candidate.RootStationary
open Root (chartVariable)
open DiskCovering.Energy.Harmonic (targetVarianceGap targetVarianceGap_zero_of_contacts)
open Geometry.Basic (Rotation cross dot vsmul vsub)
open DiskCovering.Energy.Graph (divergence scalarDivergence weightedForce)
open scoped BigOperators
open DiskCovering.N14.Lower.Candidate.Response Root.PolynomialSemantics
noncomputable section

def rootX : Anchor → ℝ := DiskCovering.N14.Lower.Candidate.AngleSimplex.ofGaps Root.AngleDomain.arc

theorem rootX_mem : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex rootX := by
  apply DiskCovering.N14.Lower.Candidate.AngleSimplex.ofGaps_mem
  · intro i
    simpa only [DiskCovering.N14.Lower.Candidate.AngleSimplex.cap,Root.AngleDomain.turnCap,Rat.cast_div,
      Rat.cast_ofNat] using Root.AngleDomain.arc_le_cap i
  · exact Root.AngleDomain.arc_sum

theorem rootX_angle (i : Anchor) :
    DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX i = Root.AngleDomain.theta i := by
  rw [rootX,DiskCovering.N14.Lower.Candidate.AngleSimplex.ofGaps_angle]
  exact (Root.AngleDomain.theta_prefix i).symm

def aligned (v : Vertex) : Point :=
  Root.AngleDomain.rootRotation.apply (Root.Realization.actualPoint v.val)

theorem rootX_represents (i : Anchor) :
    DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) i = aligned (anchorIndex i) := by
  change (Real.cos (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX i),Real.sin (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX i)) = _
  rw [rootX_angle]
  exact (Root.AngleDomain.normalized_represents i).symm

theorem harmonic_root (v : Vertex) :
    harmonic (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX)) v = aligned v := by
  have hq : DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) =
      fun j : Anchor => Root.AngleDomain.rootRotation.apply
        (Root.Realization.actualPoint j.val) := by
    funext j
    exact rootX_represents j
  rw [hq]
  change DiskCovering.Energy.Graph.LinearResponse.realization matrix _ v = _
  rw [DiskCovering.Energy.Graph.Stationarity.response_rotation]
  change Root.AngleDomain.rootRotation.apply
    (harmonic (fun j : Anchor => Root.Realization.actualPoint j.val) v) = _
  rw [root_reconstruction]
  rfl

/-- A small structural check binds the list fold used by root16 to the
typed edge set used by the continuous energy. No weights or coordinates
are duplicated in this check. -/
private theorem edge_rows :
    (List.range 44).zip Root.Input.activeEdges =
      List.ofFn (fun e : Edge => (e.val,((edges e).1.val,(edges e).2.val))) := by
  decide +kernel

private theorem eval_fold {A : Type*} (rows : List A) (f : A → Expr) (x : ℝ) :
    (rows.foldr (fun a rest => f a+rest) 0).eval x =
      (rows.map (fun a => (f a).eval x)).sum := by
  induction rows with
  | nil => simp [Expr.eval]
  | cons a as ih =>
    simpa only [List.foldr_cons,List.map_cons,List.sum_cons,Expr.eval] using
      congrArg (fun s : ℝ => (f a).eval x+s) ih

private theorem eval_ite (P : Prop) [Decidable P] (a b : Expr) (x : ℝ) :
    (if P then a else b).eval x=if P then a.eval x else b.eval x := by
  split_ifs <;> rfl

theorem forceCoordinate_semantics (v : Vertex) (second : Bool) :
    (Root.Program.forceCoordinate v.val second).eval chartVariable =
      scalarDivergence (fun e : Edge => (edges e).1) (fun e => (edges e).2)
        (fun e => weight e*
          (if second then
            (Root.Realization.coefficientPoint (edges e).1.val).2-
              (Root.Realization.coefficientPoint (edges e).2.val).2
          else (Root.Realization.coefficientPoint (edges e).1.val).1-
              (Root.Realization.coefficientPoint (edges e).2.val).1)) v := by
  unfold Root.Program.forceCoordinate
  rw [edge_rows,eval_fold,List.map_ofFn,List.sum_ofFn]
  unfold scalarDivergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases second <;>
    simp only [Function.comp_apply,eval_ite,Expr.eval_sub,Expr.eval,
      weight,Root.Realization.weight,Root.Realization.coefficientPoint,
      Bool.false_eq_true,ite_false,ite_true,Fin.ext_iff,eq_comm,Nat.cast_zero,Rat.cast_zero]

/-- The checked root-force expression is exactly the divergence of the
physical weighted edges, after the common anisotropic chart and radius
scale. This is the semantic bridge consumed by the first variation. -/
theorem actual_divergence (v : Vertex) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges weight (fun u : Vertex => Root.Realization.actualPoint u.val)) v =
      Root.Realization.actualForce v.val := by
  apply Prod.ext
  · have hf : (fun e : Edge =>
        (weightedForce edges weight (fun u : Vertex => Root.Realization.actualPoint u.val) e).1) =
        fun e => (radius*Real.sqrt chartVariable)*
          (weight e*((Root.Realization.coefficientPoint (edges e).1.val).1-
            (Root.Realization.coefficientPoint (edges e).2.val).1)) := by
      funext e
      dsimp [weightedForce,Root.Realization.actualPoint,Root.Realization.framePoint,vsmul,vsub]
      ring
    change scalarDivergence _ _ _ v = _
    have hc := forceCoordinate_semantics v false
    simp only [Bool.false_eq_true,ite_false] at hc
    rw [hf,DiskCovering.Energy.Graph.Stationarity.scalar_const_mul,← hc]
    dsimp [Root.Realization.actualForce,Root.Realization.frameForce,
      Root.Realization.coefficientForce,vsmul]
    ring
  · have hf : (fun e : Edge =>
        (weightedForce edges weight (fun u : Vertex => Root.Realization.actualPoint u.val) e).2) =
        fun e => radius*
          (weight e*((Root.Realization.coefficientPoint (edges e).1.val).2-
            (Root.Realization.coefficientPoint (edges e).2.val).2)) := by
      funext e
      dsimp [weightedForce,Root.Realization.actualPoint,Root.Realization.framePoint,vsmul,vsub]
      ring
    change scalarDivergence _ _ _ v = _
    have hc := forceCoordinate_semantics v true
    simp only [ite_true] at hc
    rw [hf,DiskCovering.Energy.Graph.Stationarity.scalar_const_mul,← hc]
    rfl

theorem root_divergence (v : Vertex) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges weight
        (harmonic (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX)))) v =
      Root.AngleDomain.rootRotation.apply (Root.Realization.actualForce v.val) := by
  have hz : harmonic (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX)) = aligned :=
    funext harmonic_root
  rw [hz]
  change divergence _ _ (weightedForce edges weight
    (fun u : Vertex => Root.AngleDomain.rootRotation.apply
      (Root.Realization.actualPoint u.val))) v = _
  rw [DiskCovering.Energy.Graph.Stationarity.weightedDivergence_rotation,actual_divergence]

attribute [local irreducible] Root.Realization.actualPoint

theorem root_contacts (e : Edge) :
    sqDist (harmonic (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX)) (edges e).1)
      (harmonic (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX)) (edges e).2) = radius^2 := by
  rw [harmonic_root,harmonic_root]
  unfold aligned
  exact (Root.AngleDomain.rootRotation.sqDist_apply
    (Root.Realization.actualPoint (edges e).1.val)
    (Root.Realization.actualPoint (edges e).2.val)).trans
    (Root.Realization.active_rods_sq ((edges e).1.val,(edges e).2.val) (edge_mem e))

theorem root_gap_zero :
    targetVarianceGap edges weight
      (harmonic (fun j => (Real.cos (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX j),
        Real.sin (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX j)))) radius (1/6) = 0 := by
  exact targetVarianceGap_zero_of_contacts edges weight _ radius (1/6)
    Root.Realization.weights_sum_fin root_contacts

theorem root_work_zero (h : Anchor → ℝ) :
    (∑ v : Vertex, dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges weight
        (harmonic (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX)))) v)
      (harmonic (DiskCovering.Energy.Graph.Stationarity.circleVelocity (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) h) v)) = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : v.val < 10
  · let i : Anchor := ⟨v.val,hv⟩
    have hi : anchorIndex i=v := by apply Fin.ext; rfl
    rw [← hi,harmonic_anchor]
    change dot _ (vsmul (h i) (DiskCovering.Energy.Graph.Stationarity.tangent
      (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) i))) = 0
    rw [DiskCovering.Energy.Graph.Stationarity.dot_tangent,rootX_represents,root_divergence]
    change h i*cross
      (Root.AngleDomain.rootRotation.apply (Root.Realization.actualPoint i.val))
      (Root.AngleDomain.rootRotation.apply (Root.Realization.actualForce i.val)) = 0
    rw [DiskCovering.Energy.Graph.Stationarity.rotation_cross,Root.Realization.anchor_tangency,mul_zero]
  · let i : Fin 22 := ⟨v.val-10,by omega⟩
    have hi : v.val=10+i.val := by dsimp [i]; omega
    rw [root_divergence,hi,Root.Realization.free_force_zero]
    simp only [Geometry.Basic.Rotation.apply,mul_zero,sub_zero,add_zero,dot,zero_mul]

theorem root_target_derivative (h : Anchor → ℝ) :
    HasDerivAt (fun t => targetVarianceGap edges weight
      (harmonic (DiskCovering.Energy.Graph.Stationarity.circle
        (DiskCovering.Energy.Analytic.CosinePolynomial.line (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) h t))) radius (1/6)) 0 0 := by
  let z : ℝ → Vertex → Point := fun t =>
    harmonic (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.Energy.Analytic.CosinePolynomial.line (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) h t))
  let velocity : Vertex → Point :=
    harmonic (DiskCovering.Energy.Graph.Stationarity.circleVelocity (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) h)
  have hd (v : Vertex) := DiskCovering.Energy.Graph.Stationarity.response_circle_hasDerivAt
    matrix (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) h v
  have hzero : z 0 = harmonic (DiskCovering.Energy.Graph.Stationarity.circle (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX)) := by
    simp only [z,DiskCovering.Energy.Analytic.CosinePolynomial.line_zero]
  apply DiskCovering.Energy.Graph.Stationarity.targetVarianceGap_hasDerivAt edges weight z velocity 0 radius (1/6)
  · exact fun v => (hd v).1
  · exact fun v => (hd v).2
  · intro e
    rw [hzero]
    exact root_contacts e
  · rw [hzero]
    exact root_work_zero h

/-- The derivative required by the nine-variable Gram consumer, at the
same aligned root inside the full closed ten-gap simplex. -/
theorem root_first_zero (h : Fin 9 → ℝ) :
    DiskCovering.Energy.Analytic.CosinePolynomial.first (fun r i => (DiskCovering.N14.Lower.Candidate.Fourier.rawFrequency r i.succ : ℝ))
      DiskCovering.N14.Lower.Candidate.Fourier.trueCoefficient (fun i => DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX i.succ) h = 0 := by
  let H : Anchor → ℝ := Fin.cons 0 h
  have hg := root_target_derivative H
  have heq : (fun t => targetVarianceGap edges weight
      (harmonic (DiskCovering.Energy.Graph.Stationarity.circle
        (DiskCovering.Energy.Analytic.CosinePolynomial.line (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) H t))) radius (1/6)) =
      fun t => DiskCovering.Energy.Analytic.CosinePolynomial.evaluate
        (fun r j => (DiskCovering.N14.Lower.Candidate.Fourier.rawFrequency r j : ℝ)) DiskCovering.N14.Lower.Candidate.Fourier.trueCoefficient
        (DiskCovering.Energy.Analytic.CosinePolynomial.line (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) H t)-(5/6:ℝ)*radius^2 := by
    funext t
    exact DiskCovering.N14.Lower.Candidate.Fourier.true_evaluate _
  rw [heq] at hg
  have hd := (DiskCovering.Energy.Analytic.CosinePolynomial.evaluate_line_deriv
    (fun r j => (DiskCovering.N14.Lower.Candidate.Fourier.rawFrequency r j : ℝ)) DiskCovering.N14.Lower.Candidate.Fourier.trueCoefficient
    (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) H 0).sub_const ((5/6:ℝ)*radius^2)
  have hf : DiskCovering.Energy.Analytic.CosinePolynomial.first
      (fun r j => (DiskCovering.N14.Lower.Candidate.Fourier.rawFrequency r j : ℝ)) DiskCovering.N14.Lower.Candidate.Fourier.trueCoefficient
      (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle rootX) H = 0 := by
    simpa only [DiskCovering.Energy.Analytic.CosinePolynomial.line_zero] using hd.unique hg
  simpa only [DiskCovering.Energy.Analytic.CosinePolynomial.first,DiskCovering.Energy.Analytic.CosinePolynomial.phase,Fin.sum_univ_succ,
    H,Fin.cons_zero,Fin.cons_succ,DiskCovering.N14.Lower.Candidate.AngleSimplex.angle_zero,mul_zero,zero_add] using hf

end
end DiskCovering.N14.Lower.Candidate.RootStationary
