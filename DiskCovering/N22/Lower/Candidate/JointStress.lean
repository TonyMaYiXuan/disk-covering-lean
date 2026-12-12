module

public import DiskCovering.N22.Lower.Candidate.JointForceCertificate

@[expose] public section

/-!
Transport of the integer force certificate to the actual real network.
The conclusion is a proved equilibrium of every unrestricted center and every
face witness, together with the exact radial load b*Q at each real anchor.
The polynomial checker uses the original 112 rods and the one shared root c.
-/

namespace DiskCovering.N22.Lower.Candidate.Joint
open Root (anchors cosHalf cosHalf_pos sinHalf)
open Energy.Graph (divergence scalarDivergence weightedEnergy_le_of_harmonic weightedForce)
open Geometry.Basic (dot vsmul vsub)
open scoped BigOperators
noncomputable section

def netForce (v : Vertex) : Point :=
  Energy.Graph.divergence (fun e => (endpoints e).1) (fun e => (endpoints e).2)
    (weightedForce endpoints weight candidate.realization) v

def radialLoad : Vertex → Point
  | Sum.inr (Sum.inr e) => vsmul b (anchors e)
  | _ => (0,0)

private theorem divergence_smul {E V : Type*} [Fintype E] [DecidableEq V]
    (source target : E → V) (F : E → Point) (t : ℝ) (v : V) :
    Energy.Graph.divergence source target (fun e => vsmul t (F e)) v =
      vsmul t (Energy.Graph.divergence source target F v) := by
  apply Prod.ext <;>
    simp [Energy.Graph.divergence,scalarDivergence,vsmul,Finset.mul_sum,
      mul_sub,mul_ite]

private theorem edgeForce_binding (e : Rod) :
    vsmul radius
      (weightedForce endpoints
        (fun e => Polynomial.eval (Polynomial.scaledWeight e) cosHalf sinHalf)
        (fun v => Polynomial.evalPoint (Polynomial.position v) cosHalf sinHalf) e) =
      vsmul (4*x) (weightedForce endpoints weight candidate.realization e) := by
  dsimp [weightedForce]
  rw [← Polynomial.position_binding (endpoints e).1,
    ← Polynomial.position_binding (endpoints e).2]
  have hw := Polynomial.scaledWeight_binding e
  apply Prod.ext <;> dsimp [vsmul,vsub] <;> rw [hw] <;> ring

private theorem scaledLoad_binding (v : Vertex) :
    vsmul radius (Polynomial.evalPoint (Polynomial.load v) cosHalf sinHalf)=
      vsmul (4*x) (radialLoad v) := by
  rcases v with i | (f | e)
  · simp [Polynomial.load,Polynomial.evalPoint,radialLoad,vsmul]
  · simp [Polynomial.load,Polynomial.evalPoint,radialLoad,vsmul]
  · have hp := Polynomial.position_binding (anchorVertex e)
    change vsmul radius
      (Polynomial.evalPoint (Polynomial.position (anchorVertex e)) cosHalf sinHalf)=
        anchors e at hp
    rw [radialLoad,← hp]
    apply Prod.ext <;>
      simp [Polynomial.load,Polynomial.evalPoint,Polynomial.bb,Polynomial.xx,
        anchorVertex,vsmul,b,a,x] <;>
      field_simp [cosHalf_pos.ne']

/-- Exact, unconditional equilibrium for the same physical candidate. -/
theorem force_balance (v : Vertex) : netForce v=radialLoad v := by
  have h := congrArg (vsmul radius) (Polynomial.force_balance v)
  rw [Polynomial.divergence_eval,← divergence_smul,scaledLoad_binding] at h
  have hfun :
      (fun e : Rod => vsmul radius
        (weightedForce endpoints
          (fun e => Polynomial.eval (Polynomial.scaledWeight e) cosHalf sinHalf)
          (fun v => Polynomial.evalPoint (Polynomial.position v) cosHalf sinHalf) e)) =
      (fun e : Rod => vsmul (4*x)
        (weightedForce endpoints weight candidate.realization e)) := by
    funext e
    exact edgeForce_binding e
  rw [hfun,divergence_smul] at h
  change vsmul (4*x) (netForce v)=vsmul (4*x) (radialLoad v) at h
  have hx : 4*x ≠ 0 := (mul_pos (by norm_num) x_pos).ne'
  apply Prod.ext
  · exact mul_left_cancel₀ hx (congrArg Prod.fst h)
  · exact mul_left_cancel₀ hx (congrArg Prod.snd h)

theorem center_balance (i : Fin 22) : netForce (centerVertex i)=(0,0) := by
  simpa [centerVertex,radialLoad] using force_balance (centerVertex i)

theorem witness_balance (f : Fin 28) : netForce (witnessVertex f)=(0,0) := by
  simpa [witnessVertex,radialLoad] using force_balance (witnessVertex f)

theorem anchor_balance (e : Fin 14) : netForce (anchorVertex e)=vsmul b (anchors e) := by
  simpa [anchorVertex,radialLoad] using force_balance (anchorVertex e)

def anchorSet : Finset Vertex :=
  Finset.univ.filter (fun v => ∃ e : Fin 14, v=anchorVertex e)

theorem mem_anchorSet (v : Vertex) : v ∈ anchorSet ↔ ∃ e : Fin 14,v=anchorVertex e := by
  simp [anchorSet]

/-- Holding the physical fourteen anchor points fixed, the supplied candidate
is the true global energy minimizer over all fifty free point coordinates. -/
theorem candidate_minimum_fixed_anchors (z : Vertex → Point)
    (hz : ∀ e : Fin 14,z (anchorVertex e)=anchors e) :
    14*b ≤ energy z := by
  rw [← candidate_energy]
  apply weightedEnergy_le_of_harmonic endpoints weight candidate.realization z anchorSet
  · intro e
    exact (weight_pos e).le
  · intro v hv
    obtain ⟨e,rfl⟩ := (mem_anchorSet v).mp hv
    exact (hz e).symm
  · intro v hv
    change netForce v=(0,0)
    rcases v with i | (f | e)
    · exact center_balance i
    · exact witness_balance f
    · exact False.elim (hv ((mem_anchorSet _).mpr ⟨e,rfl⟩))

/-- The exact work of the boundary force against an infinitesimal rotation of
each anchor vanishes separately.  Summing loses no first-order term. -/
theorem anchor_tangential_stationary (e : Fin 14) (u : ℝ) :
    dot (netForce (anchorVertex e))
      (vsmul u (-(anchors e).2,(anchors e).1))=0 := by
  rw [anchor_balance]
  dsimp [dot,vsmul]
  ring

theorem boundary_stationary (u : Fin 14 → ℝ) :
    (∑ e : Fin 14, dot (netForce (anchorVertex e))
      (vsmul (u e) (-(anchors e).2,(anchors e).1)))=0 := by
  apply Finset.sum_eq_zero
  intro e _
  exact anchor_tangential_stationary e (u e)

end
end DiskCovering.N22.Lower.Candidate.Joint
