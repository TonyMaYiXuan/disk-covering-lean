module

public import DiskCovering.N28.Lower.Candidate.Fourier
public import DiskCovering.N28.Lower.Candidate.CenterBalance
public import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique
meta import DiskCovering.N28.Lower.Candidate.Fourier
meta import DiskCovering.N28.Lower.Candidate.CenterBalance
meta import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique

@[expose] public section

/-! The actual same-root force equilibrium implies uniqueness of the harmonic
realization with root boundary values, and zero first angular variation. -/
namespace DiskCovering.N28.Lower.Candidate.Stationary
open DiskCovering.Energy.Harmonic (harmonic_edge_difference_unique targetVarianceGap)
open Geometry.Basic (dot vsmul vsub)
open scoped BigOperators
open DiskCovering.N28.Lower.Candidate.Response DiskCovering.N28.Lower.Candidate.Fourier DiskCovering.N28.Lower.Candidate.Reaction DiskCovering.Energy.Analytic.CosinePolynomial DiskCovering.Energy.Harmonic.HarmonicFourier
noncomputable section

def anchorRoute (v : Fin 71) : List (Fin 113) :=
  if hc : v.val < 28 then route ⟨v.val,hc⟩
  else if v.val < 55 then
    let e := leg (contactAt v) 0
    e :: route (owner (Root.contact (contactAt v)) 0)
  else []

private theorem connected : ∀ v : Fin 71, ∃ a ∈ boundaryNodes,
    follow v (anchorRoute v) = some a := by native_decide

private theorem path_eq (u z : Fin 71 → Point)
    (diff : ∀ e, vsub (u (rods e).1) (u (rods e).2) =
      vsub (z (rods e).1) (z (rods e).2))
    (es : List (Fin 113)) (v a : Fin 71) (h : follow v es = some a)
    (ha : u a = z a) : u v = z v := by
  induction es generalizing v with
  | nil =>
    have he : v = a := by simpa [follow] using h
    simpa [he] using ha
  | cons e es ih =>
    have hx := congrArg Prod.fst (diff e)
    have hy := congrArg Prod.snd (diff e)
    by_cases h₁ : v = (rods e).1
    · have he : u (rods e).2 = z (rods e).2 := ih _ (by simpa only [follow,ite_eq_left h₁] using h)
      rw [h₁]
      rw [he] at hx hy
      apply Prod.ext <;> dsimp [vsub] at hx hy ⊢ <;> linarith
    · have h₂ : v = (rods e).2 := by by_contra hn; simp [follow,h₁,hn] at h
      have he : u (rods e).1 = z (rods e).1 := ih _ (by simpa only [follow,ite_eq_right h₁,ite_eq_left h₂] using h)
      rw [h₂]
      rw [he] at hx hy
      apply Prod.ext <;> dsimp [vsub] at hx hy ⊢ <;> linarith

theorem root_harmonic (hc : CenterBalance) (θ : Fin 16 → ℝ)
    (hb : ∀ v ∈ boundaryNodes, harmonicNodes θ v = criticalNodes v) :
    harmonicNodes θ = criticalNodes := by
  have hz (v : Fin 71) (hv : v ∉ boundaryNodes) : force v = (0,0) := by
    rw [radial_force hc]; simp [reaction,hv,vsmul]
  have hd := harmonic_edge_difference_unique rods criticalWeight (harmonicNodes θ) criticalNodes
    boundaryNodes weight_positive hb (free_balance θ) hz
  funext v
  obtain ⟨a,ha,hr⟩ := connected v
  exact path_eq _ _ hd _ _ _ hr (hb _ ha)

theorem first_zero (hc : CenterBalance) (θ h : Fin 16 → ℝ)
    (hb : ∀ v ∈ boundaryNodes, harmonicNodes θ v = criticalNodes v) :
    first rawFrequencyReal exactCoefficients θ h = 0 := by
  let z := fun s => harmonicNodes (line θ h s)
  let vel := DiskCovering.Energy.Graph.LinearResponse.realization trueRow (DiskCovering.Energy.Graph.Stationarity.circleVelocity θ h)
  have hroot : z 0 = criticalNodes := by simpa [z] using root_harmonic hc θ hb
  have hx v : HasDerivAt (fun s => (z s v).1) (vel v).1 0 :=
    (DiskCovering.Energy.Graph.Stationarity.response_circle_hasDerivAt trueRow θ h v).1
  have hy v : HasDerivAt (fun s => (z s v).2) (vel v).2 0 :=
    (DiskCovering.Energy.Graph.Stationarity.response_circle_hasDerivAt trueRow θ h v).2
  have hstat : ∑ v, dot (force v) (vel v) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [radial_force hc]
    by_cases hv : v ∈ boundaryNodes
    · have hl : 55 ≤ v.val := by simpa [boundaryNodes] using hv
      let j : Fin 16 := ⟨v.val-55,by omega⟩
      have hi : DiskCovering.N28.Lower.Candidate.Response.index v = Fin.castAdd 55 j := by
        apply Fin.ext
        simp [DiskCovering.N28.Lower.Candidate.Response.index,show ¬ v.val < 55 by omega,j]
      have hq : criticalNodes v = DiskCovering.Energy.Graph.Stationarity.circle θ j := by
        rw [← hb v hv]
        change DiskCovering.Energy.Harmonic.DirichletResponse.realization exactMatrix θ (DiskCovering.N28.Lower.Candidate.Response.index v) = _
        rw [hi]
        exact DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor exactMatrix θ j
      have hv' : vel v = DiskCovering.Energy.Graph.Stationarity.circleVelocity θ h j := by
        apply Prod.ext <;> simp [vel,DiskCovering.Energy.Graph.LinearResponse.realization,trueRow,hi,DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse]
      rw [hv',hq]
      dsimp [DiskCovering.Energy.Graph.Stationarity.circleVelocity,DiskCovering.Energy.Graph.Stationarity.tangent,dot,vsmul]
      ring
    · simp [reaction,hv,dot,vsmul]
  have ht := DiskCovering.Energy.Graph.Stationarity.targetVarianceGap_hasDerivAt rods criticalWeight z vel 0 radius
    (2/25) hx hy (fun e => by rw [hroot]; exact critical_rods_tight e)
    (by rw [hroot]; exact hstat)
  have hFourier := (evaluate_line_deriv rawFrequencyReal exactCoefficients θ h 0).add_const
    (((2/25:ℝ)-1)*radius^2)
  have he : (fun s => targetVarianceGap rods criticalWeight (z s) radius (2/25)) =
      fun s => evaluate rawFrequencyReal exactCoefficients (line θ h s) + ((2/25:ℝ)-1)*radius^2 :=
    funext fun s => variance_as_fourier _
  rw [he] at ht
  simpa using hFourier.unique ht

end
end DiskCovering.N28.Lower.Candidate.Stationary
