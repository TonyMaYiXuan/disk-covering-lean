module

public import DiskCovering.N29.Lower.Candidate.FlowRootForces
public import DiskCovering.N29.Lower.Candidate.FlowRootAnchor
public import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Energy.Harmonic (harmonic_edge_difference_unique)
open Energy.Graph (weightedEnergy weightedForce)
open Geometry.Basic (dot length_sq vsmul vsub)
open DiskCovering.N29.Lower.Candidate.FlowVariance Energy.Graph.Stationarity
open scoped BigOperators
noncomputable section

def rootAngles : V := lifted rootBase rootTurns

private theorem root_anchor_eq (v : Node) (hv : v∈anchors) :
    physicalHarmonic rootAngles v=rootNodes v := by
  have h : 53 ≤ v.val := by simpa [anchors] using hv
  let i : Anchor := ⟨v.val-53,by omega⟩
  have id : v=⟨53+i.val,by omega⟩ := Fin.ext (by dsimp [i]; omega)
  rw [id,physical_anchor,root_node_anchors,root_anchor_phase]
  rfl

theorem root_harmonic_rod (e : Edge) :
    vsub (physicalHarmonic rootAngles (edge e).1) (physicalHarmonic rootAngles (edge e).2) =
      vsub (rootNodes (edge e).1) (rootNodes (edge e).2) :=
  harmonic_edge_difference_unique edge mass (physicalHarmonic rootAngles) rootNodes anchors
    (fun k => (mass_positive_close k).1) root_anchor_eq (free_balance rootAngles) root_free_balance e

theorem harmonic_root_contacts (e : Edge) : rodLength (physicalHarmonic rootAngles) e^2=radius^2 := by
  simpa only [rodLength,root_harmonic_rod] using (show rodLength rootNodes e^2=radius^2 from node_contacts e)

theorem root_value : potential mass (physicalHarmonic (lifted rootBase rootTurns)) radius=0 :=
  potential_zero_at_contacts mass _ radius mass_sum harmonic_root_contacts

theorem root_stationary (h : V) : deriv (fun u => potential mass
    (physicalHarmonic (Energy.Analytic.CosinePolynomial.line (lifted rootBase rootTurns) h u)) radius) 0=0 := by
  let z := fun t => physicalHarmonic (Energy.Analytic.CosinePolynomial.line rootAngles h t)
  let v := Energy.Graph.LinearResponse.realization trueFull (circleVelocity rootAngles h)
  have z0 : z 0=physicalHarmonic rootAngles := by simp [z]
  have dx (i : Node) : HasDerivAt (fun s => (z s i).1) (v i).1 0 :=
    (response_circle_hasDerivAt trueFull rootAngles h i).1
  have dy (i : Node) : HasDerivAt (fun s => (z s i).2) (v i).2 0 :=
    (response_circle_hasDerivAt trueFull rootAngles h i).2
  have head (i : Anchor) : v ⟨53+i.val,by omega⟩ = circleVelocity rootAngles h i := by
    have id : reorder ⟨53+i.val,by omega⟩=Fin.castAdd 53 i := by
      apply Fin.ext
      have above : ¬53 + i.val < 53 := by omega
      simp only [reorder, Fin.val_mk, dite_eq_right above,
        Fin.val_castAdd, Nat.add_sub_cancel_left]
    simp [v,Energy.Graph.LinearResponse.realization,trueFull,id,Energy.Harmonic.DirichletResponse.fullResponse]
  have hv (i : Anchor) : dot (Upper.anchor exactRoot i) (v ⟨53+i.val,by omega⟩)=0 := by
    rw [head,root_anchor_phase]
    dsimp [circleVelocity,tangent,circle,vsmul,dot,rootAngles]; ring
  have forceEq : weightedForce edge mass (z 0)=weightedForce edge mass rootNodes := by
    funext e; simp only [weightedForce,z0,root_harmonic_rod]
  have energy := weightedEnergy_hasDerivAt edge mass z v 0 dx dy
  rw [forceEq] at energy
  change HasDerivAt _ (2*∑ i,dot (nodeNet rootNodes i) (v i)) 0 at energy
  rw [root_nodal_work _ hv,mul_zero] at energy
  have sq (p : Node → Point) (e : Edge) : rodLength p e^2=sqDist (p (edge e).1) (p (edge e).2) := length_sq _
  have allContact (e : Edge) : sqDist (z 0 (edge e).1) (z 0 (edge e).2)=radius^2 := by
    rw [← sq,z0]; exact harmonic_root_contacts e
  have variance := variance_hasDerivAt edge (fun e => mass e*(c e/radius^2)) z v 0 radius dx dy allContact
  have heq (t : ℝ) : potential mass (z t) radius=weightedEnergy edge mass (z t)-radius^2+
      ∑ e, (mass e*(c e/radius^2))*(sqDist (z t (edge e).1) (z t (edge e).2)-radius^2)^2 := by
    simp only [potential,sq,mul_assoc]
  have hd := (energy.sub_const (radius^2)).add variance
  change deriv (fun t => potential mass (z t) radius) 0=0
  have same :
      (fun t => potential mass (z t) radius) =
        ((fun t => weightedEnergy edge mass (z t) - radius ^ 2) +
          (fun t => ∑ e, (mass e * (c e / radius ^ 2)) *
            (sqDist (z t (edge e).1) (z t (edge e).2) - radius ^ 2) ^ 2)) := by
    funext t
    rw [Pi.add_apply]
    exact heq t
  rw [same]
  simpa only [zero_add] using hd.deriv

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
