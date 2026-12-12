module

public import DiskCovering.N21.Lower.Candidate.SchurHarmonicCore
public import DiskCovering.N21.Lower.Candidate.Stationarity

@[expose] public section

namespace DiskCovering.N21.Lower.Candidate.SchurHarmonic
open scoped BigOperators
open DiskCovering.Energy Energy.Graph

/-- The elimination order is exactly every free physical node, once.
This lemma does not unfold any weights, matrices, or root coordinates. -/
theorem order_mem_iff (p : Fin 47) : p ∈ DiskCovering.N21.Lower.Candidate.Response.order ↔ 13 ≤ p.val := by
  constructor
  · intro hp
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hp
    have hv := congrArg Fin.val he
    change 13 + i.val = p.val at hv
    omega
  · intro hp
    let i : Fin 34 := ⟨p.val - 13, by omega⟩
    apply List.mem_map.mpr
    refine ⟨i, List.mem_finRange i, ?_⟩
    apply Fin.ext
    change 13 + (p.val - 13) = p.val
    omega

/-- All algebraic invariants of the actual 34-step replay are instantiated
once, at the original root and the original 47-node realization. -/
theorem root_replay_preserves :
    net DiskCovering.N21.Lower.Candidate.Response.realResult DiskCovering.N21.Lower.Candidate.Stress.rootRealization =
      net DiskCovering.N21.Lower.Candidate.Response.realInitial DiskCovering.N21.Lower.Candidate.Stress.rootRealization ∧
    networkEnergy DiskCovering.N21.Lower.Candidate.Response.realResult DiskCovering.N21.Lower.Candidate.Stress.rootRealization =
      networkEnergy DiskCovering.N21.Lower.Candidate.Response.realInitial DiskCovering.N21.Lower.Candidate.Stress.rootRealization := by
  apply replay_preserves DiskCovering.N21.Lower.Candidate.Response.order DiskCovering.N21.Lower.Candidate.Response.realInitial_good
    DiskCovering.N21.Lower.Candidate.Response.initial_contains DiskCovering.N21.Lower.Candidate.Response.actual_pivotsCheck DiskCovering.N21.Lower.Candidate.Stress.rootRealization
  intro p hp
  rw [DiskCovering.N21.Lower.Candidate.Response.realInitial, net_edgeNetwork]
  exact DiskCovering.N21.Lower.Candidate.Stationarity.free_balance p ((order_mem_iff p).mp hp)

theorem root_response_force :
    net DiskCovering.N21.Lower.Candidate.Response.realResult DiskCovering.N21.Lower.Candidate.Stress.rootRealization = DiskCovering.N21.Lower.Candidate.Stationarity.net := by
  rw [root_replay_preserves.1]
  funext i
  exact net_edgeNetwork DiskCovering.N21.Lower.Candidate.Data.rod DiskCovering.N21.Lower.Candidate.Stress.weight DiskCovering.N21.Lower.Candidate.Stress.rootRealization i

theorem root_response_energy :
    networkEnergy DiskCovering.N21.Lower.Candidate.Response.realResult DiskCovering.N21.Lower.Candidate.Stress.rootRealization = radius^2 := by
  rw [root_replay_preserves.2, DiskCovering.N21.Lower.Candidate.Response.realInitial,
    networkEnergy_edgeNetwork, DiskCovering.N21.Lower.Candidate.Stress.root_energy]

end DiskCovering.N21.Lower.Candidate.SchurHarmonic
