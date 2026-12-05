module

public import DiskCovering.N21.Lower.Candidate.SchurHarmonicCore
public import DiskCovering.N21.Lower.Candidate.Stationarity

@[expose] public section

namespace DiskCovering.N21.Candidate.SchurHarmonic
open scoped BigOperators
open Energy

/-- The elimination order is exactly every free physical node, once.
This lemma does not unfold any weights, matrices, or root coordinates. -/
theorem order_mem_iff (p : Fin 47) : p ∈ Response.order ↔ 13 ≤ p.val := by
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
    net Response.realResult Stress.rootRealization =
      net Response.realInitial Stress.rootRealization ∧
    networkEnergy Response.realResult Stress.rootRealization =
      networkEnergy Response.realInitial Stress.rootRealization := by
  apply replay_preserves Response.order Response.realInitial_good
    Response.initial_contains Response.actual_pivotsCheck Stress.rootRealization
  intro p hp
  rw [Response.realInitial, net_edgeNetwork]
  exact Stationarity.free_balance p ((order_mem_iff p).mp hp)

theorem root_response_force :
    net Response.realResult Stress.rootRealization = Stationarity.net := by
  rw [root_replay_preserves.1]
  funext i
  exact net_edgeNetwork Data.rod Stress.weight Stress.rootRealization i

theorem root_response_energy :
    networkEnergy Response.realResult Stress.rootRealization = radius^2 := by
  rw [root_replay_preserves.2, Response.realInitial,
    networkEnergy_edgeNetwork, Stress.root_energy]

end DiskCovering.N21.Candidate.SchurHarmonic
