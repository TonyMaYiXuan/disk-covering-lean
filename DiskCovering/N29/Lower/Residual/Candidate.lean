module

public import DiskCovering.N29.Lower.Residual.Transport
public import DiskCovering.N29.Lower.Candidate.FlowVariance
public import DiskCovering.Energy.Graph.ClosedTurnGaps
meta import DiskCovering.N29.Lower.Residual.Transport
meta import DiskCovering.N29.Lower.Candidate.FlowVariance
meta import DiskCovering.Energy.Graph.ClosedTurnGaps

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification Candidate.FlowVariance
open scoped BigOperators Classical
noncomputable section

abbrev FN := Candidate.FlowVariance.Node
abbrev FE := Candidate.FlowVariance.Edge
def rootSite (i : Fin 29) : FN := ⟨i.val,by omega⟩
def rootHand (i : Anchor) : FN := ⟨53+i.val,by omega⟩
def mappedSite (m : Mark) (i : Fin 29) : Fin 29 :=
  ⟨((physicalNode m (flowNodes.get (rootSite i))).val-17)%29,Nat.mod_lt _ (by decide)⟩

theorem flow_edge_labels : ∀ e : FE,
    (flowNodes.get (edge e).1,flowNodes.get (edge e).2) =
      edgeOfFaces (table candidateMark) (flowRods.get e) := by native_decide

theorem flow_anchor_labels : ∀ i, flowNodes.get (rootHand i) = anchor (next i) := by native_decide

theorem flow_center_labels : ∀ m i,physicalNode m (flowNodes.get (rootSite i)) =
    centerNode (mappedSite m i) := by native_decide

theorem actual_sites_injective : ∀ m (i j : Fin 29), mappedSite m i=mappedSite m j → i=j := by native_decide

theorem candidate_positive : ∀ m,route.get m=none → reversed.get m=false := by native_decide

def absoluteAngle (base : ℝ) (g : Anchor → ℝ) (i : Anchor) : ℝ :=
  base + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum g i.val

theorem lifted_gap {q : Anchor → Point} {g : Anchor → ℝ} (h : OrderedAnchors q g)
    (base : ℝ) (i : Anchor) : absoluteAngle base g (next i) +
      (if i.val=16 then 2*Real.pi else 0) - absoluteAngle base g i = g i := by
  have hp := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step g i
  by_cases ht : i.val=16
  · have hh : next i=0 := by
      have h' : ∀ j : Anchor,j.val=16 → next j=0 := by decide +kernel
      exact h' i ht
    have h17 : i.val+1 = 17 := by omega
    rw [h17,DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all,h.degree_one,ht] at hp
    simp only [absoluteAngle,ht,hh,Fin.val_zero,DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero,add_zero,ite_true]
    linarith
  · have hv : (next i).val=i.val+1 := by
      have h' : ∀ j : Anchor,j.val ≠ 16 → (next j).val=j.val+1 := by decide +kernel
      exact h' i ht
    simp only [absoluteAngle,ht,hv,ite_false,add_zero]
    linarith

theorem ordered_phases {q : Anchor → Point} {g : Anchor → ℝ} (h : OrderedAnchors q g) :
    ∃ base : ℝ, ∀ i, q i =
      (Real.cos (absoluteAngle base g i),Real.sin (absoluteAngle base g i)) := by
  obtain ⟨u,_,hu⟩ := Geometry.UnitDiskVoronoi.exists_boundary_turn_param (h.unit_length 0)
  let base := 2*Real.pi*u
  refine ⟨base,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => simpa [absoluteAngle,base,Geometry.UnitDiskVoronoi.boundaryPoint] using hu.symm
  | succ i ih =>
    have hs : ∀ i : Fin 16,next i.castSucc=i.succ := by decide +kernel
    have he := lifted_gap h base i.castSucc
    have hi : i.castSucc.val≠16 := by have := i.isLt; change i.val ≠ 16; omega
    rw [hs,ite_eq_right hi,add_zero] at he
    have ha : absoluteAngle base g i.succ = absoluteAngle base g i.castSucc + g i.castSucc := by linarith
    have hp := h.transport i.castSucc
    rw [hs,ih] at hp
    rw [hp,ha]
    ext <;> dsimp [rotate] <;> simp only [Real.cos_add,Real.sin_add] <;> ring

structure CandidatePlacement {n : ℕ} (d : Fin n → Point) (r : ℝ) where
  label : Fin 29 ↪ Fin n
  z : FN → Point
  gap : Anchor → ℝ
  base : ℝ
  sites : ∀ i, z (rootSite i) = d (label i)
  anchors_ordered : OrderedAnchors (fun i => z (rootHand i)) gap
  angles : ∀ i,z (rootHand i) =
    (Real.cos (absoluteAngle base gap i),Real.sin (absoluteAngle base gap i))
  rods : ∀ e : FE,sqDist (z (edge e).1) (z (edge e).2) ≤ r^2

theorem CandidatePlacement.rod_lengths {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (P : CandidatePlacement d r) (hr : 0≤r) : ∀ e,rodLength P.z e ≤ r :=
  fun e => Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr (P.rods e)

theorem CandidatePlacement.gap_identity {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (P : CandidatePlacement d r) (i : Anchor) :
    absoluteAngle P.base P.gap (next i) + (if i.val=16 then 2*Real.pi else 0) -
      absoluteAngle P.base P.gap i = P.gap i :=
  lifted_gap P.anchors_ordered P.base i

/-- The three candidate markings all use an orientation-preserving physical
mapping. The 24 triple witnesses and 17 handovers are extracted from the
same 151-rod realization; all 29 center identities remain explicit. -/
theorem candidate_of_mark {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r≤(Root.cap : ℝ)) {m : Mark} (hm : route.get m=none)
    {label : Fin 29 ↪ Fin n} (hit : MarkMatch m K label) : Nonempty (CandidatePlacement d r) := by
  obtain ⟨z,g,ha,hcent,hrod⟩ := realize_mark freq hc hU hit
  let Z (k : FN) := mappedPoints m z (flowNodes.get k)
  let G := mappedGap m g
  have hi := mapped_order m ha
  have hp : OrderedAnchors (fun i => Z (rootHand i)) (fun i => G (next i)) := by
    have he i : Z (rootHand i) = mappedPoints m z (anchor (next i)) := by simp only [Z,flow_anchor_labels]
    refine ⟨fun i => by rw [he]; exact hi.unit_length _,fun i => hi.nonnegative _,fun i => hi.capped _,
      (Equiv.sum_comp (Equiv.addRight (1 : Anchor)) G).trans hi.degree_one,?_⟩
    intro i
    simpa only [he,G] using hi.transport (next i)
  obtain ⟨base,hbase⟩ := ordered_phases hp
  let l : Fin 29 ↪ Fin n := ⟨fun i => label (mappedSite m i),
    fun i j h => actual_sites_injective m i j (label.injective h)⟩
  refine ⟨⟨l,Z,fun i => G (next i),base,?_,hp,hbase,?_⟩⟩
  · intro i
    have hl : l i = label (mappedSite m i) := rfl
    rw [hl]
    simpa only [Z,mappedPoints,orientPoint,candidate_positive m hm,
      Bool.false_eq_true,ite_false,flow_center_labels] using hcent (mappedSite m i)
  · intro e
    have hk : representative m = candidateMark := by simp [representative,hm]
    have h := canonical_rods m z r hrod (flowRods.get e)
    rw [hk] at h
    have h₁ : flowNodes.get (edge e).1 = (edgeOfFaces (table candidateMark) (flowRods.get e)).1 :=
      congrArg Prod.fst (flow_edge_labels e)
    have h₂ : flowNodes.get (edge e).2 = (edgeOfFaces (table candidateMark) (flowRods.get e)).2 :=
      congrArg Prod.snd (flow_edge_labels e)
    simpa only [Z,h₁,h₂] using h

end
end DiskCovering.N29.Lower.Residual.Receiver
