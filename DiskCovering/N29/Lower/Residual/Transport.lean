module

public import DiskCovering.N29.Lower.Residual.Topology
public import DiskCovering.N29.Lower.Residual.Energy
public import DiskCovering.N29.Lower.Residual.EnergyOrdering

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver
open Geometry.Circle (mirror)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical
noncomputable section

def orientPoint (m : Mark) (p : Point) : Point := if reversed.get m then mirror p else p

theorem orient_dist (m : Mark) (p q : Point) :
    sqDist (orientPoint m p) (orientPoint m q) = sqDist p q := by
  cases h : reversed.get m <;> simp [orientPoint,h,mirror,sqDist]; ring

def mappedPoints (m : Mark) (z : Node → Point) (i : Node) : Point :=
  orientPoint m (z (physicalNode m i))

def mappedGap (m : Mark) (g : Anchor → ℝ) (i : Anchor) : ℝ :=
  if reversed.get m then g (handIndex m (next i)) else g (handIndex m i)

theorem mapped_order (m : Mark) {z : Node → Point} {g : Anchor → ℝ}
    (h : OrderedAnchors (fun i => z (anchor i)) g) :
    OrderedAnchors (fun i => mappedPoints m z (anchor i)) (mappedGap m g) := by
  let a := handIndex m
  let σ := Equiv.ofBijective a (hand_bijective m)
  have hs : (∑ i,g (a i)) = ∑ i,g i := Equiv.sum_comp σ g
  have hn : (∑ i,g (a (next i))) = ∑ i,g (a i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Anchor)) (fun i => g (a i))
  have unit (i : Anchor) : normSq (mappedPoints m z (anchor i)) = 1 := by
    simp only [mappedPoints,transport_hands]
    cases hf : reversed.get m <;> simp [orientPoint,hf,mirror,normSq] <;>
      simpa [normSq] using h.unit_length (a i)
  refine ⟨unit,?_,?_,?_,?_⟩
  · intro i; unfold mappedGap; split <;> exact h.nonnegative _
  · intro i; unfold mappedGap; split <;> exact h.capped _
  · cases hf : reversed.get m
    · simpa only [mappedGap,hf,Bool.false_eq_true,ite_false] using hs.trans h.degree_one
    · simpa only [mappedGap,hf,ite_true] using hn.trans (hs.trans h.degree_one)
  · intro i
    have he := hand_edges m i
    cases hf : reversed.get m
    · have hj : handIndex m (next i) = next (handIndex m i) := by simpa only [hf,Bool.false_eq_true,ite_false] using he
      simpa only [mappedPoints,transport_hands,orientPoint,mappedGap,hf,Bool.false_eq_true,ite_false,hj]
        using h.transport (handIndex m i)
    · have hj : next (handIndex m (next i)) = handIndex m i := by simpa only [hf,ite_true] using he
      have h' := h.transport (handIndex m (next i))
      rw [hj] at h'
      simp only [mappedPoints,transport_hands,orientPoint,mappedGap,hf,ite_true]
      rw [h']
      exact mirror_rotate_reverse _ _

theorem canonical_rods (m : Mark) (z : Node → Point) (r : ℝ)
    (hz : ∀ e,let p := edgeOfFaces (table m) e; sqDist (z p.1) (z p.2) ≤ r^2) :
    ∀ e,let p := edgeOfFaces (table (representative m)) e
        sqDist (mappedPoints m z p.1) (mappedPoints m z p.2) ≤ r^2 := by
  intro e
  have h₁ : physicalNode m (edgeOfFaces (table (representative m)) e).1 =
      (edgeOfFaces (table m) (physicalRod m e)).1 := congrArg Prod.fst (transport_rods m e)
  have h₂ : physicalNode m (edgeOfFaces (table (representative m)) e).2 =
      (edgeOfFaces (table m) (physicalRod m e)).2 := congrArg Prod.snd (transport_rods m e)
  simpa only [mappedPoints,orient_dist,h₁,h₂] using hz (physicalRod m e)

structure MarkMatch {n : ℕ} (m : Mark) (K : DiagramLabels n) (label : Fin 29 ↪ Fin n) : Prop where
  rim : ∀ i, (label (ownerSlot i),label (ownerSlot (next i))) ∈ K.2
  triangles : ∀ f, mappedTableFace (table m) label f ∈ K.1

/-- Construct the rim order, its exact angles, and all 39 same-face witnesses
before choosing which energetic row will consume them. -/
theorem realize_table {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r ≤ (Root.cap : ℝ)) {table : Vector (Fin 29 × Fin 29 × Fin 29) 39} {label : Fin 29 ↪ Fin n}
    (rimEdges : ∀ i,(label (ownerSlot i),label (ownerSlot (next i)))∈K.2)
    (triangles : ∀ f,mappedTableFace table label f∈K.1) :
    ∃ (z : Node → Point) (g : Anchor → ℝ), OrderedAnchors (fun i => z (anchor i)) g ∧
      (∀ i,z (centerNode i) = d (label i)) ∧
      ∀ e,let p := edgeOfFaces table e; sqDist (z p.1) (z p.2) ≤ r^2 := by
  obtain ⟨o₀,t₀,hl₀,_⟩ := freq.ordered_boundary
  obtain ⟨σ₀,_,_⟩ := align_rim hl₀ rimEdges
  have h17 : (positiveOwners d).card=17 := by simpa using Fintype.card_congr σ₀.symm
  have hex : ∃ (o : Anchor → Fin n) (t : TurnBox 17), Listed (positiveOwners d) K.2 o ∧ StrictArcFamily o d t := by
    have harcs := freq.strict_arcs hc hU
    rwa [h17] at harcs
  obtain ⟨o,t,hl,H⟩ := hex
  obtain ⟨σ,ho,hnc⟩ := align_rim hl rimEdges
  have hnext : ∀ i : Anchor, next i = cycleNext i := by decide +kernel
  have hn (i) : σ (next i) = next (σ i) := by simpa only [hnext] using hnc i
  let q := fun i => switchPoint t (σ i)
  let g := fun i => switchAngle t (σ i)
  have hp := ordered_switches H
  have hg : OrderedAnchors q g := by
    refine ⟨fun i => hp.unit_length _,fun i => hp.nonnegative _,fun i => hp.capped _,
      (Equiv.sum_comp σ (switchAngle t)).trans hp.degree_one,?_⟩
    intro i
    simpa only [q,g,hn] using hp.transport (σ i)
  have rim (i) : sqDist (q i) (d (label (ownerSlot i))) ≤ r^2 ∧
      sqDist (q i) (d (label (ownerSlot (next i)))) ≤ r^2 := by
    obtain ⟨ha,hb⟩ := H.closed_arcs.switch_cells (σ i)
    rw [← ho i,← ho (next i),hn i,hnext (σ i)]
    exact ⟨cell_distance_le hc ha,cell_distance_le hc hb⟩
  obtain ⟨w,hw⟩ := table_rods_of freq hc q triangles rim
  refine ⟨pointsOf d label q w,g,?_,fun i => points_center d label q w i,hw⟩
  simpa only [points_anchor] using hg

theorem realize_mark {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r ≤ (Root.cap : ℝ)) {m : Mark} {label : Fin 29 ↪ Fin n} (hit : MarkMatch m K label) :
    ∃ (z : Node → Point) (g : Anchor → ℝ), OrderedAnchors (fun i => z (anchor i)) g ∧
      (∀ i,z (centerNode i) = d (label i)) ∧
      ∀ e,let p := edgeOfFaces (table m) e; sqDist (z p.1) (z p.2) ≤ r^2 :=
  realize_table freq hc hU hit.rim hit.triangles

end
end DiskCovering.N29.Lower.Residual.Receiver
