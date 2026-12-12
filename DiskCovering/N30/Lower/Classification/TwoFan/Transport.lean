module

public import DiskCovering.N30.Lower.Classification.TwoFan.Network

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

structure Transport where
  node : Fin 31 → Fin 31
  inverseNode : Fin 31 → Fin 31
  edge : Fin 51 → Fin 51
  inverseEdge : Fin 51 → Fin 51
  angle : Data 9

def IsFaceTransport (src : Fin 11 → Fin 3 → Fin 11) (r : Row) (t : Transport) : Prop :=
  t.angle.Valid ∧ (∀ i, t.inverseNode (t.node i) = i) ∧
  (∀ i, t.node (t.inverseNode i) = i) ∧
  (∀ e, t.inverseEdge (t.edge e) = e) ∧ (∀ e, t.edge (t.inverseEdge e) = e) ∧
  (∀ i, t.node (anchorNode i) = anchorNode (t.angle.anchor i)) ∧
  ∀ e, (t.node (rod r.faces e).1, t.node (rod r.faces e).2) =
    rod src (t.edge e)

instance (src : Fin 11 → Fin 3 → Fin 11) (r : Row) (t : Transport) :
    Decidable (IsFaceTransport src r t) := by
  unfold IsFaceTransport
  infer_instance

/-- The same node bijection and Euclidean reflection are applied to all rods.
The coefficient identity for a closed turn does not require positive gaps. -/
theorem pullback (src : Fin 11 → Fin 3 → Fin 11) (r : Row) (t : Transport)
    (ht : IsFaceTransport src r t) (z : Fin 31 → Point) (φ : ℝ) (g : Fin 9 → ℝ)
    (hu : ∀ k, g k ≤ (cap : ℝ)) (hs : ∑ k, g k = 2*Real.pi)
    (ha : ∀ i, z (anchorNode i) = circle (φ+anglePrefix g i))
    (hl : ∀ e, sqDist (z (rod src e).1)
      (z (rod src e).2) ≤ (budget : ℝ)) :
    ∃ (z' : Fin 31 → Point) (φ' : ℝ) (g' : Fin 9 → ℝ),
      (∀ k, g' k ≤ (cap : ℝ)) ∧ (∑ k, g' k = 2*Real.pi) ∧
      (∀ i, z' (anchorNode i) = circle (φ'+anglePrefix g' i)) ∧
      ∀ e, sqDist (z' (rod r.faces e).1) (z' (rod r.faces e).2) ≤ (budget : ℝ) := by
  obtain ⟨hd,_,_,_,_,hanchor,hedge⟩ := ht
  refine ⟨fun v => reflect t.angle.reverse (z (t.node v)),
    (t.angle.sign : ℝ)*(φ + anglePrefix g t.angle.base),
    fun i => g (t.angle.gap i),fun i => hu _,
    (t.angle.sum_gap hd g).trans hs, ?_, ?_⟩
  · intro i
    dsimp only
    rw [hanchor,ha]
    exact circle_transport t.angle hd g hs φ i
  · intro e
    dsimp only
    rw [sqDist_reflect]
    have h := hedge e
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change t.node (rod r.faces e).1 = (rod src (t.edge e)).1 at h1
    change t.node (rod r.faces e).2 = (rod src (t.edge e)).2 at h2
    rw [h1,h2]
    exact hl _

end DiskCovering.N30.Lower.Classification.TwoFan.Prices
