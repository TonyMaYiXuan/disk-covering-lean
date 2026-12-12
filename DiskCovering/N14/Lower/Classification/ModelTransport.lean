module

public import DiskCovering.N14.Lower.Classification.BoundaryFrame
public import DiskCovering.Geometry.Basic.CyclicRepresentative
public import DiskCovering.Geometry.Rod.IndexedRodTable

@[expose] public section

/-! Finite literal transports of complete N14 models.

All certificates in this file are lists of natural numbers and integers.
The checker examines both inverse identities, the original site/anchor/face
incidences, and both directions of the complete rod correspondence.  A true
result transports an arbitrary placement and its *whole* angle domain.  It
does not assert that an arbitrary cover has one of the semantic fan forms.
-/

namespace DiskCovering.N14.Lower.Classification.ModelTransport
open Geometry.Basic (length vsub)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Radial.BoundaryPhase Geometry.Rod.BoundaryPhase

def labelAt (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

structure Permutation where
  forward : List ℕ
  backward : List ℕ
  deriving DecidableEq, Repr

def Permutation.Valid (p : Permutation) (n : ℕ) : Prop :=
  p.forward.length = n ∧ p.backward.length = n ∧
  (∀ i : Fin n, labelAt p.forward i < n) ∧
  (∀ i : Fin n, labelAt p.backward i < n) ∧
  (∀ i : Fin n, labelAt p.backward (labelAt p.forward i) = i) ∧
  (∀ i : Fin n, labelAt p.forward (labelAt p.backward i) = i)

instance (p : Permutation) (n : ℕ) : Decidable (p.Valid n) :=
  by unfold Permutation.Valid; infer_instance

def Permutation.equiv (p : Permutation) (n : ℕ) (h : p.Valid n) : Fin n ≃ Fin n where
  toFun i := ⟨labelAt p.forward i, h.2.2.1 i⟩
  invFun i := ⟨labelAt p.backward i, h.2.2.2.1 i⟩
  left_inv i := Fin.ext (h.2.2.2.2.1 i)
  right_inv i := Fin.ext (h.2.2.2.2.2 i)

structure Model (b f : ℕ) where
  oldIndex : ℕ
  faces : List (List ℕ)
  deriving DecidableEq, Repr

def Model.face {b f : ℕ} (M : Model b f) (i : ℕ) : List ℕ :=
  M.faces[i]?.getD []

def Model.edges {b f : ℕ} (M : Model b f) : List (ℕ × ℕ) :=
  Geometry.Rod.IndexedRodTable.orderedEdges b 14 M.faces id Prod.mk

def Model.Valid {b f : ℕ} (M : Model b f) : Prop :=
  0 < b ∧ b ≤ 14 ∧ M.faces.length = f ∧
  ∀ i : Fin f,
    (M.face i).length = 3 ∧ (M.face i).Nodup ∧
      (M.face i).all (fun v => decide (v < 14)) = true

instance {b f : ℕ} (M : Model b f) : Decidable M.Valid := by
  unfold Model.Valid
  infer_instance

/-- `site`, `anchor`, `face`, and `node` map source labels to target labels.
The extra backward lists are deterministic inverses, independently checked.
`shift` is the source anchor corresponding to target anchor zero. -/
structure Transport where
  site : Permutation
  anchor : Permutation
  face : Permutation
  node : Permutation
  boundarySign : ℤ
  boundaryOffset : ℕ
  reversed : Bool
  shift : ℕ
  deriving DecidableEq, Repr

def transportedEdge (p : List ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (labelAt p e.1, labelAt p e.2)

def sameEdge (e : ℕ × ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (e ∈ xs ∨ (e.2, e.1) ∈ xs)

def Transport.Checks {b f : ℕ} (S T : Model b f) (P : Transport) : Prop :=
  S.Valid ∧ T.Valid ∧
  P.site.Valid 14 ∧ P.anchor.Valid b ∧ P.face.Valid f ∧
  P.node.Valid (b + 14 + f) ∧
  (P.boundarySign = 1 ∨ P.boundarySign = -1) ∧
  P.boundaryOffset < b ∧ P.shift < b ∧
  P.reversed = decide (P.boundarySign = -1) ∧
  (∀ i : Fin b,
    labelAt P.site.forward i =
      (((P.boundaryOffset : ℤ) + P.boundarySign * (i.val : ℤ)) % (b : ℤ)).toNat) ∧
  (∀ i : Fin b, labelAt P.anchor.forward i =
    if P.boundarySign = 1 then labelAt P.site.forward i
    else labelAt P.site.forward ((i.val + 1) % b)) ∧
  (∀ i : Fin b, labelAt P.anchor.backward i =
    if P.reversed then (P.shift + b - i.val) % b else (P.shift + i.val) % b) ∧
  (∀ i : Fin b, labelAt P.node.forward i = labelAt P.anchor.forward i) ∧
  (∀ i : Fin 14, labelAt P.node.forward (b + i) = b + labelAt P.site.forward i) ∧
  (∀ i : Fin f, labelAt P.node.forward (b + 14 + i) = b + 14 + labelAt P.face.forward i) ∧
  (∀ i : Fin b, labelAt P.node.backward i = labelAt P.anchor.backward i) ∧
  (∀ i : Fin 14, labelAt P.node.backward (b + i) = b + labelAt P.site.backward i) ∧
  (∀ i : Fin f, labelAt P.node.backward (b + 14 + i) = b + 14 + labelAt P.face.backward i) ∧
  (∀ i : Fin f,
    ((S.face i).map (labelAt P.site.forward)).toFinset =
      (T.face (labelAt P.face.forward i)).toFinset) ∧
  (∀ (i : Fin f) (v : Fin 14),
    v.val ∈ T.face i ↔ labelAt P.site.backward v ∈ S.face (labelAt P.face.backward i)) ∧
  (∀ i : Fin 14, labelAt P.site.backward i < b ↔ i.val < b) ∧
  S.edges.all (fun e => sameEdge (transportedEdge P.node.forward e) T.edges) = true ∧
  T.edges.all (fun e => sameEdge (transportedEdge P.node.backward e) S.edges) = true

instance {b f : ℕ} (S T : Model b f) (P : Transport) :
    Decidable (P.Checks S T) := by
  unfold Transport.Checks
  infer_instance

def check {b f : ℕ} (S T : Model b f) (P : Transport) : Bool :=
  decide (P.Checks S T)

theorem sound {b f : ℕ} (S T : Model b f) (P : Transport)
    (h : check S T P = true) : P.Checks S T := of_decide_eq_true h

theorem shift_lt {b f : ℕ} {S T : Model b f} {P : Transport}
    (h : check S T P = true) : P.shift < b := by
  have hs := sound S T P h
  unfold Transport.Checks at hs
  tauto

def frame {b f : ℕ} {S T : Model b f} {P : Transport}
    (h : check S T P = true) : CyclicMap b :=
  ⟨⟨P.shift, shift_lt h⟩, P.reversed⟩

theorem backward_anchor {b f : ℕ} {S T : Model b f} {P : Transport}
    (h : check S T P = true) (i : Fin b) :
    labelAt P.node.backward i = (frame h).index i := by
  have hs := sound S T P h
  unfold Transport.Checks at hs
  have ha : ∀ i : Fin b, labelAt P.anchor.backward i =
      if P.reversed then (P.shift + b - i.val) % b else (P.shift + i.val) % b := by tauto
  have hn : ∀ i : Fin b, labelAt P.node.backward i = labelAt P.anchor.backward i := by tauto
  rw [hn i, ha i]
  rfl

theorem backward_edge {b f : ℕ} {S T : Model b f} {P : Transport}
    (h : check S T P = true) {e : ℕ × ℕ} (he : e ∈ T.edges) :
    transportedEdge P.node.backward e ∈ S.edges ∨
      (labelAt P.node.backward e.2, labelAt P.node.backward e.1) ∈ S.edges := by
  have hs := sound S T P h
  unfold Transport.Checks at hs
  have hb : T.edges.all (fun e => sameEdge (transportedEdge P.node.backward e) S.edges) = true := by
    tauto
  exact of_decide_eq_true (List.all_eq_true.mp hb e he)

noncomputable def placement {b f : ℕ} {S T : Model b f} {P : Transport}
    (h : check S T P = true) (turn : ℕ → ℝ) (point : ℕ → Point) (i : ℕ) : Point :=
  (frame h).frame turn (point (labelAt P.node.backward i))

theorem placement_rods {b f : ℕ} {S T : Model b f} {P : Transport}
    (h : check S T P = true) (turn : ℕ → ℝ) (point : ℕ → Point) (ρ : ℝ)
    (hr : ∀ e ∈ S.edges, length (vsub (point e.1) (point e.2)) ≤ ρ) :
    ∀ e ∈ T.edges,
      length (vsub (placement h turn point e.1) (placement h turn point e.2)) ≤ ρ := by
  intro e he
  unfold placement
  rw [(frame h).frame_length]
  rcases backward_edge h he with hb | hb
  · exact hr _ hb
  · have hd := hr _ hb
    have hs :
        length (vsub (point (labelAt P.node.backward e.1)) (point (labelAt P.node.backward e.2))) =
        length (vsub (point (labelAt P.node.backward e.2)) (point (labelAt P.node.backward e.1))) :=
      Geometry.Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq (by unfold sqDist; ring)
    exact hs.le.trans hd

theorem placement_anchors {b f : ℕ} {S T : Model b f} {P : Transport}
    (h : check S T P = true) (turn : ℕ → ℝ) (point : ℕ → Point)
    (ha : ∀ i : Fin b, point i = boundaryPoint (turn i)) (i : Fin b) :
    placement h turn point i = boundaryPoint ((frame h).turn turn i) := by
  unfold placement
  rw [backward_anchor h i, ha ⟨(frame h).index i, (frame h).index_lt i⟩]
  exact (frame h).frame_point turn i

/-- The complete lifted gap domain is invariant under the same checked
cyclic/reflected frame used by every real node and rod. -/
theorem placement_angle_domain {b f : ℕ} {S T : Model b f} {P : Transport}
    (h : check S T P = true) (turn : ℕ → ℝ)
    (hp : turn b = turn 0 + 1)
    (hg : ∀ i : Fin b,
      0 ≤ turn (i.val + 1) - turn i ∧
        turn (i.val + 1) - turn i ≤ responsibilityCap) :
    (frame h).turn turn 0 = 0 ∧
    (frame h).turn turn b = 1 ∧
    (∀ i : Fin b,
      0 ≤ (frame h).turn turn (i.val + 1) - (frame h).turn turn i ∧
      (frame h).turn turn (i.val + 1) - (frame h).turn turn i ≤ responsibilityCap) ∧
    ∀ i : Fin b,
      (i.val : ℝ) * responsibilityCap - ((b : ℝ) * responsibilityCap - 1) ≤
          (frame h).turn turn i ∧
      (frame h).turn turn i ≤ (i.val : ℝ) * responsibilityCap := by
  have hzero := (frame h).turn_zero turn
  have hperiod := (frame h).turn_period turn
  have hgap (i : Fin b) :
      0 ≤ (frame h).turn turn (i.val + 1) - (frame h).turn turn i ∧
      (frame h).turn turn (i.val + 1) - (frame h).turn turn i ≤ responsibilityCap := by
    rw [(frame h).turn_step turn hp i]
    exact hg ⟨(frame h).gapIndex i, (frame h).gapIndex_lt i⟩
  refine ⟨hzero, by simpa only [hzero, zero_add] using hperiod, hgap, ?_⟩
  intro i
  simpa only [hzero, sub_zero] using
    normalized_turn_bounds ((frame h).turn turn) responsibilityCap hperiod
      (fun j hj => (hgap ⟨j, hj⟩).2) i.val i.isLt.le

end DiskCovering.N14.Lower.Classification.ModelTransport
