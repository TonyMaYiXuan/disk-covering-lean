module

public import DiskCovering.Basic
public import DiskCovering.N18.Lower.Exact.UndirectedEdgeSet
public import DiskCovering.Geometry.Rod.IndexedRodTable
public import DiskCovering.N18.Lower.Classification.NormalForms
public import DiskCovering.N18.Lower.Classification.FaceSorting

@[expose] public section

/-! Literal transport of the physical auxiliary graph. In particular a
reflected owner cycle transports q_i to q_{p(i+1)}, not to q_{p(i)}. The same
center map and face map are used for all rods and every subsequent force leaf. -/
namespace DiskCovering.N18.Lower.Classification.Census
open Geometry.Basic (length)

abbrev Rod := Nat × Nat

def auxiliaryRods (B : Nat) (fs : Faces) : List Rod :=
  Geometry.Rod.IndexedRodTable.orderedEdges B 18 fs id Prod.mk

structure LiteralTransport where
  B : Nat
  source : Faces
  target : Faces
  centerMap : List Nat
  faceMap : List Nat
  reflected : Bool
  deriving DecidableEq, Repr

def LiteralTransport.center (t : LiteralTransport) (v : Nat) : Nat :=
  t.centerMap.getD v 0

def LiteralTransport.anchor (t : LiteralTransport) (i : Nat) : Nat :=
  if t.reflected then t.center ((i + 1) % t.B) else t.center i

def LiteralTransport.vertex (t : LiteralTransport) (v : Nat) : Nat :=
  if v < t.B then t.anchor v
  else if v < t.B + 18 then t.B + t.center (v - t.B)
  else t.B + 18 + t.faceMap.getD (v - t.B - 18) 0

def LiteralTransport.centerCheck (t : LiteralTransport) : Bool :=
  decide (t.centerMap.Perm (List.range 18)) &&
  decide ((t.centerMap.drop t.B).Perm ((List.range (18 - t.B)).map (t.B + ·))) &&
  (List.range t.B).all (fun i =>
    decide (t.center i = if t.reflected
      then (t.center 0 + t.B - i) % t.B else (t.center 0 + i) % t.B))

def facesShapeCheck (fs : Faces) : Bool :=
  fs.all (fun f => decide (f.length = 3 ∧ f.Nodup) &&
    f.all (fun v => decide (v < 18)))

def FacesWellFormed (fs : Faces) : Prop :=
  ∀ f ∈ fs, f.length = 3 ∧ f.Nodup ∧ ∀ v ∈ f, v < 18

theorem facesWellFormed_of_check {fs : Faces} (h : facesShapeCheck fs = true) :
    FacesWellFormed fs := by
  simpa only [facesShapeCheck, FacesWellFormed, List.all_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

def LiteralTransport.faceCheck (t : LiteralTransport) : Bool :=
  decide (t.source.length = 34 - t.B ∧ t.target.length = 34 - t.B) &&
  decide (t.faceMap.Perm (List.range t.target.length)) &&
  (List.range t.source.length).all (fun i =>
    decide (sortFace ((t.source.getD i []).map t.center) =
      sortFace (t.target.getD (t.faceMap.getD i 0) []))) &&
    facesShapeCheck t.source && facesShapeCheck t.target

def mappedEndpoints (t : LiteralTransport) (e f : Rod) : Prop :=
  (t.vertex e.1 = f.1 ∧ t.vertex e.2 = f.2) ∨
    (t.vertex e.1 = f.2 ∧ t.vertex e.2 = f.1)

instance (t : LiteralTransport) (e f : Rod) : Decidable (mappedEndpoints t e f) := by
  unfold mappedEndpoints
  infer_instance

def LiteralTransport.rodCheck (t : LiteralTransport) : Bool :=
  DiskCovering.N18.Lower.Exact.UndirectedEdgeSet.check t.vertex (auxiliaryRods t.B t.source) (auxiliaryRods t.B t.target)

def LiteralTransport.boundCheck (t : LiteralTransport) : Bool :=
  (auxiliaryRods t.B t.source).all (fun e => decide (e.1 < 52 ∧ e.2 < 52)) &&
    (auxiliaryRods t.B t.target).all (fun e => decide (e.1 < 52 ∧ e.2 < 52))

def LiteralTransport.check (t : LiteralTransport) : Bool :=
  decide (t.B = 11 ∨ t.B = 12 ∨ t.B = 13) && t.centerCheck && t.faceCheck &&
    decide (((List.range 52).map t.vertex).Perm (List.range 52)) &&
    t.boundCheck && t.rodCheck

structure LiteralTransport.Valid (t : LiteralTransport) : Prop where
  boundary : t.B = 11 ∨ t.B = 12 ∨ t.B = 13
  centers : t.centerMap.Perm (List.range 18)
  inner_centers : (t.centerMap.drop t.B).Perm ((List.range (18 - t.B)).map (t.B + ·))
  outer_cycle : ∀ i < t.B, t.center i = if t.reflected
    then (t.center 0 + t.B - i) % t.B else (t.center 0 + i) % t.B
  face_count : t.source.length = 34 - t.B ∧ t.target.length = 34 - t.B
  face_permutation : t.faceMap.Perm (List.range t.target.length)
  source_faces : FacesWellFormed t.source
  target_faces : FacesWellFormed t.target
  faces : ∀ i < t.source.length,
    sortFace ((t.source.getD i []).map t.center) =
      sortFace (t.target.getD (t.faceMap.getD i 0) [])
  vertices : ((List.range 52).map t.vertex).Perm (List.range 52)
  source_bounds : ∀ e ∈ auxiliaryRods t.B t.source, e.1 < 52 ∧ e.2 < 52
  target_bounds : ∀ e ∈ auxiliaryRods t.B t.target, e.1 < 52 ∧ e.2 < 52
  rods_forward : ∀ e ∈ auxiliaryRods t.B t.source,
    ∃ f ∈ auxiliaryRods t.B t.target, mappedEndpoints t e f
  rods_backward : ∀ f ∈ auxiliaryRods t.B t.target,
    ∃ e ∈ auxiliaryRods t.B t.source, mappedEndpoints t e f

theorem LiteralTransport.valid_of_check {t : LiteralTransport} (h : t.check = true) :
    t.Valid := by
  simp only [LiteralTransport.check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hb, hc⟩, hf⟩, hv⟩, hbounds⟩, hr⟩
  have hcenter : (t.centerMap.Perm (List.range 18) ∧
      (t.centerMap.drop t.B).Perm ((List.range (18 - t.B)).map (t.B + ·))) ∧
      ∀ i ∈ List.range t.B, t.center i = if t.reflected
        then (t.center 0 + t.B - i) % t.B else (t.center 0 + i) % t.B := by
    simpa only [LiteralTransport.centerCheck, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] using hc
  have hface : ((((t.source.length = 34 - t.B ∧ t.target.length = 34 - t.B) ∧
      t.faceMap.Perm (List.range t.target.length)) ∧
      (∀ i ∈ List.range t.source.length,
        sortFace ((t.source.getD i []).map t.center) =
          sortFace (t.target.getD (t.faceMap.getD i 0) []))) ∧
      facesShapeCheck t.source = true) ∧ facesShapeCheck t.target = true := by
    simpa only [LiteralTransport.faceCheck, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] using hf
  have hbound : (∀ e ∈ auxiliaryRods t.B t.source, e.1 < 52 ∧ e.2 < 52) ∧
      (∀ e ∈ auxiliaryRods t.B t.target, e.1 < 52 ∧ e.2 < 52) := by
    simpa only [LiteralTransport.boundCheck, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] using hbounds
  have hrod : (∀ e ∈ auxiliaryRods t.B t.source,
      ∃ f ∈ auxiliaryRods t.B t.target, mappedEndpoints t e f) ∧
      (∀ f ∈ auxiliaryRods t.B t.target,
        ∃ e ∈ auxiliaryRods t.B t.source, mappedEndpoints t e f) := by
    have hs : (∀ e ∈ auxiliaryRods t.B t.source,
        ∃ f ∈ auxiliaryRods t.B t.target, DiskCovering.N18.Lower.Exact.UndirectedEdgeSet.Matches t.vertex e f) ∧
        (∀ f ∈ auxiliaryRods t.B t.target,
        ∃ e ∈ auxiliaryRods t.B t.source, DiskCovering.N18.Lower.Exact.UndirectedEdgeSet.Matches t.vertex e f) := by
      simpa only [LiteralTransport.rodCheck, DiskCovering.N18.Lower.Exact.UndirectedEdgeSet.check,
        Bool.and_eq_true, List.all_eq_true,
        List.any_eq_true, decide_eq_true_eq] using hr
    simpa only [mappedEndpoints, DiskCovering.N18.Lower.Exact.UndirectedEdgeSet.Matches] using hs
  exact ⟨hb, hcenter.1.1, hcenter.1.2,
    fun i hi => hcenter.2 i (List.mem_range.mpr hi), hface.1.1.1.1, hface.1.1.1.2,
    facesWellFormed_of_check hface.1.2, facesWellFormed_of_check hface.2,
    fun i hi => hface.1.1.2 i (List.mem_range.mpr hi), hv,
    hbound.1, hbound.2, hrod.1, hrod.2⟩

/-- All rods are interpreted in one position family. Pullback changes labels
only, so a source face still has one common target face witness. -/
def RodsSatisfied (B : Nat) (fs : Faces) (z : Nat → Point) (r : ℝ) : Prop :=
  ∀ e ∈ auxiliaryRods B fs, sqDist (z e.1) (z e.2) ≤ r ^ 2

theorem LiteralTransport.pullback_rods {t : LiteralTransport} (h : t.Valid)
    {z : Nat → Point} {r : ℝ} (hz : RodsSatisfied t.B t.target z r) :
    RodsSatisfied t.B t.source (fun v => z (t.vertex v)) r := by
  intro e he
  obtain ⟨f, hf, hends⟩ := h.rods_forward e he
  have hd := hz f hf
  rcases hends with hh | hh
  · simpa only [hh.1, hh.2] using hd
  · have hs : sqDist (z f.2) (z f.1) = sqDist (z f.1) (z f.2) := by
      unfold sqDist; ring
    simpa only [hh.1, hh.2, hs] using hd

theorem LiteralTransport.Valid.vertex_lt {t : LiteralTransport} (h : t.Valid)
    {i : Nat} (hi : i < 52) : t.vertex i < 52 := by
  have hm : t.vertex i ∈ (List.range 52).map t.vertex :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  exact List.mem_range.mp (h.vertices.mem_iff.mp hm)

/-- The permutation proof gives one actual equivalence of all 52 labels.
It is shared by anchors, centers, common face witnesses, and all force leaves. -/
noncomputable def LiteralTransport.vertexEquiv (t : LiteralTransport) (h : t.Valid) :
    Fin 52 ≃ Fin 52 := by
  let f : Fin 52 → Fin 52 := fun i => ⟨t.vertex i.val, h.vertex_lt i.isLt⟩
  have hs : Function.Surjective f := by
    intro j
    have hm : j.val ∈ (List.range 52).map t.vertex :=
      h.vertices.mem_iff.mpr (List.mem_range.mpr j.isLt)
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
    exact ⟨⟨i, List.mem_range.mp hi⟩, Fin.ext heq⟩
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

theorem LiteralTransport.vertexEquiv_apply (t : LiteralTransport) (h : t.Valid)
    (i : Fin 52) : (t.vertexEquiv h i).val = t.vertex i.val := rfl

/-- Push the actual source realization to the actual target labels. The value
outside the 52 checked labels is irrelevant to every rod, as boundCheck proves. -/
noncomputable def LiteralTransport.pushPositions (t : LiteralTransport) (h : t.Valid)
    (z : Nat → Point) (v : Nat) : Point :=
  if hv : v < 52 then z (((t.vertexEquiv h).symm ⟨v, hv⟩).val) else (0, 0)

theorem LiteralTransport.pushPositions_vertex (t : LiteralTransport) (h : t.Valid)
    (z : Nat → Point) {i : Nat} (hi : i < 52) :
    t.pushPositions h z (t.vertex i) = z i := by
  unfold LiteralTransport.pushPositions
  rw [dite_eq_left (h.vertex_lt hi)]
  change z (((t.vertexEquiv h).symm ((t.vertexEquiv h) ⟨i, hi⟩)).val) = z i
  rw [Equiv.symm_apply_apply]

/-- Correct forward direction for using a forest on a classified cover. -/
theorem LiteralTransport.pushforward_rods {t : LiteralTransport} (h : t.Valid)
    {z : Nat → Point} {r : ℝ} (hz : RodsSatisfied t.B t.source z r) :
    RodsSatisfied t.B t.target (t.pushPositions h z) r := by
  intro f hf
  obtain ⟨e, he, hends⟩ := h.rods_backward f hf
  have hbounds := h.source_bounds e he
  have hd := hz e he
  rcases hends with hh | hh
  · rw [← hh.1, ← hh.2, t.pushPositions_vertex h z hbounds.1,
      t.pushPositions_vertex h z hbounds.2]
    exact hd
  · rw [← hh.2, ← hh.1, t.pushPositions_vertex h z hbounds.2,
      t.pushPositions_vertex h z hbounds.1]
    have hs : sqDist (z e.2) (z e.1) = sqDist (z e.1) (z e.2) := by
      unfold sqDist; ring
    rwa [hs]

theorem LiteralTransport.pushPositions_anchor (t : LiteralTransport) (h : t.Valid)
    (z : Nat → Point) {i : Nat} (hi : i < t.B) :
    t.pushPositions h z (t.anchor i) = z i := by
  have hB : t.B ≤ 13 := by rcases h.boundary with h | h | h <;> omega
  have hv := t.pushPositions_vertex h z (i := i) (by omega)
  simpa only [LiteralTransport.vertex, ite_eq_left hi] using hv

theorem LiteralTransport.pushPositions_center (t : LiteralTransport) (h : t.Valid)
    (z : Nat → Point) {i : Nat} (hi : i < 18) :
    t.pushPositions h z (t.B + t.center i) = z (t.B + i) := by
  have hB : t.B ≤ 13 := by rcases h.boundary with h | h | h <;> omega
  have hv := t.pushPositions_vertex h z (i := t.B + i) (by omega)
  have hn : ¬t.B + i < t.B := by omega
  have hy : t.B + i < t.B + 18 := by omega
  simpa only [LiteralTransport.vertex, ite_eq_right hn, ite_eq_left hy, Nat.add_sub_cancel_left] using hv

theorem LiteralTransport.pushPositions_faceWitness (t : LiteralTransport) (h : t.Valid)
    (z : Nat → Point) {f : Nat} (hf : f < t.source.length) :
    t.pushPositions h z (t.B + 18 + t.faceMap.getD f 0) = z (t.B + 18 + f) := by
  have hB : t.B ≤ 13 := by rcases h.boundary with h | h | h <;> omega
  have hsize := h.face_count.1
  have hv := t.pushPositions_vertex h z (i := t.B + 18 + f) (by omega)
  have hn : ¬t.B + 18 + f < t.B := by omega
  have hy : ¬t.B + 18 + f < t.B + 18 := by omega
  have hd : t.B + 18 + f - t.B - 18 = f := by omega
  simpa only [LiteralTransport.vertex, ite_eq_right hn, ite_eq_right hy, hd] using hv

/-- A single rigid rotation or reflection may normalize the target anchor
phase. It must be applied to every physical label at once. -/
theorem RodsSatisfied.map_isometry {B : Nat} {fs : Faces} {z : Nat → Point} {r : ℝ}
    (h : RodsSatisfied B fs z r) (f : Point → Point)
    (hf : ∀ p q, sqDist (f p) (f q) = sqDist p q) :
    RodsSatisfied B fs (fun v => f (z v)) r := by
  intro e he
  rw [hf]
  exact h e he

/-- Reflection uses the boundary intersection after the next owner. This
identity is used by the explicit vertex map, not merely documented prose. -/
theorem reflected_anchor_rule (t : LiteralTransport) (h : t.reflected = true)
    (i : Nat) : t.anchor i = t.center ((i + 1) % t.B) := by
  simp [LiteralTransport.anchor, h]

end DiskCovering.N18.Lower.Classification.Census
