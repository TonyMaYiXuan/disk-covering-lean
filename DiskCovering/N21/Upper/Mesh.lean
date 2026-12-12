module

public import DiskCovering.N21.Upper.RationalExpr
meta import DiskCovering.N21.Upper.RationalExpr
public import DiskCovering.N21.Upper.Triangles
meta import DiskCovering.N21.Upper.Triangles
public import DiskCovering.Geometry.Rod.MeshCertificate
meta import DiskCovering.Geometry.Rod.MeshCertificate
public import DiskCovering.Geometry.FiniteComplex.FiniteRadialFan
meta import DiskCovering.Geometry.FiniteComplex.FiniteRadialFan

@[expose] public section

namespace DiskCovering.N21.Upper.Mesh
open Root.Upper (anchor contactPair root_boundary_contact)
open Geometry.Rod (orient triangle_of_halfplanes)
open Geometry.Basic (InTriangle cross disk_contains_barycentric switching_triangle_covered vsub)
open Geometry.Rod.MeshCertificate
open scoped BigOperators

def next (j : Fin 13) : Fin 13 := Geometry.FiniteComplex.FiniteRadialFan.next (by decide) j
def previous (j : Fin 13) : Fin 13 := ⟨(j.val + 12) % 13, by omega⟩
def outerOrder : Fin 13 → Fin 21 := ![0, 1, 2, 3, 4, 5, 6, 20, 19, 7, 8, 9, 10]
def anchorIndex (j : Fin 13) : ℕ := 1 + j.val
def centerIndex (i : Fin 21) : ℕ := 14 + i.val

def vertexExpr (i : ℕ) : RPoint :=
  if i = 0 then (0, 0)
  else if h : i < 14 then anchorExpr ⟨i - 1, by omega⟩
  else if h : i < 35 then rpoint (Root.centerExpr ⟨i - 14, by omega⟩)
  else (0, 0)

noncomputable def vertex (i : ℕ) : Point := pointValue (vertexExpr i)

theorem vertex_zero : vertex 0 = (0, 0) := by
  simp [vertex, vertexExpr, pointValue]

theorem vertex_anchor (j : Fin 13) : vertex (anchorIndex j) = anchor j := by
  have hn : 1 + j.val ≠ 0 := by omega
  have hl : 1 + j.val < 14 := by omega
  have he : (⟨1 + j.val - 1, by omega⟩ : Fin 13) = j := by
    apply Fin.ext
    change 1 + j.val - 1 = j.val
    omega
  simpa only [vertex, vertexExpr, anchorIndex, ite_eq_right hn, dite_eq_left hl, he] using anchorExpr_value j

theorem vertex_center (i : Fin 21) : vertex (centerIndex i) = centers i := by
  have hn : 14 + i.val ≠ 0 := by omega
  have hl : ¬14 + i.val < 14 := by omega
  have hu : 14 + i.val < 35 := by omega
  have he : (⟨14 + i.val - 14, by omega⟩ : Fin 21) = i := by
    apply Fin.ext
    change 14 + i.val - 14 = i.val
    omega
  simp only [vertex, vertexExpr, centerIndex, ite_eq_right hn, dite_eq_right hl, dite_eq_left hu, he]
  rfl

def positive (a b c : ℕ) : Bool := (rorient (vertexExpr a) (vertexExpr b) (vertexExpr c)).positive

theorem positive_sound {a b c : ℕ} (h : positive a b c = true) :
    0 < orient (vertex a) (vertex b) (vertex c) := by
  have hp := RExpr.positive_sound h
  simpa only [rorient_value, vertex] using hp

/-- The finite axis labels are exact identities, including the slack center. -/
def axis (i : ℕ) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 20 ∨ i = 28 ∨ i = 31)

theorem axis_sound {i : ℕ} (h : axis i = true) : (vertex i).2 = 0 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 20 ∨ i = 28 ∨ i = 31 := of_decide_eq_true h
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [vertex, vertexExpr, anchorExpr, contactPair, pointValue, rpoint,
      RExpr.eval, Root.Expr.eval, Root.centerExpr]

def stepConditions : Step → Prop
  | .insert a b c u =>
      positive a b c = true ∧ positive a b u = true ∧
      positive b c u = true ∧ positive c a u = true
  | .flip a b c d =>
      positive a b c = true ∧ positive a c d = true ∧
      positive a b d = true ∧ positive b c d = true
  | .edge a b c u | .merge a b c u =>
      positive a b c = true ∧ positive a u c = true ∧
      positive u b c = true ∧ axis a = true ∧ axis b = true ∧ axis u = true

instance (s : Step) : Decidable (stepConditions s) := by cases s <;> unfold stepConditions <;> infer_instance
def stepCheck (s : Step) : Bool := decide (stepConditions s)

theorem stepCheck_sound (s : Step) (h : stepCheck s = true) : s.Valid vertex := by
  have hc : stepConditions s := of_decide_eq_true h
  cases s with
  | insert a b c u =>
      exact ⟨positive_sound hc.1, positive_sound hc.2.1,
        positive_sound hc.2.2.1, positive_sound hc.2.2.2⟩
  | flip a b c d =>
      exact ⟨positive_sound hc.1, positive_sound hc.2.1,
        positive_sound hc.2.2.1, positive_sound hc.2.2.2⟩
  | edge a b c u | merge a b c u =>
      refine ⟨positive_sound hc.1, positive_sound hc.2.1,
        positive_sound hc.2.2.1, ?_⟩
      have ha := axis_sound hc.2.2.2.1
      have hb := axis_sound hc.2.2.2.2.1
      have hu := axis_sound hc.2.2.2.2.2
      simp [orient, Geometry.Basic.cross, vsub, ha, hb, hu]

def initialFaces : List Face := (List.finRange 13).map fun j =>
  (Geometry.Rod.MeshCertificate.Face.mk 0 (anchorIndex j) (anchorIndex (next j))).normalize

theorem initial_contains (j : Fin 13) {p : Point}
    (hp : InTriangle (0, 0) (anchor j) (anchor (next j)) p) :
    Contains vertex initialFaces p := by
  refine ⟨(Geometry.Rod.MeshCertificate.Face.mk 0 (anchorIndex j) (anchorIndex (next j))).normalize, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨j, by simp, rfl⟩
  · rw [Geometry.Rod.MeshCertificate.Face.contains_normalize]
    simpa only [Geometry.Rod.MeshCertificate.Face.Contains, vertex_zero, vertex_anchor] using hp

def ownerConditions : Prop := ∀ j : Fin 13,
  (outerOrder j = contactPair j 0 ∨ outerOrder j = contactPair j 1) ∧
  (outerOrder j = contactPair (next j) 0 ∨ outerOrder j = contactPair (next j) 1) ∧
  (outerOrder (previous j) = contactPair j 0 ∨ outerOrder (previous j) = contactPair j 1)

instance : Decidable ownerConditions := by unfold ownerConditions; infer_instance
theorem actual_owner_conditions : ownerConditions := by native_decide

theorem anchor_distance (j : Fin 13) (i : Fin 21)
    (h : i = contactPair j 0 ∨ i = contactPair j 1) : sqDist (anchor j) (centers i) ≤ radius^2 := by
  rcases h with rfl | rfl
  · exact (root_boundary_contact j).2.1.le
  · exact (root_boundary_contact j).2.2.le

theorem owner_left (j : Fin 13) : sqDist (anchor j) (centers (outerOrder j)) ≤ radius^2 :=
  anchor_distance j _ (actual_owner_conditions j).1
theorem owner_right (j : Fin 13) : sqDist (anchor (next j)) (centers (outerOrder j)) ≤ radius^2 :=
  anchor_distance (next j) _ (actual_owner_conditions j).2.1
theorem previous_contact (j : Fin 13) : sqDist (anchor j) (centers (outerOrder (previous j))) ≤ radius^2 :=
  anchor_distance j _ (actual_owner_conditions j).2.2

inductive Kind where
  | common : Fin 27 → Kind
  | disk : Fin 13 → Kind
  | switching : Fin 13 → Kind
  deriving DecidableEq, Repr

def Kind.parent : Kind → Face
  | .common f =>
      (Geometry.Rod.MeshCertificate.Face.mk (centerIndex (fullFace f 0)) (centerIndex (fullFace f 1)) (centerIndex (fullFace f 2))).normalize
  | .disk j =>
      (Geometry.Rod.MeshCertificate.Face.mk (anchorIndex j) (anchorIndex (next j)) (centerIndex (outerOrder j))).normalize
  | .switching j =>
      (Geometry.Rod.MeshCertificate.Face.mk (centerIndex (outerOrder j)) (centerIndex (outerOrder (previous j))) (anchorIndex j)).normalize

theorem Kind.parent_covered (k : Kind) {p : Point} (hp : k.parent.Contains vertex p) :
    ∃ i : Fin 21, sqDist p (centers i) ≤ radius^2 := by
  cases k with
  | common f =>
      dsimp only [Kind.parent] at hp
      rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
      simp only [Geometry.Rod.MeshCertificate.Face.Contains, vertex_center] at hp
      exact full_triangle_covered f hp
  | disk j =>
      dsimp only [Kind.parent] at hp
      rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
      simp only [Geometry.Rod.MeshCertificate.Face.Contains, vertex_center, vertex_anchor] at hp
      obtain ⟨w, hw, hs, hx, hy⟩ := hp
      refine ⟨outerOrder j, disk_contains_barycentric w
        ![anchor j, anchor (next j), centers (outerOrder j)] p (centers (outerOrder j)) radius
        hw hs hx hy ?_⟩
      intro i
      fin_cases i
      · exact owner_left j
      · exact owner_right j
      · simpa [sqDist] using sq_nonneg radius
  | switching j =>
      dsimp only [Kind.parent] at hp
      rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
      simp only [Geometry.Rod.MeshCertificate.Face.Contains, vertex_center, vertex_anchor] at hp
      obtain h | h := switching_triangle_covered (owner_left j) (previous_contact j) hp
      · exact ⟨outerOrder j, h⟩
      · exact ⟨outerOrder (previous j), h⟩

def sideCheck (a b x : ℕ) : Bool :=
  if x = a ∨ x = b then true else positive a b x

theorem sideCheck_sound {a b x : ℕ} (h : sideCheck a b x = true) :
    0 ≤ orient (vertex a) (vertex b) (vertex x) := by
  by_cases he : x = a ∨ x = b
  · rcases he with rfl | rfl <;> simp
  · exact (positive_sound (by simpa [sideCheck, he] using h)).le

structure Record where
  face : Face
  kind : Kind
  deriving DecidableEq, Repr

def Record.conditions (r : Record) : Prop :=
  positive r.kind.parent.a r.kind.parent.b r.kind.parent.c = true ∧
  ∀ j : Fin 3,
    sideCheck r.kind.parent.a r.kind.parent.b (r.face.vertex j) = true ∧
    sideCheck r.kind.parent.b r.kind.parent.c (r.face.vertex j) = true ∧
    sideCheck r.kind.parent.c r.kind.parent.a (r.face.vertex j) = true

instance (r : Record) : Decidable r.conditions := by unfold Record.conditions; infer_instance
def Record.check (r : Record) : Bool := decide r.conditions

theorem Record.sound (r : Record) (hr : r.check = true) {p : Point}
    (hp : r.face.Contains vertex p) : ∃ i : Fin 21, sqDist p (centers i) ≤ radius^2 := by
  have hc : r.conditions := of_decide_eq_true hr
  change InTriangle (vertex r.face.a) (vertex r.face.b) (vertex r.face.c) p at hp
  apply r.kind.parent_covered
  apply triangle_of_halfplanes (positive_sound hc.1)
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (sideCheck_sound (hc.2 0).1)
      (sideCheck_sound (hc.2 1).1) (sideCheck_sound (hc.2 2).1)
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (sideCheck_sound (hc.2 0).2.1)
      (sideCheck_sound (hc.2 1).2.1) (sideCheck_sound (hc.2 2).2.1)
  · exact (Geometry.Rod.InTriangle.orient_nonneg hp) (sideCheck_sound (hc.2 0).2.2)
      (sideCheck_sound (hc.2 1).2.2) (sideCheck_sound (hc.2 2).2.2)

structure Certificate where
  steps : List Step
  records : List Record
  deriving DecidableEq, Repr

/-- Every raw index is one of the origin, the thirteen actual anchors or
the twenty-one actual centers.  In particular, a malformed index cannot
silently use the total expression reader's default origin. -/
def Certificate.labelsBounded (a : Certificate) : Prop :=
  (∀ s ∈ a.steps, ∀ f ∈ s.oldFaces ++ s.newFaces, ∀ j : Fin 3,
    f.vertex j < 35) ∧
  (∀ r ∈ a.records, ∀ j : Fin 3, r.face.vertex j < 35)

instance (a : Certificate) : Decidable a.labelsBounded := by
  unfold Certificate.labelsBounded
  infer_instance

def Conditions (a : Certificate) : Prop :=
  a.labelsBounded ∧
  (∀ s ∈ a.steps, stepCheck s = true) ∧
  (∀ r ∈ a.records, r.check = true) ∧
  (∀ f ∈ run a.steps initialFaces, ∃ r ∈ a.records, r.face = f) ∧
  (∀ j : Fin 13, positive 0 (anchorIndex j) (anchorIndex (next j)) = true) ∧
  positive 0 (anchorIndex 0) (anchorIndex 4) = true ∧
  positive 0 (anchorIndex 4) (anchorIndex 8) = true ∧
  positive 0 (anchorIndex 8) (anchorIndex 0) = true

instance (a : Certificate) : Decidable (Conditions a) := by
  unfold Conditions
  infer_instance

def check (a : Certificate) : Bool := decide (Conditions a)

theorem labelsBounded_of_check (a : Certificate) (ha : check a = true) :
    a.labelsBounded := (of_decide_eq_true ha : Conditions a).1

/-- Finite rewrite completeness plus endpoint caps gives the entire closed
unit disk, with no Voronoi-topology or finite-extrema premise left over. -/
theorem sound (a : Certificate) (ha : check a = true) : covers 21 centers radius := by
  rcases (of_decide_eq_true ha : Conditions a) with ⟨_, hs, hr, hf, hcross, h04, h48, h80⟩
  have htriangle : ∀ j p, InTriangle (0, 0) (anchor j) (anchor (next j)) p →
      ∃ i : Fin 21, sqDist p (centers i) ≤ radius^2 := by
    intro j p hp
    apply run_elim (fun s hm => stepCheck_sound s (hs s hm)) (initial_contains j hp)
    intro f hfm hfp
    obtain ⟨r, hrm, hrf⟩ := hf f hfm
    apply r.sound (hr r hrm)
    simpa only [hrf] using hfp
  have hangle {i j : Fin 13}
      (h : positive 0 (anchorIndex i) (anchorIndex j) = true) :
      0 < Geometry.Basic.cross (anchor i) (anchor j) := by
    have hp := positive_sound h
    simpa only [vertex_zero, vertex_anchor, orient, vsub, sub_zero] using hp
  apply Geometry.FiniteComplex.FiniteRadialFan.covers_of_fan (by decide : 0 < 13) anchor centers outerOrder radius
    Root.radius_positive.le (by nlinarith [Root.radius_positive, Root.radius_lt_one])
    0 4 8 (hangle h04) (hangle h48) (hangle h80)
    (fun j => (root_boundary_contact j).1)
    (fun j => hangle (hcross j)) owner_left owner_right
  exact htriangle

end DiskCovering.N21.Upper.Mesh
