module

public import DiskCovering.N25.Upper.QuadraticPair
public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-!
A computable interpreter for planar mesh certificates over Q(sqrt(2)).
The only sign test is a rational interval lower bound.  Its soundness is
transported through the exact quadratic-pair interpretation and, separately,
through an arbitrary positive scaling.  There is no disk-specific input.
-/

namespace DiskCovering.N25.Upper.QuadraticMeshCertificate
open Geometry.Rod (orient)
open Geometry.Basic (cross sqNorm vsmul vsub)

open Geometry.Rod.MeshCertificate

abbrev QPoint := DiskCovering.N25.Upper.QuadraticPair.Data × DiskCovering.N25.Upper.QuadraticPair.Data

noncomputable def denote (p : QPoint) : Point :=
  (DiskCovering.N25.Upper.QuadraticPair.real p.1, DiskCovering.N25.Upper.QuadraticPair.real p.2)

def normQ (p : QPoint) : DiskCovering.N25.Upper.QuadraticPair.Data :=
  DiskCovering.N25.Upper.QuadraticPair.mul 2 p.1 p.1 + DiskCovering.N25.Upper.QuadraticPair.mul 2 p.2 p.2

def distQ (p q : QPoint) : DiskCovering.N25.Upper.QuadraticPair.Data := normQ (p - q)

def crossQ (p q : QPoint) : DiskCovering.N25.Upper.QuadraticPair.Data :=
  DiskCovering.N25.Upper.QuadraticPair.mul 2 p.1 q.2 - DiskCovering.N25.Upper.QuadraticPair.mul 2 p.2 q.1

def orientQ (a b c : QPoint) : DiskCovering.N25.Upper.QuadraticPair.Data := crossQ (b - a) (c - a)

@[simp] theorem denote_zero : denote (0 : QPoint) = (0, 0) := by
  simp [denote]

@[simp] theorem denote_sub (p q : QPoint) :
    denote (p - q) = vsub (denote p) (denote q) := by
  simp [denote, vsub]

@[simp] theorem denote_neg (p : QPoint) :
    denote (-p) = vsmul (-1) (denote p) := by
  simp [denote, vsmul]

@[simp] theorem normQ_sound (p : QPoint) :
    DiskCovering.N25.Upper.QuadraticPair.real (normQ p) = sqNorm (denote p) := by
  simp [normQ, sqNorm, denote, pow_two]

@[simp] theorem distQ_sound (p q : QPoint) :
    DiskCovering.N25.Upper.QuadraticPair.real (distQ p q) = sqDist (denote p) (denote q) := by
  simp [distQ, sqDist, sqNorm, vsub]

@[simp] theorem crossQ_sound (p q : QPoint) :
    DiskCovering.N25.Upper.QuadraticPair.real (crossQ p q) = cross (denote p) (denote q) := by
  simp [crossQ, cross, denote]

@[simp] theorem orientQ_sound (a b c : QPoint) :
    DiskCovering.N25.Upper.QuadraticPair.real (orientQ a b c) = orient (denote a) (denote b) (denote c) := by
  simp [orientQ, orient]

/-- A sufficient sign condition using only exact rational arithmetic. -/
def Positive (q : DiskCovering.N25.Upper.QuadraticPair.Data) : Prop :=
  0 < (DiskCovering.N25.Upper.QuadraticPair.bounds DiskCovering.N25.Upper.QuadraticPair.sqrtTwoBounds q).lo

instance (q : DiskCovering.N25.Upper.QuadraticPair.Data) : Decidable (Positive q) := by
  unfold Positive
  infer_instance

theorem positive_sound {q : DiskCovering.N25.Upper.QuadraticPair.Data} (h : Positive q) :
    0 < DiskCovering.N25.Upper.QuadraticPair.real q := by
  have hq : 0 < (DiskCovering.N25.Upper.QuadraticPair.bounds DiskCovering.N25.Upper.QuadraticPair.sqrtTwoBounds q).lo := h
  have hr : (0 : ℝ) <
      ((DiskCovering.N25.Upper.QuadraticPair.bounds DiskCovering.N25.Upper.QuadraticPair.sqrtTwoBounds q).lo : ℝ) := by
    exact_mod_cast hq
  exact hr.trans_le (DiskCovering.N25.Upper.QuadraticPair.real_bounds q).1

theorem orient_positive {a b c : QPoint} (h : Positive (orientQ a b c)) :
    0 < orient (denote a) (denote b) (denote c) := by
  simpa only [orientQ_sound] using positive_sound h

theorem orient_zero {a b c : QPoint} (h : orientQ a b c = 0) :
    orient (denote a) (denote b) (denote c) = 0 := by
  rw [← orientQ_sound, h, DiskCovering.N25.Upper.QuadraticPair.real_zero]

def checkStep (v : ℕ → QPoint) : Step → Bool
  | .insert a b c u => decide (
      Positive (orientQ (v a) (v b) (v c)) ∧
      Positive (orientQ (v a) (v b) (v u)) ∧
      Positive (orientQ (v b) (v c) (v u)) ∧
      Positive (orientQ (v c) (v a) (v u)))
  | .flip a b c d => decide (
      Positive (orientQ (v a) (v b) (v c)) ∧
      Positive (orientQ (v a) (v c) (v d)) ∧
      Positive (orientQ (v a) (v b) (v d)) ∧
      Positive (orientQ (v b) (v c) (v d)))
  | .edge a b c u | .merge a b c u => decide (
      Positive (orientQ (v a) (v b) (v c)) ∧
      Positive (orientQ (v a) (v u) (v c)) ∧
      Positive (orientQ (v u) (v b) (v c)) ∧
      orientQ (v a) (v b) (v u) = 0)

theorem checkStep_sound (v : ℕ → QPoint) (s : Step)
    (h : checkStep v s = true) : s.Valid (fun i => denote (v i)) := by
  cases s with
  | insert a b c u =>
    have hh := of_decide_eq_true h
    exact ⟨orient_positive hh.1, orient_positive hh.2.1,
      orient_positive hh.2.2.1, orient_positive hh.2.2.2⟩
  | flip a b c d =>
    have hh := of_decide_eq_true h
    exact ⟨orient_positive hh.1, orient_positive hh.2.1,
      orient_positive hh.2.2.1, orient_positive hh.2.2.2⟩
  | edge a b c u =>
    have hh := of_decide_eq_true h
    exact ⟨orient_positive hh.1, orient_positive hh.2.1,
      orient_positive hh.2.2.1, orient_zero hh.2.2.2⟩
  | merge a b c u =>
    have hh := of_decide_eq_true h
    exact ⟨orient_positive hh.1, orient_positive hh.2.1,
      orient_positive hh.2.2.1, orient_zero hh.2.2.2⟩

theorem scaled_norm (r : ℝ) (p : Point) :
    sqNorm (vsmul r p) = r ^ 2 * sqNorm p := by
  dsimp [sqNorm, vsmul]
  ring

theorem scaled_dist (r : ℝ) (p q : Point) :
    sqDist (vsmul r p) (vsmul r q) = r ^ 2 * sqDist p q := by
  dsimp [sqDist, vsmul]
  ring

theorem scaled_cross (r : ℝ) (p q : Point) :
    cross (vsmul r p) (vsmul r q) = r ^ 2 * cross p q := by
  dsimp [cross, vsmul]
  ring

theorem scaled_orient (r : ℝ) (a b c : Point) :
    orient (vsmul r a) (vsmul r b) (vsmul r c) = r ^ 2 * orient a b c := by
  dsimp [orient, cross, vsub, vsmul]
  ring

theorem valid_scaled (s : Step) (v : ℕ → Point) {r : ℝ}
    (hr : 0 < r) (h : s.Valid v) : s.Valid (fun i => vsmul r (v i)) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  cases s <;> simp only [Geometry.Rod.MeshCertificate.Step.Valid, scaled_orient] at h ⊢
  · exact ⟨mul_pos hr2 h.1, mul_pos hr2 h.2.1,
      mul_pos hr2 h.2.2.1, mul_pos hr2 h.2.2.2⟩
  · exact ⟨mul_pos hr2 h.1, mul_pos hr2 h.2.1,
      mul_pos hr2 h.2.2.1, mul_pos hr2 h.2.2.2⟩
  · exact ⟨mul_pos hr2 h.1, mul_pos hr2 h.2.1,
      mul_pos hr2 h.2.2.1, by rw [h.2.2.2, mul_zero]⟩
  · exact ⟨mul_pos hr2 h.1, mul_pos hr2 h.2.1,
      mul_pos hr2 h.2.2.1, by rw [h.2.2.2, mul_zero]⟩

def check (v : ℕ → QPoint) (steps : List Step) : Bool :=
  steps.all (checkStep v)

theorem check_sound (v : ℕ → QPoint) (steps : List Step)
    (h : check v steps = true) : ∀ s ∈ steps, s.Valid (fun i => denote (v i)) := by
  intro s hs
  exact checkStep_sound v s (List.all_eq_true.mp h s hs)

theorem check_scaled_sound (v : ℕ → QPoint) (steps : List Step) {r : ℝ}
    (hr : 0 < r) (h : check v steps = true) :
    ∀ s ∈ steps, s.Valid (fun i => vsmul r (denote (v i))) := by
  intro s hs
  exact valid_scaled s _ hr (check_sound v steps h s hs)

end DiskCovering.N25.Upper.QuadraticMeshCertificate
