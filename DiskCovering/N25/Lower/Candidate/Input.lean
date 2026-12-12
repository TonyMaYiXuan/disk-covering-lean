module

public import DiskCovering.Basic
public import DiskCovering.Exact.Certificate.FastFin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The original 25-disk candidate, with the 73 shared physical vertices.
Vertices 0..15 are anchors; 16..40 are centers; 41..72 are common face
witnesses. The 128 oriented rods are exactly the original JSON input.
This module has no radius, harmonic, or lower-bound assumptions. -/

namespace DiskCovering.N25.Lower.Candidate

abbrev Anchor := Fin 16
abbrev Vertex := Fin 73
abbrev Edge := Fin 128
abbrev Angle := Anchor → ℝ

def gapCap : ℚ := 768676 / 10000000

def rawFaces : Array (ℕ × ℕ × ℕ) := #[
  (0, 1, 16),
  (1, 2, 16),
  (0, 16, 23),
  (16, 17, 24),
  (2, 3, 17),
  (3, 4, 17),
  (2, 17, 16),
  (17, 18, 24),
  (4, 5, 18),
  (5, 6, 18),
  (4, 18, 17),
  (18, 19, 24),
  (6, 7, 19),
  (7, 8, 19),
  (6, 19, 18),
  (19, 20, 24),
  (8, 9, 20),
  (9, 10, 20),
  (8, 20, 19),
  (20, 21, 24),
  (10, 11, 21),
  (11, 12, 21),
  (10, 21, 20),
  (21, 22, 24),
  (12, 13, 22),
  (13, 14, 22),
  (12, 22, 21),
  (22, 23, 24),
  (14, 15, 23),
  (15, 0, 23),
  (14, 23, 22),
  (23, 16, 24)]

def rawEdges : Array (ℕ × ℕ) := #[
  (0, 16),
  (1, 17),
  (2, 18),
  (3, 19),
  (4, 20),
  (5, 21),
  (6, 22),
  (7, 23),
  (8, 24),
  (9, 25),
  (10, 26),
  (11, 27),
  (12, 28),
  (13, 29),
  (14, 30),
  (15, 31),
  (0, 17),
  (1, 18),
  (2, 19),
  (3, 20),
  (4, 21),
  (5, 22),
  (6, 23),
  (7, 24),
  (8, 25),
  (9, 26),
  (10, 27),
  (11, 28),
  (12, 29),
  (13, 30),
  (14, 31),
  (15, 16),
  (41, 16),
  (41, 17),
  (41, 32),
  (42, 17),
  (42, 18),
  (42, 32),
  (43, 16),
  (43, 32),
  (43, 39),
  (44, 32),
  (44, 33),
  (44, 40),
  (45, 18),
  (45, 19),
  (45, 33),
  (46, 19),
  (46, 20),
  (46, 33),
  (47, 18),
  (47, 33),
  (47, 32),
  (48, 33),
  (48, 34),
  (48, 40),
  (49, 20),
  (49, 21),
  (49, 34),
  (50, 21),
  (50, 22),
  (50, 34),
  (51, 20),
  (51, 34),
  (51, 33),
  (52, 34),
  (52, 35),
  (52, 40),
  (53, 22),
  (53, 23),
  (53, 35),
  (54, 23),
  (54, 24),
  (54, 35),
  (55, 22),
  (55, 35),
  (55, 34),
  (56, 35),
  (56, 36),
  (56, 40),
  (57, 24),
  (57, 25),
  (57, 36),
  (58, 25),
  (58, 26),
  (58, 36),
  (59, 24),
  (59, 36),
  (59, 35),
  (60, 36),
  (60, 37),
  (60, 40),
  (61, 26),
  (61, 27),
  (61, 37),
  (62, 27),
  (62, 28),
  (62, 37),
  (63, 26),
  (63, 37),
  (63, 36),
  (64, 37),
  (64, 38),
  (64, 40),
  (65, 28),
  (65, 29),
  (65, 38),
  (66, 29),
  (66, 30),
  (66, 38),
  (67, 28),
  (67, 38),
  (67, 37),
  (68, 38),
  (68, 39),
  (68, 40),
  (69, 30),
  (69, 31),
  (69, 39),
  (70, 31),
  (70, 16),
  (70, 39),
  (71, 30),
  (71, 39),
  (71, 38),
  (72, 39),
  (72, 32),
  (72, 40)]

theorem rawFaces_size : rawFaces.size = 32 := by decide +kernel
theorem rawEdges_size : rawEdges.size = 128 := by decide +kernel

def rawEdge (e : Edge) : ℕ × ℕ :=
  rawEdges[e.val]'(by simpa only [rawEdges_size] using e.isLt)

theorem rawEdge_bound : ∀ e : Edge,
    (rawEdge e).1 < 73 ∧ (rawEdge e).2 < 73 := by decide +kernel

def edges (e : Edge) : Vertex × Vertex :=
  (⟨(rawEdge e).1, (rawEdge_bound e).1⟩,
   ⟨(rawEdge e).2, (rawEdge_bound e).2⟩)

noncomputable def circlePoint (t : ℝ) : Point := (Real.cos t, Real.sin t)

noncomputable def cyclicGap (θ : Angle) (i : Anchor) : ℝ :=
  (if h : i.val + 1 < 16 then θ ⟨i.val + 1, h⟩ else 2 * Real.pi) - θ i

/-- The whole necessary domain; no proximity or extra DBM restriction. -/
def OrderedDomain (θ : Angle) : Prop :=
  θ 0 = 0 ∧ ∀ i, 0 ≤ cyclicGap θ i ∧
    cyclicGap θ i ≤ 2 * Real.pi * (gapCap : ℝ)

/-- An actual realization retains each shared center and each shared witness.
Only its anchors are prescribed; the other 57 points are arbitrary. -/
structure Realization (θ : Angle) (z : Vertex → Point) (ρ : ℝ) : Prop where
  radius_nonneg : 0 ≤ ρ
  anchor : ∀ i : Anchor, z (Fin.castAdd 57 i) = circlePoint (θ i)
  rods : ∀ e : Edge, sqDist (z (edges e).1) (z (edges e).2) ≤ ρ ^ 2

end DiskCovering.N25.Lower.Candidate
