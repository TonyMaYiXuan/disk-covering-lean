module

public import DiskCovering.Basic
public import DiskCovering.Exact.Certificate.FastFin
public import Mathlib.Algebra.BigOperators.Fin
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Generated exact dimensions and ordered edges of the retained N20 system.
The generator checks that the root file uses the same ordered edges. -/
namespace DiskCovering.N20.Root

abbrev Dimension := 198
abbrev Index := Fin 198
abbrev Vector := Index → ℝ
abbrev Vertex := Fin 52
abbrev Coord := Fin 102
abbrev Rod := Fin 83
abbrev Anchor := Fin 12

def edgesData : Array (Vertex × Vertex) := #[
  (0, 13), (1, 14), (2, 15), (3, 16), (4, 17), (5, 18), (6, 19),
  (7, 20), (8, 21), (9, 22), (10, 23), (11, 24), (12, 25), (0, 14),
  (1, 15), (2, 16), (3, 17), (4, 18), (5, 19), (6, 20), (7, 21),
  (8, 22), (9, 23), (10, 24), (11, 25), (12, 13), (33, 13), (33, 28),
  (33, 29), (34, 14), (34, 15), (34, 29), (35, 16), (35, 29), (35, 30),
  (36, 17), (36, 18), (36, 30), (37, 18), (37, 30), (37, 31), (38, 19),
  (38, 20), (38, 31), (39, 20), (39, 21), (39, 32), (40, 20), (40, 31),
  (40, 32), (41, 21), (41, 22), (41, 32), (42, 22), (42, 23), (42, 27),
  (43, 22), (43, 27), (43, 32), (44, 24), (44, 25), (44, 28), (45, 24),
  (45, 27), (45, 28), (46, 26), (46, 27), (46, 28), (47, 26), (47, 27),
  (47, 32), (48, 26), (48, 28), (48, 29), (49, 26), (49, 29), (49, 30),
  (50, 26), (50, 30), (50, 31), (51, 26), (51, 31), (51, 32)]

def edges : Rod → Vertex × Vertex := fun e => edgesData.getD e.val (0, 0)

end DiskCovering.N20.Root
