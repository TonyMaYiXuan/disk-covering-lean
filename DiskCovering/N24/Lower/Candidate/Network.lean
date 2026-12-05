module

public import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! Frozen contact incidences. Three-way contacts retain one shared vertex.
The first fifteen graph vertices are the boundary anchors in cyclic order.
The next twenty-three are active centers; the last twenty are face witnesses. -/
namespace DiskCovering.N24.Candidate

abbrev Anchor := Fin 15
abbrev Vertex := Fin (15 + 43)
abbrev Rod := Fin 90

inductive Contact where
  | boundary (u v : Fin 24)
  | triangle (u v w : Fin 24)
  deriving DecidableEq, Repr

def Contact.members : Contact → List (Fin 24)
  | .boundary a b => [a,b]
  | .triangle a b c => [a,b,c]

def contacts : Fin 35 → Contact := ![.boundary 9 16,
  .boundary 9 19,
  .boundary 10 17,
  .boundary 10 19,
  .boundary 11 12,
  .boundary 11 23,
  .boundary 12 20,
  .boundary 13 20,
  .boundary 13 22,
  .boundary 14 21,
  .boundary 14 23,
  .boundary 15 16,
  .boundary 15 21,
  .boundary 17 18,
  .boundary 18 22,
  .triangle 0 1 8,
  .triangle 0 3 6,
  .triangle 0 4 7,
  .triangle 0 4 8,
  .triangle 0 5 6,
  .triangle 0 5 7,
  .triangle 1 8 13,
  .triangle 1 12 20,
  .triangle 3 6 14,
  .triangle 3 11 23,
  .triangle 4 7 10,
  .triangle 4 8 18,
  .triangle 4 10 17,
  .triangle 5 6 15,
  .triangle 5 7 9,
  .triangle 5 9 16,
  .triangle 6 14 21,
  .triangle 7 9 19,
  .triangle 7 10 19,
  .triangle 8 13 22]

def activeCenter : Fin 23 → Fin 24 := ![0,
  1,
  3,
  4,
  5,
  6,
  7,
  8,
  9,
  10,
  11,
  12,
  13,
  14,
  15,
  16,
  17,
  18,
  19,
  20,
  21,
  22,
  23]

def orbitAddress : Fin 35 → Fin 18 × Nat := ![(0, 2),
  (1, 2),
  (0, 2),
  (1, 2),
  (2, 1),
  (3, 2),
  (3, 2),
  (4, 2),
  (5, 2),
  (5, 2),
  (4, 2),
  (6, 2),
  (7, 2),
  (6, 2),
  (7, 2),
  (8, 2),
  (8, 2),
  (9, 2),
  (10, 2),
  (10, 2),
  (9, 2),
  (11, 2),
  (12, 2),
  (11, 2),
  (12, 2),
  (13, 2),
  (14, 2),
  (15, 2),
  (14, 2),
  (13, 2),
  (15, 2),
  (16, 2),
  (17, 2),
  (17, 2),
  (16, 2)]

def contactVertex : Fin 35 → Vertex := ![13,
  14,
  1,
  0,
  7,
  8,
  6,
  5,
  4,
  10,
  9,
  12,
  11,
  2,
  3,
  38,
  39,
  40,
  41,
  42,
  43,
  44,
  45,
  46,
  47,
  48,
  49,
  50,
  51,
  52,
  53,
  54,
  55,
  56,
  57]

def boundarySource : Anchor → Fin 35 := ![3,
  2,
  13,
  14,
  8,
  7,
  6,
  4,
  5,
  10,
  9,
  12,
  11,
  0,
  1]

def triangleSource : Fin 20 → Fin 35 := ![15,
  16,
  17,
  18,
  19,
  20,
  21,
  22,
  23,
  24,
  25,
  26,
  27,
  28,
  29,
  30,
  31,
  32,
  33,
  34]

structure RodAddress where
  source : Fin 35
  slot : Fin 3
  center : Fin 23
  deriving DecidableEq, Repr

def rodAddress : Rod → RodAddress := ![⟨15, 0, 0⟩,
  ⟨15, 1, 1⟩,
  ⟨15, 2, 7⟩,
  ⟨16, 0, 0⟩,
  ⟨16, 1, 2⟩,
  ⟨16, 2, 5⟩,
  ⟨17, 0, 0⟩,
  ⟨17, 1, 3⟩,
  ⟨17, 2, 6⟩,
  ⟨18, 0, 0⟩,
  ⟨18, 1, 3⟩,
  ⟨18, 2, 7⟩,
  ⟨19, 0, 0⟩,
  ⟨19, 1, 4⟩,
  ⟨19, 2, 5⟩,
  ⟨20, 0, 0⟩,
  ⟨20, 1, 4⟩,
  ⟨20, 2, 6⟩,
  ⟨21, 0, 1⟩,
  ⟨21, 1, 7⟩,
  ⟨21, 2, 12⟩,
  ⟨22, 0, 1⟩,
  ⟨22, 1, 11⟩,
  ⟨22, 2, 19⟩,
  ⟨23, 0, 2⟩,
  ⟨23, 1, 5⟩,
  ⟨23, 2, 13⟩,
  ⟨24, 0, 2⟩,
  ⟨24, 1, 10⟩,
  ⟨24, 2, 22⟩,
  ⟨25, 0, 3⟩,
  ⟨25, 1, 6⟩,
  ⟨25, 2, 9⟩,
  ⟨26, 0, 3⟩,
  ⟨26, 1, 7⟩,
  ⟨26, 2, 17⟩,
  ⟨27, 0, 3⟩,
  ⟨27, 1, 9⟩,
  ⟨27, 2, 16⟩,
  ⟨28, 0, 4⟩,
  ⟨28, 1, 5⟩,
  ⟨28, 2, 14⟩,
  ⟨29, 0, 4⟩,
  ⟨29, 1, 6⟩,
  ⟨29, 2, 8⟩,
  ⟨30, 0, 4⟩,
  ⟨30, 1, 8⟩,
  ⟨30, 2, 15⟩,
  ⟨31, 0, 5⟩,
  ⟨31, 1, 13⟩,
  ⟨31, 2, 20⟩,
  ⟨32, 0, 6⟩,
  ⟨32, 1, 8⟩,
  ⟨32, 2, 18⟩,
  ⟨33, 0, 6⟩,
  ⟨33, 1, 9⟩,
  ⟨33, 2, 18⟩,
  ⟨34, 0, 7⟩,
  ⟨34, 1, 12⟩,
  ⟨34, 2, 21⟩,
  ⟨0, 0, 8⟩,
  ⟨0, 1, 15⟩,
  ⟨1, 0, 8⟩,
  ⟨1, 1, 18⟩,
  ⟨2, 0, 9⟩,
  ⟨2, 1, 16⟩,
  ⟨3, 0, 9⟩,
  ⟨3, 1, 18⟩,
  ⟨4, 0, 10⟩,
  ⟨4, 1, 11⟩,
  ⟨5, 0, 10⟩,
  ⟨5, 1, 22⟩,
  ⟨6, 0, 11⟩,
  ⟨6, 1, 19⟩,
  ⟨7, 0, 12⟩,
  ⟨7, 1, 19⟩,
  ⟨8, 0, 12⟩,
  ⟨8, 1, 21⟩,
  ⟨9, 0, 13⟩,
  ⟨9, 1, 20⟩,
  ⟨10, 0, 13⟩,
  ⟨10, 1, 22⟩,
  ⟨11, 0, 14⟩,
  ⟨11, 1, 15⟩,
  ⟨12, 0, 14⟩,
  ⟨12, 1, 20⟩,
  ⟨13, 0, 16⟩,
  ⟨13, 1, 17⟩,
  ⟨14, 0, 17⟩,
  ⟨14, 1, 21⟩]

def centerVertex (i : Fin 23) : Vertex := ⟨15 + i.val, by omega⟩

def edges (e : Rod) : Vertex × Vertex :=
  (contactVertex (rodAddress e).source, centerVertex (rodAddress e).center)

theorem rod_source (e : Rod) :
    (contacts (rodAddress e).source).members[(rodAddress e).slot.val]? =
      some (activeCenter (rodAddress e).center) := by
  revert e
  decide +kernel

theorem all_physical_rods (j : Fin 35) (u : Fin 24) :
    u ∈ (contacts j).members ↔
      ∃ e : Rod, (rodAddress e).source = j ∧ activeCenter (rodAddress e).center = u := by
  revert j u
  decide +kernel

theorem boundary_vertex (i : Anchor) :
    contactVertex (boundarySource i) = Fin.castAdd 43 i := by
  revert i
  decide +kernel

theorem orbit_multiplicity (j : Fin 35) :
    ((Finset.univ : Finset (Fin 35)).filter (fun k => (orbitAddress k).1 = (orbitAddress j).1)).card =
      (orbitAddress j).2 := by
  revert j
  decide +kernel

end DiskCovering.N24.Candidate
