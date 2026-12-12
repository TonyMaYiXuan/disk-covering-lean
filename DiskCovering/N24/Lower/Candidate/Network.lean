module

public import DiskCovering.Energy.Harmonic.DirichletResponse

@[expose] public section

/-! Frozen contact incidences. Three-way contacts retain one shared vertex.
The first fifteen graph vertices are the boundary anchors in cyclic order.
The next twenty-three are active centers; the last twenty are face witnesses. -/
namespace DiskCovering.N24.Lower.Candidate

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

def contacts : Fin 35 → Contact := (
  _root_.Matrix.vecCons (.boundary 9 16) <|
  _root_.Matrix.vecCons (.boundary 9 19) <|
  _root_.Matrix.vecCons (.boundary 10 17) <|
  _root_.Matrix.vecCons (.boundary 10 19) <|
  _root_.Matrix.vecCons (.boundary 11 12) <|
  _root_.Matrix.vecCons (.boundary 11 23) <|
  _root_.Matrix.vecCons (.boundary 12 20) <|
  _root_.Matrix.vecCons (.boundary 13 20) <|
  _root_.Matrix.vecCons (.boundary 13 22) <|
  _root_.Matrix.vecCons (.boundary 14 21) <|
  _root_.Matrix.vecCons (.boundary 14 23) <|
  _root_.Matrix.vecCons (.boundary 15 16) <|
  _root_.Matrix.vecCons (.boundary 15 21) <|
  _root_.Matrix.vecCons (.boundary 17 18) <|
  _root_.Matrix.vecCons (.boundary 18 22) <|
  _root_.Matrix.vecCons (.triangle 0 1 8) <|
  _root_.Matrix.vecCons (.triangle 0 3 6) <|
  _root_.Matrix.vecCons (.triangle 0 4 7) <|
  _root_.Matrix.vecCons (.triangle 0 4 8) <|
  _root_.Matrix.vecCons (.triangle 0 5 6) <|
  _root_.Matrix.vecCons (.triangle 0 5 7) <|
  _root_.Matrix.vecCons (.triangle 1 8 13) <|
  _root_.Matrix.vecCons (.triangle 1 12 20) <|
  _root_.Matrix.vecCons (.triangle 3 6 14) <|
  _root_.Matrix.vecCons (.triangle 3 11 23) <|
  _root_.Matrix.vecCons (.triangle 4 7 10) <|
  _root_.Matrix.vecCons (.triangle 4 8 18) <|
  _root_.Matrix.vecCons (.triangle 4 10 17) <|
  _root_.Matrix.vecCons (.triangle 5 6 15) <|
  _root_.Matrix.vecCons (.triangle 5 7 9) <|
  _root_.Matrix.vecCons (.triangle 5 9 16) <|
  _root_.Matrix.vecCons (.triangle 6 14 21) <|
  _root_.Matrix.vecCons (.triangle 7 9 19) <|
  _root_.Matrix.vecCons (.triangle 7 10 19) <|
  _root_.Matrix.vecCons (.triangle 8 13 22) <|
  _root_.Matrix.vecEmpty)

def activeCenter : Fin 23 → Fin 24 := (
  _root_.Matrix.vecCons (0) <|
  _root_.Matrix.vecCons (1) <|
  _root_.Matrix.vecCons (3) <|
  _root_.Matrix.vecCons (4) <|
  _root_.Matrix.vecCons (5) <|
  _root_.Matrix.vecCons (6) <|
  _root_.Matrix.vecCons (7) <|
  _root_.Matrix.vecCons (8) <|
  _root_.Matrix.vecCons (9) <|
  _root_.Matrix.vecCons (10) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (12) <|
  _root_.Matrix.vecCons (13) <|
  _root_.Matrix.vecCons (14) <|
  _root_.Matrix.vecCons (15) <|
  _root_.Matrix.vecCons (16) <|
  _root_.Matrix.vecCons (17) <|
  _root_.Matrix.vecCons (18) <|
  _root_.Matrix.vecCons (19) <|
  _root_.Matrix.vecCons (20) <|
  _root_.Matrix.vecCons (21) <|
  _root_.Matrix.vecCons (22) <|
  _root_.Matrix.vecCons (23) <|
  _root_.Matrix.vecEmpty)

def orbitAddress : Fin 35 → Fin 18 × Nat := (
  _root_.Matrix.vecCons ((0, 2)) <|
  _root_.Matrix.vecCons ((1, 2)) <|
  _root_.Matrix.vecCons ((0, 2)) <|
  _root_.Matrix.vecCons ((1, 2)) <|
  _root_.Matrix.vecCons ((2, 1)) <|
  _root_.Matrix.vecCons ((3, 2)) <|
  _root_.Matrix.vecCons ((3, 2)) <|
  _root_.Matrix.vecCons ((4, 2)) <|
  _root_.Matrix.vecCons ((5, 2)) <|
  _root_.Matrix.vecCons ((5, 2)) <|
  _root_.Matrix.vecCons ((4, 2)) <|
  _root_.Matrix.vecCons ((6, 2)) <|
  _root_.Matrix.vecCons ((7, 2)) <|
  _root_.Matrix.vecCons ((6, 2)) <|
  _root_.Matrix.vecCons ((7, 2)) <|
  _root_.Matrix.vecCons ((8, 2)) <|
  _root_.Matrix.vecCons ((8, 2)) <|
  _root_.Matrix.vecCons ((9, 2)) <|
  _root_.Matrix.vecCons ((10, 2)) <|
  _root_.Matrix.vecCons ((10, 2)) <|
  _root_.Matrix.vecCons ((9, 2)) <|
  _root_.Matrix.vecCons ((11, 2)) <|
  _root_.Matrix.vecCons ((12, 2)) <|
  _root_.Matrix.vecCons ((11, 2)) <|
  _root_.Matrix.vecCons ((12, 2)) <|
  _root_.Matrix.vecCons ((13, 2)) <|
  _root_.Matrix.vecCons ((14, 2)) <|
  _root_.Matrix.vecCons ((15, 2)) <|
  _root_.Matrix.vecCons ((14, 2)) <|
  _root_.Matrix.vecCons ((13, 2)) <|
  _root_.Matrix.vecCons ((15, 2)) <|
  _root_.Matrix.vecCons ((16, 2)) <|
  _root_.Matrix.vecCons ((17, 2)) <|
  _root_.Matrix.vecCons ((17, 2)) <|
  _root_.Matrix.vecCons ((16, 2)) <|
  _root_.Matrix.vecEmpty)

def contactVertex : Fin 35 → Vertex := (
  _root_.Matrix.vecCons (13) <|
  _root_.Matrix.vecCons (14) <|
  _root_.Matrix.vecCons (1) <|
  _root_.Matrix.vecCons (0) <|
  _root_.Matrix.vecCons (7) <|
  _root_.Matrix.vecCons (8) <|
  _root_.Matrix.vecCons (6) <|
  _root_.Matrix.vecCons (5) <|
  _root_.Matrix.vecCons (4) <|
  _root_.Matrix.vecCons (10) <|
  _root_.Matrix.vecCons (9) <|
  _root_.Matrix.vecCons (12) <|
  _root_.Matrix.vecCons (11) <|
  _root_.Matrix.vecCons (2) <|
  _root_.Matrix.vecCons (3) <|
  _root_.Matrix.vecCons (38) <|
  _root_.Matrix.vecCons (39) <|
  _root_.Matrix.vecCons (40) <|
  _root_.Matrix.vecCons (41) <|
  _root_.Matrix.vecCons (42) <|
  _root_.Matrix.vecCons (43) <|
  _root_.Matrix.vecCons (44) <|
  _root_.Matrix.vecCons (45) <|
  _root_.Matrix.vecCons (46) <|
  _root_.Matrix.vecCons (47) <|
  _root_.Matrix.vecCons (48) <|
  _root_.Matrix.vecCons (49) <|
  _root_.Matrix.vecCons (50) <|
  _root_.Matrix.vecCons (51) <|
  _root_.Matrix.vecCons (52) <|
  _root_.Matrix.vecCons (53) <|
  _root_.Matrix.vecCons (54) <|
  _root_.Matrix.vecCons (55) <|
  _root_.Matrix.vecCons (56) <|
  _root_.Matrix.vecCons (57) <|
  _root_.Matrix.vecEmpty)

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

def triangleSource : Fin 20 → Fin 35 := (
  _root_.Matrix.vecCons (15) <|
  _root_.Matrix.vecCons (16) <|
  _root_.Matrix.vecCons (17) <|
  _root_.Matrix.vecCons (18) <|
  _root_.Matrix.vecCons (19) <|
  _root_.Matrix.vecCons (20) <|
  _root_.Matrix.vecCons (21) <|
  _root_.Matrix.vecCons (22) <|
  _root_.Matrix.vecCons (23) <|
  _root_.Matrix.vecCons (24) <|
  _root_.Matrix.vecCons (25) <|
  _root_.Matrix.vecCons (26) <|
  _root_.Matrix.vecCons (27) <|
  _root_.Matrix.vecCons (28) <|
  _root_.Matrix.vecCons (29) <|
  _root_.Matrix.vecCons (30) <|
  _root_.Matrix.vecCons (31) <|
  _root_.Matrix.vecCons (32) <|
  _root_.Matrix.vecCons (33) <|
  _root_.Matrix.vecCons (34) <|
  _root_.Matrix.vecEmpty)

structure RodAddress where
  source : Fin 35
  slot : Fin 3
  center : Fin 23
  deriving DecidableEq, Repr

def rodAddress : Rod → RodAddress := (
  _root_.Matrix.vecCons (⟨15, 0, 0⟩) <|
  _root_.Matrix.vecCons (⟨15, 1, 1⟩) <|
  _root_.Matrix.vecCons (⟨15, 2, 7⟩) <|
  _root_.Matrix.vecCons (⟨16, 0, 0⟩) <|
  _root_.Matrix.vecCons (⟨16, 1, 2⟩) <|
  _root_.Matrix.vecCons (⟨16, 2, 5⟩) <|
  _root_.Matrix.vecCons (⟨17, 0, 0⟩) <|
  _root_.Matrix.vecCons (⟨17, 1, 3⟩) <|
  _root_.Matrix.vecCons (⟨17, 2, 6⟩) <|
  _root_.Matrix.vecCons (⟨18, 0, 0⟩) <|
  _root_.Matrix.vecCons (⟨18, 1, 3⟩) <|
  _root_.Matrix.vecCons (⟨18, 2, 7⟩) <|
  _root_.Matrix.vecCons (⟨19, 0, 0⟩) <|
  _root_.Matrix.vecCons (⟨19, 1, 4⟩) <|
  _root_.Matrix.vecCons (⟨19, 2, 5⟩) <|
  _root_.Matrix.vecCons (⟨20, 0, 0⟩) <|
  _root_.Matrix.vecCons (⟨20, 1, 4⟩) <|
  _root_.Matrix.vecCons (⟨20, 2, 6⟩) <|
  _root_.Matrix.vecCons (⟨21, 0, 1⟩) <|
  _root_.Matrix.vecCons (⟨21, 1, 7⟩) <|
  _root_.Matrix.vecCons (⟨21, 2, 12⟩) <|
  _root_.Matrix.vecCons (⟨22, 0, 1⟩) <|
  _root_.Matrix.vecCons (⟨22, 1, 11⟩) <|
  _root_.Matrix.vecCons (⟨22, 2, 19⟩) <|
  _root_.Matrix.vecCons (⟨23, 0, 2⟩) <|
  _root_.Matrix.vecCons (⟨23, 1, 5⟩) <|
  _root_.Matrix.vecCons (⟨23, 2, 13⟩) <|
  _root_.Matrix.vecCons (⟨24, 0, 2⟩) <|
  _root_.Matrix.vecCons (⟨24, 1, 10⟩) <|
  _root_.Matrix.vecCons (⟨24, 2, 22⟩) <|
  _root_.Matrix.vecCons (⟨25, 0, 3⟩) <|
  _root_.Matrix.vecCons (⟨25, 1, 6⟩) <|
  _root_.Matrix.vecCons (⟨25, 2, 9⟩) <|
  _root_.Matrix.vecCons (⟨26, 0, 3⟩) <|
  _root_.Matrix.vecCons (⟨26, 1, 7⟩) <|
  _root_.Matrix.vecCons (⟨26, 2, 17⟩) <|
  _root_.Matrix.vecCons (⟨27, 0, 3⟩) <|
  _root_.Matrix.vecCons (⟨27, 1, 9⟩) <|
  _root_.Matrix.vecCons (⟨27, 2, 16⟩) <|
  _root_.Matrix.vecCons (⟨28, 0, 4⟩) <|
  _root_.Matrix.vecCons (⟨28, 1, 5⟩) <|
  _root_.Matrix.vecCons (⟨28, 2, 14⟩) <|
  _root_.Matrix.vecCons (⟨29, 0, 4⟩) <|
  _root_.Matrix.vecCons (⟨29, 1, 6⟩) <|
  _root_.Matrix.vecCons (⟨29, 2, 8⟩) <|
  _root_.Matrix.vecCons (⟨30, 0, 4⟩) <|
  _root_.Matrix.vecCons (⟨30, 1, 8⟩) <|
  _root_.Matrix.vecCons (⟨30, 2, 15⟩) <|
  _root_.Matrix.vecCons (⟨31, 0, 5⟩) <|
  _root_.Matrix.vecCons (⟨31, 1, 13⟩) <|
  _root_.Matrix.vecCons (⟨31, 2, 20⟩) <|
  _root_.Matrix.vecCons (⟨32, 0, 6⟩) <|
  _root_.Matrix.vecCons (⟨32, 1, 8⟩) <|
  _root_.Matrix.vecCons (⟨32, 2, 18⟩) <|
  _root_.Matrix.vecCons (⟨33, 0, 6⟩) <|
  _root_.Matrix.vecCons (⟨33, 1, 9⟩) <|
  _root_.Matrix.vecCons (⟨33, 2, 18⟩) <|
  _root_.Matrix.vecCons (⟨34, 0, 7⟩) <|
  _root_.Matrix.vecCons (⟨34, 1, 12⟩) <|
  _root_.Matrix.vecCons (⟨34, 2, 21⟩) <|
  _root_.Matrix.vecCons (⟨0, 0, 8⟩) <|
  _root_.Matrix.vecCons (⟨0, 1, 15⟩) <|
  _root_.Matrix.vecCons (⟨1, 0, 8⟩) <|
  _root_.Matrix.vecCons (⟨1, 1, 18⟩) <|
  _root_.Matrix.vecCons (⟨2, 0, 9⟩) <|
  _root_.Matrix.vecCons (⟨2, 1, 16⟩) <|
  _root_.Matrix.vecCons (⟨3, 0, 9⟩) <|
  _root_.Matrix.vecCons (⟨3, 1, 18⟩) <|
  _root_.Matrix.vecCons (⟨4, 0, 10⟩) <|
  _root_.Matrix.vecCons (⟨4, 1, 11⟩) <|
  _root_.Matrix.vecCons (⟨5, 0, 10⟩) <|
  _root_.Matrix.vecCons (⟨5, 1, 22⟩) <|
  _root_.Matrix.vecCons (⟨6, 0, 11⟩) <|
  _root_.Matrix.vecCons (⟨6, 1, 19⟩) <|
  _root_.Matrix.vecCons (⟨7, 0, 12⟩) <|
  _root_.Matrix.vecCons (⟨7, 1, 19⟩) <|
  _root_.Matrix.vecCons (⟨8, 0, 12⟩) <|
  _root_.Matrix.vecCons (⟨8, 1, 21⟩) <|
  _root_.Matrix.vecCons (⟨9, 0, 13⟩) <|
  _root_.Matrix.vecCons (⟨9, 1, 20⟩) <|
  _root_.Matrix.vecCons (⟨10, 0, 13⟩) <|
  _root_.Matrix.vecCons (⟨10, 1, 22⟩) <|
  _root_.Matrix.vecCons (⟨11, 0, 14⟩) <|
  _root_.Matrix.vecCons (⟨11, 1, 15⟩) <|
  _root_.Matrix.vecCons (⟨12, 0, 14⟩) <|
  _root_.Matrix.vecCons (⟨12, 1, 20⟩) <|
  _root_.Matrix.vecCons (⟨13, 0, 16⟩) <|
  _root_.Matrix.vecCons (⟨13, 1, 17⟩) <|
  _root_.Matrix.vecCons (⟨14, 0, 17⟩) <|
  _root_.Matrix.vecCons (⟨14, 1, 21⟩) <|
  _root_.Matrix.vecEmpty)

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

end DiskCovering.N24.Lower.Candidate
