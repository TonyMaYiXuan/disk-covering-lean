module

public import DiskCovering.N30.Lower.Geometry.StarAreaReduction
public import DiskCovering.N30.Lower.Candidate.RelativeFilling

@[expose] public section

/-!
Complete kernel-checked exclusion of all twenty-one candidate-topology leaves
arising from the `B = 16`, `K = 10`, `d = 4` classification (`16` with `c_SS = 0`
and `5` with `c_SS = 1`).

Each leaf carries its exact orientation-preserving (`ROT`) permutation
`Fin 30 ≃ Fin 30`, cyclic boundary shift `s: Fin 16`, and `71`-edge triangulation.
All bijectivity, cyclic-boundary alignment, and edge-inclusion checks are proved
purely by `decide +kernel`, then wired directly into
`StarAreaReduction.candidate_exit_contradiction_shifted`.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.CandidateExit

open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (voronoiEdges)
open DiskCovering.N30.Lower.Candidate (allowed)
open DiskCovering.N30.Lower.Candidate.Angles
open DiskCovering.N30.Lower.Candidate.Stress
open DiskCovering.N30.Lower.Candidate.Bernstein
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (ShiftedOwnerOrder candidate_exit_contradiction_shifted)

/-- Explicit combinatorial data for one candidate triangulation leaf:
`siteToVertex` maps each candidate `Site` (`0..29`) to its triangulation vertex
(`0..29`), `vertexToSite` is its exact inverse, `shift` is the CCW cyclic boundary
offset modulo `16`, and `edges` lists the `71` undirected edges `(u, v)` (`u < v`). -/
structure CandidateLeaf where
  cSS : Nat
  sid : Nat
  shift : Fin 16
  siteToVertex : Array Nat
  vertexToSite : Array Nat
  edges : Array (Nat × Nat)
  deriving DecidableEq, Repr

/-- Adjacency bitmasks for the `80` allowed candidate edges on `Fin 30`. -/
def allowedRowMask : Array Nat :=
  #[1081346, 3145733, 6291482, 4194324, 12582956, 25165904, 16777376, 50331968,
    33555072, 100664576, 201333248, 134222848, 402664448, 805326848, 536911872,
    537935873, 809369600, 33357824, 126550016, 1040646144, 539197443, 13828102,
    10616860, 23461936, 42336480, 84673408, 436995584, 336075776, 738799616,
    270131200]

/-- All `21` candidate-topology leaves (`16` with `c_SS = 0` and `5` with `c_SS = 1`),
each equipped with an orientation-preserving cyclic embedding into the candidate
allowed-edge table. -/
def candidateLeaves : Array CandidateLeaf := #[
  { cSS := 0, sid := 305, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (17, 27), (18, 19), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (22, 29), (23, 24), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 319, shift := ⟨1, by decide⟩,
    siteToVertex := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 29, 26, 27, 28, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25],
    vertexToSite := #[15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 17, 18, 19, 16],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (19, 20), (19, 26), (20, 21), (20, 26), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (24, 25), (24, 28), (25, 28), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 316, shift := ⟨7, by decide⟩,
    siteToVertex := #[7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 26, 20, 21, 22, 23, 24, 25, 16, 17, 18, 19],
    vertexToSite := #[9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 20, 21, 22, 23, 24, 25, 19, 16, 17, 18],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (19, 20), (19, 26), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (24, 25), (24, 28), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 303, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (17, 27), (18, 19), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (22, 29), (23, 24), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 304, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (17, 27), (18, 19), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 311, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (22, 29), (23, 24), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 313, shift := ⟨7, by decide⟩,
    siteToVertex := #[7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 26, 20, 21, 22, 23, 24, 25, 16, 17, 18, 19],
    vertexToSite := #[9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 20, 21, 22, 23, 24, 25, 19, 16, 17, 18],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (24, 25), (24, 28), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 318, shift := ⟨7, by decide⟩,
    siteToVertex := #[7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 26, 20, 21, 22, 23, 24, 25, 16, 17, 18, 19],
    vertexToSite := #[9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 20, 21, 22, 23, 24, 25, 19, 16, 17, 18],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (19, 20), (19, 26), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (24, 25), (24, 28), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 318, shift := ⟨4, by decide⟩,
    siteToVertex := #[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 26, 27, 28, 29, 18, 19, 20, 21, 22, 23, 24, 25, 16, 17],
    vertexToSite := #[12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 28, 29, 20, 21, 22, 23, 24, 25, 26, 27, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (19, 20), (19, 26), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (24, 25), (24, 28), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 318, shift := ⟨1, by decide⟩,
    siteToVertex := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 29, 26, 27, 28, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25],
    vertexToSite := #[15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 17, 18, 19, 16],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (19, 20), (19, 26), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (24, 25), (24, 28), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 315, shift := ⟨7, by decide⟩,
    siteToVertex := #[7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 26, 20, 21, 22, 23, 24, 25, 16, 17, 18, 19],
    vertexToSite := #[9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 20, 21, 22, 23, 24, 25, 19, 16, 17, 18],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (19, 20), (19, 26), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 1, sid := 1452, shift := ⟨7, by decide⟩,
    siteToVertex := #[7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 26, 20, 21, 22, 23, 24, 25, 16, 17, 18, 19],
    vertexToSite := #[9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 20, 21, 22, 23, 24, 25, 19, 16, 17, 18],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 18), (16, 25), (16, 26), (16, 29), (17, 18), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 1, sid := 1454, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (17, 27), (18, 19), (18, 20), (18, 27), (19, 20), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 1, sid := 1485, shift := ⟨7, by decide⟩,
    siteToVertex := #[7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 26, 20, 21, 22, 23, 24, 25, 16, 17, 18, 19],
    vertexToSite := #[9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 20, 21, 22, 23, 24, 25, 19, 16, 17, 18],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 18), (16, 25), (16, 26), (16, 29), (17, 18), (18, 19), (18, 26), (19, 20), (19, 26), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 1, sid := 1487, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 20), (18, 26), (18, 27), (19, 20), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 1, sid := 1489, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (22, 29), (23, 24), (23, 25), (23, 29), (24, 25), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 312, shift := ⟨7, by decide⟩,
    siteToVertex := #[7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 26, 20, 21, 22, 23, 24, 25, 16, 17, 18, 19],
    vertexToSite := #[9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 20, 21, 22, 23, 24, 25, 19, 16, 17, 18],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 312, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (20, 28), (21, 22), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 314, shift := ⟨7, by decide⟩,
    siteToVertex := #[7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 26, 20, 21, 22, 23, 24, 25, 16, 17, 18, 19],
    vertexToSite := #[9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 20, 21, 22, 23, 24, 25, 19, 16, 17, 18],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (12, 24), (13, 14), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 314, shift := ⟨4, by decide⟩,
    siteToVertex := #[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 26, 27, 28, 29, 18, 19, 20, 21, 22, 23, 24, 25, 16, 17],
    vertexToSite := #[12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 28, 29, 20, 21, 22, 23, 24, 25, 26, 27, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (14, 25), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] },
  { cSS := 0, sid := 314, shift := ⟨3, by decide⟩,
    siteToVertex := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 26, 27, 28, 29, 17, 18, 19, 20, 21, 22, 23, 24, 25, 16],
    vertexToSite := #[13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 16, 17, 18, 19],
    edges := #[(0, 1), (0, 15), (0, 16), (0, 25), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 23), (13, 14), (13, 23), (13, 24), (14, 15), (14, 24), (15, 24), (15, 25), (16, 17), (16, 25), (16, 26), (16, 29), (17, 18), (17, 26), (18, 19), (18, 26), (18, 27), (19, 20), (19, 27), (20, 21), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (23, 24), (23, 28), (23, 29), (24, 25), (24, 29), (25, 29), (26, 27), (26, 28), (26, 29), (27, 28), (28, 29)] }
]

theorem candidateLeaves_size : candidateLeaves.size = 21 := by decide +kernel

def defaultCandidateLeaf : CandidateLeaf where
  cSS := 0
  sid := 0
  shift := ⟨0, by decide⟩
  siteToVertex := #[]
  vertexToSite := #[]
  edges := #[]

/-- Indexed access to the `k`-th candidate leaf (`k: Fin 21`). -/
def candidateLeaf (k : Fin 21) : CandidateLeaf :=
  candidateLeaves.getD k.val defaultCandidateLeaf

/-- Undirected edge membership in a candidate triangulation leaf. -/
def CandidateLeaf.hasEdge (leaf : CandidateLeaf) (u v : Nat) : Bool :=
  leaf.edges.toList.contains (min u v, max u v)

/-- Check that `allowedRowMask` only sets bits corresponding to allowed edges in
`Candidate.allowed`. -/
def checkAllowedRowMask : Bool :=
  (List.finRange 30).all fun a =>
    (List.finRange 30).all fun b =>
      !(allowedRowMask.getD a.val 0).testBit b.val || allowed a.val b.val

theorem checkAllowedRowMask_ok : checkAllowedRowMask = true := by
  decide +kernel

theorem allowedRowMask_sound {a b : Fin 30}
    (h : (allowedRowMask.getD a.val 0).testBit b.val = true) :
    allowed a.val b.val = true := by
  have hall := List.all_eq_true.mp checkAllowedRowMask_ok a (List.mem_finRange a)
  have hrow := List.all_eq_true.mp hall b (List.mem_finRange b)
  simp only [h, Bool.not_true, Bool.false_or] at hrow
  exact hrow

/-- Complete finite verifier for one candidate leaf:
bijectivity on `Fin 30`, CCW boundary cyclic-shift alignment modulo `16`,
and inclusion of all `71` triangulation edges into `allowedRowMask`. -/
def checkLeafValid (leaf : CandidateLeaf) : Bool :=
  leaf.siteToVertex.size == 30 &&
  leaf.vertexToSite.size == 30 &&
  leaf.edges.size == 71 &&
  (List.finRange 30).all (fun i =>
    let v := leaf.siteToVertex.getD i.val 30
    let s := leaf.vertexToSite.getD i.val 30
    v < 30 && s < 30 &&
      leaf.vertexToSite.getD v 30 == i.val &&
      leaf.siteToVertex.getD s 30 == i.val) &&
  (List.finRange 16).all (fun j =>
    leaf.siteToVertex.getD j.val 30 == (j.val + leaf.shift.val) % 16) &&
  leaf.edges.toList.all (fun e =>
    e.1 < 30 && e.2 < 30 &&
      let sa := leaf.vertexToSite.getD e.1 30
      let sb := leaf.vertexToSite.getD e.2 30
      (allowedRowMask.getD sa 0).testBit sb)

def checkAllLeavesValid : Bool :=
  (List.finRange 21).all fun k => checkLeafValid (candidateLeaf k)

theorem checkAllLeavesValid_ok : checkAllLeavesValid = true := by
  decide +kernel

theorem leaf_valid (k : Fin 21) : checkLeafValid (candidateLeaf k) = true :=
  List.all_eq_true.mp checkAllLeavesValid_ok k (List.mem_finRange k)

theorem siteToVertex_lt (k : Fin 21) (a : Fin 30) :
    (candidateLeaf k).siteToVertex.getD a.val 30 < 30 := by
  have hv := leaf_valid k
  simp only [checkLeafValid, Bool.and_eq_true] at hv
  have hbij := List.all_eq_true.mp hv.1.1.2 a (List.mem_finRange a)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbij
  exact hbij.1.1.1

theorem vertexToSite_lt (k : Fin 21) (v : Fin 30) :
    (candidateLeaf k).vertexToSite.getD v.val 30 < 30 := by
  have hv := leaf_valid k
  simp only [checkLeafValid, Bool.and_eq_true] at hv
  have hbij := List.all_eq_true.mp hv.1.1.2 v (List.mem_finRange v)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbij
  exact hbij.1.1.2

/-- Exact orientation-preserving (`ROT`) bijection `Site ≃ Fin 30` for leaf `k`. -/
def candidatePerm (k : Fin 21) : Site ≃ Fin 30 where
  toFun a := ⟨(candidateLeaf k).siteToVertex.getD a.val 30, siteToVertex_lt k a⟩
  invFun v := ⟨(candidateLeaf k).vertexToSite.getD v.val 30, vertexToSite_lt k v⟩
  left_inv a := by
    apply Fin.ext
    have hv := leaf_valid k
    simp only [checkLeafValid, Bool.and_eq_true] at hv
    have hbij := List.all_eq_true.mp hv.1.1.2 a (List.mem_finRange a)
    simp only [Bool.and_eq_true, beq_iff_eq] at hbij
    exact hbij.1.2
  right_inv v := by
    apply Fin.ext
    have hv := leaf_valid k
    simp only [checkLeafValid, Bool.and_eq_true] at hv
    have hbij := List.all_eq_true.mp hv.1.1.2 v (List.mem_finRange v)
    simp only [Bool.and_eq_true, beq_iff_eq] at hbij
    exact hbij.2

/-- Explicit kernel-verified bijectivity of `candidatePerm k`. -/
theorem candidate_perm_bijective (k : Fin 21) :
    Function.Bijective (candidatePerm k) :=
  (candidatePerm k).bijective

/-- Exact CCW cyclic-boundary alignment: `candidatePerm k` maps candidate boundary
site `j` to triangulation boundary vertex `(j + shift) mod 16`. -/
theorem candidate_perm_boundary_aligned (k : Fin 21) (j : Anchor) :
    candidatePerm k (boundarySite j) = boundarySite (j + (candidateLeaf k).shift) := by
  apply Fin.ext
  have hv := leaf_valid k
  simp only [checkLeafValid, Bool.and_eq_true] at hv
  have hbd := List.all_eq_true.mp hv.1.2 j (List.mem_finRange j)
  simp only [beq_iff_eq] at hbd
  change (candidateLeaf k).siteToVertex.getD j.val 30 = (j.val + (candidateLeaf k).shift.val) % 16
  exact hbd

theorem allowed_comm (a b : Nat) : allowed a b = allowed b a := by
  unfold allowed
  rw [Nat.min_comm, Nat.max_comm]

/-- Every undirected edge of the `k`-th candidate triangulation maps under
`(candidatePerm k).symm` into `Candidate.allowed`. -/
theorem candidate_edges_allowed (k : Fin 21) {a b : Site}
    (hEdge : (candidateLeaf k).hasEdge (candidatePerm k a).val (candidatePerm k b).val = true) :
    allowed a.val b.val = true := by
  have hv := leaf_valid k
  simp only [checkLeafValid, Bool.and_eq_true] at hv
  set u := (candidatePerm k a).val
  set v := (candidatePerm k b).val
  have hmem : (min u v, max u v) ∈ (candidateLeaf k).edges.toList := by
    simpa [CandidateLeaf.hasEdge] using hEdge
  have hcheck := List.all_eq_true.mp hv.2 (min u v, max u v) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hleft_a : (candidateLeaf k).vertexToSite.getD u 30 = a.val := by
    have := (candidatePerm k).left_inv a
    exact congrArg Fin.val this
  have hleft_b : (candidateLeaf k).vertexToSite.getD v 30 = b.val := by
    have := (candidatePerm k).left_inv b
    exact congrArg Fin.val this
  by_cases huv : u ≤ v
  · have hmin : min u v = u := Nat.min_eq_left huv
    have hmax : max u v = v := Nat.max_eq_right huv
    have hbit : (allowedRowMask.getD a.val 0).testBit b.val = true := by
      simpa only [hmin, hmax, hleft_a, hleft_b] using hcheck.2
    exact allowedRowMask_sound hbit
  · have hvu : v ≤ u := Nat.le_of_not_ge huv
    have hmin : min u v = v := Nat.min_eq_right hvu
    have hmax : max u v = u := Nat.max_eq_left hvu
    have hbit : (allowedRowMask.getD b.val 0).testBit a.val = true := by
      simpa only [hmin, hmax, hleft_a, hleft_b] using hcheck.2
    rw [allowed_comm]
    exact allowedRowMask_sound hbit

/-- Realization predicate: a prepared `B = 16` strict Voronoi cover `D` realizes
the `k`-th candidate triangulation leaf if its `30` sites possess a bijection
`φ: Fin 30 ≃ Fin D.m` aligning the `16` CCW boundary owners to `0..15` and
sending every actual Voronoi edge into the `71` triangulation edges of leaf `k`. -/
def MatchesCandidateLeaf (D : RadialStrictVoronoiCover 30 radius)
    (hB : D.B = 16) (k : Fin 21) : Prop :=
  ∃ φ : Fin 30 ≃ Fin D.m,
    (∀ j : Anchor, φ (boundarySite j) = D.boundary.owner (boundaryIndex D hB j)) ∧
    (∀ u v : Fin 30, u ≠ v → {φ u, φ v} ∈ voronoiEdges D.center →
      (candidateLeaf k).hasEdge u.val v.val = true)

/-- **Master `21/21` Candidate-Leaf Exclusion Theorem**:
every strict `30`-disk cover below `radius` matching any of the `21` candidate
triangulation leaves (`16` with `c_SS = 0` and `5` with `c_SS = 1`) is impossible. -/
theorem candidate_leaf_excluded (k : Fin 21)
    (D : RadialStrictVoronoiCover 30 radius) (hB : D.B = 16)
    (hMatch : MatchesCandidateLeaf D hB k) : False := by
  rcases hMatch with ⟨φ, hBound, hEdges⟩
  let E : Site ≃ Fin D.m := (candidatePerm k).trans φ
  have ho : ShiftedOwnerOrder D E hB (candidateLeaf k).shift := by
    intro j
    change φ (candidatePerm k (boundarySite j)) = _
    rw [candidate_perm_boundary_aligned k j, hBound]
  have he : PhysicalEdges D E := by
    intro a b hab hedge
    have hne : candidatePerm k a ≠ candidatePerm k b :=
      (candidatePerm k).injective.ne hab
    exact candidate_edges_allowed k (hEdges _ _ hne hedge)
  exact candidate_exit_contradiction_shifted D E hB (candidateLeaf k).shift ho he

end DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
