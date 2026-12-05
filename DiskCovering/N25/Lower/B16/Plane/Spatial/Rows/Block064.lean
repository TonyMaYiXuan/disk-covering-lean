module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block064

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1), (23,-1)], (-120331/312500)⟩,
  ⟨#[(1,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(1,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(2,1), (17,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (17,(1/2))], (96421/1000000)⟩,
  ⟨#[(36,(132629/250000)), (37,-1)], (64623/500000)⟩,
  ⟨#[(38,(132629/250000)), (39,-1)], (64623/500000)⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩,
  ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩,
  ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩,
  ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩,
  ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩,
  ⟨#[(58,(-48296291/50000000)), (59,(-1617619/6250000)), (84,(48296291/50000000)), (85,(1617619/6250000))], 1⟩,
  ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩,
  ⟨#[(58,(-4330127/5000000)), (59,(49999999/100000000)), (86,(4330127/5000000)), (87,(-49999999/100000000))], 1⟩,
  ⟨#[(74,(48296291/50000000)), (75,(1617619/6250000)), (86,(-48296291/50000000)), (87,(-1617619/6250000))], 1⟩,
  ⟨#[(66,(49999999/100000000)), (67,(-4330127/5000000)), (88,(-49999999/100000000)), (89,(4330127/5000000))], 1⟩,
  ⟨#[(74,(1617619/6250000)), (75,(48296291/50000000)), (88,(-1617619/6250000)), (89,(-48296291/50000000))], 1⟩,
  ⟨#[(66,(-1617619/6250000)), (67,(-48296291/50000000)), (90,(1617619/6250000)), (91,(48296291/50000000))], 1⟩,
  ⟨#[(70,(48296291/50000000)), (71,(-1617619/6250000)), (90,(-48296291/50000000)), (91,(1617619/6250000))], 1⟩,
  ⟨#[(74,(-49999999/100000000)), (75,(4330127/5000000)), (90,(49999999/100000000)), (91,(-4330127/5000000))], 1⟩,
  ⟨#[(42,(-4330127/5000000)), (43,(-49999999/100000000)), (44,(4330127/5000000)), (45,(49999999/100000000))], 1⟩,
  ⟨#[(44,(49999999/100000000)), (45,(-4330127/5000000)), (46,(-49999999/100000000)), (47,(4330127/5000000))], 1⟩,
  ⟨#[(44,(35355339/50000000)), (45,(-35355339/50000000)), (46,(-35355339/50000000)), (47,(35355339/50000000))], 1⟩,
  ⟨#[(44,(4330127/5000000)), (45,(-49999999/100000000)), (46,(-4330127/5000000)), (47,(49999999/100000000))], 1⟩,
  ⟨#[(46,(49999999/100000000)), (47,(-4330127/5000000)), (48,(-49999999/100000000)), (49,(4330127/5000000))], 1⟩,
  ⟨#[(46,(35355339/50000000)), (47,(-35355339/50000000)), (48,(-35355339/50000000)), (49,(35355339/50000000))], 1⟩,
  ⟨#[(46,(4330127/5000000)), (47,(-49999999/100000000)), (48,(-4330127/5000000)), (49,(49999999/100000000))], 1⟩,
  ⟨#[(48,(49999999/100000000)), (49,(4330127/5000000)), (50,(-49999999/100000000)), (51,(-4330127/5000000))], 1⟩,
  ⟨#[(50,(35355339/50000000)), (51,(-35355339/50000000)), (52,(-35355339/50000000)), (53,(35355339/50000000))], 1⟩,
  ⟨#[(50,(4330127/5000000)), (51,(-49999999/100000000)), (52,(-4330127/5000000)), (53,(49999999/100000000))], 1⟩,
  ⟨#[(52,(35355339/50000000)), (53,(35355339/50000000)), (54,(-35355339/50000000)), (55,(-35355339/50000000))], 1⟩,
  ⟨#[(54,(48296291/50000000)), (55,(1617619/6250000)), (56,(-48296291/50000000)), (57,(-1617619/6250000))], 1⟩,
  ⟨#[(56,(-1617619/6250000)), (57,(48296291/50000000)), (58,(1617619/6250000)), (59,(-48296291/50000000))], 1⟩,
  ⟨#[(58,(49999999/100000000)), (59,(4330127/5000000)), (60,(-49999999/100000000)), (61,(-4330127/5000000))], 1⟩,
  ⟨#[(58,(1617619/6250000)), (59,(48296291/50000000)), (60,(-1617619/6250000)), (61,(-48296291/50000000))], 1⟩,
  ⟨#[(60,(-4330127/5000000)), (61,(49999999/100000000)), (62,(4330127/5000000)), (63,(-49999999/100000000))], 1⟩,
  ⟨#[(62,(-49999999/100000000)), (63,(4330127/5000000)), (64,(49999999/100000000)), (65,(-4330127/5000000))], 1⟩,
  ⟨#[(64,(-48296291/50000000)), (65,(-1617619/6250000)), (66,(48296291/50000000)), (67,(1617619/6250000))], 1⟩,
  ⟨#[(66,(-48296291/50000000)), (67,(1617619/6250000)), (68,(48296291/50000000)), (69,(-1617619/6250000))], 1⟩,
  ⟨#[(68,(-1617619/6250000)), (69,(-48296291/50000000)), (70,(1617619/6250000)), (71,(48296291/50000000))], 1⟩,
  ⟨#[(70,(-35355339/50000000)), (71,(-35355339/50000000)), (72,(35355339/50000000)), (73,(35355339/50000000))], 1⟩,
  ⟨#[(42,(-49999999/100000000)), (43,(4330127/5000000)), (72,(49999999/100000000)), (73,(-4330127/5000000))], 1⟩,
  ⟨#[(42,(-35355339/50000000)), (43,(35355339/50000000)), (72,(35355339/50000000)), (73,(-35355339/50000000))], 1⟩,
  ⟨#[(24,-2), (43,(-99999999/100000000)), (47,(99999999/100000000))], 0⟩,
  ⟨#[(26,-2), (42,(35355339/50000000)), (43,(-35355339/50000000)), (50,(-35355339/50000000)), (51,(35355339/50000000))], 0⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  decide +kernel

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(58,(-48296291/50000000)), (59,(-1617619/6250000)), (84,(48296291/50000000)), (85,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(58,(-4330127/5000000)), (59,(49999999/100000000)), (86,(4330127/5000000)), (87,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(48296291/50000000)), (75,(1617619/6250000)), (86,(-48296291/50000000)), (87,(-1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(66,(49999999/100000000)), (67,(-4330127/5000000)), (88,(-49999999/100000000)), (89,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 6)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 6) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(1617619/6250000)), (75,(48296291/50000000)), (88,(-1617619/6250000)), (89,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 8)) ((-1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 6) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(66,(-1617619/6250000)), (67,(-48296291/50000000)), (90,(1617619/6250000)), (91,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 6)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 7) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(70,(48296291/50000000)), (71,(-1617619/6250000)), (90,(-48296291/50000000)), (91,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 7)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 7) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(-49999999/100000000)), (75,(4330127/5000000)), (90,(49999999/100000000)), (91,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 8)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 7) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(-4330127/5000000)), (43,(-49999999/100000000)), (44,(4330127/5000000)), (45,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 0)) (point H (.witness (.outer 0))) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 0) 0 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(44,(49999999/100000000)), (45,(-4330127/5000000)), (46,(-49999999/100000000)), (47,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 0))) (point H (.site 1)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.outer 0) 1 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(44,(35355339/50000000)), (45,(-35355339/50000000)), (46,(-35355339/50000000)), (47,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 0))) (point H (.site 1)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.outer 0) 1 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(44,(4330127/5000000)), (45,(-49999999/100000000)), (46,(-4330127/5000000)), (47,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 0))) (point H (.site 1)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.outer 0) 1 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(46,(49999999/100000000)), (47,(-4330127/5000000)), (48,(-49999999/100000000)), (49,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(46,(35355339/50000000)), (47,(-35355339/50000000)), (48,(-35355339/50000000)), (49,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(46,(4330127/5000000)), (47,(-49999999/100000000)), (48,(-4330127/5000000)), (49,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(48,(49999999/100000000)), (49,(4330127/5000000)), (50,(-49999999/100000000)), (51,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 1))) (point H (.site 2)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.outer 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(35355339/50000000)), (51,(-35355339/50000000)), (52,(-35355339/50000000)), (53,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 2)) (point H (.witness (.outer 2))) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 2) 2 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(4330127/5000000)), (51,(-49999999/100000000)), (52,(-4330127/5000000)), (53,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 2)) (point H (.witness (.outer 2))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 2) 2 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(52,(35355339/50000000)), (53,(35355339/50000000)), (54,(-35355339/50000000)), (55,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 2))) (point H (.site 3)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.outer 2) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(54,(48296291/50000000)), (55,(1617619/6250000)), (56,(-48296291/50000000)), (57,(-1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 3))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 3)) (point H (.witness (.outer 3))) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 3) 3 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(56,(-1617619/6250000)), (57,(48296291/50000000)), (58,(1617619/6250000)), (59,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 3))).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 3))).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 3))) (point H (.site 4)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.outer 3) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(58,(49999999/100000000)), (59,(4330127/5000000)), (60,(-49999999/100000000)), (61,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 4)) (point H (.witness (.outer 4))) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 4) 4 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(58,(1617619/6250000)), (59,(48296291/50000000)), (60,(-1617619/6250000)), (61,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 4)) (point H (.witness (.outer 4))) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 4) 4 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(60,(-4330127/5000000)), (61,(49999999/100000000)), (62,(4330127/5000000)), (63,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 4))) (point H (.site 5)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.outer 4) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(62,(-49999999/100000000)), (63,(4330127/5000000)), (64,(49999999/100000000)), (65,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 5)) (point H (.witness (.outer 5))) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 5) 5 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(64,(-48296291/50000000)), (65,(-1617619/6250000)), (66,(48296291/50000000)), (67,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 5))) (point H (.site 6)) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) (rod H (.outer 5) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(66,(-48296291/50000000)), (67,(1617619/6250000)), (68,(48296291/50000000)), (69,(-1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 6)) (point H (.witness (.outer 6))) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 6) 6 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(68,(-1617619/6250000)), (69,(-48296291/50000000)), (70,(1617619/6250000)), (71,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 6))) (point H (.site 7)) ((-1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(-48296291/50000000))≤1) (rod H (.outer 6) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(70,(-35355339/50000000)), (71,(-35355339/50000000)), (72,(35355339/50000000)), (73,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 7)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 7)) (point H (.witness (.outer 7))) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 7) 7 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(-49999999/100000000)), (43,(4330127/5000000)), (72,(49999999/100000000)), (73,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 7))) (point H (.site 0)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.outer 7) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(-35355339/50000000)), (43,(35355339/50000000)), (72,(35355339/50000000)), (73,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 7))) (point H (.site 0)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.outer 7) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(24,-2), (43,(-99999999/100000000)), (47,(99999999/100000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 0 1+((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+(((99999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) 0 1
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(26,-2), (42,(35355339/50000000)), (43,(-35355339/50000000)), (50,(-35355339/50000000)), (51,(35355339/50000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) 0 2
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (_prior : Ready H Frame.Block005.before) :
    Replay.pays (coordinates H Frame.Block005.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats=∅ := H.marked
  have domain : P.Profile [0] none := by
    refine ⟨?_,mark⟩
    intro i hi
    change Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [Roles.ear, Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have tr01 := Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr02 := Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr07 := Faces.triangle P (a:=0) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr12 := Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr23 := Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr34 := Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr45 := Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr56 := Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr67 := Faces.triangle P (a:=6) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have rim := (Faces.row20 P key).1.rim
  simp only [Fin.sum_univ_seven] at rim
  rw [show Faces.hub20 (finRotate 7 0) = (2 : Fin 10) by decide, show Faces.hub20 (finRotate 7 1) = (3 : Fin 10) by decide, show Faces.hub20 (finRotate 7 2) = (4 : Fin 10) by decide, show Faces.hub20 (finRotate 7 3) = (5 : Fin 10) by decide, show Faces.hub20 (finRotate 7 4) = (6 : Fin 10) by decide, show Faces.hub20 (finRotate 7 5) = (7 : Fin 10) by decide, show Faces.hub20 (finRotate 7 6) = (0 : Fin 10) by decide, show Faces.hub20 0 = (0 : Fin 10) by decide, show Faces.hub20 1 = (2 : Fin 10) by decide, show Faces.hub20 2 = (3 : Fin 10) by decide, show Faces.hub20 3 = (4 : Fin 10) by decide, show Faces.hub20 4 = (5 : Fin 10) by decide, show Faces.hub20 5 = (6 : Fin 10) by decide, show Faces.hub20 6 = (7 : Fin 10) by decide] at rim
  rw [Faces.angle_swap P 7 0] at rim
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.arc 0+(((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7)))))))≤(((-120331/312500) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
      have original := P.all_arc_budget domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((13/40) : ℚ) : ℝ)*P.arc 0)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/2) : ℚ) : ℝ)*P.arc 0)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((13/40) : ℚ) : ℝ)*P.arc 1)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/2) : ℚ) : ℝ)*P.arc 1)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 4 5+((-1 : ℚ) : ℝ)*Faces.angle P 4 5)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr45.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 4 5-((1 : ℚ) : ℝ)*Faces.angle P 4 5≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 5 6+((-1 : ℚ) : ℝ)*Faces.angle P 5 6)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr56.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 5 6-((1 : ℚ) : ℝ)*Faces.angle P 5 6≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
  · exact row_8 H
  · exact row_9 H
  · exact row_10 H
  · exact row_11 H
  · exact row_12 H
  · exact row_13 H
  · exact row_14 H
  · exact row_15 H
  · exact row_16 H
  · exact row_17 H
  · exact row_18 H
  · exact row_19 H
  · exact row_20 H
  · exact row_21 H
  · exact row_22 H
  · exact row_23 H
  · exact row_24 H
  · exact row_25 H
  · exact row_26 H
  · exact row_27 H
  · exact row_28 H
  · exact row_29 H
  · exact row_30 H
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H
  · exact row_37 H
  · exact row_38 H
  · exact row_39 H
  · exact row_40 H
  · exact row_41 H
  · exact row_42 H
  · exact row_43 H
  · exact row_44 H
  · exact row_45 H
  · exact row_46 H
  · exact row_47 H

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block064
