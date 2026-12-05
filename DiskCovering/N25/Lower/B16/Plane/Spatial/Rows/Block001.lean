module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block001

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(6,1), (7,1), (18,(1/4)), (35,(-3/50))], (105431/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/2)), (35,(-3/50))], (56863/500000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (35,(-3/50))], (63141/500000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (35,(-1/10))], (3017/31250)⟩,
  ⟨#[(6,1), (7,1), (18,1), (35,(-1/10))], (111709/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/4)), (37,(-3/50))], (105431/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/2)), (37,(-3/50))], (56863/500000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (37,(-3/50))], (63141/500000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (37,(-1/10))], (3017/31250)⟩,
  ⟨#[(8,1), (9,1), (19,1), (37,(-1/10))], (111709/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(3/4)), (39,(-7/50))], (72139/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (41,(-7/50))], (72139/1000000)⟩,
  ⟨#[(14,1), (15,1), (22,(1/2)), (29,(-9/50))], (10029/250000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (16,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (16,(5/4)), (22,(5/4)), (25,(-9313911/62500000))], (35093053/125000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(4/5)), (15,(4/5)), (17,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,(9/5)), (16,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(4/5)), (11,(4/5)), (12,1), (13,1), (14,1), (15,1), (20,(17/20)), (22,(17/20)), (27,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(12,(9/5)), (13,1), (14,1), (15,(9/5)), (21,(17/20)), (22,(17/20)), (27,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(4/5)), (12,(9/5)), (13,1), (14,1), (15,1), (21,(17/20)), (22,(17/20)), (27,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(4/5)), (12,(9/5)), (13,1), (14,1), (15,1), (21,(5/4)), (22,(5/4)), (27,(-9313911/62500000))], (35093053/125000000)⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(43,(35355339/50000000)), (44,(-35355339/50000000)), (79,(-35355339/50000000)), (80,(35355339/50000000))], 1⟩,
  ⟨#[(43,(4330127/5000000)), (44,(-49999999/100000000)), (79,(-4330127/5000000)), (80,(49999999/100000000))], 1⟩,
  ⟨#[(51,(-1617619/6250000)), (52,(48296291/50000000)), (79,(1617619/6250000)), (80,(-48296291/50000000))], 1⟩,
  ⟨#[(51,(-49999999/100000000)), (52,(4330127/5000000)), (79,(49999999/100000000)), (80,(-4330127/5000000))], 1⟩,
  ⟨#[(75,(-35355339/50000000)), (76,(-35355339/50000000)), (79,(35355339/50000000)), (80,(35355339/50000000))], 1⟩,
  ⟨#[(43,(4330127/5000000)), (44,(49999999/100000000)), (83,(-4330127/5000000)), (84,(-49999999/100000000))], 1⟩,
  ⟨#[(43,(35355339/50000000)), (44,(35355339/50000000)), (83,(-35355339/50000000)), (84,(-35355339/50000000))], 1⟩,
  ⟨#[(67,(-49999999/100000000)), (68,(-4330127/5000000)), (83,(49999999/100000000)), (84,(4330127/5000000))], 1⟩,
  ⟨#[(67,(-1617619/6250000)), (68,(-48296291/50000000)), (83,(1617619/6250000)), (84,(48296291/50000000))], 1⟩,
  ⟨#[(75,(-35355339/50000000)), (76,(35355339/50000000)), (83,(35355339/50000000)), (84,(-35355339/50000000))], 1⟩,
  ⟨#[(51,(4330127/5000000)), (52,(49999999/100000000)), (85,(-4330127/5000000)), (86,(-49999999/100000000))], 1⟩,
  ⟨#[(51,(35355339/50000000)), (52,(35355339/50000000)), (85,(-35355339/50000000)), (86,(-35355339/50000000))], 1⟩,
  ⟨#[(55,(-4330127/5000000)), (56,(49999999/100000000)), (85,(4330127/5000000)), (86,(-49999999/100000000))], 1⟩,
  ⟨#[(75,(1617619/6250000)), (76,(-48296291/50000000)), (85,(-1617619/6250000)), (86,(48296291/50000000))], 1⟩,
  ⟨#[(75,(49999999/100000000)), (76,(-4330127/5000000)), (85,(-49999999/100000000)), (86,(4330127/5000000))], 1⟩,
  ⟨#[(55,(-1617619/6250000)), (56,(48296291/50000000)), (87,(1617619/6250000)), (88,(-48296291/50000000))], 1⟩,
  ⟨#[(59,(-48296291/50000000)), (60,(-1617619/6250000)), (87,(48296291/50000000)), (88,(1617619/6250000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(-49999999/100000000)), (87,(4330127/5000000)), (88,(49999999/100000000))], 1⟩,
  ⟨#[(59,(-35355339/50000000)), (60,(-35355339/50000000)), (87,(35355339/50000000)), (88,(35355339/50000000))], 1⟩,
  ⟨#[(75,(4330127/5000000)), (76,(-49999999/100000000)), (87,(-4330127/5000000)), (88,(49999999/100000000))], 1⟩,
  ⟨#[(75,(48296291/50000000)), (76,(-1617619/6250000)), (87,(-48296291/50000000)), (88,(1617619/6250000))], 1⟩,
  ⟨#[(59,(-35355339/50000000)), (60,(35355339/50000000)), (89,(35355339/50000000)), (90,(-35355339/50000000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (89,(4330127/5000000)), (90,(-49999999/100000000))], 1⟩,
  ⟨#[(59,(-48296291/50000000)), (60,(1617619/6250000)), (89,(48296291/50000000)), (90,(-1617619/6250000))], 1⟩,
  ⟨#[(63,(-1617619/6250000)), (64,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩,
  ⟨#[(75,(48296291/50000000)), (76,(1617619/6250000)), (89,(-48296291/50000000)), (90,(-1617619/6250000))], 1⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  decide +kernel

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(43,(35355339/50000000)), (44,(-35355339/50000000)), (79,(-35355339/50000000)), (80,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(43,(4330127/5000000)), (44,(-49999999/100000000)), (79,(-4330127/5000000)), (80,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(51,(-1617619/6250000)), (52,(48296291/50000000)), (79,(1617619/6250000)), (80,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(51,(-49999999/100000000)), (52,(4330127/5000000)), (79,(49999999/100000000)), (80,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(-35355339/50000000)), (76,(-35355339/50000000)), (79,(35355339/50000000)), (80,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(43,(4330127/5000000)), (44,(49999999/100000000)), (83,(-4330127/5000000)), (84,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 0)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 3) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(43,(35355339/50000000)), (44,(35355339/50000000)), (83,(-35355339/50000000)), (84,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 0)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(67,(-49999999/100000000)), (68,(-4330127/5000000)), (83,(49999999/100000000)), (84,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 6)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 3) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(67,(-1617619/6250000)), (68,(-48296291/50000000)), (83,(1617619/6250000)), (84,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 6)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 3) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(-35355339/50000000)), (76,(35355339/50000000)), (83,(35355339/50000000)), (84,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(51,(4330127/5000000)), (52,(49999999/100000000)), (85,(-4330127/5000000)), (86,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 2)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 4) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(51,(35355339/50000000)), (52,(35355339/50000000)), (85,(-35355339/50000000)), (86,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 2)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 4) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(55,(-4330127/5000000)), (56,(49999999/100000000)), (85,(4330127/5000000)), (86,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(1617619/6250000)), (76,(-48296291/50000000)), (85,(-1617619/6250000)), (86,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(49999999/100000000)), (76,(-4330127/5000000)), (85,(-49999999/100000000)), (86,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(55,(-1617619/6250000)), (56,(48296291/50000000)), (87,(1617619/6250000)), (88,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 5) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-48296291/50000000)), (60,(-1617619/6250000)), (87,(48296291/50000000)), (88,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-4330127/5000000)), (60,(-49999999/100000000)), (87,(4330127/5000000)), (88,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-35355339/50000000)), (60,(-35355339/50000000)), (87,(35355339/50000000)), (88,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(4330127/5000000)), (76,(-49999999/100000000)), (87,(-4330127/5000000)), (88,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(48296291/50000000)), (76,(-1617619/6250000)), (87,(-48296291/50000000)), (88,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-35355339/50000000)), (60,(35355339/50000000)), (89,(35355339/50000000)), (90,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 4)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 6) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (89,(4330127/5000000)), (90,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 6) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-48296291/50000000)), (60,(1617619/6250000)), (89,(48296291/50000000)), (90,(-1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 4)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 6) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(63,(-1617619/6250000)), (64,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 5)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 6) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(48296291/50000000)), (76,(1617619/6250000)), (89,(-48296291/50000000)), (90,(-1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 8)) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 6) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (_prior : Ready H Frame.Block000.before) :
    Replay.pays (coordinates H Frame.Block000.cols) data := by
  classical
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0, 6] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [Roles.ear, Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*Faces.chord P 3 4≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/2) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*Faces.chord P 3 4≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 14 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*Faces.chord P 3 4≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 15 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*Faces.chord P 3 4≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 19 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*Faces.chord P 3 4≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*Faces.chord P 4 5≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/2) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*Faces.chord P 4 5≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 14 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*Faces.chord P 4 5≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 15 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*Faces.chord P 4 5≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 19 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*Faces.chord P 4 5≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-7/50) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*Faces.chord P 5 6≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-7/50) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*Faces.chord P 6 7≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-9/50) : ℚ) : ℝ)*Faces.chord P 0 7)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 12 7
    rw [Faces.rim_eq] at h
    change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((9/50) : ℚ) : ℝ)*Faces.chord P 7 0≤(((10029/250000) : ℚ) : ℝ) at h
    rw [Faces.chord_swap P 7 0] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.Y 7+((((5/4) : ℚ) : ℝ)*P.arc 1+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-9313911/62500000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((35093053/125000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.X 2+((((4/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((4/5) : ℚ) : ℝ)*P.X 0+((((4/5) : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 5+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 6))))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 true false
    rw [Faces.ear_eq] at h
    change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 5+(((8/5) : ℚ) : ℝ)*P.Y 5)+((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [Faces.chord_swap P 6 0] at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((((9/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 6+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 6))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false true
    rw [Faces.ear_eq] at h
    change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [Faces.chord_swap P 6 0] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((4/5) : ℚ) : ℝ)*P.X 0+((((9/5) : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 6+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 6)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
    rw [Faces.ear_eq] at h
    change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [Faces.chord_swap P 6 0] at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((4/5) : ℚ) : ℝ)*P.X 0+((((9/5) : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((5/4) : ℚ) : ℝ)*P.arc 6+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-9313911/62500000) : ℚ) : ℝ)*Faces.chord P 0 6)))))))≤(((35093053/125000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
    rw [Faces.ear_eq] at h
    change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((5/2) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*Faces.chord P 6 0≤(((35093053/125000000) : ℚ) : ℝ) at h
    rw [Faces.chord_swap P 6 0] at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block001
