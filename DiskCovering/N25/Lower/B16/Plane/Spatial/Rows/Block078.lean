module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block078

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(12,1), (13,1), (21,(3/2)), (39,(-1/10))], (73129/500000)⟩,
  ⟨#[(14,1), (15,1), (22,(1/4)), (27,(-1/10))], (38031/500000)⟩,
  ⟨#[(14,1), (15,1), (22,(3/4)), (27,(-7/50))], (72139/1000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (16,(1/4)), (22,(1/4)), (25,(-257332039/1250000000))], (224082961/1250000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (16,(1/2)), (22,(1/2)), (25,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (16,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (16,(17/20)), (22,(17/20)), (25,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(5/2)), (15,(3/2)), (16,(17/20)), (22,(17/20)), (25,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(3/2)), (15,(1/2)), (16,(5/4)), (22,(5/4)), (25,(-7857933/50000000))], (12350167/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (16,(5/4)), (22,(5/4)), (25,(-9313911/62500000))], (35093053/125000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(11/10)), (15,(11/10)), (17,(1/2)), (22,(1/2)), (25,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(3/2)), (15,(3/2)), (17,(1/2)), (22,(1/2)), (25,(-18439881/100000000))], (25887019/100000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(4/5)), (15,(4/5)), (17,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(11/10)), (15,(11/10)), (17,(17/20)), (22,(17/20)), (25,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(3/2)), (15,(3/2)), (17,(17/20)), (22,(17/20)), (25,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,(21/10)), (16,(1/2)), (22,(1/2)), (25,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,(9/5)), (16,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(3/2)), (1,1), (2,1), (3,(3/2)), (16,(5/4)), (22,(5/4)), (25,(-7857933/50000000))], (12350167/50000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,1), (4,(11/10)), (17,(1/2)), (22,(1/2)), (25,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,1), (4,(4/5)), (17,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,1), (4,(11/10)), (17,(17/20)), (22,(17/20)), (25,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1), (8,1), (9,1), (10,1), (11,1), (12,1), (13,1), (14,1), (15,1)], 1⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(41,(1617619/6250000)), (42,(-48296291/50000000)), (75,(-1617619/6250000)), (76,(48296291/50000000))], 1⟩,
  ⟨#[(45,(4330127/5000000)), (46,(49999999/100000000)), (75,(-4330127/5000000)), (76,(-49999999/100000000))], 1⟩,
  ⟨#[(49,(-4330127/5000000)), (50,(49999999/100000000)), (75,(4330127/5000000)), (76,(-49999999/100000000))], 1⟩,
  ⟨#[(49,(-48296291/50000000)), (50,(1617619/6250000)), (75,(48296291/50000000)), (76,(-1617619/6250000))], 1⟩,
  ⟨#[(41,(35355339/50000000)), (42,(-35355339/50000000)), (77,(-35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩,
  ⟨#[(41,(48296291/50000000)), (42,(-1617619/6250000)), (77,(-48296291/50000000)), (78,(1617619/6250000))], 1⟩,
  ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩,
  ⟨#[(49,(-49999999/100000000)), (50,(4330127/5000000)), (77,(49999999/100000000)), (78,(-4330127/5000000))], 1⟩,
  ⟨#[(73,(-4330127/5000000)), (74,(-49999999/100000000)), (77,(4330127/5000000)), (78,(49999999/100000000))], 1⟩,
  ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(73,(-49999999/100000000)), (74,(-4330127/5000000)), (77,(49999999/100000000)), (78,(4330127/5000000))], 1⟩,
  ⟨#[(41,(35355339/50000000)), (42,(35355339/50000000)), (79,(-35355339/50000000)), (80,(-35355339/50000000))], 1⟩,
  ⟨#[(69,(49999999/100000000)), (70,(-4330127/5000000)), (79,(-49999999/100000000)), (80,(4330127/5000000))], 1⟩,
  ⟨#[(73,(-48296291/50000000)), (74,(1617619/6250000)), (79,(48296291/50000000)), (80,(-1617619/6250000))], 1⟩,
  ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩,
  ⟨#[(49,(49999999/100000000)), (50,(4330127/5000000)), (81,(-49999999/100000000)), (82,(-4330127/5000000))], 1⟩,
  ⟨#[(53,(-35355339/50000000)), (54,(35355339/50000000)), (81,(35355339/50000000)), (82,(-35355339/50000000))], 1⟩,
  ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩,
  ⟨#[(74,(-99999999/100000000)), (82,(99999999/100000000))], 1⟩,
  ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩,
  ⟨#[(54,(99999999/100000000)), (84,(-99999999/100000000))], 1⟩,
  ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩,
  ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩,
  ⟨#[(57,(-4330127/5000000)), (58,(-49999999/100000000)), (83,(4330127/5000000)), (84,(49999999/100000000))], 1⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  decide +kernel

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(1617619/6250000)), (42,(-48296291/50000000)), (75,(-1617619/6250000)), (76,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 0)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 0) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(45,(4330127/5000000)), (46,(49999999/100000000)), (75,(-4330127/5000000)), (76,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 1)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 0) 1 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(-4330127/5000000)), (50,(49999999/100000000)), (75,(4330127/5000000)), (76,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 2)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 0) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(-48296291/50000000)), (50,(1617619/6250000)), (75,(48296291/50000000)), (76,(-1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 2)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 0) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(35355339/50000000)), (42,(-35355339/50000000)), (77,(-35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(48296291/50000000)), (42,(-1617619/6250000)), (77,(-48296291/50000000)), (78,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(-49999999/100000000)), (50,(4330127/5000000)), (77,(49999999/100000000)), (78,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(-4330127/5000000)), (74,(-49999999/100000000)), (77,(4330127/5000000)), (78,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(-49999999/100000000)), (74,(-4330127/5000000)), (77,(49999999/100000000)), (78,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(35355339/50000000)), (42,(35355339/50000000)), (79,(-35355339/50000000)), (80,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 2))) (point H (.site 0)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 2) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(69,(49999999/100000000)), (70,(-4330127/5000000)), (79,(-49999999/100000000)), (80,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 7)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 2))) (point H (.site 7)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 2) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(-48296291/50000000)), (74,(1617619/6250000)), (79,(48296291/50000000)), (80,(-1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 2))) (point H (.site 8)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 2) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(49999999/100000000)), (50,(4330127/5000000)), (81,(-49999999/100000000)), (82,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(53,(-35355339/50000000)), (54,(35355339/50000000)), (81,(35355339/50000000)), (82,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 3)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 3)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 3) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(74,(-99999999/100000000)), (82,(99999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+(((99999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) (0,(99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(99999999/100000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(54,(99999999/100000000)), (84,(-99999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+(((-99999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(57,(-4330127/5000000)), (58,(-49999999/100000000)), (83,(4330127/5000000)), (84,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (_prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [Roles.ear, Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/2) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((73129/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 23 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/2) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*Faces.chord P 6 7≤(((73129/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((1/4) : ℚ) : ℝ)*P.arc 7+(((-1/10) : ℚ) : ℝ)*Faces.chord P 0 7)))≤(((38031/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 5 7
    rw [Faces.rim_eq] at h
    change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*Faces.chord P 7 0≤(((38031/500000) : ℚ) : ℝ) at h
    rw [Faces.chord_swap P 7 0] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((3/4) : ℚ) : ℝ)*P.arc 7+(((-7/50) : ℚ) : ℝ)*Faces.chord P 0 7)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 7
    rw [Faces.rim_eq] at h
    change P.X 7+P.Y 7+(((3/4) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*Faces.chord P 7 0≤(((72139/1000000) : ℚ) : ℝ) at h
    rw [Faces.chord_swap P 7 0] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.Y 7+((((1/4) : ℚ) : ℝ)*P.arc 1+((((1/4) : ℚ) : ℝ)*P.arc 7+(((-257332039/1250000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((224082961/1250000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.four 0) 2 (224082961/1250000000) (96283/250000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((1/2) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((1/2) : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((224082961/1250000000) : ℚ) : ℝ)-(((96283/250000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((224082961/1250000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 1+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-8207651/50000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((5/2) : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-4081637/25000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((7615913/25000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((3/2) : ℚ) : ℝ)*P.Y 1+((((1/2) : ℚ) : ℝ)*P.Y 7+((((5/4) : ℚ) : ℝ)*P.arc 1+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-7857933/50000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((12350167/50000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((11/10) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 2+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((3/2) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 2+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-18439881/100000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))))≤(((25887019/100000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((11/10) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-8207651/50000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((3/2) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-4081637/25000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))))≤(((7615913/25000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((1/2) : ℚ) : ℝ)*P.arc 1+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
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
    change ((((3/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((3/2) : ℚ) : ℝ)*P.Y 1+((((5/4) : ℚ) : ℝ)*P.arc 1+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-7857933/50000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))≤(((12350167/50000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((1/2) : ℚ) : ℝ)*P.arc 2+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-8207651/50000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((1 : ℚ) : ℝ)
    push_cast
    have h : 1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤1 := by
      linarith only [hw]
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block078
