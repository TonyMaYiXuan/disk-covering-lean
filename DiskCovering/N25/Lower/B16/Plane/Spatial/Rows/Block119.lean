module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block119

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(1,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(1,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (16,(1/10))], (76823/1000000)⟩,
  ⟨#[(2,1), (16,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(5,1), (17,(21/100))], (80157/1000000)⟩,
  ⟨#[(9,1), (19,(21/100))], (80157/1000000)⟩,
  ⟨#[(10,1), (20,(13/40))], (171299/2000000)⟩,
  ⟨#[(14,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(1/5))], (218313/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(21/50))], (112247/500000)⟩,
  ⟨#[(23,(222861/500000)), (24,-1)], (6519/100000)⟩,
  ⟨#[(25,(145959/200000)), (26,-1)], (30039/100000)⟩,
  ⟨#[(25,(125257/125000)), (26,-1)], (553271/1000000)⟩,
  ⟨#[(31,(222861/500000)), (32,-1)], (6519/100000)⟩,
  ⟨#[(33,(222861/500000)), (34,-1)], (6519/100000)⟩,
  ⟨#[(33,(132629/250000)), (34,-1)], (64623/500000)⟩,
  ⟨#[(35,(222861/500000)), (36,-1)], (6519/100000)⟩,
  ⟨#[(35,(132629/250000)), (36,-1)], (64623/500000)⟩,
  ⟨#[(37,(222861/500000)), (38,-1)], (6519/100000)⟩,
  ⟨#[(37,(132629/250000)), (38,-1)], (64623/500000)⟩,
  ⟨#[(39,(222861/500000)), (40,-1)], (6519/100000)⟩,
  ⟨#[(39,(132629/250000)), (40,-1)], (64623/500000)⟩,
  ⟨#[(24,1), (26,1), (30,1)], 1⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1), (8,1), (9,1), (10,1), (11,1), (12,1), (13,1), (14,1), (15,1)], 1⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(41,(1617619/6250000)), (42,(-48296291/50000000)), (75,(-1617619/6250000)), (76,(48296291/50000000))], 1⟩,
  ⟨#[(41,(35355339/50000000)), (42,(-35355339/50000000)), (77,(-35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩,
  ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩,
  ⟨#[(49,(-49999999/100000000)), (50,(4330127/5000000)), (77,(49999999/100000000)), (78,(-4330127/5000000))], 1⟩,
  ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(73,(-49999999/100000000)), (74,(-4330127/5000000)), (77,(49999999/100000000)), (78,(4330127/5000000))], 1⟩,
  ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩,
  ⟨#[(49,(49999999/100000000)), (50,(4330127/5000000)), (81,(-49999999/100000000)), (82,(-4330127/5000000))], 1⟩,
  ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩,
  ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩,
  ⟨#[(73,(49999999/100000000)), (74,(-4330127/5000000)), (81,(-49999999/100000000)), (82,(4330127/5000000))], 1⟩,
  ⟨#[(54,(99999999/100000000)), (84,(-99999999/100000000))], 1⟩,
  ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩,
  ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩,
  ⟨#[(57,(-4330127/5000000)), (58,(-49999999/100000000)), (83,(4330127/5000000)), (84,(49999999/100000000))], 1⟩,
  ⟨#[(73,(4330127/5000000)), (74,(-49999999/100000000)), (83,(-4330127/5000000)), (84,(49999999/100000000))], 1⟩,
  ⟨#[(57,(-4330127/5000000)), (58,(49999999/100000000)), (85,(4330127/5000000)), (86,(-49999999/100000000))], 1⟩,
  ⟨#[(61,(-49999999/100000000)), (62,(-4330127/5000000)), (85,(49999999/100000000)), (86,(4330127/5000000))], 1⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  decide +kernel

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(41,(1617619/6250000)), (42,(-48296291/50000000)), (75,(-1617619/6250000)), (76,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 0)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 0) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(41,(35355339/50000000)), (42,(-35355339/50000000)), (77,(-35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(49,(-49999999/100000000)), (50,(4330127/5000000)), (77,(49999999/100000000)), (78,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(-49999999/100000000)), (74,(-4330127/5000000)), (77,(49999999/100000000)), (78,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(49,(49999999/100000000)), (50,(4330127/5000000)), (81,(-49999999/100000000)), (82,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 3)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 3) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(49999999/100000000)), (74,(-4330127/5000000)), (81,(-49999999/100000000)), (82,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(54,(99999999/100000000)), (84,(-99999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+(((-99999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(57,(-4330127/5000000)), (58,(-49999999/100000000)), (83,(4330127/5000000)), (84,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(4330127/5000000)), (74,(-49999999/100000000)), (83,(-4330127/5000000)), (84,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(57,(-4330127/5000000)), (58,(49999999/100000000)), (85,(4330127/5000000)), (86,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(61,(-49999999/100000000)), (62,(-4330127/5000000)), (85,(49999999/100000000)), (86,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 5)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 5) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (_prior : Ready H Frame.Block009.before) :
    Replay.pays (coordinates H Frame.Block009.cols) data := by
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
    change (((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7))))))≤(((-770479/2500000) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
      have original := P.double_arc_budget 0 domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/10) : ℚ) : ℝ)*P.arc 1)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((21/100) : ℚ) : ℝ)*P.arc 1)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 1 true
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
    change (((1 : ℚ) : ℝ)*P.Y 2+(((21/100) : ℚ) : ℝ)*P.arc 2)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 4+(((21/100) : ℚ) : ℝ)*P.arc 4)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 4 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((13/40) : ℚ) : ℝ)*P.arc 5)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((1/5) : ℚ) : ℝ)*P.arc 7))))≤(((218313/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
      exact P.dual_price 33 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((21/50) : ℚ) : ℝ)*P.arc 7))))≤(((112247/500000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
      exact P.dual_price 34 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 0 1+((-1 : ℚ) : ℝ)*Faces.angle P 0 1)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr01.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 0 1-((1 : ℚ) : ℝ)*Faces.angle P 0 1≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((145959/200000) : ℚ) : ℝ)*Faces.chord P 0 2+((-1 : ℚ) : ℝ)*Faces.angle P 0 2)≤(((30039/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 4 tr02.2
    change (((145959/200000) : ℚ) : ℝ)*Faces.chord P 0 2-((1 : ℚ) : ℝ)*Faces.angle P 0 2≤(((30039/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((125257/125000) : ℚ) : ℝ)*Faces.chord P 0 2+((-1 : ℚ) : ℝ)*Faces.angle P 0 2)≤(((553271/1000000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 5 tr02.2
    change (((125257/125000) : ℚ) : ℝ)*Faces.chord P 0 2-((1 : ℚ) : ℝ)*Faces.angle P 0 2≤(((553271/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 2 3+((-1 : ℚ) : ℝ)*Faces.angle P 2 3)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr23.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 2 3-((1 : ℚ) : ℝ)*Faces.angle P 2 3≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 3 4+((-1 : ℚ) : ℝ)*Faces.angle P 3 4)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr34.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 3 4-((1 : ℚ) : ℝ)*Faces.angle P 3 4≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 3 4+((-1 : ℚ) : ℝ)*Faces.angle P 3 4)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr34.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 3 4-((1 : ℚ) : ℝ)*Faces.angle P 3 4≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 4 5+((-1 : ℚ) : ℝ)*Faces.angle P 4 5)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr45.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 4 5-((1 : ℚ) : ℝ)*Faces.angle P 4 5≤(((6519/100000) : ℚ) : ℝ) at h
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
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 5 6+((-1 : ℚ) : ℝ)*Faces.angle P 5 6)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr56.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 5 6-((1 : ℚ) : ℝ)*Faces.angle P 5 6≤(((6519/100000) : ℚ) : ℝ) at h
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
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 6 7+((-1 : ℚ) : ℝ)*Faces.angle P 6 7)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr67.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 6 7-((1 : ℚ) : ℝ)*Faces.angle P 6 7≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 6 7+((-1 : ℚ) : ℝ)*Faces.angle P 6 7)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr67.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 6 7-((1 : ℚ) : ℝ)*Faces.angle P 6 7≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*Faces.angle P 0 1+(((1 : ℚ) : ℝ)*Faces.angle P 0 2+((1 : ℚ) : ℝ)*Faces.angle P 1 2))≤((1 : ℚ) : ℝ)
    push_cast
    have h := tr01.1.1
    change Faces.angle P 0 1+Faces.angle P 1 2+Faces.angle P 2 0≤1 at h
    rw [Faces.angle_swap P 2 0] at h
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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block119
