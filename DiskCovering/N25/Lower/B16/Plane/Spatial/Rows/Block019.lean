module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block019

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(8,1), (9,1), (20,(3/4)), (36,(-7/50))], (72139/1000000)⟩,
  ⟨#[(8,1), (9,1), (20,1), (36,(-1/10))], (111709/1000000)⟩,
  ⟨#[(10,1), (11,1), (21,(1/4)), (38,(-3/50))], (105431/1000000)⟩,
  ⟨#[(10,1), (11,1), (21,(1/2)), (38,(-3/50))], (56863/500000)⟩,
  ⟨#[(10,1), (11,1), (21,(1/2)), (38,(-1/10))], (84169/1000000)⟩,
  ⟨#[(10,1), (11,1), (21,(3/4)), (38,(-3/50))], (63141/500000)⟩,
  ⟨#[(10,1), (11,1), (21,(3/4)), (38,(-1/10))], (3017/31250)⟩,
  ⟨#[(10,1), (11,1), (21,(3/4)), (38,(-7/50))], (72139/1000000)⟩,
  ⟨#[(10,1), (11,1), (21,1), (38,(-1/10))], (111709/1000000)⟩,
  ⟨#[(12,1), (13,1), (22,(1/4)), (40,(-3/50))], (105431/1000000)⟩,
  ⟨#[(12,1), (13,1), (22,(1/2)), (40,(-3/50))], (56863/500000)⟩,
  ⟨#[(12,1), (13,1), (22,(1/2)), (40,(-1/10))], (84169/1000000)⟩,
  ⟨#[(12,1), (13,1), (22,(3/4)), (40,(-3/50))], (63141/500000)⟩,
  ⟨#[(12,1), (13,1), (22,(3/4)), (40,(-1/10))], (3017/31250)⟩,
  ⟨#[(12,1), (13,1), (22,(3/4)), (40,(-7/50))], (72139/1000000)⟩,
  ⟨#[(12,1), (13,1), (22,1), (40,(-1/10))], (111709/1000000)⟩,
  ⟨#[(14,1), (15,1), (23,(1/2)), (28,(-7/50))], (1483/25000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (17,(1/2)), (23,(1/2)), (26,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(5/2)), (15,(3/2)), (17,(1/2)), (23,(1/2)), (26,(-18439881/100000000))], (25887019/100000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (17,(17/20)), (23,(17/20)), (26,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (17,(17/20)), (23,(17/20)), (26,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(5/2)), (15,(3/2)), (17,(17/20)), (23,(17/20)), (26,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(11/10)), (15,(11/10)), (18,(1/2)), (23,(1/2)), (26,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(3/2)), (15,(3/2)), (18,(1/2)), (23,(1/2)), (26,(-18439881/100000000))], (25887019/100000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(11/10)), (15,(11/10)), (18,(17/20)), (23,(17/20)), (26,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(3/2)), (15,(3/2)), (18,(17/20)), (23,(17/20)), (26,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,(9/5)), (16,(17/20)), (17,(17/20)), (26,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(3/2)), (1,1), (2,1), (3,(3/2)), (16,(5/4)), (17,(5/4)), (26,(-7857933/50000000))], (12350167/50000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,(9/5)), (16,(5/4)), (17,(5/4)), (26,(-9313911/62500000))], (35093053/125000000)⟩,
  ⟨#[(0,(5/4)), (1,1), (2,1), (3,(5/4)), (16,(33/20)), (17,(33/20)), (26,(-643907/4000000))], (1124321/4000000)⟩,
  ⟨#[(0,(3/2)), (1,1), (2,1), (3,(3/2)), (16,(33/20)), (17,(33/20)), (26,(-7401579/50000000))], (15424871/50000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,1), (4,(11/10)), (16,(1/2)), (18,(1/2)), (26,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,(5/2)), (1,1), (2,1), (3,1), (4,(3/2)), (16,(1/2)), (18,(1/2)), (26,(-18439881/100000000))], (25887019/100000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,1), (4,(4/5)), (16,(17/20)), (18,(17/20)), (26,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,1), (4,(11/10)), (16,(17/20)), (18,(17/20)), (26,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,(5/2)), (1,1), (2,1), (3,1), (4,(3/2)), (16,(17/20)), (18,(17/20)), (26,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(42,(1617619/6250000)), (43,(-48296291/50000000)), (76,(-1617619/6250000)), (77,(48296291/50000000))], 1⟩,
  ⟨#[(50,(-48296291/50000000)), (51,(1617619/6250000)), (76,(48296291/50000000)), (77,(-1617619/6250000))], 1⟩,
  ⟨#[(42,(35355339/50000000)), (43,(-35355339/50000000)), (78,(-35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩,
  ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩,
  ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩,
  ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩,
  ⟨#[(50,(-35355339/50000000)), (51,(35355339/50000000)), (78,(35355339/50000000)), (79,(-35355339/50000000))], 1⟩,
  ⟨#[(74,(-4330127/5000000)), (75,(-49999999/100000000)), (78,(4330127/5000000)), (79,(49999999/100000000))], 1⟩,
  ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(74,(-49999999/100000000)), (75,(-4330127/5000000)), (78,(49999999/100000000)), (79,(4330127/5000000))], 1⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 274))) (data) = true := by
  decide +kernel

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(42,(1617619/6250000)), (43,(-48296291/50000000)), (76,(-1617619/6250000)), (77,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 0)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 0) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(50,(-48296291/50000000)), (51,(1617619/6250000)), (76,(48296291/50000000)), (77,(-1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 2)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 0) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(42,(35355339/50000000)), (43,(-35355339/50000000)), (78,(-35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(50,(-35355339/50000000)), (51,(35355339/50000000)), (78,(35355339/50000000)), (79,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(74,(-4330127/5000000)), (75,(-49999999/100000000)), (78,(4330127/5000000)), (79,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(74,(-49999999/100000000)), (75,(-4330127/5000000)), (78,(49999999/100000000)), (79,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (_prior : Ready H Frame.Block002.before) :
    Replay.pays (coordinates H Frame.Block002.cols) data := by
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
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-7/50) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*Faces.chord P 4 5≤(((72139/1000000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/4) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*Faces.chord P 5 6≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/2) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*Faces.chord P 5 6≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/2) : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 10 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*Faces.chord P 5 6≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 14 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*Faces.chord P 5 6≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 15 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*Faces.chord P 5 6≤(((3017/31250) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 19 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*Faces.chord P 5 6≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/4) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*Faces.chord P 6 7≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/2) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*Faces.chord P 6 7≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/2) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 10 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*Faces.chord P 6 7≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 14 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*Faces.chord P 6 7≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 15 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*Faces.chord P 6 7≤(((3017/31250) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 19 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*Faces.chord P 6 7≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-7/50) : ℚ) : ℝ)*Faces.chord P 0 7)))≤(((1483/25000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 11 7
    rw [Faces.rim_eq] at h
    change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*Faces.chord P 7 0≤(((1483/25000) : ℚ) : ℝ) at h
    rw [Faces.chord_swap P 7 0] at h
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((5/2) : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 1+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-18439881/100000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((25887019/100000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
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
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((17/20) : ℚ) : ℝ)*P.arc 0+((((17/20) : ℚ) : ℝ)*P.arc 1+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((3/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((3/2) : ℚ) : ℝ)*P.Y 1+((((5/4) : ℚ) : ℝ)*P.arc 0+((((5/4) : ℚ) : ℝ)*P.arc 1+(((-7857933/50000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))≤(((12350167/50000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((5/4) : ℚ) : ℝ)*P.arc 0+((((5/4) : ℚ) : ℝ)*P.arc 1+(((-9313911/62500000) : ℚ) : ℝ)*Faces.chord P 0 2))))))≤(((35093053/125000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((5/4) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((5/4) : ℚ) : ℝ)*P.Y 1+((((33/20) : ℚ) : ℝ)*P.arc 0+((((33/20) : ℚ) : ℝ)*P.arc 1+(((-643907/4000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))≤(((1124321/4000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.four 3) 7 (1124321/4000000) (442057/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((33/10) : ℚ) : ℝ)*P.arc 0+(((1/2) : ℚ) : ℝ)*P.X 0)+((((33/10) : ℚ) : ℝ)*P.arc 1+(((1/2) : ℚ) : ℝ)*P.Y 1))/2+((((1124321/4000000) : ℚ) : ℝ)-(((442057/1000000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((1124321/4000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((3/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((3/2) : ℚ) : ℝ)*P.Y 1+((((33/20) : ℚ) : ℝ)*P.arc 0+((((33/20) : ℚ) : ℝ)*P.arc 1+(((-7401579/50000000) : ℚ) : ℝ)*Faces.chord P 0 2))))))≤(((15424871/50000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.nine 0) 7 (15424871/50000000) (456529/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((33/10) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((33/10) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((15424871/50000000) : ℚ) : ℝ)-(((456529/1000000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((15424871/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((1/2) : ℚ) : ℝ)*P.arc 0+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-92004917/500000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((5/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((1/2) : ℚ) : ℝ)*P.arc 0+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-18439881/100000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((25887019/100000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 0+((((17/20) : ℚ) : ℝ)*P.arc 2+(((-832517/5000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 0+((((17/20) : ℚ) : ℝ)*P.arc 2+(((-8207651/50000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((5/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 0+((((17/20) : ℚ) : ℝ)*P.arc 2+(((-4081637/25000000) : ℚ) : ℝ)*Faces.chord P 0 2)))))))≤(((7615913/25000000) : ℚ) : ℝ)
    push_cast
    have h := Endpoint.coupled P (Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block019
