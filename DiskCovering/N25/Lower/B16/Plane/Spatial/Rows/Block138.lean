module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block010

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block072
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block073

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block138

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩,
  ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩,
  ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩,
  ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩,
  ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩,
  ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩,
  ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩,
  ⟨#[(73,(4330127/5000000)), (74,(-49999999/100000000)), (83,(-4330127/5000000)), (84,(49999999/100000000))], 1⟩,
  ⟨#[(65,(-1617619/6250000)), (66,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩,
  ⟨#[(69,(48296291/50000000)), (70,(-1617619/6250000)), (89,(-48296291/50000000)), (90,(1617619/6250000))], 1⟩,
  ⟨#[(73,(-49999999/100000000)), (74,(4330127/5000000)), (89,(49999999/100000000)), (90,(-4330127/5000000))], 1⟩,
  ⟨#[(41,(-48296291/50000000)), (42,(-1617619/6250000)), (43,(48296291/50000000)), (44,(1617619/6250000))], 1⟩,
  ⟨#[(45,(49999999/100000000)), (46,(-4330127/5000000)), (47,(-49999999/100000000)), (48,(4330127/5000000))], 1⟩,
  ⟨#[(45,(35355339/50000000)), (46,(-35355339/50000000)), (47,(-35355339/50000000)), (48,(35355339/50000000))], 1⟩,
  ⟨#[(49,(4330127/5000000)), (50,(-49999999/100000000)), (51,(-4330127/5000000)), (52,(49999999/100000000))], 1⟩,
  ⟨#[(51,(35355339/50000000)), (52,(35355339/50000000)), (53,(-35355339/50000000)), (54,(-35355339/50000000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (61,(4330127/5000000)), (62,(-49999999/100000000))], 1⟩,
  ⟨#[(67,(-49999999/100000000)), (68,(-4330127/5000000)), (69,(49999999/100000000)), (70,(4330127/5000000))], 1⟩,
  ⟨#[(69,(-35355339/50000000)), (70,(-35355339/50000000)), (71,(35355339/50000000)), (72,(35355339/50000000))], 1⟩,
  ⟨#[(41,(-4330127/5000000)), (42,(49999999/100000000)), (71,(4330127/5000000)), (72,(-49999999/100000000))], 1⟩,
  ⟨#[(27,-2), (42,(99999999/100000000)), (70,(-99999999/100000000))], 0⟩,
  ⟨#[(35,-2), (57,(-1617619/6250000)), (58,(48296291/50000000)), (61,(1617619/6250000)), (62,(-48296291/50000000))], 0⟩,
  ⟨#[(37,-2), (61,(-48296291/50000000)), (62,(1617619/6250000)), (65,(48296291/50000000)), (66,(-1617619/6250000))], 0⟩,
  ⟨#[(39,-2), (65,(-4330127/5000000)), (66,(-49999999/100000000)), (69,(4330127/5000000)), (70,(49999999/100000000))], 0⟩,
  ⟨#[(43,(-4330127/5000000)), (44,(49999999/100000000)), (103,(4330127/5000000)), (104,(-49999999/100000000))], 1⟩,
  ⟨#[(0,(626527635561/88506250000)), (1,(626527635561/88506250000)), (2,(626527635561/88506250000)), (3,(626527635561/88506250000)), (4,(208842545187/35402500000)), (5,(208842545187/35402500000)), (6,(208842545187/44253125000)), (7,(208842545187/44253125000)), (8,(626527635561/177012500000)), (9,(626527635561/177012500000)), (10,(208842545187/88506250000)), (11,(208842545187/88506250000)), (12,(208842545187/177012500000)), (13,(208842545187/177012500000)), (41,(-1617619/6250000)), (42,(48296291/50000000)), (105,(331959/50000000))], (64547597632981651/17701250000000000)⟩,
  ⟨#[(16,(1448953/125000)), (108,-1)], (-111651/62500)⟩,
  ⟨#[(0,(5111295093/2975000000)), (1,(5111295093/2975000000)), (2,(5111295093/2975000000)), (3,(-15333885279/1487500000)), (4,(-5111295093/595000000)), (5,(-5111295093/595000000)), (6,(-5111295093/743750000)), (7,(-5111295093/743750000)), (8,(-15333885279/2975000000)), (9,(-15333885279/2975000000)), (10,(-5111295093/1487500000)), (11,(-5111295093/1487500000)), (12,(-5111295093/2975000000)), (13,(-5111295093/2975000000)), (47,(49999999/100000000)), (48,(-4330127/5000000)), (108,(867293/2000000))], (-292872073733807/74375000000000)⟩,
  ⟨#[(0,(5728909257/2975000000)), (1,(5728909257/2975000000)), (2,(5728909257/2975000000)), (3,(-17186727771/1487500000)), (4,(-5728909257/595000000)), (5,(-5728909257/595000000)), (6,(-5728909257/743750000)), (7,(-5728909257/743750000)), (8,(-17186727771/2975000000)), (9,(-17186727771/2975000000)), (10,(-5728909257/1487500000)), (11,(-5728909257/1487500000)), (12,(-5728909257/2975000000)), (13,(-5728909257/2975000000)), (47,(35355339/50000000)), (48,(-35355339/50000000)), (108,(18565289/100000000))], (-328260747716843/74375000000000)⟩,
  ⟨#[(4,(25578053/1000000)), (17,(328389/25000)), (109,-1)], (246127/500000)⟩,
  ⟨#[(3,(17985487/1000000)), (16,(756467/50000)), (109,-1)], (23321/200000)⟩,
  ⟨#[(3,(18441111/1000000)), (16,(17634909/1000000)), (109,-1)], (139209/500000)⟩,
  ⟨#[(17,(21207/4000)), (110,-1)], (-2082217/1000000)⟩,
  ⟨#[(17,(3550983/500000)), (110,-1)], (-31433/15625)⟩,
  ⟨#[(0,(29089160647/52412500000)), (1,(29089160647/52412500000)), (2,(29089160647/52412500000)), (3,(29089160647/52412500000)), (4,(29089160647/26206250000)), (5,(-29089160647/10482500000)), (6,(-29089160647/13103125000)), (7,(-29089160647/13103125000)), (8,(-87267481941/52412500000)), (9,(-87267481941/52412500000)), (10,(-29089160647/26206250000)), (11,(-29089160647/26206250000)), (12,(-29089160647/52412500000)), (13,(-29089160647/52412500000)), (51,(49999999/100000000)), (52,(-4330127/5000000)), (110,(93539219/100000000))], (-4201433062528151/5241250000000000)⟩,
  ⟨#[(0,(171795175561/167720000000)), (1,(171795175561/167720000000)), (2,(171795175561/167720000000)), (3,(171795175561/167720000000)), (4,(171795175561/83860000000)), (5,(-171795175561/33544000000)), (6,(-171795175561/41930000000)), (7,(-171795175561/41930000000)), (8,(-515385526683/167720000000)), (9,(-515385526683/167720000000)), (10,(-171795175561/83860000000)), (11,(-171795175561/83860000000)), (12,(-171795175561/167720000000)), (13,(-171795175561/167720000000)), (51,(35355339/50000000)), (52,(-35355339/50000000)), (110,(20299949/25000000))], (-24812887224761913/16772000000000000)⟩,
  ⟨#[(6,(8362173/200000)), (18,(10042263/500000)), (111,-1)], (37707/20000)⟩,
  ⟨#[(5,(62985577/1000000)), (17,(428973/25000)), (111,-1)], (3234813/1000000)⟩,
  ⟨#[(8,(8174997/200000)), (19,(16911481/1000000)), (113,-1)], (1677499/1000000)⟩,
  ⟨#[(8,(8362173/200000)), (19,(10042263/500000)), (113,-1)], (37707/20000)⟩,
  ⟨#[(7,(8174997/200000)), (18,(16911481/1000000)), (113,-1)], (1677499/1000000)⟩,
  ⟨#[(7,(8362173/200000)), (18,(10042263/500000)), (113,-1)], (37707/20000)⟩,
  ⟨#[(19,(8512043/1000000)), (114,-1)], (-486859/250000)⟩,
  ⟨#[(10,(32358307/500000)), (20,(22635581/1000000)), (115,-1)], (3571309/1000000)⟩,
  ⟨#[(10,(65864333/1000000)), (20,(26753721/1000000)), (115,-1)], (479789/125000)⟩,
  ⟨#[(9,(65864333/1000000)), (19,(26753721/1000000)), (115,-1)], (479789/125000)⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  decide +kernel

private theorem row_1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 3)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 3) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(73,(4330127/5000000)), (74,(-49999999/100000000)), (83,(-4330127/5000000)), (84,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(65,(-1617619/6250000)), (66,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 6)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 7) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(69,(48296291/50000000)), (70,(-1617619/6250000)), (89,(-48296291/50000000)), (90,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 7)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 7) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(73,(-49999999/100000000)), (74,(4330127/5000000)), (89,(49999999/100000000)), (90,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 8)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 7) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(41,(-48296291/50000000)), (42,(-1617619/6250000)), (43,(48296291/50000000)), (44,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 0)) (point H (.witness (.outer 0))) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 0) 0 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(45,(49999999/100000000)), (46,(-4330127/5000000)), (47,(-49999999/100000000)), (48,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(45,(35355339/50000000)), (46,(-35355339/50000000)), (47,(-35355339/50000000)), (48,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(49,(4330127/5000000)), (50,(-49999999/100000000)), (51,(-4330127/5000000)), (52,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 2)) (point H (.witness (.outer 2))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 2) 2 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(51,(35355339/50000000)), (52,(35355339/50000000)), (53,(-35355339/50000000)), (54,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 2))) (point H (.site 3)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.outer 2) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (61,(4330127/5000000)), (62,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 4))) (point H (.site 5)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.outer 4) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(67,(-49999999/100000000)), (68,(-4330127/5000000)), (69,(49999999/100000000)), (70,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.site 7)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 6))) (point H (.site 7)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.outer 6) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(69,(-35355339/50000000)), (70,(-35355339/50000000)), (71,(35355339/50000000)), (72,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 7)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 7)) (point H (.witness (.outer 7))) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 7) 7 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(41,(-4330127/5000000)), (42,(49999999/100000000)), (71,(4330127/5000000)), (72,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 7))) (point H (.site 0)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.outer 7) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(27,-2), (42,(99999999/100000000)), (70,(-99999999/100000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 0 7+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+(((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).2))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H (0,(99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(99999999/100000000))≤1) 0 7
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(35,-2), (57,(-1617619/6250000)), (58,(48296291/50000000)), (61,(1617619/6250000)), (62,(-48296291/50000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) 4 5
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(37,-2), (61,(-48296291/50000000)), (62,(1617619/6250000)), (65,(48296291/50000000)), (66,(-1617619/6250000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) 5 6
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(39,-2), (65,(-4330127/5000000)), (66,(-49999999/100000000)), (69,(4330127/5000000)), (70,(49999999/100000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 7)).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) 6 7
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(43,(-4330127/5000000)), (44,(49999999/100000000)), (103,(4330127/5000000)), (104,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 9)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 9)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 9)) (point H (.witness (.outer 0))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 0) 9 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(626527635561/88506250000)), (1,(626527635561/88506250000)), (2,(626527635561/88506250000)), (3,(626527635561/88506250000)), (4,(208842545187/35402500000)), (5,(208842545187/35402500000)), (6,(208842545187/44253125000)), (7,(208842545187/44253125000)), (8,(626527635561/177012500000)), (9,(626527635561/177012500000)), (10,(208842545187/88506250000)), (11,(208842545187/88506250000)), (12,(208842545187/177012500000)), (13,(208842545187/177012500000)), (41,(-1617619/6250000)), (42,(48296291/50000000)), (105,(331959/50000000))], (64547597632981651/17701250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((626527635561/88506250000) : ℚ) : ℝ)*P.X 0+((((626527635561/88506250000) : ℚ) : ℝ)*P.Y 0+((((626527635561/88506250000) : ℚ) : ℝ)*P.X 1+((((626527635561/88506250000) : ℚ) : ℝ)*P.Y 1+((((208842545187/35402500000) : ℚ) : ℝ)*P.X 2+((((208842545187/35402500000) : ℚ) : ℝ)*P.Y 2+((((208842545187/44253125000) : ℚ) : ℝ)*P.X 3+((((208842545187/44253125000) : ℚ) : ℝ)*P.Y 3+((((626527635561/177012500000) : ℚ) : ℝ)*P.X 4+((((626527635561/177012500000) : ℚ) : ℝ)*P.Y 4+((((208842545187/88506250000) : ℚ) : ℝ)*P.X 5+((((208842545187/88506250000) : ℚ) : ℝ)*P.Y 5+((((208842545187/177012500000) : ℚ) : ℝ)*P.X 6+((((208842545187/177012500000) : ℚ) : ℝ)*P.Y 6+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+(((331959/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))))))))))))))))))≤(((64547597632981651/17701250000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase0 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 0))∈Set.Icc (3/20000) (4061/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨16,by decide⟩
  change (Ray.rad (P:=P) (.inner 0))∈Set.Icc (((16623/12500) : ℚ) : ℝ) (((7051/4000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (16623/12500)≤(Ray.rad (P:=P) (.inner 0)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 0) (Scalars.Block072.entry 8) (Scalars.Block072.checked 8) zlow (by rw [show (Scalars.Block072.entry 8).lo = ((3/20000) : ℚ) by rfl, show (Scalars.Block072.entry 8).hi = ((4061/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block072.entry 8).x = ((1617619/6250000) : ℚ) by rfl, show (Scalars.Block072.entry 8).y = ((-48296291/50000000) : ℚ) by rfl, show (Scalars.Block072.entry 8).lo = ((3/20000) : ℚ) by rfl, show (Scalars.Block072.entry 8).hi = ((4061/100000) : ℚ) by rfl, show (Scalars.Block072.entry 8).first = ((3223857/12500000) : ℚ) by rfl, show (Scalars.Block072.entry 8).last = ((331959/50000000) : ℚ) by rfl, show min ((3223857/12500000) : ℚ) ((331959/50000000) : ℚ) = ((331959/50000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block010.t0 H]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(16,(1448953/125000)), (108,-1)], (-111651/62500)⟩ := by
  rw [Advance.paid_iff]
  change ((((1448953/125000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 3)))≤(((-111651/62500) : ℚ) : ℝ)
  push_cast
  have h := Entrance.witness_support P 1 48
  change (((49151/62500) : ℚ) : ℝ)+(((1448953/125000) : ℚ) : ℝ)*P.arc 1+1≤(Ray.rad (P:=P) (.inner 3)) at h
  push_cast at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(5111295093/2975000000)), (1,(5111295093/2975000000)), (2,(5111295093/2975000000)), (3,(-15333885279/1487500000)), (4,(-5111295093/595000000)), (5,(-5111295093/595000000)), (6,(-5111295093/743750000)), (7,(-5111295093/743750000)), (8,(-15333885279/2975000000)), (9,(-15333885279/2975000000)), (10,(-5111295093/1487500000)), (11,(-5111295093/1487500000)), (12,(-5111295093/2975000000)), (13,(-5111295093/2975000000)), (47,(49999999/100000000)), (48,(-4330127/5000000)), (108,(867293/2000000))], (-292872073733807/74375000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((5111295093/2975000000) : ℚ) : ℝ)*P.X 0+((((5111295093/2975000000) : ℚ) : ℝ)*P.Y 0+((((5111295093/2975000000) : ℚ) : ℝ)*P.X 1+((((-15333885279/1487500000) : ℚ) : ℝ)*P.Y 1+((((-5111295093/595000000) : ℚ) : ℝ)*P.X 2+((((-5111295093/595000000) : ℚ) : ℝ)*P.Y 2+((((-5111295093/743750000) : ℚ) : ℝ)*P.X 3+((((-5111295093/743750000) : ℚ) : ℝ)*P.Y 3+((((-15333885279/2975000000) : ℚ) : ℝ)*P.X 4+((((-15333885279/2975000000) : ℚ) : ℝ)*P.Y 4+((((-5111295093/1487500000) : ℚ) : ℝ)*P.X 5+((((-5111295093/1487500000) : ℚ) : ℝ)*P.Y 5+((((-5111295093/2975000000) : ℚ) : ℝ)*P.X 6+((((-5111295093/2975000000) : ℚ) : ℝ)*P.Y 6+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2+(((867293/2000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 3))))))))))))))))))≤(((-292872073733807/74375000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase3 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 3))∈Set.Icc (967/6250) (9181/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨19,by decide⟩
  change (Ray.rad (P:=P) (.inner 3))∈Set.Icc (((11169/5000) : ℚ) : ℝ) (((268399/100000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (11169/5000)≤(Ray.rad (P:=P) (.inner 3)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 3) (Scalars.Block072.entry 9) (Scalars.Block072.checked 9) zlow (by rw [show (Scalars.Block072.entry 9).lo = ((967/6250) : ℚ) by rfl, show (Scalars.Block072.entry 9).hi = ((9181/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 3) : Ray).knot = (.witness (.outer 1)) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block072.entry 9).x = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block072.entry 9).y = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block072.entry 9).lo = ((967/6250) : ℚ) by rfl, show (Scalars.Block072.entry 9).hi = ((9181/50000) : ℚ) by rfl, show (Scalars.Block072.entry 9).first = ((867293/2000000) : ℚ) by rfl, show (Scalars.Block072.entry 9).last = ((14731037/25000000) : ℚ) by rfl, show min ((867293/2000000) : ℚ) ((14731037/25000000) : ℚ) = ((867293/2000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block010.t3 H]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(5728909257/2975000000)), (1,(5728909257/2975000000)), (2,(5728909257/2975000000)), (3,(-17186727771/1487500000)), (4,(-5728909257/595000000)), (5,(-5728909257/595000000)), (6,(-5728909257/743750000)), (7,(-5728909257/743750000)), (8,(-17186727771/2975000000)), (9,(-17186727771/2975000000)), (10,(-5728909257/1487500000)), (11,(-5728909257/1487500000)), (12,(-5728909257/2975000000)), (13,(-5728909257/2975000000)), (47,(35355339/50000000)), (48,(-35355339/50000000)), (108,(18565289/100000000))], (-328260747716843/74375000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((5728909257/2975000000) : ℚ) : ℝ)*P.X 0+((((5728909257/2975000000) : ℚ) : ℝ)*P.Y 0+((((5728909257/2975000000) : ℚ) : ℝ)*P.X 1+((((-17186727771/1487500000) : ℚ) : ℝ)*P.Y 1+((((-5728909257/595000000) : ℚ) : ℝ)*P.X 2+((((-5728909257/595000000) : ℚ) : ℝ)*P.Y 2+((((-5728909257/743750000) : ℚ) : ℝ)*P.X 3+((((-5728909257/743750000) : ℚ) : ℝ)*P.Y 3+((((-17186727771/2975000000) : ℚ) : ℝ)*P.X 4+((((-17186727771/2975000000) : ℚ) : ℝ)*P.Y 4+((((-5728909257/1487500000) : ℚ) : ℝ)*P.X 5+((((-5728909257/1487500000) : ℚ) : ℝ)*P.Y 5+((((-5728909257/2975000000) : ℚ) : ℝ)*P.X 6+((((-5728909257/2975000000) : ℚ) : ℝ)*P.Y 6+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2+(((18565289/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 3))))))))))))))))))≤(((-328260747716843/74375000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase3 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 3))∈Set.Icc (967/6250) (9181/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨19,by decide⟩
  change (Ray.rad (P:=P) (.inner 3))∈Set.Icc (((11169/5000) : ℚ) : ℝ) (((268399/100000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (11169/5000)≤(Ray.rad (P:=P) (.inner 3)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 3) (Scalars.Block072.entry 10) (Scalars.Block072.checked 10) zlow (by rw [show (Scalars.Block072.entry 10).lo = ((967/6250) : ℚ) by rfl, show (Scalars.Block072.entry 10).hi = ((9181/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 3) : Ray).knot = (.witness (.outer 1)) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block072.entry 10).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block072.entry 10).y = ((35355339/50000000) : ℚ) by rfl, show (Scalars.Block072.entry 10).lo = ((967/6250) : ℚ) by rfl, show (Scalars.Block072.entry 10).hi = ((9181/50000) : ℚ) by rfl, show (Scalars.Block072.entry 10).first = ((18565289/100000000) : ℚ) by rfl, show (Scalars.Block072.entry 10).last = ((36004891/100000000) : ℚ) by rfl, show min ((18565289/100000000) : ℚ) ((36004891/100000000) : ℚ) = ((18565289/100000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block010.t3 H]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(4,(25578053/1000000)), (17,(328389/25000)), (109,-1)], (246127/500000)⟩ := by
  rw [Advance.paid_iff]
  change ((((25578053/1000000) : ℚ) : ℝ)*P.X 2+((((328389/25000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((246127/500000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 false 28
  change (((-246127/500000) : ℚ) : ℝ)+(((328389/25000) : ℚ) : ℝ)*P.arc 2+(((25578053/1000000) : ℚ) : ℝ)*P.X 2≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(3,(17985487/1000000)), (16,(756467/50000)), (109,-1)], (23321/200000)⟩ := by
  rw [Advance.paid_iff]
  change ((((17985487/1000000) : ℚ) : ℝ)*P.Y 1+((((756467/50000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((23321/200000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 true 43
  change (((-23321/200000) : ℚ) : ℝ)+(((756467/50000) : ℚ) : ℝ)*P.arc 1+(((17985487/1000000) : ℚ) : ℝ)*P.Y 1≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(3,(18441111/1000000)), (16,(17634909/1000000)), (109,-1)], (139209/500000)⟩ := by
  rw [Advance.paid_iff]
  change ((((18441111/1000000) : ℚ) : ℝ)*P.Y 1+((((17634909/1000000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((139209/500000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 true 51
  change (((-139209/500000) : ℚ) : ℝ)+(((17634909/1000000) : ℚ) : ℝ)*P.arc 1+(((18441111/1000000) : ℚ) : ℝ)*P.Y 1≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(17,(21207/4000)), (110,-1)], (-2082217/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((21207/4000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 5)))≤(((-2082217/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.witness_support P 2 16
  change (((1082217/1000000) : ℚ) : ℝ)+(((21207/4000) : ℚ) : ℝ)*P.arc 2+1≤(Ray.rad (P:=P) (.inner 5)) at h
  push_cast at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(17,(3550983/500000)), (110,-1)], (-31433/15625)⟩ := by
  rw [Advance.paid_iff]
  change ((((3550983/500000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 5)))≤(((-31433/15625) : ℚ) : ℝ)
  push_cast
  have h := Entrance.witness_support P 2 24
  change (((15808/15625) : ℚ) : ℝ)+(((3550983/500000) : ℚ) : ℝ)*P.arc 2+1≤(Ray.rad (P:=P) (.inner 5)) at h
  push_cast at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(29089160647/52412500000)), (1,(29089160647/52412500000)), (2,(29089160647/52412500000)), (3,(29089160647/52412500000)), (4,(29089160647/26206250000)), (5,(-29089160647/10482500000)), (6,(-29089160647/13103125000)), (7,(-29089160647/13103125000)), (8,(-87267481941/52412500000)), (9,(-87267481941/52412500000)), (10,(-29089160647/26206250000)), (11,(-29089160647/26206250000)), (12,(-29089160647/52412500000)), (13,(-29089160647/52412500000)), (51,(49999999/100000000)), (52,(-4330127/5000000)), (110,(93539219/100000000))], (-4201433062528151/5241250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((29089160647/52412500000) : ℚ) : ℝ)*P.X 0+((((29089160647/52412500000) : ℚ) : ℝ)*P.Y 0+((((29089160647/52412500000) : ℚ) : ℝ)*P.X 1+((((29089160647/52412500000) : ℚ) : ℝ)*P.Y 1+((((29089160647/26206250000) : ℚ) : ℝ)*P.X 2+((((-29089160647/10482500000) : ℚ) : ℝ)*P.Y 2+((((-29089160647/13103125000) : ℚ) : ℝ)*P.X 3+((((-29089160647/13103125000) : ℚ) : ℝ)*P.Y 3+((((-87267481941/52412500000) : ℚ) : ℝ)*P.X 4+((((-87267481941/52412500000) : ℚ) : ℝ)*P.Y 4+((((-29089160647/26206250000) : ℚ) : ℝ)*P.X 5+((((-29089160647/26206250000) : ℚ) : ℝ)*P.Y 5+((((-29089160647/52412500000) : ℚ) : ℝ)*P.X 6+((((-29089160647/52412500000) : ℚ) : ℝ)*P.Y 6+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+(((93539219/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 5))))))))))))))))))≤(((-4201433062528151/5241250000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase5 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 5))∈Set.Icc (27581/100000) (29977/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨21,by decide⟩
  change (Ray.rad (P:=P) (.inner 5))∈Set.Icc (((109631/50000) : ℚ) : ℝ) (((246653/100000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (109631/50000)≤(Ray.rad (P:=P) (.inner 5)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 5) (Scalars.Block072.entry 11) (Scalars.Block072.checked 11) zlow (by rw [show (Scalars.Block072.entry 11).lo = ((27581/100000) : ℚ) by rfl, show (Scalars.Block072.entry 11).hi = ((29977/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 5) : Ray).knot = (.witness (.outer 2)) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block072.entry 11).x = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block072.entry 11).y = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block072.entry 11).lo = ((27581/100000) : ℚ) by rfl, show (Scalars.Block072.entry 11).hi = ((29977/100000) : ℚ) by rfl, show (Scalars.Block072.entry 11).first = ((93539219/100000000) : ℚ) by rfl, show (Scalars.Block072.entry 11).last = ((97784611/100000000) : ℚ) by rfl, show min ((93539219/100000000) : ℚ) ((97784611/100000000) : ℚ) = ((93539219/100000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block010.t5 H]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(171795175561/167720000000)), (1,(171795175561/167720000000)), (2,(171795175561/167720000000)), (3,(171795175561/167720000000)), (4,(171795175561/83860000000)), (5,(-171795175561/33544000000)), (6,(-171795175561/41930000000)), (7,(-171795175561/41930000000)), (8,(-515385526683/167720000000)), (9,(-515385526683/167720000000)), (10,(-171795175561/83860000000)), (11,(-171795175561/83860000000)), (12,(-171795175561/167720000000)), (13,(-171795175561/167720000000)), (51,(35355339/50000000)), (52,(-35355339/50000000)), (110,(20299949/25000000))], (-24812887224761913/16772000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((171795175561/167720000000) : ℚ) : ℝ)*P.X 0+((((171795175561/167720000000) : ℚ) : ℝ)*P.Y 0+((((171795175561/167720000000) : ℚ) : ℝ)*P.X 1+((((171795175561/167720000000) : ℚ) : ℝ)*P.Y 1+((((171795175561/83860000000) : ℚ) : ℝ)*P.X 2+((((-171795175561/33544000000) : ℚ) : ℝ)*P.Y 2+((((-171795175561/41930000000) : ℚ) : ℝ)*P.X 3+((((-171795175561/41930000000) : ℚ) : ℝ)*P.Y 3+((((-515385526683/167720000000) : ℚ) : ℝ)*P.X 4+((((-515385526683/167720000000) : ℚ) : ℝ)*P.Y 4+((((-171795175561/83860000000) : ℚ) : ℝ)*P.X 5+((((-171795175561/83860000000) : ℚ) : ℝ)*P.Y 5+((((-171795175561/167720000000) : ℚ) : ℝ)*P.X 6+((((-171795175561/167720000000) : ℚ) : ℝ)*P.Y 6+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+(((20299949/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 5))))))))))))))))))≤(((-24812887224761913/16772000000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase5 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 5))∈Set.Icc (27581/100000) (29977/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨21,by decide⟩
  change (Ray.rad (P:=P) (.inner 5))∈Set.Icc (((109631/50000) : ℚ) : ℝ) (((246653/100000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (109631/50000)≤(Ray.rad (P:=P) (.inner 5)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 5) (Scalars.Block073.entry 0) (Scalars.Block073.checked 0) zlow (by rw [show (Scalars.Block073.entry 0).lo = ((27581/100000) : ℚ) by rfl, show (Scalars.Block073.entry 0).hi = ((29977/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 5) : Ray).knot = (.witness (.outer 2)) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block073.entry 0).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block073.entry 0).y = ((35355339/50000000) : ℚ) by rfl, show (Scalars.Block073.entry 0).lo = ((27581/100000) : ℚ) by rfl, show (Scalars.Block073.entry 0).hi = ((29977/100000) : ℚ) by rfl, show (Scalars.Block073.entry 0).first = ((20299949/25000000) : ℚ) by rfl, show (Scalars.Block073.entry 0).last = ((89034951/100000000) : ℚ) by rfl, show min ((20299949/25000000) : ℚ) ((89034951/100000000) : ℚ) = ((20299949/25000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block010.t5 H]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(6,(8362173/200000)), (18,(10042263/500000)), (111,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.X 3≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(5,(62985577/1000000)), (17,(428973/25000)), (111,-1)], (3234813/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((62985577/1000000) : ℚ) : ℝ)*P.Y 2+((((428973/25000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((3234813/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 true 22
  change (((-3234813/1000000) : ℚ) : ℝ)+(((428973/25000) : ℚ) : ℝ)*P.arc 2+(((62985577/1000000) : ℚ) : ℝ)*P.Y 2≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(8,(8174997/200000)), (19,(16911481/1000000)), (113,-1)], (1677499/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8174997/200000) : ℚ) : ℝ)*P.X 4+((((16911481/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((1677499/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 false 29
  change (((-1677499/1000000) : ℚ) : ℝ)+(((16911481/1000000) : ℚ) : ℝ)*P.arc 4+(((8174997/200000) : ℚ) : ℝ)*P.X 4≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(8,(8362173/200000)), (19,(10042263/500000)), (113,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 4+((((10042263/500000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 4+(((8362173/200000) : ℚ) : ℝ)*P.X 4≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(7,(8174997/200000)), (18,(16911481/1000000)), (113,-1)], (1677499/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8174997/200000) : ℚ) : ℝ)*P.Y 3+((((16911481/1000000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((1677499/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 true 29
  change (((-1677499/1000000) : ℚ) : ℝ)+(((16911481/1000000) : ℚ) : ℝ)*P.arc 3+(((8174997/200000) : ℚ) : ℝ)*P.Y 3≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(7,(8362173/200000)), (18,(10042263/500000)), (113,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.Y 3≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(19,(8512043/1000000)), (114,-1)], (-486859/250000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8512043/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 9)))≤(((-486859/250000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.witness_support P 4 32
  change (((236859/250000) : ℚ) : ℝ)+(((8512043/1000000) : ℚ) : ℝ)*P.arc 4+1≤(Ray.rad (P:=P) (.inner 9)) at h
  push_cast at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(10,(32358307/500000)), (20,(22635581/1000000)), (115,-1)], (3571309/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.X 5+((((22635581/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 false 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 5+(((32358307/500000) : ℚ) : ℝ)*P.X 5≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(10,(65864333/1000000)), (20,(26753721/1000000)), (115,-1)], (479789/125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.X 5+((((26753721/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 false 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 5+(((65864333/1000000) : ℚ) : ℝ)*P.X 5≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(9,(65864333/1000000)), (19,(26753721/1000000)), (115,-1)], (479789/125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.Y 4+((((26753721/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 true 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 4+(((65864333/1000000) : ℚ) : ℝ)*P.Y 4≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Replay.pays (coordinates H Frame.Block010.cols) data := by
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
    change (((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7))))))≤(((-770479/2500000) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
      have original := P.double_arc_budget 0 domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · exact row_1 H
  · exact row_2 H
  · exact row_3 H
  · exact row_4 H
  · exact row_5 H
  · exact row_6 H
  · exact row_7 H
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
  · exact row_27 H prior
  · exact row_28 H
  · exact row_29 H prior
  · exact row_30 H prior
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H prior
  · exact row_37 H prior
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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block138
