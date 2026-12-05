module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block007

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block015

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(55,(-1617619/6250000)), (56,(48296291/50000000)), (87,(1617619/6250000)), (88,(-48296291/50000000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(-49999999/100000000)), (87,(4330127/5000000)), (88,(49999999/100000000))], 1⟩,
  ⟨#[(75,(4330127/5000000)), (76,(-49999999/100000000)), (87,(-4330127/5000000)), (88,(49999999/100000000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (89,(4330127/5000000)), (90,(-49999999/100000000))], 1⟩,
  ⟨#[(63,(-1617619/6250000)), (64,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩,
  ⟨#[(75,(4330127/5000000)), (76,(49999999/100000000)), (89,(-4330127/5000000)), (90,(-49999999/100000000))], 1⟩,
  ⟨#[(47,(49999999/100000000)), (48,(-4330127/5000000)), (49,(-49999999/100000000)), (50,(4330127/5000000))], 1⟩,
  ⟨#[(49,(4330127/5000000)), (50,(49999999/100000000)), (51,(-4330127/5000000)), (52,(-49999999/100000000))], 1⟩,
  ⟨#[(51,(4330127/5000000)), (52,(-49999999/100000000)), (53,(-4330127/5000000)), (54,(49999999/100000000))], 1⟩,
  ⟨#[(53,(35355339/50000000)), (54,(35355339/50000000)), (55,(-35355339/50000000)), (56,(-35355339/50000000))], 1⟩,
  ⟨#[(59,(1617619/6250000)), (60,(48296291/50000000)), (61,(-1617619/6250000)), (62,(-48296291/50000000))], 1⟩,
  ⟨#[(61,(-4330127/5000000)), (62,(49999999/100000000)), (63,(4330127/5000000)), (64,(-49999999/100000000))], 1⟩,
  ⟨#[(63,(-35355339/50000000)), (64,(35355339/50000000)), (65,(35355339/50000000)), (66,(-35355339/50000000))], 1⟩,
  ⟨#[(65,(-4330127/5000000)), (66,(-49999999/100000000)), (67,(4330127/5000000)), (68,(49999999/100000000))], 1⟩,
  ⟨#[(69,(-49999999/100000000)), (70,(-4330127/5000000)), (71,(49999999/100000000)), (72,(4330127/5000000))], 1⟩,
  ⟨#[(23,-2), (43,(-1617619/6250000)), (44,(-48296291/50000000)), (47,(1617619/6250000)), (48,(48296291/50000000))], 0⟩,
  ⟨#[(25,-2), (43,(49999999/100000000)), (44,(-4330127/5000000)), (51,(-49999999/100000000)), (52,(4330127/5000000))], 0⟩,
  ⟨#[(27,-2), (43,(49999999/100000000)), (44,(4330127/5000000)), (67,(-49999999/100000000)), (68,(-4330127/5000000))], 0⟩,
  ⟨#[(29,-2), (43,(-1617619/6250000)), (44,(48296291/50000000)), (71,(1617619/6250000)), (72,(-48296291/50000000))], 0⟩,
  ⟨#[(0,(18359/3125)), (22,(3017133/500000)), (107,-1)], (-14446/15625)⟩,
  ⟨#[(43,(-99999999/100000000)), (107,(19871089/20000000))], (1/3125000)⟩,
  ⟨#[(2,(16799381/250000)), (16,(6151583/200000)), (109,-1)], (1032333/250000)⟩,
  ⟨#[(1,(139174527/1000000)), (22,(7805521/250000)), (109,-1)], (576039/62500)⟩,
  ⟨#[(16,(494351/50000)), (110,-1)], (-939299/500000)⟩,
  ⟨#[(4,(24836177/1000000)), (17,(9903597/1000000)), (111,-1)], (316953/1000000)⟩,
  ⟨#[(4,(17185997/1000000)), (17,(10986473/1000000)), (111,-1)], (-8049/62500)⟩,
  ⟨#[(3,(17985487/1000000)), (16,(756467/50000)), (111,-1)], (23321/200000)⟩,
  ⟨#[(17,(3550983/500000)), (112,-1)], (-31433/15625)⟩,
  ⟨#[(0,(13757049628645569891/12531266735076964000)), (1,(13757049628645569891/12531266735076964000)), (2,(13757049628645569891/12531266735076964000)), (3,(13757049628645569891/12531266735076964000)), (4,(13757049628645569891/6265633367538482000)), (5,(-13757049628645569891/3132816683769241000)), (6,(-41271148885936709673/12531266735076964000)), (7,(-41271148885936709673/12531266735076964000)), (8,(-13757049628645569891/6265633367538482000)), (9,(-13757049628645569891/6265633367538482000)), (10,(-13757049628645569891/12531266735076964000)), (11,(-13757049628645569891/12531266735076964000)), (53,(35355339/50000000)), (54,(-35355339/50000000)), (112,(41707387/50000000))], (-55570206219924138894563/62656333675384820000000)⟩,
  ⟨#[(0,(9888276407295826923/6265633367538482000)), (1,(9888276407295826923/6265633367538482000)), (2,(9888276407295826923/6265633367538482000)), (3,(9888276407295826923/6265633367538482000)), (4,(9888276407295826923/3132816683769241000)), (5,(-9888276407295826923/1566408341884620500)), (6,(-29664829221887480769/6265633367538482000)), (7,(-29664829221887480769/6265633367538482000)), (8,(-9888276407295826923/3132816683769241000)), (9,(-9888276407295826923/3132816683769241000)), (10,(-9888276407295826923/6265633367538482000)), (11,(-9888276407295826923/6265633367538482000)), (53,(4330127/5000000)), (54,(-49999999/100000000)), (112,(4143597/6250000))], (-7988538738923475042239/6265633367538482000000)⟩,
  ⟨#[(6,(8362173/200000)), (18,(10042263/500000)), (113,-1)], (37707/20000)⟩,
  ⟨#[(6,(65864333/1000000)), (18,(26753721/1000000)), (113,-1)], (479789/125000)⟩,
  ⟨#[(5,(139174527/1000000)), (17,(7805521/250000)), (113,-1)], (576039/62500)⟩,
  ⟨#[(5,(32358307/500000)), (17,(22635581/1000000)), (113,-1)], (3571309/1000000)⟩,
  ⟨#[(5,(28731061/200000)), (17,(4123527/100000)), (113,-1)], (9929177/1000000)⟩,
  ⟨#[(8,(8362173/200000)), (19,(10042263/500000)), (115,-1)], (37707/20000)⟩,
  ⟨#[(8,(21311067/500000)), (19,(11555459/500000)), (115,-1)], (2090733/1000000)⟩,
  ⟨#[(7,(8362173/200000)), (18,(10042263/500000)), (115,-1)], (37707/20000)⟩,
  ⟨#[(59,(99999999/100000000)), (115,(49716043/50000000))], (1/3125000)⟩,
  ⟨#[(19,(8512043/1000000)), (116,-1)], (-486859/250000)⟩,
  ⟨#[(10,(32358307/500000)), (20,(22635581/1000000)), (117,-1)], (3571309/1000000)⟩,
  ⟨#[(10,(28731061/200000)), (20,(4123527/100000)), (117,-1)], (9929177/1000000)⟩,
  ⟨#[(9,(65864333/1000000)), (19,(26753721/1000000)), (117,-1)], (479789/125000)⟩,
  ⟨#[(20,(3550983/500000)), (118,-1)], (-31433/15625)⟩,
  ⟨#[(0,(-13757049628645569891/12531266735076964000)), (1,(-13757049628645569891/12531266735076964000)), (2,(-13757049628645569891/12531266735076964000)), (3,(-13757049628645569891/12531266735076964000)), (4,(-13757049628645569891/6265633367538482000)), (5,(-13757049628645569891/6265633367538482000)), (6,(-41271148885936709673/12531266735076964000)), (7,(-41271148885936709673/12531266735076964000)), (8,(-13757049628645569891/3132816683769241000)), (9,(-13757049628645569891/3132816683769241000)), (10,(-13757049628645569891/2506253347015392800)), (11,(13757049628645569891/12531266735076964000)), (65,(35355339/50000000)), (66,(35355339/50000000)), (118,(41707387/50000000))], (-124355454363151988349563/62656333675384820000000)⟩,
  ⟨#[(0,(-34000113179324787813/62656333675384820000)), (1,(-34000113179324787813/62656333675384820000)), (2,(-34000113179324787813/62656333675384820000)), (3,(-34000113179324787813/62656333675384820000)), (4,(-34000113179324787813/31328166837692410000)), (5,(-34000113179324787813/31328166837692410000)), (6,(-102000339537974363439/62656333675384820000)), (7,(-102000339537974363439/62656333675384820000)), (8,(-34000113179324787813/15664083418846205000)), (9,(-34000113179324787813/15664083418846205000)), (10,(-34000113179324787813/12531266735076964000)), (11,(34000113179324787813/62656333675384820000)), (65,(49999999/100000000)), (66,(4330127/5000000)), (118,(47423709/50000000))], (-1536702614115273031705601/1566408341884620500000000)⟩,
  ⟨#[(12,(17607753/1000000)), (21,(13096319/1000000)), (119,-1)], (-3693/500000)⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 284))) (data) = true := by
  decide +kernel

private theorem row_1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(55,(-1617619/6250000)), (56,(48296291/50000000)), (87,(1617619/6250000)), (88,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 5) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(59,(-4330127/5000000)), (60,(-49999999/100000000)), (87,(4330127/5000000)), (88,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(75,(4330127/5000000)), (76,(-49999999/100000000)), (87,(-4330127/5000000)), (88,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (89,(4330127/5000000)), (90,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 6) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(63,(-1617619/6250000)), (64,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 5)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 6) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(75,(4330127/5000000)), (76,(49999999/100000000)), (89,(-4330127/5000000)), (90,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 8)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 6) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(47,(49999999/100000000)), (48,(-4330127/5000000)), (49,(-49999999/100000000)), (50,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(49,(4330127/5000000)), (50,(49999999/100000000)), (51,(-4330127/5000000)), (52,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 1))) (point H (.site 2)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.outer 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(51,(4330127/5000000)), (52,(-49999999/100000000)), (53,(-4330127/5000000)), (54,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 2)) (point H (.witness (.outer 2))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 2) 2 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(53,(35355339/50000000)), (54,(35355339/50000000)), (55,(-35355339/50000000)), (56,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 2))) (point H (.site 3)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.outer 2) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(59,(1617619/6250000)), (60,(48296291/50000000)), (61,(-1617619/6250000)), (62,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 4)) (point H (.witness (.outer 4))) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 4) 4 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(61,(-4330127/5000000)), (62,(49999999/100000000)), (63,(4330127/5000000)), (64,(-49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 4))) (point H (.site 5)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.outer 4) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(63,(-35355339/50000000)), (64,(35355339/50000000)), (65,(35355339/50000000)), (66,(-35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 5)) (point H (.witness (.outer 5))) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 5) 5 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(65,(-4330127/5000000)), (66,(-49999999/100000000)), (67,(4330127/5000000)), (68,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 5))) (point H (.site 6)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.outer 5) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(69,(-49999999/100000000)), (70,(-4330127/5000000)), (71,(49999999/100000000)), (72,(4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.site 7)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 6))) (point H (.site 7)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.outer 6) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(23,-2), (43,(-1617619/6250000)), (44,(-48296291/50000000)), (47,(1617619/6250000)), (48,(48296291/50000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 0 1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 1)).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.site 1)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(-48296291/50000000))≤1) 0 1
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(25,-2), (43,(49999999/100000000)), (44,(-4330127/5000000)), (51,(-49999999/100000000)), (52,(4330127/5000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) 0 2
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(27,-2), (43,(49999999/100000000)), (44,(4330127/5000000)), (67,(-49999999/100000000)), (68,(-4330127/5000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 0 6+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) 0 6
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(29,-2), (43,(-1617619/6250000)), (44,(48296291/50000000)), (71,(1617619/6250000)), (72,(-48296291/50000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 0 7+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) 0 7
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(18359/3125)), (22,(3017133/500000)), (107,-1)], (-14446/15625)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((18359/3125) : ℚ) : ℝ)*P.X 0+((((3017133/500000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))))≤(((-14446/15625) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 0 false 17
  change (((14446/15625) : ℚ) : ℝ)+(((3017133/500000) : ℚ) : ℝ)*P.arc 0+(((18359/3125) : ℚ) : ℝ)*P.X 0≤(Ray.rad (P:=P) (.inner 0)) at h
  rw [sameSupport] at h
  push_cast at h
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(43,(-99999999/100000000)), (107,(19871089/20000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+(((19871089/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0)))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase0 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 0))∈Set.Icc (-113/6250) (113/6250) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨16,by decide⟩
  change (Ray.rad (P:=P) (.inner 0))∈Set.Icc (((118429/100000) : ℚ) : ℝ) (((18631/12500) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (118429/100000)≤(Ray.rad (P:=P) (.inner 0)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 0) (Scalars.Block007.entry 4) (Scalars.Block007.checked 4) zlow (by rw [show (Scalars.Block007.entry 4).lo = ((-113/6250) : ℚ) by rfl, show (Scalars.Block007.entry 4).hi = ((113/6250) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 4).x = ((99999999/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 4).y = (0 : ℚ) by rfl, show (Scalars.Block007.entry 4).lo = ((-113/6250) : ℚ) by rfl, show (Scalars.Block007.entry 4).hi = ((113/6250) : ℚ) by rfl, show (Scalars.Block007.entry 4).first = ((19871089/20000000) : ℚ) by rfl, show (Scalars.Block007.entry 4).last = ((19871089/20000000) : ℚ) by rfl, show min ((19871089/20000000) : ℚ) ((19871089/20000000) : ℚ) = ((19871089/20000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block001.t0 H]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(2,(16799381/250000)), (16,(6151583/200000)), (109,-1)], (1032333/250000)⟩ := by
  rw [Advance.paid_iff]
  change ((((16799381/250000) : ℚ) : ℝ)*P.X 1+((((6151583/200000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))))≤(((1032333/250000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 1 false 46
  change (((-1032333/250000) : ℚ) : ℝ)+(((6151583/200000) : ℚ) : ℝ)*P.arc 1+(((16799381/250000) : ℚ) : ℝ)*P.X 1≤(Ray.rad (P:=P) (.inner 2)) at h
  push_cast at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(1,(139174527/1000000)), (22,(7805521/250000)), (109,-1)], (576039/62500)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((139174527/1000000) : ℚ) : ℝ)*P.Y 0+((((7805521/250000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))))≤(((576039/62500) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 1 true 23
  change (((-576039/62500) : ℚ) : ℝ)+(((7805521/250000) : ℚ) : ℝ)*P.arc 0+(((139174527/1000000) : ℚ) : ℝ)*P.Y 0≤(Ray.rad (P:=P) (.inner 2)) at h
  rw [sameSupport] at h
  push_cast at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(16,(494351/50000)), (110,-1)], (-939299/500000)⟩ := by
  rw [Advance.paid_iff]
  change ((((494351/50000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 3)))≤(((-939299/500000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.witness_support P 1 40
  change (((439299/500000) : ℚ) : ℝ)+(((494351/50000) : ℚ) : ℝ)*P.arc 1+1≤(Ray.rad (P:=P) (.inner 3)) at h
  push_cast at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(4,(24836177/1000000)), (17,(9903597/1000000)), (111,-1)], (316953/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((24836177/1000000) : ℚ) : ℝ)*P.X 2+((((9903597/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((316953/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 false 20
  change (((-316953/1000000) : ℚ) : ℝ)+(((9903597/1000000) : ℚ) : ℝ)*P.arc 2+(((24836177/1000000) : ℚ) : ℝ)*P.X 2≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(4,(17185997/1000000)), (17,(10986473/1000000)), (111,-1)], (-8049/62500)⟩ := by
  rw [Advance.paid_iff]
  change ((((17185997/1000000) : ℚ) : ℝ)*P.X 2+((((10986473/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((-8049/62500) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 false 27
  change (((8049/62500) : ℚ) : ℝ)+(((10986473/1000000) : ℚ) : ℝ)*P.arc 2+(((17185997/1000000) : ℚ) : ℝ)*P.X 2≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(3,(17985487/1000000)), (16,(756467/50000)), (111,-1)], (23321/200000)⟩ := by
  rw [Advance.paid_iff]
  change ((((17985487/1000000) : ℚ) : ℝ)*P.Y 1+((((756467/50000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((23321/200000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 true 43
  change (((-23321/200000) : ℚ) : ℝ)+(((756467/50000) : ℚ) : ℝ)*P.arc 1+(((17985487/1000000) : ℚ) : ℝ)*P.Y 1≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(17,(3550983/500000)), (112,-1)], (-31433/15625)⟩ := by
  rw [Advance.paid_iff]
  change ((((3550983/500000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 5)))≤(((-31433/15625) : ℚ) : ℝ)
  push_cast
  have h := Entrance.witness_support P 2 24
  change (((15808/15625) : ℚ) : ℝ)+(((3550983/500000) : ℚ) : ℝ)*P.arc 2+1≤(Ray.rad (P:=P) (.inner 5)) at h
  push_cast at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(13757049628645569891/12531266735076964000)), (1,(13757049628645569891/12531266735076964000)), (2,(13757049628645569891/12531266735076964000)), (3,(13757049628645569891/12531266735076964000)), (4,(13757049628645569891/6265633367538482000)), (5,(-13757049628645569891/3132816683769241000)), (6,(-41271148885936709673/12531266735076964000)), (7,(-41271148885936709673/12531266735076964000)), (8,(-13757049628645569891/6265633367538482000)), (9,(-13757049628645569891/6265633367538482000)), (10,(-13757049628645569891/12531266735076964000)), (11,(-13757049628645569891/12531266735076964000)), (53,(35355339/50000000)), (54,(-35355339/50000000)), (112,(41707387/50000000))], (-55570206219924138894563/62656333675384820000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 0+((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 0+((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 1+((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 1+((((13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.X 2+((((-13757049628645569891/3132816683769241000) : ℚ) : ℝ)*P.Y 2+((((-41271148885936709673/12531266735076964000) : ℚ) : ℝ)*P.X 3+((((-41271148885936709673/12531266735076964000) : ℚ) : ℝ)*P.Y 3+((((-13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.X 4+((((-13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.Y 4+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 5+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 5+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+(((41707387/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 5))))))))))))))))≤(((-55570206219924138894563/62656333675384820000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase5 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 5))∈Set.Icc (14101/50000) (15411/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbase := Short.radius_min P 5
  norm_num [U,Residual.Capacity.upper,AngularCaps.upper] at rbase
  have zlow : (52170737652378/23914631173811)≤(Ray.rad (P:=P) (.inner 5)) := by norm_num [Ray.rad]; linarith only [rbase]
  have h := AngularSector.affine H (.inner 5) (Scalars.Block007.entry 5) (Scalars.Block007.checked 5) zlow (by rw [show (Scalars.Block007.entry 5).lo = ((14101/50000) : ℚ) by rfl, show (Scalars.Block007.entry 5).hi = ((15411/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 5) : Ray).knot = (.witness (.outer 2)) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 5).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 5).y = ((35355339/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 5).lo = ((14101/50000) : ℚ) by rfl, show (Scalars.Block007.entry 5).hi = ((15411/50000) : ℚ) by rfl, show (Scalars.Block007.entry 5).first = ((41707387/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 5).last = ((91325559/100000000) : ℚ) by rfl, show min ((41707387/50000000) : ℚ) ((91325559/100000000) : ℚ) = ((41707387/50000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block001.t5 H]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(9888276407295826923/6265633367538482000)), (1,(9888276407295826923/6265633367538482000)), (2,(9888276407295826923/6265633367538482000)), (3,(9888276407295826923/6265633367538482000)), (4,(9888276407295826923/3132816683769241000)), (5,(-9888276407295826923/1566408341884620500)), (6,(-29664829221887480769/6265633367538482000)), (7,(-29664829221887480769/6265633367538482000)), (8,(-9888276407295826923/3132816683769241000)), (9,(-9888276407295826923/3132816683769241000)), (10,(-9888276407295826923/6265633367538482000)), (11,(-9888276407295826923/6265633367538482000)), (53,(4330127/5000000)), (54,(-49999999/100000000)), (112,(4143597/6250000))], (-7988538738923475042239/6265633367538482000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.X 0+((((9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.Y 0+((((9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.X 1+((((9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.Y 1+((((9888276407295826923/3132816683769241000) : ℚ) : ℝ)*P.X 2+((((-9888276407295826923/1566408341884620500) : ℚ) : ℝ)*P.Y 2+((((-29664829221887480769/6265633367538482000) : ℚ) : ℝ)*P.X 3+((((-29664829221887480769/6265633367538482000) : ℚ) : ℝ)*P.Y 3+((((-9888276407295826923/3132816683769241000) : ℚ) : ℝ)*P.X 4+((((-9888276407295826923/3132816683769241000) : ℚ) : ℝ)*P.Y 4+((((-9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.X 5+((((-9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.Y 5+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+(((4143597/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 5))))))))))))))))≤(((-7988538738923475042239/6265633367538482000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase5 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 5))∈Set.Icc (14101/50000) (15411/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbase := Short.radius_min P 5
  norm_num [U,Residual.Capacity.upper,AngularCaps.upper] at rbase
  have zlow : (52170737652378/23914631173811)≤(Ray.rad (P:=P) (.inner 5)) := by norm_num [Ray.rad]; linarith only [rbase]
  have h := AngularSector.affine H (.inner 5) (Scalars.Block007.entry 6) (Scalars.Block007.checked 6) zlow (by rw [show (Scalars.Block007.entry 6).lo = ((14101/50000) : ℚ) by rfl, show (Scalars.Block007.entry 6).hi = ((15411/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 5) : Ray).knot = (.witness (.outer 2)) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 6).x = ((-4330127/5000000) : ℚ) by rfl, show (Scalars.Block007.entry 6).y = ((49999999/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 6).lo = ((14101/50000) : ℚ) by rfl, show (Scalars.Block007.entry 6).hi = ((15411/50000) : ℚ) by rfl, show (Scalars.Block007.entry 6).first = ((4143597/6250000) : ℚ) by rfl, show (Scalars.Block007.entry 6).last = ((38834881/50000000) : ℚ) by rfl, show min ((4143597/6250000) : ℚ) ((38834881/50000000) : ℚ) = ((4143597/6250000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block001.t5 H]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(6,(8362173/200000)), (18,(10042263/500000)), (113,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.X 3≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(6,(65864333/1000000)), (18,(26753721/1000000)), (113,-1)], (479789/125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.X 3+((((26753721/1000000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 false 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 3+(((65864333/1000000) : ℚ) : ℝ)*P.X 3≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(5,(139174527/1000000)), (17,(7805521/250000)), (113,-1)], (576039/62500)⟩ := by
  rw [Advance.paid_iff]
  change ((((139174527/1000000) : ℚ) : ℝ)*P.Y 2+((((7805521/250000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((576039/62500) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 true 23
  change (((-576039/62500) : ℚ) : ℝ)+(((7805521/250000) : ℚ) : ℝ)*P.arc 2+(((139174527/1000000) : ℚ) : ℝ)*P.Y 2≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(5,(32358307/500000)), (17,(22635581/1000000)), (113,-1)], (3571309/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.Y 2+((((22635581/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 true 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 2+(((32358307/500000) : ℚ) : ℝ)*P.Y 2≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(5,(28731061/200000)), (17,(4123527/100000)), (113,-1)], (9929177/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((28731061/200000) : ℚ) : ℝ)*P.Y 2+((((4123527/100000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((9929177/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 true 31
  change (((-9929177/1000000) : ℚ) : ℝ)+(((4123527/100000) : ℚ) : ℝ)*P.arc 2+(((28731061/200000) : ℚ) : ℝ)*P.Y 2≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(8,(8362173/200000)), (19,(10042263/500000)), (115,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 4+((((10042263/500000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 4+(((8362173/200000) : ℚ) : ℝ)*P.X 4≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(8,(21311067/500000)), (19,(11555459/500000)), (115,-1)], (2090733/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((21311067/500000) : ℚ) : ℝ)*P.X 4+((((11555459/500000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((2090733/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 false 45
  change (((-2090733/1000000) : ℚ) : ℝ)+(((11555459/500000) : ℚ) : ℝ)*P.arc 4+(((21311067/500000) : ℚ) : ℝ)*P.X 4≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(7,(8362173/200000)), (18,(10042263/500000)), (115,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.Y 3≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(59,(99999999/100000000)), (115,(49716043/50000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).1+(((49716043/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8)))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase8 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 8))∈Set.Icc (48303/100000) (51697/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨24,by decide⟩
  change (Ray.rad (P:=P) (.inner 8))∈Set.Icc (((5107/3125) : ℚ) : ℝ) (((22329/10000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (5107/3125)≤(Ray.rad (P:=P) (.inner 8)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 8) (Scalars.Block007.entry 7) (Scalars.Block007.checked 7) zlow (by rw [show (Scalars.Block007.entry 7).lo = ((48303/100000) : ℚ) by rfl, show (Scalars.Block007.entry 7).hi = ((51697/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 8) : Ray).knot = (.site 4) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 7).x = ((-99999999/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 7).y = (0 : ℚ) by rfl, show (Scalars.Block007.entry 7).lo = ((48303/100000) : ℚ) by rfl, show (Scalars.Block007.entry 7).hi = ((51697/100000) : ℚ) by rfl, show (Scalars.Block007.entry 7).first = ((49716043/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 7).last = ((49716043/50000000) : ℚ) by rfl, show min ((49716043/50000000) : ℚ) ((49716043/50000000) : ℚ) = ((49716043/50000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block001.t8 H]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(19,(8512043/1000000)), (116,-1)], (-486859/250000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8512043/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 9)))≤(((-486859/250000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.witness_support P 4 32
  change (((236859/250000) : ℚ) : ℝ)+(((8512043/1000000) : ℚ) : ℝ)*P.arc 4+1≤(Ray.rad (P:=P) (.inner 9)) at h
  push_cast at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(10,(32358307/500000)), (20,(22635581/1000000)), (117,-1)], (3571309/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.X 5+((((22635581/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 false 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 5+(((32358307/500000) : ℚ) : ℝ)*P.X 5≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(10,(28731061/200000)), (20,(4123527/100000)), (117,-1)], (9929177/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((28731061/200000) : ℚ) : ℝ)*P.X 5+((((4123527/100000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((9929177/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 false 31
  change (((-9929177/1000000) : ℚ) : ℝ)+(((4123527/100000) : ℚ) : ℝ)*P.arc 5+(((28731061/200000) : ℚ) : ℝ)*P.X 5≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(9,(65864333/1000000)), (19,(26753721/1000000)), (117,-1)], (479789/125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.Y 4+((((26753721/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 true 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 4+(((65864333/1000000) : ℚ) : ℝ)*P.Y 4≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(20,(3550983/500000)), (118,-1)], (-31433/15625)⟩ := by
  rw [Advance.paid_iff]
  change ((((3550983/500000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 11)))≤(((-31433/15625) : ℚ) : ℝ)
  push_cast
  have h := Entrance.witness_support P 5 24
  change (((15808/15625) : ℚ) : ℝ)+(((3550983/500000) : ℚ) : ℝ)*P.arc 5+1≤(Ray.rad (P:=P) (.inner 11)) at h
  push_cast at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(-13757049628645569891/12531266735076964000)), (1,(-13757049628645569891/12531266735076964000)), (2,(-13757049628645569891/12531266735076964000)), (3,(-13757049628645569891/12531266735076964000)), (4,(-13757049628645569891/6265633367538482000)), (5,(-13757049628645569891/6265633367538482000)), (6,(-41271148885936709673/12531266735076964000)), (7,(-41271148885936709673/12531266735076964000)), (8,(-13757049628645569891/3132816683769241000)), (9,(-13757049628645569891/3132816683769241000)), (10,(-13757049628645569891/2506253347015392800)), (11,(13757049628645569891/12531266735076964000)), (65,(35355339/50000000)), (66,(35355339/50000000)), (118,(41707387/50000000))], (-124355454363151988349563/62656333675384820000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 0+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 0+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 1+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 1+((((-13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.X 2+((((-13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.Y 2+((((-41271148885936709673/12531266735076964000) : ℚ) : ℝ)*P.X 3+((((-41271148885936709673/12531266735076964000) : ℚ) : ℝ)*P.Y 3+((((-13757049628645569891/3132816683769241000) : ℚ) : ℝ)*P.X 4+((((-13757049628645569891/3132816683769241000) : ℚ) : ℝ)*P.Y 4+((((-13757049628645569891/2506253347015392800) : ℚ) : ℝ)*P.X 5+((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 5+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2+(((41707387/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 11))))))))))))))))≤(((-124355454363151988349563/62656333675384820000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase11 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 11))∈Set.Icc (34589/50000) (35899/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbase := Short.radius_min P 11
  norm_num [U,Residual.Capacity.upper,AngularCaps.upper] at rbase
  have zlow : (52170737652378/23914631173811)≤(Ray.rad (P:=P) (.inner 11)) := by norm_num [Ray.rad]; linarith only [rbase]
  have h := AngularSector.affine H (.inner 11) (Scalars.Block007.entry 8) (Scalars.Block007.checked 8) zlow (by rw [show (Scalars.Block007.entry 8).lo = ((34589/50000) : ℚ) by rfl, show (Scalars.Block007.entry 8).hi = ((35899/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 11) : Ray).knot = (.witness (.outer 5)) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 8).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 8).y = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 8).lo = ((34589/50000) : ℚ) by rfl, show (Scalars.Block007.entry 8).hi = ((35899/50000) : ℚ) by rfl, show (Scalars.Block007.entry 8).first = ((91325559/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 8).last = ((41707387/50000000) : ℚ) by rfl, show min ((91325559/100000000) : ℚ) ((41707387/50000000) : ℚ) = ((41707387/50000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block001.t11 H]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(-34000113179324787813/62656333675384820000)), (1,(-34000113179324787813/62656333675384820000)), (2,(-34000113179324787813/62656333675384820000)), (3,(-34000113179324787813/62656333675384820000)), (4,(-34000113179324787813/31328166837692410000)), (5,(-34000113179324787813/31328166837692410000)), (6,(-102000339537974363439/62656333675384820000)), (7,(-102000339537974363439/62656333675384820000)), (8,(-34000113179324787813/15664083418846205000)), (9,(-34000113179324787813/15664083418846205000)), (10,(-34000113179324787813/12531266735076964000)), (11,(34000113179324787813/62656333675384820000)), (65,(49999999/100000000)), (66,(4330127/5000000)), (118,(47423709/50000000))], (-1536702614115273031705601/1566408341884620500000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.X 0+((((-34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.Y 0+((((-34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.X 1+((((-34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.Y 1+((((-34000113179324787813/31328166837692410000) : ℚ) : ℝ)*P.X 2+((((-34000113179324787813/31328166837692410000) : ℚ) : ℝ)*P.Y 2+((((-102000339537974363439/62656333675384820000) : ℚ) : ℝ)*P.X 3+((((-102000339537974363439/62656333675384820000) : ℚ) : ℝ)*P.Y 3+((((-34000113179324787813/15664083418846205000) : ℚ) : ℝ)*P.X 4+((((-34000113179324787813/15664083418846205000) : ℚ) : ℝ)*P.Y 4+((((-34000113179324787813/12531266735076964000) : ℚ) : ℝ)*P.X 5+((((34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.Y 5+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2+(((47423709/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 11))))))))))))))))≤(((-1536702614115273031705601/1566408341884620500000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase11 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 11))∈Set.Icc (34589/50000) (35899/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbase := Short.radius_min P 11
  norm_num [U,Residual.Capacity.upper,AngularCaps.upper] at rbase
  have zlow : (52170737652378/23914631173811)≤(Ray.rad (P:=P) (.inner 11)) := by norm_num [Ray.rad]; linarith only [rbase]
  have h := AngularSector.affine H (.inner 11) (Scalars.Block007.entry 9) (Scalars.Block007.checked 9) zlow (by rw [show (Scalars.Block007.entry 9).lo = ((34589/50000) : ℚ) by rfl, show (Scalars.Block007.entry 9).hi = ((35899/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 11) : Ray).knot = (.witness (.outer 5)) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 9).x = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 9).y = ((-4330127/5000000) : ℚ) by rfl, show (Scalars.Block007.entry 9).lo = ((34589/50000) : ℚ) by rfl, show (Scalars.Block007.entry 9).hi = ((35899/50000) : ℚ) by rfl, show (Scalars.Block007.entry 9).first = ((98757669/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 9).last = ((47423709/50000000) : ℚ) by rfl, show min ((98757669/100000000) : ℚ) ((47423709/50000000) : ℚ) = ((47423709/50000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block001.t11 H]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(12,(17607753/1000000)), (21,(13096319/1000000)), (119,-1)], (-3693/500000)⟩ := by
  rw [Advance.paid_iff]
  change ((((17607753/1000000) : ℚ) : ℝ)*P.X 6+((((13096319/1000000) : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))≤(((-3693/500000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 6 false 35
  change (((3693/500000) : ℚ) : ℝ)+(((13096319/1000000) : ℚ) : ℝ)*P.arc 6+(((17607753/1000000) : ℚ) : ℝ)*P.X 6≤(Ray.rad (P:=P) (.inner 12)) at h
  push_cast at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.pays (coordinates H Frame.Block001.cols) data := by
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
  · exact row_21 H prior
  · exact row_22 H
  · exact row_23 H
  · exact row_24 H
  · exact row_25 H
  · exact row_26 H
  · exact row_27 H
  · exact row_28 H
  · exact row_29 H prior
  · exact row_30 H prior
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H
  · exact row_37 H
  · exact row_38 H
  · exact row_39 H prior
  · exact row_40 H
  · exact row_41 H
  · exact row_42 H
  · exact row_43 H
  · exact row_44 H
  · exact row_45 H prior
  · exact row_46 H prior
  · exact row_47 H

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block015
