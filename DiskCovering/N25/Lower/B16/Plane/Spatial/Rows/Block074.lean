module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block006

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block041
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block074

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1), (23,-1)], (-120331/312500)⟩,
  ⟨#[(1,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(1,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(2,1), (17,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (17,(1/2))], (96421/1000000)⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩,
  ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩,
  ⟨#[(70,(48296291/50000000)), (71,(-1617619/6250000)), (90,(-48296291/50000000)), (91,(1617619/6250000))], 1⟩,
  ⟨#[(74,(-49999999/100000000)), (75,(4330127/5000000)), (90,(49999999/100000000)), (91,(-4330127/5000000))], 1⟩,
  ⟨#[(26,-2), (42,(35355339/50000000)), (43,(-35355339/50000000)), (50,(-35355339/50000000)), (51,(35355339/50000000))], 0⟩,
  ⟨#[(36,-2), (58,(-1617619/6250000)), (59,(48296291/50000000)), (62,(1617619/6250000)), (63,(-48296291/50000000))], 0⟩,
  ⟨#[(38,-2), (62,(-48296291/50000000)), (63,(1617619/6250000)), (66,(48296291/50000000)), (67,(-1617619/6250000))], 0⟩,
  ⟨#[(0,(6942419/1000000)), (16,(4392299/250000)), (108,-1)], (-143/500)⟩,
  ⟨#[(15,(16660377/1000000)), (23,(8262223/1000000)), (108,-1)], (-53509/200000)⟩,
  ⟨#[(15,(17185997/1000000)), (23,(10986473/1000000)), (108,-1)], (-8049/62500)⟩,
  ⟨#[(4,(16660377/1000000)), (18,(8262223/1000000)), (112,-1)], (-53509/200000)⟩,
  ⟨#[(4,(17185997/1000000)), (18,(10986473/1000000)), (112,-1)], (-8049/62500)⟩,
  ⟨#[(3,(6942419/1000000)), (17,(4392299/250000)), (112,-1)], (-143/500)⟩,
  ⟨#[(6,(8362173/200000)), (19,(10042263/500000)), (114,-1)], (37707/20000)⟩,
  ⟨#[(5,(62985577/1000000)), (18,(428973/25000)), (114,-1)], (3234813/1000000)⟩,
  ⟨#[(5,(32358307/500000)), (18,(22635581/1000000)), (114,-1)], (3571309/1000000)⟩,
  ⟨#[(8,(8174997/200000)), (20,(16911481/1000000)), (116,-1)], (1677499/1000000)⟩,
  ⟨#[(7,(104641/4000)), (19,(7812129/500000)), (116,-1)], (321589/500000)⟩,
  ⟨#[(7,(8362173/200000)), (19,(10042263/500000)), (116,-1)], (37707/20000)⟩,
  ⟨#[(0,(3565187263/37012500000)), (1,(3565187263/37012500000)), (2,(3565187263/37012500000)), (3,(3565187263/37012500000)), (4,(3565187263/18506250000)), (5,(3565187263/18506250000)), (6,(3565187263/12337500000)), (7,(3565187263/12337500000)), (8,(-3565187263/12337500000)), (9,(-3565187263/12337500000)), (10,(-3565187263/18506250000)), (11,(-3565187263/18506250000)), (12,(-3565187263/37012500000)), (13,(-3565187263/37012500000)), (58,(99999999/100000000)), (116,(99618861/100000000))], (987675311851/370125000000000)⟩,
  ⟨#[(0,(4653007447/9253125000)), (1,(4653007447/9253125000)), (2,(4653007447/9253125000)), (3,(4653007447/9253125000)), (4,(4653007447/4626562500)), (5,(4653007447/4626562500)), (6,(4653007447/3084375000)), (7,(4653007447/3084375000)), (8,(-4653007447/3084375000)), (9,(-4653007447/3084375000)), (10,(-4653007447/4626562500)), (11,(-4653007447/4626562500)), (12,(-4653007447/9253125000)), (13,(-4653007447/9253125000)), (58,(48296291/50000000)), (59,(1617619/6250000)), (116,(46983437/50000000))], (1288912672819/92531250000000)⟩,
  ⟨#[(10,(32358307/500000)), (21,(22635581/1000000)), (118,-1)], (3571309/1000000)⟩,
  ⟨#[(10,(8362173/200000)), (21,(10042263/500000)), (118,-1)], (37707/20000)⟩,
  ⟨#[(10,(65864333/1000000)), (21,(26753721/1000000)), (118,-1)], (479789/125000)⟩,
  ⟨#[(9,(32358307/500000)), (20,(22635581/1000000)), (118,-1)], (3571309/1000000)⟩,
  ⟨#[(9,(8362173/200000)), (20,(10042263/500000)), (118,-1)], (37707/20000)⟩,
  ⟨#[(62,(35355339/50000000)), (63,(35355339/50000000)), (118,(49979117/50000000))], (1/3125000)⟩,
  ⟨#[(12,(104641/4000)), (22,(7812129/500000)), (120,-1)], (321589/500000)⟩,
  ⟨#[(12,(8362173/200000)), (22,(10042263/500000)), (120,-1)], (37707/20000)⟩,
  ⟨#[(11,(8174997/200000)), (21,(16911481/1000000)), (120,-1)], (1677499/1000000)⟩,
  ⟨#[(0,(-8271966439/16450000000)), (1,(-8271966439/16450000000)), (2,(-8271966439/16450000000)), (3,(-8271966439/16450000000)), (4,(-8271966439/8225000000)), (5,(-8271966439/8225000000)), (6,(-24815899317/16450000000)), (7,(-24815899317/16450000000)), (8,(-8271966439/4112500000)), (9,(-8271966439/4112500000)), (10,(-8271966439/3290000000)), (11,(-8271966439/3290000000)), (12,(8271966439/16450000000)), (13,(8271966439/16450000000)), (66,(1617619/6250000)), (67,(48296291/50000000)), (120,(46983437/50000000))], (-163147941436397/164500000000000)⟩,
  ⟨#[(0,(-6338074831/65800000000)), (1,(-6338074831/65800000000)), (2,(-6338074831/65800000000)), (3,(-6338074831/65800000000)), (4,(-6338074831/32900000000)), (5,(-6338074831/32900000000)), (6,(-19014224493/65800000000)), (7,(-19014224493/65800000000)), (8,(-6338074831/16450000000)), (9,(-6338074831/16450000000)), (10,(-6338074831/13160000000)), (11,(-6338074831/13160000000)), (12,(6338074831/65800000000)), (13,(6338074831/65800000000)), (67,(99999999/100000000)), (120,(99618861/100000000))], (-125005639331813/658000000000000)⟩,
  ⟨#[(14,(62985577/1000000)), (23,(428973/25000)), (122,-1)], (3234813/1000000)⟩,
  ⟨#[(13,(8362173/200000)), (22,(10042263/500000)), (122,-1)], (37707/20000)⟩,
  ⟨#[(58,(-99999999/100000000)), (74,(99999999/100000000)), (130,-2)], 0⟩,
  ⟨#[(62,(-35355339/50000000)), (63,(-35355339/50000000)), (74,(35355339/50000000)), (75,(35355339/50000000)), (132,-2)], 0⟩,
  ⟨#[(67,(-99999999/100000000)), (75,(99999999/100000000)), (134,-2)], 0⟩,
  ⟨#[(37,1), (131,1), (133,1)], 1⟩,
  ⟨#[(39,1), (133,1), (135,1)], 1⟩,
  ⟨#[(36,1), (37,(-398601/200000))], (212479/1000000)⟩,
  ⟨#[(38,1), (39,(-398601/200000))], (212479/1000000)⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  decide +kernel

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(70,(48296291/50000000)), (71,(-1617619/6250000)), (90,(-48296291/50000000)), (91,(1617619/6250000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 7)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 7) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(74,(-49999999/100000000)), (75,(4330127/5000000)), (90,(49999999/100000000)), (91,(-4330127/5000000))], 1⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 8)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 7) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(26,-2), (42,(35355339/50000000)), (43,(-35355339/50000000)), (50,(-35355339/50000000)), (51,(35355339/50000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) 0 2
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(36,-2), (58,(-1617619/6250000)), (59,(48296291/50000000)), (62,(1617619/6250000)), (63,(-48296291/50000000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) 4 5
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(38,-2), (62,(-48296291/50000000)), (63,(1617619/6250000)), (66,(48296291/50000000)), (67,(-1617619/6250000))], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) 5 6
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(6942419/1000000)), (16,(4392299/250000)), (108,-1)], (-143/500)⟩ := by
  rw [Advance.paid_iff]
  change ((((6942419/1000000) : ℚ) : ℝ)*P.X 0+((((4392299/250000) : ℚ) : ℝ)*P.arc 0+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))))≤(((-143/500) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 0 false 65
  change (((143/500) : ℚ) : ℝ)+(((4392299/250000) : ℚ) : ℝ)*P.arc 0+(((6942419/1000000) : ℚ) : ℝ)*P.X 0≤(Ray.rad (P:=P) (.inner 0)) at h
  push_cast at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(15,(16660377/1000000)), (23,(8262223/1000000)), (108,-1)], (-53509/200000)⟩ := by
  rw [Advance.paid_iff]
  change ((((16660377/1000000) : ℚ) : ℝ)*P.Y 7+((((8262223/1000000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))))≤(((-53509/200000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 0 true 19
  change (((53509/200000) : ℚ) : ℝ)+(((8262223/1000000) : ℚ) : ℝ)*P.arc 7+(((16660377/1000000) : ℚ) : ℝ)*P.Y 7≤(Ray.rad (P:=P) (.inner 0)) at h
  push_cast at h
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(15,(17185997/1000000)), (23,(10986473/1000000)), (108,-1)], (-8049/62500)⟩ := by
  rw [Advance.paid_iff]
  change ((((17185997/1000000) : ℚ) : ℝ)*P.Y 7+((((10986473/1000000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))))≤(((-8049/62500) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 0 true 27
  change (((8049/62500) : ℚ) : ℝ)+(((10986473/1000000) : ℚ) : ℝ)*P.arc 7+(((17185997/1000000) : ℚ) : ℝ)*P.Y 7≤(Ray.rad (P:=P) (.inner 0)) at h
  push_cast at h
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(4,(16660377/1000000)), (18,(8262223/1000000)), (112,-1)], (-53509/200000)⟩ := by
  rw [Advance.paid_iff]
  change ((((16660377/1000000) : ℚ) : ℝ)*P.X 2+((((8262223/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((-53509/200000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 false 19
  change (((53509/200000) : ℚ) : ℝ)+(((8262223/1000000) : ℚ) : ℝ)*P.arc 2+(((16660377/1000000) : ℚ) : ℝ)*P.X 2≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(4,(17185997/1000000)), (18,(10986473/1000000)), (112,-1)], (-8049/62500)⟩ := by
  rw [Advance.paid_iff]
  change ((((17185997/1000000) : ℚ) : ℝ)*P.X 2+((((10986473/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((-8049/62500) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 false 27
  change (((8049/62500) : ℚ) : ℝ)+(((10986473/1000000) : ℚ) : ℝ)*P.arc 2+(((17185997/1000000) : ℚ) : ℝ)*P.X 2≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(3,(6942419/1000000)), (17,(4392299/250000)), (112,-1)], (-143/500)⟩ := by
  rw [Advance.paid_iff]
  change ((((6942419/1000000) : ℚ) : ℝ)*P.Y 1+((((4392299/250000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))≤(((-143/500) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 2 true 65
  change (((143/500) : ℚ) : ℝ)+(((4392299/250000) : ℚ) : ℝ)*P.arc 1+(((6942419/1000000) : ℚ) : ℝ)*P.Y 1≤(Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(6,(8362173/200000)), (19,(10042263/500000)), (114,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.X 3≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(5,(62985577/1000000)), (18,(428973/25000)), (114,-1)], (3234813/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((62985577/1000000) : ℚ) : ℝ)*P.Y 2+((((428973/25000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((3234813/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 true 22
  change (((-3234813/1000000) : ℚ) : ℝ)+(((428973/25000) : ℚ) : ℝ)*P.arc 2+(((62985577/1000000) : ℚ) : ℝ)*P.Y 2≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(5,(32358307/500000)), (18,(22635581/1000000)), (114,-1)], (3571309/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.Y 2+((((22635581/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 3 true 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 2+(((32358307/500000) : ℚ) : ℝ)*P.Y 2≤(Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(8,(8174997/200000)), (20,(16911481/1000000)), (116,-1)], (1677499/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8174997/200000) : ℚ) : ℝ)*P.X 4+((((16911481/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((1677499/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 false 29
  change (((-1677499/1000000) : ℚ) : ℝ)+(((16911481/1000000) : ℚ) : ℝ)*P.arc 4+(((8174997/200000) : ℚ) : ℝ)*P.X 4≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(7,(104641/4000)), (19,(7812129/500000)), (116,-1)], (321589/500000)⟩ := by
  rw [Advance.paid_iff]
  change ((((104641/4000) : ℚ) : ℝ)*P.Y 3+((((7812129/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((321589/500000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 true 36
  change (((-321589/500000) : ℚ) : ℝ)+(((7812129/500000) : ℚ) : ℝ)*P.arc 3+(((104641/4000) : ℚ) : ℝ)*P.Y 3≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(7,(8362173/200000)), (19,(10042263/500000)), (116,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 4 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.Y 3≤(Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(3565187263/37012500000)), (1,(3565187263/37012500000)), (2,(3565187263/37012500000)), (3,(3565187263/37012500000)), (4,(3565187263/18506250000)), (5,(3565187263/18506250000)), (6,(3565187263/12337500000)), (7,(3565187263/12337500000)), (8,(-3565187263/12337500000)), (9,(-3565187263/12337500000)), (10,(-3565187263/18506250000)), (11,(-3565187263/18506250000)), (12,(-3565187263/37012500000)), (13,(-3565187263/37012500000)), (58,(99999999/100000000)), (116,(99618861/100000000))], (987675311851/370125000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((3565187263/37012500000) : ℚ) : ℝ)*P.X 0+((((3565187263/37012500000) : ℚ) : ℝ)*P.Y 0+((((3565187263/37012500000) : ℚ) : ℝ)*P.X 1+((((3565187263/37012500000) : ℚ) : ℝ)*P.Y 1+((((3565187263/18506250000) : ℚ) : ℝ)*P.X 2+((((3565187263/18506250000) : ℚ) : ℝ)*P.Y 2+((((3565187263/12337500000) : ℚ) : ℝ)*P.X 3+((((3565187263/12337500000) : ℚ) : ℝ)*P.Y 3+((((-3565187263/12337500000) : ℚ) : ℝ)*P.X 4+((((-3565187263/12337500000) : ℚ) : ℝ)*P.Y 4+((((-3565187263/18506250000) : ℚ) : ℝ)*P.X 5+((((-3565187263/18506250000) : ℚ) : ℝ)*P.Y 5+((((-3565187263/37012500000) : ℚ) : ℝ)*P.X 6+((((-3565187263/37012500000) : ℚ) : ℝ)*P.Y 6+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).1+(((99618861/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8)))))))))))))))))≤(((987675311851/370125000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase8 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 8))∈Set.Icc (4861/10000) (3091/6250) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨24,by decide⟩
  change (Ray.rad (P:=P) (.inner 8))∈Set.Icc (((11047/6250) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (11047/6250)≤(Ray.rad (P:=P) (.inner 8)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 8) (Scalars.Block041.entry 10) (Scalars.Block041.checked 10) zlow (by rw [show (Scalars.Block041.entry 10).lo = ((4861/10000) : ℚ) by rfl, show (Scalars.Block041.entry 10).hi = ((3091/6250) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 8) : Ray).knot = (.site 4) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block041.entry 10).x = ((-99999999/100000000) : ℚ) by rfl, show (Scalars.Block041.entry 10).y = (0 : ℚ) by rfl, show (Scalars.Block041.entry 10).lo = ((4861/10000) : ℚ) by rfl, show (Scalars.Block041.entry 10).hi = ((3091/6250) : ℚ) by rfl, show (Scalars.Block041.entry 10).first = ((99618861/100000000) : ℚ) by rfl, show (Scalars.Block041.entry 10).last = ((9994159/10000000) : ℚ) by rfl, show min ((99618861/100000000) : ℚ) ((9994159/10000000) : ℚ) = ((99618861/100000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block006.t8 H]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(4653007447/9253125000)), (1,(4653007447/9253125000)), (2,(4653007447/9253125000)), (3,(4653007447/9253125000)), (4,(4653007447/4626562500)), (5,(4653007447/4626562500)), (6,(4653007447/3084375000)), (7,(4653007447/3084375000)), (8,(-4653007447/3084375000)), (9,(-4653007447/3084375000)), (10,(-4653007447/4626562500)), (11,(-4653007447/4626562500)), (12,(-4653007447/9253125000)), (13,(-4653007447/9253125000)), (58,(48296291/50000000)), (59,(1617619/6250000)), (116,(46983437/50000000))], (1288912672819/92531250000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((4653007447/9253125000) : ℚ) : ℝ)*P.X 0+((((4653007447/9253125000) : ℚ) : ℝ)*P.Y 0+((((4653007447/9253125000) : ℚ) : ℝ)*P.X 1+((((4653007447/9253125000) : ℚ) : ℝ)*P.Y 1+((((4653007447/4626562500) : ℚ) : ℝ)*P.X 2+((((4653007447/4626562500) : ℚ) : ℝ)*P.Y 2+((((4653007447/3084375000) : ℚ) : ℝ)*P.X 3+((((4653007447/3084375000) : ℚ) : ℝ)*P.Y 3+((((-4653007447/3084375000) : ℚ) : ℝ)*P.X 4+((((-4653007447/3084375000) : ℚ) : ℝ)*P.Y 4+((((-4653007447/4626562500) : ℚ) : ℝ)*P.X 5+((((-4653007447/4626562500) : ℚ) : ℝ)*P.Y 5+((((-4653007447/9253125000) : ℚ) : ℝ)*P.X 6+((((-4653007447/9253125000) : ℚ) : ℝ)*P.Y 6+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+(((46983437/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))))))))))))))≤(((1288912672819/92531250000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase8 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 8))∈Set.Icc (4861/10000) (3091/6250) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨24,by decide⟩
  change (Ray.rad (P:=P) (.inner 8))∈Set.Icc (((11047/6250) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (11047/6250)≤(Ray.rad (P:=P) (.inner 8)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 8) (Scalars.Block041.entry 11) (Scalars.Block041.checked 11) zlow (by rw [show (Scalars.Block041.entry 11).lo = ((4861/10000) : ℚ) by rfl, show (Scalars.Block041.entry 11).hi = ((3091/6250) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 8) : Ray).knot = (.site 4) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block041.entry 11).x = ((-48296291/50000000) : ℚ) by rfl, show (Scalars.Block041.entry 11).y = ((-1617619/6250000) : ℚ) by rfl, show (Scalars.Block041.entry 11).lo = ((4861/10000) : ℚ) by rfl, show (Scalars.Block041.entry 11).hi = ((3091/6250) : ℚ) by rfl, show (Scalars.Block041.entry 11).first = ((46983437/50000000) : ℚ) by rfl, show (Scalars.Block041.entry 11).last = ((47825839/50000000) : ℚ) by rfl, show min ((46983437/50000000) : ℚ) ((47825839/50000000) : ℚ) = ((46983437/50000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block006.t8 H]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(10,(32358307/500000)), (21,(22635581/1000000)), (118,-1)], (3571309/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.X 5+((((22635581/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 false 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 5+(((32358307/500000) : ℚ) : ℝ)*P.X 5≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(10,(8362173/200000)), (21,(10042263/500000)), (118,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 5+((((10042263/500000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 5+(((8362173/200000) : ℚ) : ℝ)*P.X 5≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(10,(65864333/1000000)), (21,(26753721/1000000)), (118,-1)], (479789/125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.X 5+((((26753721/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 false 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 5+(((65864333/1000000) : ℚ) : ℝ)*P.X 5≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(9,(32358307/500000)), (20,(22635581/1000000)), (118,-1)], (3571309/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.Y 4+((((22635581/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 true 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 4+(((32358307/500000) : ℚ) : ℝ)*P.Y 4≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(9,(8362173/200000)), (20,(10042263/500000)), (118,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 4+((((10042263/500000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 5 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 4+(((8362173/200000) : ℚ) : ℝ)*P.Y 4≤(Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(62,(35355339/50000000)), (63,(35355339/50000000)), (118,(49979117/50000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+(((49979117/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase10 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 10))∈Set.Icc (1551/2500) (787/1250) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨26,by decide⟩
  change (Ray.rad (P:=P) (.inner 10))∈Set.Icc (((180523/100000) : ℚ) : ℝ) (((96847/50000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (180523/100000)≤(Ray.rad (P:=P) (.inner 10)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 10) (Scalars.Block042.entry 0) (Scalars.Block042.checked 0) zlow (by rw [show (Scalars.Block042.entry 0).lo = ((1551/2500) : ℚ) by rfl, show (Scalars.Block042.entry 0).hi = ((787/1250) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 10) : Ray).knot = (.site 5) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block042.entry 0).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 0).y = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 0).lo = ((1551/2500) : ℚ) by rfl, show (Scalars.Block042.entry 0).hi = ((787/1250) : ℚ) by rfl, show (Scalars.Block042.entry 0).first = ((49979117/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 0).last = ((49979117/50000000) : ℚ) by rfl, show min ((49979117/50000000) : ℚ) ((49979117/50000000) : ℚ) = ((49979117/50000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block006.t10 H]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(12,(104641/4000)), (22,(7812129/500000)), (120,-1)], (321589/500000)⟩ := by
  rw [Advance.paid_iff]
  change ((((104641/4000) : ℚ) : ℝ)*P.X 6+((((7812129/500000) : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))≤(((321589/500000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 6 false 36
  change (((-321589/500000) : ℚ) : ℝ)+(((7812129/500000) : ℚ) : ℝ)*P.arc 6+(((104641/4000) : ℚ) : ℝ)*P.X 6≤(Ray.rad (P:=P) (.inner 12)) at h
  push_cast at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(12,(8362173/200000)), (22,(10042263/500000)), (120,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 6+((((10042263/500000) : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 6 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 6+(((8362173/200000) : ℚ) : ℝ)*P.X 6≤(Ray.rad (P:=P) (.inner 12)) at h
  push_cast at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(11,(8174997/200000)), (21,(16911481/1000000)), (120,-1)], (1677499/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8174997/200000) : ℚ) : ℝ)*P.Y 5+((((16911481/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))≤(((1677499/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 6 true 29
  change (((-1677499/1000000) : ℚ) : ℝ)+(((16911481/1000000) : ℚ) : ℝ)*P.arc 5+(((8174997/200000) : ℚ) : ℝ)*P.Y 5≤(Ray.rad (P:=P) (.inner 12)) at h
  push_cast at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(-8271966439/16450000000)), (1,(-8271966439/16450000000)), (2,(-8271966439/16450000000)), (3,(-8271966439/16450000000)), (4,(-8271966439/8225000000)), (5,(-8271966439/8225000000)), (6,(-24815899317/16450000000)), (7,(-24815899317/16450000000)), (8,(-8271966439/4112500000)), (9,(-8271966439/4112500000)), (10,(-8271966439/3290000000)), (11,(-8271966439/3290000000)), (12,(8271966439/16450000000)), (13,(8271966439/16450000000)), (66,(1617619/6250000)), (67,(48296291/50000000)), (120,(46983437/50000000))], (-163147941436397/164500000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-8271966439/16450000000) : ℚ) : ℝ)*P.X 0+((((-8271966439/16450000000) : ℚ) : ℝ)*P.Y 0+((((-8271966439/16450000000) : ℚ) : ℝ)*P.X 1+((((-8271966439/16450000000) : ℚ) : ℝ)*P.Y 1+((((-8271966439/8225000000) : ℚ) : ℝ)*P.X 2+((((-8271966439/8225000000) : ℚ) : ℝ)*P.Y 2+((((-24815899317/16450000000) : ℚ) : ℝ)*P.X 3+((((-24815899317/16450000000) : ℚ) : ℝ)*P.Y 3+((((-8271966439/4112500000) : ℚ) : ℝ)*P.X 4+((((-8271966439/4112500000) : ℚ) : ℝ)*P.Y 4+((((-8271966439/3290000000) : ℚ) : ℝ)*P.X 5+((((-8271966439/3290000000) : ℚ) : ℝ)*P.Y 5+((((8271966439/16450000000) : ℚ) : ℝ)*P.X 6+((((8271966439/16450000000) : ℚ) : ℝ)*P.Y 6+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).2+(((46983437/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))))))))))))))≤(((-163147941436397/164500000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase12 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 12))∈Set.Icc (9443/12500) (7639/10000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨28,by decide⟩
  change (Ray.rad (P:=P) (.inner 12))∈Set.Icc (((176751/100000) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (176751/100000)≤(Ray.rad (P:=P) (.inner 12)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 12) (Scalars.Block042.entry 1) (Scalars.Block042.checked 1) zlow (by rw [show (Scalars.Block042.entry 1).lo = ((9443/12500) : ℚ) by rfl, show (Scalars.Block042.entry 1).hi = ((7639/10000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 12) : Ray).knot = (.site 6) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block042.entry 1).x = ((-1617619/6250000) : ℚ) by rfl, show (Scalars.Block042.entry 1).y = ((-48296291/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 1).lo = ((9443/12500) : ℚ) by rfl, show (Scalars.Block042.entry 1).hi = ((7639/10000) : ℚ) by rfl, show (Scalars.Block042.entry 1).first = ((47825839/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 1).last = ((46983437/50000000) : ℚ) by rfl, show min ((47825839/50000000) : ℚ) ((46983437/50000000) : ℚ) = ((46983437/50000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block006.t12 H]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(-6338074831/65800000000)), (1,(-6338074831/65800000000)), (2,(-6338074831/65800000000)), (3,(-6338074831/65800000000)), (4,(-6338074831/32900000000)), (5,(-6338074831/32900000000)), (6,(-19014224493/65800000000)), (7,(-19014224493/65800000000)), (8,(-6338074831/16450000000)), (9,(-6338074831/16450000000)), (10,(-6338074831/13160000000)), (11,(-6338074831/13160000000)), (12,(6338074831/65800000000)), (13,(6338074831/65800000000)), (67,(99999999/100000000)), (120,(99618861/100000000))], (-125005639331813/658000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-6338074831/65800000000) : ℚ) : ℝ)*P.X 0+((((-6338074831/65800000000) : ℚ) : ℝ)*P.Y 0+((((-6338074831/65800000000) : ℚ) : ℝ)*P.X 1+((((-6338074831/65800000000) : ℚ) : ℝ)*P.Y 1+((((-6338074831/32900000000) : ℚ) : ℝ)*P.X 2+((((-6338074831/32900000000) : ℚ) : ℝ)*P.Y 2+((((-19014224493/65800000000) : ℚ) : ℝ)*P.X 3+((((-19014224493/65800000000) : ℚ) : ℝ)*P.Y 3+((((-6338074831/16450000000) : ℚ) : ℝ)*P.X 4+((((-6338074831/16450000000) : ℚ) : ℝ)*P.Y 4+((((-6338074831/13160000000) : ℚ) : ℝ)*P.X 5+((((-6338074831/13160000000) : ℚ) : ℝ)*P.Y 5+((((6338074831/65800000000) : ℚ) : ℝ)*P.X 6+((((6338074831/65800000000) : ℚ) : ℝ)*P.Y 6+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2+(((99618861/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12)))))))))))))))))≤(((-125005639331813/658000000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase12 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 12))∈Set.Icc (9443/12500) (7639/10000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨28,by decide⟩
  change (Ray.rad (P:=P) (.inner 12))∈Set.Icc (((176751/100000) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (176751/100000)≤(Ray.rad (P:=P) (.inner 12)) := by linarith only [rbox.1]
  have h := AngularSector.affine H (.inner 12) (Scalars.Block042.entry 2) (Scalars.Block042.checked 2) zlow (by rw [show (Scalars.Block042.entry 2).lo = ((9443/12500) : ℚ) by rfl, show (Scalars.Block042.entry 2).hi = ((7639/10000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 12) : Ray).knot = (.site 6) by decide] at h
  dsimp only [AngularSector.intercept, AngularSector.slope] at h
  rw [show (Scalars.Block042.entry 2).x = (0 : ℚ) by rfl, show (Scalars.Block042.entry 2).y = ((-99999999/100000000) : ℚ) by rfl, show (Scalars.Block042.entry 2).lo = ((9443/12500) : ℚ) by rfl, show (Scalars.Block042.entry 2).hi = ((7639/10000) : ℚ) by rfl, show (Scalars.Block042.entry 2).first = ((9994159/10000000) : ℚ) by rfl, show (Scalars.Block042.entry 2).last = ((99618861/100000000) : ℚ) by rfl, show min ((9994159/10000000) : ℚ) ((99618861/100000000) : ℚ) = ((99618861/100000000) : ℚ) by norm_num] at h
  norm_num [Ray.phase] at h
  linarith only [h,Frame.Block006.t12 H]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(14,(62985577/1000000)), (23,(428973/25000)), (122,-1)], (3234813/1000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((62985577/1000000) : ℚ) : ℝ)*P.X 7+((((428973/25000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))≤(((3234813/1000000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 7 false 22
  change (((-3234813/1000000) : ℚ) : ℝ)+(((428973/25000) : ℚ) : ℝ)*P.arc 7+(((62985577/1000000) : ℚ) : ℝ)*P.X 7≤(Ray.rad (P:=P) (.inner 14)) at h
  push_cast at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(13,(8362173/200000)), (22,(10042263/500000)), (122,-1)], (37707/20000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 6+((((10042263/500000) : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := Entrance.shell_support P 7 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 6+(((8362173/200000) : ℚ) : ℝ)*P.Y 6≤(Ray.rad (P:=P) (.inner 14)) at h
  push_cast at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(58,(-99999999/100000000)), (74,(99999999/100000000)), (130,-2)], 0⟩ := by
  rw [Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((-2 : ℚ) : ℝ)*Faces.chord P 4 8))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-99999999/100000000),0) (by norm_num [sqNorm] : sqNorm ((-99999999/100000000),0)≤1) 4 8
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(62,(-35355339/50000000)), (63,(-35355339/50000000)), (74,(35355339/50000000)), (75,(35355339/50000000)), (132,-2)], 0⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((-2 : ℚ) : ℝ)*Faces.chord P 5 8))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) 5 8
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(67,(-99999999/100000000)), (75,(99999999/100000000)), (134,-2)], 0⟩ := by
  rw [Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((-2 : ℚ) : ℝ)*Faces.chord P 6 8))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) 6 8
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(37,1), (131,1), (133,1)], 1⟩ := by
  rw [Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*Faces.angle P 4 5+(((1 : ℚ) : ℝ)*Faces.angle P 4 8+((1 : ℚ) : ℝ)*Faces.angle P 5 8))≤((1 : ℚ) : ℝ)
  push_cast
  have h := closed_triangle H (a:=4) (b:=5) (c:=8) (by decide +kernel) (by decide) (by decide) (by decide)
  rw [Faces.angle_swap P 8 4] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(39,1), (133,1), (135,1)], 1⟩ := by
  rw [Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*Faces.angle P 5 6+(((1 : ℚ) : ℝ)*Faces.angle P 5 8+((1 : ℚ) : ℝ)*Faces.angle P 6 8))≤((1 : ℚ) : ℝ)
  push_cast
  have h := closed_triangle H (a:=5) (b:=6) (c:=8) (by decide +kernel) (by decide) (by decide) (by decide)
  rw [Faces.angle_swap P 8 5] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(36,1), (37,(-398601/200000))], (212479/1000000)⟩ := by
  rw [Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*Faces.chord P 4 5+(((-398601/200000) : ℚ) : ℝ)*Faces.angle P 4 5)≤(((212479/1000000) : ℚ) : ℝ)
  push_cast
  have h := Faces.sine_price P 12 (chord_box H (.central 5) 4 5 (by decide) (by decide))
  change ((1 : ℚ) : ℝ)*Faces.chord P 4 5-(((398601/200000) : ℚ) : ℝ)*Faces.angle P 4 5≤(((212479/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(38,1), (39,(-398601/200000))], (212479/1000000)⟩ := by
  rw [Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*Faces.chord P 5 6+(((-398601/200000) : ℚ) : ℝ)*Faces.angle P 5 6)≤(((212479/1000000) : ℚ) : ℝ)
  push_cast
  have h := Faces.sine_price P 12 (chord_box H (.central 6) 5 6 (by decide) (by decide))
  change ((1 : ℚ) : ℝ)*Faces.chord P 5 6-(((398601/200000) : ℚ) : ℝ)*Faces.angle P 5 6≤(((212479/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Replay.pays (coordinates H Frame.Block006.cols) data := by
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
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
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
  · exact row_26 H prior
  · exact row_27 H prior
  · exact row_28 H
  · exact row_29 H
  · exact row_30 H
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H prior
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H
  · exact row_37 H prior
  · exact row_38 H prior
  · exact row_39 H
  · exact row_40 H
  · exact row_41 H
  · exact row_42 H
  · exact row_43 H
  · exact row_44 H
  · exact row_45 H
  · exact row_46 H
  · exact row_47 H

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block074
