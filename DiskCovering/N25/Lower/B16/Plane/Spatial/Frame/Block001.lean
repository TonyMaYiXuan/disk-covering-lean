module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Model
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
open Root (radius)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.Exact.LinearCertificate
open scoped BigOperators

def cols : Array Column := #[
  (Column.half 0), (Column.half 1), (Column.half 2), (Column.half 3), (Column.half 4), (Column.half 5), (Column.half 6), (Column.half 7), (Column.half 8), (Column.half 9),
  (Column.half 10), (Column.half 11), (Column.half 12), (Column.half 13), (Column.scalar ((-1/12))), (Column.scalar ((-1/12))), (Column.arc 1), (Column.arc 2), (Column.arc 3), (Column.arc 4),
  (Column.arc 5), (Column.arc 6), (Column.arc 7), (Column.chord 0 1), (Column.angle 0 1), (Column.chord 0 2), (Column.angle 0 2), (Column.chord 0 6), (Column.angle 0 6), (Column.chord 0 7),
  (Column.angle 0 7), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.x (.site 0)), (Column.y (.site 0)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 1)), (Column.y (.site 1)), (Column.x (.witness (.outer 1))),
  (Column.y (.witness (.outer 1))), (Column.x (.site 2)), (Column.y (.site 2)), (Column.x (.witness (.outer 2))), (Column.y (.witness (.outer 2))), (Column.x (.site 3)), (Column.y (.site 3)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 4)),
  (Column.y (.site 4)), (Column.x (.witness (.outer 4))), (Column.y (.witness (.outer 4))), (Column.x (.site 5)), (Column.y (.site 5)), (Column.x (.witness (.outer 5))), (Column.y (.witness (.outer 5))), (Column.x (.site 6)), (Column.y (.site 6)), (Column.x (.witness (.outer 6))),
  (Column.y (.witness (.outer 6))), (Column.x (.site 7)), (Column.y (.site 7)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 8)), (Column.y (.site 8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)),
  (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.witness (.central 5))), (Column.y (.witness (.central 5))), (Column.x (.witness (.central 6))),
  (Column.y (.witness (.central 6))), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)),
  (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 9)), (Column.y (.site 9)), (Column.radius (.inner 0)), (Column.scalar ((52170737652378/23914631173811))), (Column.radius (.inner 2)),
  (Column.radius (.inner 3)), (Column.radius (.inner 4)), (Column.radius (.inner 5)), (Column.radius (.inner 6)), (Column.scalar ((52170737652378/23914631173811))), (Column.radius (.inner 8)), (Column.radius (.inner 9)), (Column.radius (.inner 10)), (Column.radius (.inner 11)), (Column.radius (.inner 12)),
  (Column.radius (.inner 13)), (Column.radius (.inner 14)), (Column.scalar ((52170737652378/23914631173811))), (Column.chord 0 8), (Column.angle 0 8), (Column.chord 2 8), (Column.angle 2 8), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.chord 6 8), (Column.angle 6 8), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar ((-113/6250))), (Column.scalar ((-2105303/78125000))), (Column.scalar ((623/50000))), (Column.scalar ((2321597825530821/85409397049325000))), (Column.scalar ((1699/20000))),
  (Column.product (.inner 2)), (Column.scalar ((1561/10000))), (Column.product (.inner 3)), (Column.scalar ((21257/100000))), (Column.product (.inner 4)), (Column.scalar ((14101/50000))), (Column.scalar ((367829785818091089/597865779345275000))), (Column.scalar ((17493/50000))), (Column.product (.inner 6)), (Column.scalar ((4203/10000))),
  (Column.scalar ((923983317/1000000000))), (Column.scalar ((48303/100000))), (Column.scalar ((246683421/312500000))), (Column.scalar ((3459/6250))), (Column.product (.inner 9)), (Column.scalar ((7723/12500))), (Column.product (.inner 10)), (Column.scalar ((34589/50000))), (Column.scalar ((902266822329051321/597865779345275000))), (Column.scalar ((37563/50000))),
  (Column.product (.inner 12)), (Column.scalar ((81097/100000))), (Column.scalar ((447574343/250000000))), (Column.scalar ((21899/25000))), (Column.product (.inner 14)), (Column.scalar ((2353/2500))), (Column.scalar ((61378872848022717/29893288967263750))), (Column.scalar ((1051/10000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((79965722636324639/239146311738110000))),
  (Column.scalar ((333331/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((6666620000000/23914631173811))), (Column.scalar ((333331/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((6666620000000/23914631173811))),
  (Column.scalar ((11551/50000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((878862095311309139/1195731558690550000))), (Column.scalar ((962931/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((19258620000000/23914631173811))), (Column.scalar ((962931/5000000))), (Column.scalar (-5)),
  (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((19258620000000/23914631173811))), (Column.scalar ((3693/10000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((280983267075115977/239146311738110000))), (Column.scalar ((1654331/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))),
  (Column.scalar ((4726660000000/3416375881973))), (Column.scalar ((1654331/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((4726660000000/3416375881973))), (Column.scalar ((12561/25000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((955708317825760029/597865779345275000))), (Column.scalar ((2320031/5000000))),
  (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((6628660000000/3416375881973))), (Column.scalar ((2320031/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((6628660000000/3416375881973))), (Column.scalar ((32039/50000))),
  (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((348242733117467053/170818794098650000))), (Column.scalar ((3011731/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((60234620000000/23914631173811))), (Column.scalar ((3011731/5000000))), (Column.scalar (-5)), (Column.scalar (-5)),
  (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((60234620000000/23914631173811))), (Column.scalar ((75997/100000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((5782259774683885433/2391463117381100000))), (Column.scalar ((3607681/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((10307660000000/3416375881973))),
  (Column.scalar ((3607681/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((10307660000000/3416375881973))), (Column.phase (.outer)), (Column.radius (.outer)), (Column.product (.outer)), (Column.scalar ((-384869/5000000))), (Column.scalar (-5)),
  (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((-7697380000000/23914631173811))), (Column.scalar ((-384869/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((-7697380000000/23914631173811))), (Column.chord 0 9), (Column.angle 0 9),
  (Column.chord 1 9), (Column.angle 1 9), (Column.chord 7 9), (Column.angle 7 9)]
def before : Array Limit := #[
  ⟨(Column.phase (.inner 0)), (-113/6250), (113/6250)⟩,
  ⟨(Column.phase (.inner 1)), (623/50000), (147/2500)⟩,
  ⟨(Column.phase (.inner 2)), (1699/20000), (3101/25000)⟩,
  ⟨(Column.phase (.inner 3)), (1561/10000), (18903/100000)⟩,
  ⟨(Column.phase (.inner 4)), (21257/100000), (12437/50000)⟩,
  ⟨(Column.phase (.inner 5)), (14101/50000), (15411/50000)⟩,
  ⟨(Column.phase (.inner 6)), (17493/50000), (4777/12500)⟩,
  ⟨(Column.phase (.inner 7)), (4203/10000), (2791/6250)⟩,
  ⟨(Column.phase (.inner 8)), (48303/100000), (51697/100000)⟩,
  ⟨(Column.phase (.inner 9)), (3459/6250), (5797/10000)⟩,
  ⟨(Column.phase (.inner 10)), (7723/12500), (32507/50000)⟩,
  ⟨(Column.phase (.inner 11)), (34589/50000), (35899/50000)⟩,
  ⟨(Column.phase (.inner 12)), (37563/50000), (78743/100000)⟩,
  ⟨(Column.phase (.inner 13)), (81097/100000), (8439/10000)⟩,
  ⟨(Column.phase (.inner 14)), (21899/25000), (18301/20000)⟩,
  ⟨(Column.phase (.inner 15)), (2353/2500), (49377/50000)⟩,
  ⟨(Column.radius (.inner 0)), (118429/100000), (18631/12500)⟩,
  ⟨(Column.radius (.inner 1)), (109077/50000), (251323/100000)⟩,
  ⟨(Column.radius (.inner 2)), (39613/25000), (2669/1000)⟩,
  ⟨(Column.radius (.inner 3)), (5519/2500), (277569/100000)⟩,
  ⟨(Column.radius (.inner 4)), (151093/100000), (38589/20000)⟩,
  ⟨(Column.radius (.inner 5)), (109077/50000), (126099/50000)⟩,
  ⟨(Column.radius (.inner 6)), (83057/50000), (227979/100000)⟩,
  ⟨(Column.radius (.inner 7)), (219839/100000), (136043/50000)⟩,
  ⟨(Column.radius (.inner 8)), (5107/3125), (22329/10000)⟩,
  ⟨(Column.radius (.inner 9)), (219839/100000), (136043/50000)⟩,
  ⟨(Column.radius (.inner 10)), (83057/50000), (227979/100000)⟩,
  ⟨(Column.radius (.inner 11)), (109077/50000), (126099/50000)⟩,
  ⟨(Column.radius (.inner 12)), (151093/100000), (38589/20000)⟩,
  ⟨(Column.radius (.inner 13)), (5519/2500), (55349/20000)⟩,
  ⟨(Column.radius (.inner 14)), (158453/100000), (66553/25000)⟩,
  ⟨(Column.radius (.inner 15)), (109077/50000), (251323/100000)⟩,
  ⟨(Column.chord 0 1), (42887/100000), (44169/50000)⟩,
  ⟨(Column.chord 0 2), (89113/100000), 1⟩,
  ⟨(Column.chord 0 6), (89113/100000), 1⟩,
  ⟨(Column.chord 0 7), (42887/100000), (43481/50000)⟩,
  ⟨(Column.chord 1 2), (55019/100000), (99633/100000)⟩,
  ⟨(Column.chord 2 3), (29147/50000), (94073/100000)⟩,
  ⟨(Column.chord 3 4), (62197/100000), (95477/100000)⟩,
  ⟨(Column.chord 4 5), (62197/100000), (95477/100000)⟩,
  ⟨(Column.chord 5 6), (29147/50000), (11759/12500)⟩,
  ⟨(Column.chord 6 7), (55019/100000), (24899/25000)⟩]
def after : Array Limit := #[
  ]
set_option maxHeartbeats 600000 in
def lower : Array ℚ := #[
  (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12),
  (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811),
  (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811),
  (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, (-113/6250), (-2105303/78125000), (623/50000), (2321597825530821/85409397049325000), (1699/20000),
  (67302487/500000000), (1561/10000), (8615159/25000000), (21257/100000), (3211783901/10000000000), (14101/50000), (367829785818091089/597865779345275000), (17493/50000), (1452916101/2500000000), (4203/10000),
  (923983317/1000000000), (48303/100000), (246683421/312500000), (3459/6250), (760423101/625000000), (7723/12500), (641449211/625000000), (34589/50000), (902266822329051321/597865779345275000), (37563/50000),
  (5675506359/5000000000), (81097/100000), (447574343/250000000), (21899/25000), (3469962247/2500000000), (2353/2500), (61378872848022717/29893288967263750), (1051/10000), (76085368826189/23914631173811), (79965722636324639/239146311738110000),
  (333331/5000000), -5, -5, (100000000000000/23914631173811), (6666620000000/23914631173811), (333331/5000000), -5, -5, (100000000000000/23914631173811), (6666620000000/23914631173811),
  (11551/50000), (76085368826189/23914631173811), (878862095311309139/1195731558690550000), (962931/5000000), -5, -5, (100000000000000/23914631173811), (19258620000000/23914631173811), (962931/5000000), -5,
  -5, (100000000000000/23914631173811), (19258620000000/23914631173811), (3693/10000), (76085368826189/23914631173811), (280983267075115977/239146311738110000), (1654331/5000000), -5, -5, (100000000000000/23914631173811),
  (4726660000000/3416375881973), (1654331/5000000), -5, -5, (100000000000000/23914631173811), (4726660000000/3416375881973), (12561/25000), (76085368826189/23914631173811), (955708317825760029/597865779345275000), (2320031/5000000),
  -5, -5, (100000000000000/23914631173811), (6628660000000/3416375881973), (2320031/5000000), -5, -5, (100000000000000/23914631173811), (6628660000000/3416375881973), (32039/50000),
  (76085368826189/23914631173811), (348242733117467053/170818794098650000), (3011731/5000000), -5, -5, (100000000000000/23914631173811), (60234620000000/23914631173811), (3011731/5000000), -5, -5,
  (100000000000000/23914631173811), (60234620000000/23914631173811), (75997/100000), (76085368826189/23914631173811), (5782259774683885433/2391463117381100000), (3607681/5000000), -5, -5, (100000000000000/23914631173811), (10307660000000/3416375881973),
  (3607681/5000000), -5, -5, (100000000000000/23914631173811), (10307660000000/3416375881973), (-1927/50000), (76085368826189/23914631173811), (-3854000000000/23914631173811), (-384869/5000000), -5,
  -5, (100000000000000/23914631173811), (-7697380000000/23914631173811), (-384869/5000000), -5, -5, (100000000000000/23914631173811), (-7697380000000/23914631173811), 0, 0,
  0, 0, 0, 0]
set_option maxHeartbeats 600000 in
def upper : Array ℚ := #[
  (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12),
  (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (192169/2500000), (192169/2500000), (192169/2500000), (192169/2500000),
  (192169/2500000), (192169/2500000), (192169/2500000), 1, (1/2), 1, (1/2), 1, (1/2), 1,
  (1/2), 1, (1/2), 1, (1/2), 1, (1/2), 1, (1/2), 1,
  (1/2), 1, (1/2), 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, (18631/12500), (251323/100000), (2669/1000),
  (277569/100000), (38589/20000), (126099/50000), (227979/100000), (136043/50000), (22329/10000), (136043/50000), (227979/100000), (126099/50000), (38589/20000),
  (55349/20000), (66553/25000), (251323/100000), 1, (1/2), 1, (1/2), 1, (1/2), 1,
  (1/2), 1, (1/2), 1, (1/2), (1/2), (1/2), (1/2), (1/2), (1/2),
  (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2),
  (1/2), (1/2), (1/2), (1/2), (1/2), (113/6250), (2105303/78125000), (147/2500), (36944481/250000000), (3101/25000),
  (8276569/25000000), (18903/100000), (5246886807/10000000000), (12437/50000), (479931393/1000000000), (15411/50000), (1943311689/2500000000), (4777/12500), (1089055683/1250000000), (2791/6250),
  (379696013/312500000), (51697/100000), (1154342313/1000000000), (5797/10000), (788641271/500000000), (32507/50000), (7410913353/5000000000), (35899/50000), (4526828001/2500000000), (78743/100000),
  (3038613627/2000000000), (8439/10000), (467090211/200000000), (18301/20000), (1217986453/500000000), (49377/50000), (12409575771/5000000000), (24003/100000), (100000000000000/23914631173811), (3429000000000/3416375881973),
  (1392319/5000000), 5, 5, (100000000000000/23914631173811), (27846380000000/23914631173811), (1392319/5000000), 5, 5, (100000000000000/23914631173811), (27846380000000/23914631173811),
  (17961/50000), (100000000000000/23914631173811), (35922000000000/23914631173811), (1988269/5000000), 5, 5, (100000000000000/23914631173811), (39765380000000/23914631173811), (1988269/5000000), 5,
  5, (100000000000000/23914631173811), (39765380000000/23914631173811), (12439/25000), (100000000000000/23914631173811), (7108000000000/3416375881973), (2679969/5000000), 5, 5, (100000000000000/23914631173811),
  (53599380000000/23914631173811), (2679969/5000000), 5, 5, (100000000000000/23914631173811), (53599380000000/23914631173811), (6307/10000), (100000000000000/23914631173811), (9010000000000/3416375881973), (3345669/5000000),
  5, 5, (100000000000000/23914631173811), (66913380000000/23914631173811), (3345669/5000000), 5, 5, (100000000000000/23914631173811), (66913380000000/23914631173811), (38449/50000),
  (100000000000000/23914631173811), (76898000000000/23914631173811), (4037069/5000000), 5, 5, (100000000000000/23914631173811), (80741380000000/23914631173811), (4037069/5000000), 5, 5,
  (100000000000000/23914631173811), (80741380000000/23914631173811), (8949/10000), (100000000000000/23914631173811), (89490000000000/23914631173811), (4666669/5000000), 5, 5, (100000000000000/23914631173811), (13333340000000/3416375881973),
  (4666669/5000000), 5, 5, (100000000000000/23914631173811), (13333340000000/3416375881973), (549/5000), (100000000000000/23914631173811), (10980000000000/23914631173811), (741169/5000000), 5,
  5, (100000000000000/23914631173811), (14823380000000/23914631173811), (741169/5000000), 5, 5, (100000000000000/23914631173811), (14823380000000/23914631173811), 1, (1/2),
  1, (1/2), 1, (1/2)]
def targets : List Row := [
  ⟨#[], (-15915507/250000000000)⟩]
def other : Limit := ⟨(Column.phase (.outer)), (-1927/50000), (549/5000)⟩
def origins : Array Origin := #[
  (Origin.half 0), (Origin.half 1), (Origin.half 2), (Origin.half 3), (Origin.half 4), (Origin.half 5),
  (Origin.half 6), (Origin.half 7), (Origin.half 8), (Origin.half 9), (Origin.half 10), (Origin.half 11),
  (Origin.half 12), (Origin.half 13), (Origin.scalar ((-1/12))), (Origin.scalar ((-1/12))), (Origin.arc 1), (Origin.arc 2),
  (Origin.arc 3), (Origin.arc 4), (Origin.arc 5), (Origin.arc 6), (Origin.arc 7), (Origin.edge 0 1 (.central 0)),
  (Origin.angle 0 1), (Origin.edge 0 2 (.central 0)), (Origin.angle 0 2), (Origin.edge 0 6 (.central 2)), (Origin.angle 0 6), (Origin.edge 0 7 (.central 2)),
  (Origin.angle 0 7), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.coord (.site 0) true), (Origin.coord (.site 0) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 1) true),
  (Origin.coord (.site 1) false), (Origin.coord (.witness (.outer 1)) true), (Origin.coord (.witness (.outer 1)) false), (Origin.coord (.site 2) true), (Origin.coord (.site 2) false), (Origin.coord (.witness (.outer 2)) true),
  (Origin.coord (.witness (.outer 2)) false), (Origin.coord (.site 3) true), (Origin.coord (.site 3) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 4) true),
  (Origin.coord (.site 4) false), (Origin.coord (.witness (.outer 4)) true), (Origin.coord (.witness (.outer 4)) false), (Origin.coord (.site 5) true), (Origin.coord (.site 5) false), (Origin.coord (.witness (.outer 5)) true),
  (Origin.coord (.witness (.outer 5)) false), (Origin.coord (.site 6) true), (Origin.coord (.site 6) false), (Origin.coord (.witness (.outer 6)) true), (Origin.coord (.witness (.outer 6)) false), (Origin.coord (.site 7) true),
  (Origin.coord (.site 7) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 8) true), (Origin.coord (.site 8) false), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.witness (.central 5)) true), (Origin.coord (.witness (.central 5)) false), (Origin.coord (.witness (.central 6)) true),
  (Origin.coord (.witness (.central 6)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 9) true), (Origin.coord (.site 9) false), (Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)),
  (Origin.scalar ((52170737652378/23914631173811))), (Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)), (Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)), (Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)), (Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)), (Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)),
  (Origin.scalar ((52170737652378/23914631173811))), (Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)), (Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)), (Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)), (Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)), (Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)),
  (Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)), (Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)), (Origin.scalar ((52170737652378/23914631173811))), (Origin.edge 0 8 (.central 1)), (Origin.angle 0 8), (Origin.edge 2 8 (.central 1)),
  (Origin.angle 2 8), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.edge 6 8 (.central 3)), (Origin.angle 6 8), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar ((-113/6250))),
  (Origin.scalar ((-2105303/78125000))), (Origin.scalar ((623/50000))), (Origin.scalar ((2321597825530821/85409397049325000))), (Origin.scalar ((1699/20000))), (Origin.product (.inner 2) (Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)) (Origin.previous 2)), (Origin.scalar ((1561/10000))),
  (Origin.product (.inner 3) (Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)) (Origin.previous 3)), (Origin.scalar ((21257/100000))), (Origin.product (.inner 4) (Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)) (Origin.previous 4)), (Origin.scalar ((14101/50000))), (Origin.scalar ((367829785818091089/597865779345275000))), (Origin.scalar ((17493/50000))),
  (Origin.product (.inner 6) (Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)) (Origin.previous 6)), (Origin.scalar ((4203/10000))), (Origin.scalar ((923983317/1000000000))), (Origin.scalar ((48303/100000))), (Origin.scalar ((246683421/312500000))), (Origin.scalar ((3459/6250))),
  (Origin.product (.inner 9) (Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)) (Origin.previous 9)), (Origin.scalar ((7723/12500))), (Origin.product (.inner 10) (Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)) (Origin.previous 10)), (Origin.scalar ((34589/50000))), (Origin.scalar ((902266822329051321/597865779345275000))), (Origin.scalar ((37563/50000))),
  (Origin.product (.inner 12) (Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)) (Origin.previous 12)), (Origin.scalar ((81097/100000))), (Origin.scalar ((447574343/250000000))), (Origin.scalar ((21899/25000))), (Origin.product (.inner 14) (Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)) (Origin.previous 14)), (Origin.scalar ((2353/2500))),
  (Origin.scalar ((61378872848022717/29893288967263750))), (Origin.scalar ((1051/10000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((79965722636324639/239146311738110000))), (Origin.scalar ((333331/5000000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((6666620000000/23914631173811))), (Origin.scalar ((333331/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((6666620000000/23914631173811))), (Origin.scalar ((11551/50000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((878862095311309139/1195731558690550000))), (Origin.scalar ((962931/5000000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((19258620000000/23914631173811))), (Origin.scalar ((962931/5000000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((19258620000000/23914631173811))), (Origin.scalar ((3693/10000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((280983267075115977/239146311738110000))),
  (Origin.scalar ((1654331/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((4726660000000/3416375881973))), (Origin.scalar ((1654331/5000000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((4726660000000/3416375881973))), (Origin.scalar ((12561/25000))), (Origin.scalar ((76085368826189/23914631173811))),
  (Origin.scalar ((955708317825760029/597865779345275000))), (Origin.scalar ((2320031/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((6628660000000/3416375881973))),
  (Origin.scalar ((2320031/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((6628660000000/3416375881973))), (Origin.scalar ((32039/50000))),
  (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((348242733117467053/170818794098650000))), (Origin.scalar ((3011731/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((60234620000000/23914631173811))), (Origin.scalar ((3011731/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((60234620000000/23914631173811))),
  (Origin.scalar ((75997/100000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((5782259774683885433/2391463117381100000))), (Origin.scalar ((3607681/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((10307660000000/3416375881973))), (Origin.scalar ((3607681/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((10307660000000/3416375881973))), (Origin.extra), (Origin.radius (.outer)), (Origin.product (.outer) (Origin.radius (.outer)) (Origin.extra)), (Origin.scalar ((-384869/5000000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((-7697380000000/23914631173811))), (Origin.scalar ((-384869/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((-7697380000000/23914631173811))), (Origin.edge 0 9 (.outer 0)), (Origin.angle 0 9), (Origin.edge 1 9 (.outer 0)), (Origin.angle 1 9),
  (Origin.edge 7 9 (.outer 7)), (Origin.angle 7 9)]

theorem actual_check : (DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.check .seventeen before other cols lower upper) (origins) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16} {P : CatalogPlacement C hB} (H : Chart P .seventeen)

include H in
theorem t0 : theta P (Entrance.Family.gauge .seventeen) 0=((5/12) + (-5/6)*P.X 0 + (-5/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t0 H
include H in
theorem t1 : theta P (Entrance.Family.gauge .seventeen) 1=((5/12) + (1/6)*P.X 0 + (-5/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t1 H
include H in
theorem t2 : theta P (Entrance.Family.gauge .seventeen) 2=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t2 H
include H in
theorem t3 : theta P (Entrance.Family.gauge .seventeen) 3=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t3 H
include H in
theorem t4 : theta P (Entrance.Family.gauge .seventeen) 4=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t4 H
include H in
theorem t5 : theta P (Entrance.Family.gauge .seventeen) 5=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t5 H
include H in
theorem t6 : theta P (Entrance.Family.gauge .seventeen) 6=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t6 H
include H in
theorem t7 : theta P (Entrance.Family.gauge .seventeen) 7=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t7 H
include H in
theorem t8 : theta P (Entrance.Family.gauge .seventeen) 8=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t8 H
include H in
theorem t9 : theta P (Entrance.Family.gauge .seventeen) 9=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t9 H
include H in
theorem t10 : theta P (Entrance.Family.gauge .seventeen) 10=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t10 H
include H in
theorem t11 : theta P (Entrance.Family.gauge .seventeen) 11=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (-1/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t11 H
include H in
theorem t12 : theta P (Entrance.Family.gauge .seventeen) 12=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t12 H
include H in
theorem t13 : theta P (Entrance.Family.gauge .seventeen) 13=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t13 H
include H in
theorem t14 : theta P (Entrance.Family.gauge .seventeen) 14=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6 + 1*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t14 H
include H in
theorem t15 : theta P (Entrance.Family.gauge .seventeen) 15=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000.t15 H
theorem phase0 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 0))∈Set.Icc (((-113/6250) : ℚ) : ℝ) (((113/6250) : ℚ) : ℝ) :=
  prior ⟨0,by decide⟩
theorem phase1 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 1))∈Set.Icc (((623/50000) : ℚ) : ℝ) (((147/2500) : ℚ) : ℝ) :=
  prior ⟨1,by decide⟩
theorem phase2 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 2))∈Set.Icc (((1699/20000) : ℚ) : ℝ) (((3101/25000) : ℚ) : ℝ) :=
  prior ⟨2,by decide⟩
theorem phase3 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 3))∈Set.Icc (((1561/10000) : ℚ) : ℝ) (((18903/100000) : ℚ) : ℝ) :=
  prior ⟨3,by decide⟩
theorem phase4 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 4))∈Set.Icc (((21257/100000) : ℚ) : ℝ) (((12437/50000) : ℚ) : ℝ) :=
  prior ⟨4,by decide⟩
theorem phase5 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 5))∈Set.Icc (((14101/50000) : ℚ) : ℝ) (((15411/50000) : ℚ) : ℝ) :=
  prior ⟨5,by decide⟩
theorem phase6 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 6))∈Set.Icc (((17493/50000) : ℚ) : ℝ) (((4777/12500) : ℚ) : ℝ) :=
  prior ⟨6,by decide⟩
theorem phase7 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 7))∈Set.Icc (((4203/10000) : ℚ) : ℝ) (((2791/6250) : ℚ) : ℝ) :=
  prior ⟨7,by decide⟩
theorem phase8 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 8))∈Set.Icc (((48303/100000) : ℚ) : ℝ) (((51697/100000) : ℚ) : ℝ) :=
  prior ⟨8,by decide⟩
theorem phase9 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 9))∈Set.Icc (((3459/6250) : ℚ) : ℝ) (((5797/10000) : ℚ) : ℝ) :=
  prior ⟨9,by decide⟩
theorem phase10 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 10))∈Set.Icc (((7723/12500) : ℚ) : ℝ) (((32507/50000) : ℚ) : ℝ) :=
  prior ⟨10,by decide⟩
theorem phase11 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 11))∈Set.Icc (((34589/50000) : ℚ) : ℝ) (((35899/50000) : ℚ) : ℝ) :=
  prior ⟨11,by decide⟩
theorem phase12 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 12))∈Set.Icc (((37563/50000) : ℚ) : ℝ) (((78743/100000) : ℚ) : ℝ) :=
  prior ⟨12,by decide⟩
theorem phase13 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 13))∈Set.Icc (((81097/100000) : ℚ) : ℝ) (((8439/10000) : ℚ) : ℝ) :=
  prior ⟨13,by decide⟩
theorem phase14 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 14))∈Set.Icc (((21899/25000) : ℚ) : ℝ) (((18301/20000) : ℚ) : ℝ) :=
  prior ⟨14,by decide⟩
theorem phase15 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 15))∈Set.Icc (((2353/2500) : ℚ) : ℝ) (((49377/50000) : ℚ) : ℝ) :=
  prior ⟨15,by decide⟩
theorem other_actual (prior : Ready H before) : other.contains H := by
  change _≤Contraction.Owner.zeta H ∧ Contraction.Owner.zeta H≤_
  have u1:=abs_le.mp (exterior_turn H (by decide) 1 (by decide))
  have t1:=phase1 H prior
  change _≤theta P (Entrance.Family.gauge .seventeen) 1 ∧ theta P (Entrance.Family.gauge .seventeen) 1≤_ at t1
  norm_num [Contraction.Owner.wrap] at u1
  change (((-1927/50000) : ℚ) : ℝ)≤Contraction.Owner.zeta H ∧ Contraction.Owner.zeta H≤(((549/5000) : ℚ) : ℝ)
  constructor
  · linarith only [u1.1,t1.1]
  · linarith only [u1.2,t1.2]
theorem rad0 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 0))∈Set.Icc (((118429/100000) : ℚ) : ℝ) (((18631/12500) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .seventeen before other).col = Column.radius (.inner 0) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .seventeen before other).lo = ((118429/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .seventeen before other).hi = ((18631/12500)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad1 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 1))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) (((251323/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .seventeen before other).col = Column.radius (.inner 1) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .seventeen before other).hi = ((251323/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad2 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 2))∈Set.Icc (((39613/25000) : ℚ) : ℝ) (((2669/1000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .seventeen before other).col = Column.radius (.inner 2) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .seventeen before other).lo = ((39613/25000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .seventeen before other).hi = ((2669/1000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad3 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 3))∈Set.Icc (((5519/2500) : ℚ) : ℝ) (((277569/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .seventeen before other).col = Column.radius (.inner 3) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .seventeen before other).lo = ((5519/2500)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .seventeen before other).hi = ((277569/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad4 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 4))∈Set.Icc (((151093/100000) : ℚ) : ℝ) (((38589/20000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .seventeen before other).col = Column.radius (.inner 4) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .seventeen before other).lo = ((151093/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .seventeen before other).hi = ((38589/20000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad5 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 5))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) (((126099/50000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .seventeen before other).col = Column.radius (.inner 5) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .seventeen before other).hi = ((126099/50000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad6 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 6))∈Set.Icc (((83057/50000) : ℚ) : ℝ) (((227979/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .seventeen before other).col = Column.radius (.inner 6) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .seventeen before other).lo = ((83057/50000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .seventeen before other).hi = ((227979/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad7 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 7))∈Set.Icc (((219839/100000) : ℚ) : ℝ) (((136043/50000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .seventeen before other).col = Column.radius (.inner 7) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .seventeen before other).lo = ((219839/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .seventeen before other).hi = ((136043/50000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad8 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 8))∈Set.Icc (((5107/3125) : ℚ) : ℝ) (((22329/10000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .seventeen before other).col = Column.radius (.inner 8) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .seventeen before other).lo = ((5107/3125)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .seventeen before other).hi = ((22329/10000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad9 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 9))∈Set.Icc (((219839/100000) : ℚ) : ℝ) (((136043/50000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .seventeen before other).col = Column.radius (.inner 9) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .seventeen before other).lo = ((219839/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .seventeen before other).hi = ((136043/50000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad10 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 10))∈Set.Icc (((83057/50000) : ℚ) : ℝ) (((227979/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .seventeen before other).col = Column.radius (.inner 10) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .seventeen before other).lo = ((83057/50000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .seventeen before other).hi = ((227979/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad11 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 11))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) (((126099/50000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .seventeen before other).col = Column.radius (.inner 11) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .seventeen before other).hi = ((126099/50000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad12 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 12))∈Set.Icc (((151093/100000) : ℚ) : ℝ) (((38589/20000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .seventeen before other).col = Column.radius (.inner 12) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .seventeen before other).lo = ((151093/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .seventeen before other).hi = ((38589/20000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad13 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 13))∈Set.Icc (((5519/2500) : ℚ) : ℝ) (((55349/20000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .seventeen before other).col = Column.radius (.inner 13) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .seventeen before other).lo = ((5519/2500)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .seventeen before other).hi = ((55349/20000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad14 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 14))∈Set.Icc (((158453/100000) : ℚ) : ℝ) (((66553/25000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .seventeen before other).col = Column.radius (.inner 14) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .seventeen before other).lo = ((158453/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .seventeen before other).hi = ((66553/25000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad15 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 15))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) (((251323/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .seventeen before other).col = Column.radius (.inner 15) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .seventeen before other).hi = ((251323/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad31 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.outer))∈Set.Icc (((76085368826189/23914631173811) : ℚ) : ℝ) (((100000000000000/23914631173811) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.outer)) (by decide +kernel)
  have hcol : ((Origin.radius (.outer)).limit .seventeen before other).col = Column.radius (.outer) := by decide +kernel
  have hlo : ((Origin.radius (.outer)).limit .seventeen before other).lo = ((76085368826189/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.outer)).limit .seventeen before other).hi = ((100000000000000/23914631173811)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem phase31 (prior : Ready H before) :
    (Contraction.Ray.phase H .outer)∈Set.Icc (((-1927/50000) : ℚ) : ℝ) (((549/5000) : ℚ) : ℝ) :=
  other_actual H prior
theorem box (prior : Ready H before) (i : Fin lower.size) :
    (lower[i]:ℝ)≤coordinates H cols i.val ∧ coordinates H cols i.val≤(upper.getD i.val 0:ℝ) :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.sound H before other cols lower upper origins actual_check prior (other_actual H prior) i

end DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
