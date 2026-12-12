module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Model
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
open Root (radius)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.Exact.LinearCertificate
open scoped BigOperators

def cols : Array Column := #[
  (Column.half 0), (Column.half 1), (Column.half 2), (Column.half 3), (Column.half 4), (Column.half 5), (Column.half 6), (Column.half 7), (Column.half 8), (Column.half 9),
  (Column.half 10), (Column.half 11), (Column.half 12), (Column.half 13), (Column.half 14), (Column.half 15), (Column.arc 1), (Column.arc 2), (Column.arc 3), (Column.arc 4),
  (Column.arc 5), (Column.arc 6), (Column.arc 7), (Column.chord 0 1), (Column.angle 0 1), (Column.chord 0 2), (Column.angle 0 2), (Column.chord 0 6), (Column.angle 0 6), (Column.chord 0 7),
  (Column.angle 0 7), (Column.chord 1 2), (Column.angle 1 2), (Column.chord 2 3), (Column.angle 2 3), (Column.chord 3 4), (Column.angle 3 4), (Column.chord 4 5), (Column.angle 4 5), (Column.chord 5 6),
  (Column.angle 5 6), (Column.chord 6 7), (Column.angle 6 7), (Column.x (.site 0)), (Column.y (.site 0)), (Column.x (.witness (.outer 0))), (Column.y (.witness (.outer 0))), (Column.x (.site 1)), (Column.y (.site 1)), (Column.x (.witness (.outer 1))),
  (Column.y (.witness (.outer 1))), (Column.x (.site 2)), (Column.y (.site 2)), (Column.x (.witness (.outer 2))), (Column.y (.witness (.outer 2))), (Column.x (.site 3)), (Column.y (.site 3)), (Column.x (.witness (.outer 3))), (Column.y (.witness (.outer 3))), (Column.x (.site 4)),
  (Column.y (.site 4)), (Column.x (.witness (.outer 4))), (Column.y (.witness (.outer 4))), (Column.x (.site 5)), (Column.y (.site 5)), (Column.x (.witness (.outer 5))), (Column.y (.witness (.outer 5))), (Column.x (.site 6)), (Column.y (.site 6)), (Column.x (.witness (.outer 6))),
  (Column.y (.witness (.outer 6))), (Column.x (.site 7)), (Column.y (.site 7)), (Column.x (.witness (.outer 7))), (Column.y (.witness (.outer 7))), (Column.x (.site 8)), (Column.y (.site 8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.witness (.central 1))),
  (Column.y (.witness (.central 1))), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.witness (.central 3))), (Column.y (.witness (.central 3))), (Column.x (.witness (.central 4))), (Column.y (.witness (.central 4))), (Column.x (.witness (.central 5))), (Column.y (.witness (.central 5))), (Column.x (.witness (.central 6))),
  (Column.y (.witness (.central 6))), (Column.x (.witness (.central 7))), (Column.y (.witness (.central 7))), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)),
  (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 9)), (Column.y (.site 9)), (Column.radius (.inner 0)), (Column.radius (.inner 1)), (Column.radius (.inner 2)),
  (Column.radius (.inner 3)), (Column.radius (.inner 4)), (Column.radius (.inner 5)), (Column.radius (.inner 6)), (Column.radius (.inner 7)), (Column.radius (.inner 8)), (Column.radius (.inner 9)), (Column.radius (.inner 10)), (Column.radius (.inner 11)), (Column.radius (.inner 12)),
  (Column.radius (.inner 13)), (Column.radius (.inner 14)), (Column.radius (.inner 15)), (Column.chord 0 8), (Column.angle 0 8), (Column.chord 2 8), (Column.angle 2 8), (Column.chord 3 8), (Column.angle 3 8), (Column.chord 4 8),
  (Column.angle 4 8), (Column.chord 5 8), (Column.angle 5 8), (Column.chord 6 8), (Column.angle 6 8), (Column.scalar ((-3387/100000))), (Column.scalar ((-10161/100000))), (Column.scalar ((-931/100000))), (Column.product (.inner 1)), (Column.scalar ((6261/100000))),
  (Column.product (.inner 2)), (Column.phase (.inner 3)), (Column.product (.inner 3)), (Column.scalar ((10083/50000))), (Column.product (.inner 4)), (Column.phase (.inner 5)), (Column.product (.inner 5)), (Column.scalar ((33451/100000))), (Column.product (.inner 6)), (Column.scalar ((40223/100000))),
  (Column.product (.inner 7)), (Column.scalar ((4669/10000))), (Column.scalar ((18846823021204189/34163758819730000))), (Column.phase (.inner 9)), (Column.product (.inner 9)), (Column.scalar ((59807/100000))), (Column.product (.inner 10)), (Column.scalar ((533/800))), (Column.product (.inner 11)), (Column.scalar ((36457/50000))),
  (Column.product (.inner 12)), (Column.scalar ((15917/20000))), (Column.product (.inner 13)), (Column.scalar ((85729/100000))), (Column.product (.inner 14)), (Column.scalar ((46129/50000))), (Column.product (.inner 15)), (Column.scalar ((427/5000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((4641207498397529/17081879409865000))),
  (Column.scalar ((234831/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((4696620000000/23914631173811))), (Column.scalar ((234831/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((4696620000000/23914631173811))),
  (Column.scalar ((4387/20000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((333786513040491143/478292623476220000))), (Column.scalar ((904581/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((18091620000000/23914631173811))), (Column.scalar ((904581/5000000))), (Column.scalar (-5)),
  (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((18091620000000/23914631173811))), (Column.scalar ((35123/100000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((2672346409282236247/2391463117381100000))), (Column.scalar ((1563981/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))),
  (Column.scalar ((31279620000000/23914631173811))), (Column.scalar ((1563981/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((31279620000000/23914631173811))), (Column.scalar ((9661/20000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((735060748229811929/478292623476220000))), (Column.scalar ((2223081/5000000))),
  (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((6351660000000/3416375881973))), (Column.scalar ((2223081/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((6351660000000/3416375881973))), (Column.scalar ((2461/4000))),
  (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((187246092681251129/95658524695244000))), (Column.scalar ((2884081/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((57681620000000/23914631173811))), (Column.scalar ((2884081/5000000))), (Column.scalar (-5)), (Column.scalar (-5)),
  (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((57681620000000/23914631173811))), (Column.scalar ((14897/20000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((1133443739403737533/478292623476220000))), (Column.scalar ((3532081/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((10091660000000/3416375881973))),
  (Column.scalar ((3532081/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((10091660000000/3416375881973))), (Column.phase (.outer)), (Column.radius (.outer)), (Column.product (.outer)), (Column.scalar ((-493719/5000000))), (Column.scalar (-5)),
  (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((-9874380000000/23914631173811))), (Column.scalar ((-493719/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((-9874380000000/23914631173811))), (Column.chord 0 9), (Column.angle 0 9),
  (Column.chord 1 9), (Column.angle 1 9), (Column.chord 7 9), (Column.angle 7 9)]
def before : Array Limit := #[
  ⟨(Column.phase (.inner 0)), (-3387/100000), (3387/100000)⟩,
  ⟨(Column.phase (.inner 1)), (-931/100000), (3871/50000)⟩,
  ⟨(Column.phase (.inner 2)), (6261/100000), (14271/100000)⟩,
  ⟨(Column.phase (.inner 3)), (341/2500), (4083/20000)⟩,
  ⟨(Column.phase (.inner 4)), (10083/50000), (13543/50000)⟩,
  ⟨(Column.phase (.inner 5)), (5407/20000), (267/800)⟩,
  ⟨(Column.phase (.inner 6)), (33451/100000), (40193/100000)⟩,
  ⟨(Column.phase (.inner 7)), (40223/100000), (9319/20000)⟩,
  ⟨(Column.phase (.inner 8)), (4669/10000), (5331/10000)⟩,
  ⟨(Column.phase (.inner 9)), (10681/20000), (59777/100000)⟩,
  ⟨(Column.phase (.inner 10)), (59807/100000), (66549/100000)⟩,
  ⟨(Column.phase (.inner 11)), (533/800), (14593/20000)⟩,
  ⟨(Column.phase (.inner 12)), (36457/50000), (39917/50000)⟩,
  ⟨(Column.phase (.inner 13)), (15917/20000), (2159/2500)⟩,
  ⟨(Column.phase (.inner 14)), (85729/100000), (93739/100000)⟩,
  ⟨(Column.phase (.inner 15)), (46129/50000), (100931/100000)⟩]
def after : Array Limit := #[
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
  0, 0, 0, 0, 0, (-3387/100000), (-10161/100000), (-931/100000), (-931/25000), (6261/100000),
  (176911482662307987/2391463117381100000), (341/2500), (8895110769730449/29893288967263750), (10083/50000), (284906321623391061/1195731558690550000), (5407/20000), (141043589243203923/239146311738110000), (33451/100000), (945195017814544717/2391463117381100000), (40223/100000),
  (1049231790295800147/1195731558690550000), (4669/10000), (18846823021204189/34163758819730000), (10681/20000), (278617824432524709/239146311738110000), (59807/100000), (1689912960163656569/2391463117381100000), (533/800), (13903501584358737/9565852469524400), (36457/50000),
  (1030132873889117119/1195731558690550000), (15917/20000), (415200815606450313/239146311738110000), (85729/100000), (346052536043010049/341637588197300000), (46129/50000), (1203291978583272381/597865779345275000), (427/5000), (76085368826189/23914631173811), (4641207498397529/17081879409865000),
  (234831/5000000), -5, -5, (100000000000000/23914631173811), (4696620000000/23914631173811), (234831/5000000), -5, -5, (100000000000000/23914631173811), (4696620000000/23914631173811),
  (4387/20000), (76085368826189/23914631173811), (333786513040491143/478292623476220000), (904581/5000000), -5, -5, (100000000000000/23914631173811), (18091620000000/23914631173811), (904581/5000000), -5,
  -5, (100000000000000/23914631173811), (18091620000000/23914631173811), (35123/100000), (76085368826189/23914631173811), (2672346409282236247/2391463117381100000), (1563981/5000000), -5, -5, (100000000000000/23914631173811),
  (31279620000000/23914631173811), (1563981/5000000), -5, -5, (100000000000000/23914631173811), (31279620000000/23914631173811), (9661/20000), (76085368826189/23914631173811), (735060748229811929/478292623476220000), (2223081/5000000),
  -5, -5, (100000000000000/23914631173811), (6351660000000/3416375881973), (2223081/5000000), -5, -5, (100000000000000/23914631173811), (6351660000000/3416375881973), (2461/4000),
  (76085368826189/23914631173811), (187246092681251129/95658524695244000), (2884081/5000000), -5, -5, (100000000000000/23914631173811), (57681620000000/23914631173811), (2884081/5000000), -5, -5,
  (100000000000000/23914631173811), (57681620000000/23914631173811), (14897/20000), (76085368826189/23914631173811), (1133443739403737533/478292623476220000), (3532081/5000000), -5, -5, (100000000000000/23914631173811), (10091660000000/3416375881973),
  (3532081/5000000), -5, -5, (100000000000000/23914631173811), (10091660000000/3416375881973), (-6031/100000), (76085368826189/23914631173811), (-6031000000000/23914631173811), (-493719/5000000), -5,
  -5, (100000000000000/23914631173811), (-9874380000000/23914631173811), (-493719/5000000), -5, -5, (100000000000000/23914631173811), (-9874380000000/23914631173811), 0, 0,
  0, 0, 0, 0]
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
  8, 8, 8, 8, 8, 8, 8, 3, 4, 5,
  4, 3, 4, 3, 4, 3, 4, 3, 4, 3,
  4, 5, 4, 1, (1/2), 1, (1/2), 1, (1/2), 1,
  (1/2), 1, (1/2), 1, (1/2), (3387/100000), (10161/100000), (3871/50000), (3871/12500), (14271/100000),
  (14271/20000), (4083/20000), (4083/5000), (13543/50000), (40629/50000), (267/800), (267/200), (40193/100000), (120579/100000), (9319/20000),
  (9319/5000), (5331/10000), (15993/10000), (59777/100000), (59777/25000), (66549/100000), (199647/100000), (14593/20000), (14593/5000), (39917/50000),
  (119751/50000), (2159/2500), (2159/625), (93739/100000), (93739/20000), (100931/100000), (100931/25000), (5103/20000), (100000000000000/23914631173811), (3645000000000/3416375881973),
  (1467919/5000000), 5, 5, (100000000000000/23914631173811), (29358380000000/23914631173811), (1467919/5000000), 5, 5, (100000000000000/23914631173811), (29358380000000/23914631173811),
  (1539/4000), (100000000000000/23914631173811), (38475000000000/23914631173811), (2115919/5000000), 5, 5, (100000000000000/23914631173811), (42318380000000/23914631173811), (2115919/5000000), 5,
  5, (100000000000000/23914631173811), (42318380000000/23914631173811), (10339/20000), (100000000000000/23914631173811), (7385000000000/3416375881973), (2776919/5000000), 5, 5, (100000000000000/23914631173811),
  (55538380000000/23914631173811), (2776919/5000000), 5, 5, (100000000000000/23914631173811), (55538380000000/23914631173811), (64877/100000), (100000000000000/23914631173811), (64877000000000/23914631173811), (3436019/5000000),
  5, 5, (100000000000000/23914631173811), (68720380000000/23914631173811), (3436019/5000000), 5, 5, (100000000000000/23914631173811), (68720380000000/23914631173811), (15613/20000),
  (100000000000000/23914631173811), (78065000000000/23914631173811), (4095419/5000000), 5, 5, (100000000000000/23914631173811), (81908380000000/23914631173811), (4095419/5000000), 5, 5,
  (100000000000000/23914631173811), (81908380000000/23914631173811), (4573/5000), (100000000000000/23914631173811), (91460000000000/23914631173811), (4765169/5000000), 5, 5, (100000000000000/23914631173811), (95303380000000/23914631173811),
  (4765169/5000000), 5, 5, (100000000000000/23914631173811), (95303380000000/23914631173811), (6421/50000), (100000000000000/23914631173811), (12842000000000/23914631173811), (834269/5000000), 5,
  5, (100000000000000/23914631173811), (16685380000000/23914631173811), (834269/5000000), 5, 5, (100000000000000/23914631173811), (16685380000000/23914631173811), 1, (1/2),
  1, (1/2), 1, (1/2)]
def targets : List Row := [
  ⟨#[(0,(5/6)), (1,(5/6)), (2,(5/6)), (3,(5/6)), (4,(2/3)), (5,(2/3)), (6,(1/2)), (7,(1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (16303/37500)⟩,
  ⟨#[(0,(-5/6)), (1,(-5/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (-14947/37500)⟩,
  ⟨#[(0,(-1/6)), (1,(5/6)), (2,(5/6)), (3,(5/6)), (4,(2/3)), (5,(2/3)), (6,(1/2)), (7,(1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (60631/150000)⟩,
  ⟨#[(0,(1/6)), (1,(-5/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (-671/1875)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(5/6)), (3,(5/6)), (4,(2/3)), (5,(2/3)), (6,(1/2)), (7,(1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (19903/60000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (-21947/75000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(5/6)), (4,(2/3)), (5,(2/3)), (6,(1/2)), (7,(1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (7817/30000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (-68291/300000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(2/3)), (5,(2/3)), (6,(1/2)), (7,(1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (61229/300000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (-25189/150000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(2/3)), (6,(1/2)), (7,(1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (20197/150000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (-16267/150000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(1/2)), (7,(1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (10021/150000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (-647/18750)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (-109/30000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (1121/37500)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(1/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (-19909/300000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (30091/300000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(1/3)), (10,(1/6)), (11,(1/6))], (-5129/37500)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(1/2)), (8,(2/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6))], (4891/30000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(1/6)), (11,(1/6))], (-1886/9375)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(1/2)), (8,(2/3)), (9,(2/3)), (10,(-1/6)), (11,(-1/6))], (35021/150000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(1/6))], (-41267/150000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(1/2)), (8,(2/3)), (9,(2/3)), (10,(5/6)), (11,(-1/6))], (45197/150000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6))], (-50189/150000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(1/2)), (8,(2/3)), (9,(2/3)), (10,(5/6)), (11,(5/6))], (111229/300000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1)], (-118291/300000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(1/2)), (8,(2/3)), (9,(2/3)), (10,(5/6)), (11,(5/6)), (12,1)], (12817/30000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1)], (-34447/75000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(1/2)), (8,(2/3)), (9,(2/3)), (10,(5/6)), (11,(5/6)), (12,1), (13,1)], (29903/60000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (14,-1)], (-1967/3750)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(1/6)), (3,(1/6)), (4,(1/3)), (5,(1/3)), (6,(1/2)), (7,(1/2)), (8,(2/3)), (9,(2/3)), (10,(5/6)), (11,(5/6)), (12,1), (13,1), (14,1)], (85631/150000)⟩,
  ⟨#[(107,-1)], (-118429/100000)⟩,
  ⟨#[(107,1)], (18631/12500)⟩,
  ⟨#[(108,-1)], (-109077/50000)⟩,
  ⟨#[(108,1)], (251323/100000)⟩,
  ⟨#[(109,-1)], (-39613/25000)⟩,
  ⟨#[(109,1)], (2669/1000)⟩,
  ⟨#[(110,-1)], (-5519/2500)⟩,
  ⟨#[(110,1)], (277569/100000)⟩,
  ⟨#[(111,-1)], (-151093/100000)⟩,
  ⟨#[(111,1)], (38589/20000)⟩,
  ⟨#[(112,-1)], (-109077/50000)⟩,
  ⟨#[(112,1)], (126099/50000)⟩,
  ⟨#[(113,-1)], (-83057/50000)⟩,
  ⟨#[(113,1)], (227979/100000)⟩,
  ⟨#[(114,-1)], (-219839/100000)⟩,
  ⟨#[(114,1)], (136043/50000)⟩,
  ⟨#[(115,-1)], (-5107/3125)⟩,
  ⟨#[(115,1)], (22329/10000)⟩,
  ⟨#[(116,-1)], (-219839/100000)⟩,
  ⟨#[(116,1)], (136043/50000)⟩,
  ⟨#[(117,-1)], (-83057/50000)⟩,
  ⟨#[(117,1)], (227979/100000)⟩,
  ⟨#[(118,-1)], (-109077/50000)⟩,
  ⟨#[(118,1)], (126099/50000)⟩,
  ⟨#[(119,-1)], (-151093/100000)⟩,
  ⟨#[(119,1)], (38589/20000)⟩,
  ⟨#[(120,-1)], (-5519/2500)⟩,
  ⟨#[(120,1)], (55349/20000)⟩,
  ⟨#[(121,-1)], (-158453/100000)⟩,
  ⟨#[(121,1)], (66553/25000)⟩,
  ⟨#[(122,-1)], (-109077/50000)⟩,
  ⟨#[(122,1)], (251323/100000)⟩,
  ⟨#[(23,-1)], (-42887/100000)⟩,
  ⟨#[(23,1)], (44169/50000)⟩,
  ⟨#[(25,-1)], (-89113/100000)⟩,
  ⟨#[(25,1)], 1⟩,
  ⟨#[(27,-1)], (-89113/100000)⟩,
  ⟨#[(27,1)], 1⟩,
  ⟨#[(29,-1)], (-42887/100000)⟩,
  ⟨#[(29,1)], (43481/50000)⟩,
  ⟨#[(31,-1)], (-55019/100000)⟩,
  ⟨#[(31,1)], (99633/100000)⟩,
  ⟨#[(33,-1)], (-29147/50000)⟩,
  ⟨#[(33,1)], (94073/100000)⟩,
  ⟨#[(35,-1)], (-62197/100000)⟩,
  ⟨#[(35,1)], (95477/100000)⟩,
  ⟨#[(37,-1)], (-62197/100000)⟩,
  ⟨#[(37,1)], (95477/100000)⟩,
  ⟨#[(39,-1)], (-29147/50000)⟩,
  ⟨#[(39,1)], (11759/12500)⟩,
  ⟨#[(41,-1)], (-55019/100000)⟩,
  ⟨#[(41,1)], (24899/25000)⟩]
def other : Limit := ⟨(Column.phase (.outer)), (-6031/100000), (6421/50000)⟩
def origins : Array Origin := #[
  (Origin.half 0), (Origin.half 1), (Origin.half 2), (Origin.half 3), (Origin.half 4), (Origin.half 5),
  (Origin.half 6), (Origin.half 7), (Origin.half 8), (Origin.half 9), (Origin.half 10), (Origin.half 11),
  (Origin.half 12), (Origin.half 13), (Origin.half 14), (Origin.half 15), (Origin.arc 1), (Origin.arc 2),
  (Origin.arc 3), (Origin.arc 4), (Origin.arc 5), (Origin.arc 6), (Origin.arc 7), (Origin.edge 0 1 (.central 0)),
  (Origin.angle 0 1), (Origin.edge 0 2 (.central 0)), (Origin.angle 0 2), (Origin.edge 0 6 (.central 2)), (Origin.angle 0 6), (Origin.edge 0 7 (.central 2)),
  (Origin.angle 0 7), (Origin.edge 1 2 (.central 0)), (Origin.angle 1 2), (Origin.edge 2 3 (.central 4)), (Origin.angle 2 3), (Origin.edge 3 4 (.central 5)),
  (Origin.angle 3 4), (Origin.edge 4 5 (.central 6)), (Origin.angle 4 5), (Origin.edge 5 6 (.central 7)), (Origin.angle 5 6), (Origin.edge 6 7 (.central 2)),
  (Origin.angle 6 7), (Origin.coord (.site 0) true), (Origin.coord (.site 0) false), (Origin.coord (.witness (.outer 0)) true), (Origin.coord (.witness (.outer 0)) false), (Origin.coord (.site 1) true),
  (Origin.coord (.site 1) false), (Origin.coord (.witness (.outer 1)) true), (Origin.coord (.witness (.outer 1)) false), (Origin.coord (.site 2) true), (Origin.coord (.site 2) false), (Origin.coord (.witness (.outer 2)) true),
  (Origin.coord (.witness (.outer 2)) false), (Origin.coord (.site 3) true), (Origin.coord (.site 3) false), (Origin.coord (.witness (.outer 3)) true), (Origin.coord (.witness (.outer 3)) false), (Origin.coord (.site 4) true),
  (Origin.coord (.site 4) false), (Origin.coord (.witness (.outer 4)) true), (Origin.coord (.witness (.outer 4)) false), (Origin.coord (.site 5) true), (Origin.coord (.site 5) false), (Origin.coord (.witness (.outer 5)) true),
  (Origin.coord (.witness (.outer 5)) false), (Origin.coord (.site 6) true), (Origin.coord (.site 6) false), (Origin.coord (.witness (.outer 6)) true), (Origin.coord (.witness (.outer 6)) false), (Origin.coord (.site 7) true),
  (Origin.coord (.site 7) false), (Origin.coord (.witness (.outer 7)) true), (Origin.coord (.witness (.outer 7)) false), (Origin.coord (.site 8) true), (Origin.coord (.site 8) false), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.coord (.witness (.central 1)) true), (Origin.coord (.witness (.central 1)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.witness (.central 3)) true),
  (Origin.coord (.witness (.central 3)) false), (Origin.coord (.witness (.central 4)) true), (Origin.coord (.witness (.central 4)) false), (Origin.coord (.witness (.central 5)) true), (Origin.coord (.witness (.central 5)) false), (Origin.coord (.witness (.central 6)) true),
  (Origin.coord (.witness (.central 6)) false), (Origin.coord (.witness (.central 7)) true), (Origin.coord (.witness (.central 7)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 9) true), (Origin.coord (.site 9) false), (Origin.radius (.inner 0)),
  (Origin.radius (.inner 1)), (Origin.radius (.inner 2)), (Origin.radius (.inner 3)), (Origin.radius (.inner 4)), (Origin.radius (.inner 5)), (Origin.radius (.inner 6)),
  (Origin.radius (.inner 7)), (Origin.radius (.inner 8)), (Origin.radius (.inner 9)), (Origin.radius (.inner 10)), (Origin.radius (.inner 11)), (Origin.radius (.inner 12)),
  (Origin.radius (.inner 13)), (Origin.radius (.inner 14)), (Origin.radius (.inner 15)), (Origin.edge 0 8 (.central 1)), (Origin.angle 0 8), (Origin.edge 2 8 (.central 1)),
  (Origin.angle 2 8), (Origin.edge 3 8 (.central 4)), (Origin.angle 3 8), (Origin.edge 4 8 (.central 5)), (Origin.angle 4 8), (Origin.edge 5 8 (.central 6)),
  (Origin.angle 5 8), (Origin.edge 6 8 (.central 3)), (Origin.angle 6 8), (Origin.scalar ((-3387/100000))), (Origin.scalar ((-10161/100000))), (Origin.scalar ((-931/100000))),
  (Origin.product (.inner 1) (Origin.radius (.inner 1)) (Origin.previous 1)), (Origin.scalar ((6261/100000))), (Origin.product (.inner 2) (Origin.radius (.inner 2)) (Origin.previous 2)), (Origin.previous 3), (Origin.product (.inner 3) (Origin.radius (.inner 3)) (Origin.previous 3)), (Origin.scalar ((10083/50000))),
  (Origin.product (.inner 4) (Origin.radius (.inner 4)) (Origin.previous 4)), (Origin.previous 5), (Origin.product (.inner 5) (Origin.radius (.inner 5)) (Origin.previous 5)), (Origin.scalar ((33451/100000))), (Origin.product (.inner 6) (Origin.radius (.inner 6)) (Origin.previous 6)), (Origin.scalar ((40223/100000))),
  (Origin.product (.inner 7) (Origin.radius (.inner 7)) (Origin.previous 7)), (Origin.scalar ((4669/10000))), (Origin.scalar ((18846823021204189/34163758819730000))), (Origin.previous 9), (Origin.product (.inner 9) (Origin.radius (.inner 9)) (Origin.previous 9)), (Origin.scalar ((59807/100000))),
  (Origin.product (.inner 10) (Origin.radius (.inner 10)) (Origin.previous 10)), (Origin.scalar ((533/800))), (Origin.product (.inner 11) (Origin.radius (.inner 11)) (Origin.previous 11)), (Origin.scalar ((36457/50000))), (Origin.product (.inner 12) (Origin.radius (.inner 12)) (Origin.previous 12)), (Origin.scalar ((15917/20000))),
  (Origin.product (.inner 13) (Origin.radius (.inner 13)) (Origin.previous 13)), (Origin.scalar ((85729/100000))), (Origin.product (.inner 14) (Origin.radius (.inner 14)) (Origin.previous 14)), (Origin.scalar ((46129/50000))), (Origin.product (.inner 15) (Origin.radius (.inner 15)) (Origin.previous 15)), (Origin.scalar ((427/5000))),
  (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((4641207498397529/17081879409865000))), (Origin.scalar ((234831/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((4696620000000/23914631173811))), (Origin.scalar ((234831/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((4696620000000/23914631173811))),
  (Origin.scalar ((4387/20000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((333786513040491143/478292623476220000))), (Origin.scalar ((904581/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((18091620000000/23914631173811))), (Origin.scalar ((904581/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((18091620000000/23914631173811))), (Origin.scalar ((35123/100000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((2672346409282236247/2391463117381100000))), (Origin.scalar ((1563981/5000000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((31279620000000/23914631173811))), (Origin.scalar ((1563981/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((31279620000000/23914631173811))), (Origin.scalar ((9661/20000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((735060748229811929/478292623476220000))), (Origin.scalar ((2223081/5000000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((6351660000000/3416375881973))), (Origin.scalar ((2223081/5000000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((6351660000000/3416375881973))), (Origin.scalar ((2461/4000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((187246092681251129/95658524695244000))),
  (Origin.scalar ((2884081/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((57681620000000/23914631173811))), (Origin.scalar ((2884081/5000000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((57681620000000/23914631173811))), (Origin.scalar ((14897/20000))), (Origin.scalar ((76085368826189/23914631173811))),
  (Origin.scalar ((1133443739403737533/478292623476220000))), (Origin.scalar ((3532081/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((10091660000000/3416375881973))),
  (Origin.scalar ((3532081/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((10091660000000/3416375881973))), (Origin.extra),
  (Origin.radius (.outer)), (Origin.product (.outer) (Origin.radius (.outer)) (Origin.extra)), (Origin.scalar ((-493719/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((-9874380000000/23914631173811))), (Origin.scalar ((-493719/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((-9874380000000/23914631173811))),
  (Origin.edge 0 9 (.outer 0)), (Origin.angle 0 9), (Origin.edge 1 9 (.outer 0)), (Origin.angle 1 9), (Origin.edge 7 9 (.outer 7)), (Origin.angle 7 9)]

theorem actual_check : (DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.check .seventeen before other cols lower upper) (origins) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16} {P : CatalogPlacement C hB} (H : Chart P .seventeen)

theorem t0 (_H : Chart P .seventeen) : theta P (Entrance.Family.gauge .seventeen) 0=((5/12) + (-5/6)*P.X 0 + (-5/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have hcard : (Entrance.Block000.marks).card = 6 := by decide
  have hsum : ∀ f : Fin 16 → ℝ, ∑ j ∈ Entrance.Block000.marks, f j = f 0 + f 4 + f 6 + f 8 + f 10 + f 12 := by intro f; simp [Entrance.Block000.marks, add_assoc]
  simp only [Entrance.Family.gauge,theta,meanShift,hcard,hsum,turnSum]
  norm_num [Finset.sum_range_succ,half]
  simp only [show shellSlot 0 = (0 : Fin 8) by decide, show shellSlot 1 = (0 : Fin 8) by decide, show shellSlot 2 = (1 : Fin 8) by decide, show shellSlot 3 = (1 : Fin 8) by decide, show shellSlot 4 = (2 : Fin 8) by decide, show shellSlot 5 = (2 : Fin 8) by decide, show shellSlot 6 = (3 : Fin 8) by decide, show shellSlot 7 = (3 : Fin 8) by decide, show shellSlot 8 = (4 : Fin 8) by decide, show shellSlot 9 = (4 : Fin 8) by decide, show shellSlot 10 = (5 : Fin 8) by decide, show shellSlot 11 = (5 : Fin 8) by decide]
  ring
include H in
theorem t1 : theta P (Entrance.Family.gauge .seventeen) 1=((5/12) + (1/6)*P.X 0 + (-5/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 0
  have hh : half P 0=P.X 0 := by
    simp only [half]
    rw [show shellSlot 0 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t0 H,step]
include H in
theorem t2 : theta P (Entrance.Family.gauge .seventeen) 2=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 1
  have hh : half P 1=P.Y 0 := by
    simp only [half]
    rw [show shellSlot 1 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t1 H,step]
include H in
theorem t3 : theta P (Entrance.Family.gauge .seventeen) 3=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 2
  have hh : half P 2=P.X 1 := by
    simp only [half]
    rw [show shellSlot 2 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t2 H,step]
include H in
theorem t4 : theta P (Entrance.Family.gauge .seventeen) 4=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 3
  have hh : half P 3=P.Y 1 := by
    simp only [half]
    rw [show shellSlot 3 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t3 H,step]
include H in
theorem t5 : theta P (Entrance.Family.gauge .seventeen) 5=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 4
  have hh : half P 4=P.X 2 := by
    simp only [half]
    rw [show shellSlot 4 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t4 H,step]
include H in
theorem t6 : theta P (Entrance.Family.gauge .seventeen) 6=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 5
  have hh : half P 5=P.Y 2 := by
    simp only [half]
    rw [show shellSlot 5 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t5 H,step]
include H in
theorem t7 : theta P (Entrance.Family.gauge .seventeen) 7=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 6
  have hh : half P 6=P.X 3 := by
    simp only [half]
    rw [show shellSlot 6 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t6 H,step]
include H in
theorem t8 : theta P (Entrance.Family.gauge .seventeen) 8=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 7
  have hh : half P 7=P.Y 3 := by
    simp only [half]
    rw [show shellSlot 7 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t7 H,step]
include H in
theorem t9 : theta P (Entrance.Family.gauge .seventeen) 9=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 8
  have hh : half P 8=P.X 4 := by
    simp only [half]
    rw [show shellSlot 8 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t8 H,step]
include H in
theorem t10 : theta P (Entrance.Family.gauge .seventeen) 10=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 9
  have hh : half P 9=P.Y 4 := by
    simp only [half]
    rw [show shellSlot 9 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t9 H,step]
include H in
theorem t11 : theta P (Entrance.Family.gauge .seventeen) 11=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 10
  have hh : half P 10=P.X 5 := by
    simp only [half]
    rw [show shellSlot 10 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t10 H,step]
include H in
theorem t12 : theta P (Entrance.Family.gauge .seventeen) 12=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 11
  have hh : half P 11=P.Y 5 := by
    simp only [half]
    rw [show shellSlot 11 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t11 H,step]
include H in
theorem t13 : theta P (Entrance.Family.gauge .seventeen) 13=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 12
  have hh : half P 12=P.X 6 := by
    simp only [half]
    rw [show shellSlot 12 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t12 H,step]
include H in
theorem t14 : theta P (Entrance.Family.gauge .seventeen) 14=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6 + 1*P.Y 6) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 13
  have hh : half P 13=P.Y 6 := by
    simp only [half]
    rw [show shellSlot 13 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t13 H,step]
include H in
theorem t15 : theta P (Entrance.Family.gauge .seventeen) 15=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7) := by
  have step:=theta_succ P (Entrance.Family.gauge .seventeen) 14
  have hh : half P 14=P.X 7 := by
    simp only [half]
    rw [show shellSlot 14 = (7 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t14 H,step]
theorem phase0 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 0))∈Set.Icc (((-3387/100000) : ℚ) : ℝ) (((3387/100000) : ℚ) : ℝ) :=
  prior ⟨0,by decide⟩
theorem phase1 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 1))∈Set.Icc (((-931/100000) : ℚ) : ℝ) (((3871/50000) : ℚ) : ℝ) :=
  prior ⟨1,by decide⟩
theorem phase2 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 2))∈Set.Icc (((6261/100000) : ℚ) : ℝ) (((14271/100000) : ℚ) : ℝ) :=
  prior ⟨2,by decide⟩
theorem phase3 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 3))∈Set.Icc (((341/2500) : ℚ) : ℝ) (((4083/20000) : ℚ) : ℝ) :=
  prior ⟨3,by decide⟩
theorem phase4 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 4))∈Set.Icc (((10083/50000) : ℚ) : ℝ) (((13543/50000) : ℚ) : ℝ) :=
  prior ⟨4,by decide⟩
theorem phase5 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 5))∈Set.Icc (((5407/20000) : ℚ) : ℝ) (((267/800) : ℚ) : ℝ) :=
  prior ⟨5,by decide⟩
theorem phase6 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 6))∈Set.Icc (((33451/100000) : ℚ) : ℝ) (((40193/100000) : ℚ) : ℝ) :=
  prior ⟨6,by decide⟩
theorem phase7 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 7))∈Set.Icc (((40223/100000) : ℚ) : ℝ) (((9319/20000) : ℚ) : ℝ) :=
  prior ⟨7,by decide⟩
theorem phase8 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 8))∈Set.Icc (((4669/10000) : ℚ) : ℝ) (((5331/10000) : ℚ) : ℝ) :=
  prior ⟨8,by decide⟩
theorem phase9 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 9))∈Set.Icc (((10681/20000) : ℚ) : ℝ) (((59777/100000) : ℚ) : ℝ) :=
  prior ⟨9,by decide⟩
theorem phase10 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 10))∈Set.Icc (((59807/100000) : ℚ) : ℝ) (((66549/100000) : ℚ) : ℝ) :=
  prior ⟨10,by decide⟩
theorem phase11 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 11))∈Set.Icc (((533/800) : ℚ) : ℝ) (((14593/20000) : ℚ) : ℝ) :=
  prior ⟨11,by decide⟩
theorem phase12 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 12))∈Set.Icc (((36457/50000) : ℚ) : ℝ) (((39917/50000) : ℚ) : ℝ) :=
  prior ⟨12,by decide⟩
theorem phase13 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 13))∈Set.Icc (((15917/20000) : ℚ) : ℝ) (((2159/2500) : ℚ) : ℝ) :=
  prior ⟨13,by decide⟩
theorem phase14 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 14))∈Set.Icc (((85729/100000) : ℚ) : ℝ) (((93739/100000) : ℚ) : ℝ) :=
  prior ⟨14,by decide⟩
theorem phase15 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 15))∈Set.Icc (((46129/50000) : ℚ) : ℝ) (((100931/100000) : ℚ) : ℝ) :=
  prior ⟨15,by decide⟩
theorem other_actual (prior : Ready H before) : other.contains H := by
  change _≤Contraction.Owner.zeta H ∧ Contraction.Owner.zeta H≤_
  have u1:=abs_le.mp (exterior_turn H (by decide) 1 (by decide))
  have t1:=phase1 H prior
  change _≤theta P (Entrance.Family.gauge .seventeen) 1 ∧ theta P (Entrance.Family.gauge .seventeen) 1≤_ at t1
  norm_num [Contraction.Owner.wrap] at u1
  change (((-6031/100000) : ℚ) : ℝ)≤Contraction.Owner.zeta H ∧ Contraction.Owner.zeta H≤(((6421/50000) : ℚ) : ℝ)
  constructor
  · linarith only [u1.1,t1.1]
  · linarith only [u1.2,t1.2]
theorem rad0 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 0))∈Set.Icc (((28256106478567/23914631173811) : ℚ) : ℝ) ((3 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 0)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 0)).limit .seventeen before other).col = Column.radius (.inner 0) := by decide +kernel
  have hlo : ((Origin.radius (.inner 0)).limit .seventeen before other).lo = ((28256106478567/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 0)).limit .seventeen before other).hi = (3) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad1 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 1))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) ((4 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 1)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 1)).limit .seventeen before other).col = Column.radius (.inner 1) := by decide +kernel
  have hlo : ((Origin.radius (.inner 1)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 1)).limit .seventeen before other).hi = (4) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad2 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 2))∈Set.Icc (((28256106478567/23914631173811) : ℚ) : ℝ) ((5 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 2)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 2)).limit .seventeen before other).col = Column.radius (.inner 2) := by decide +kernel
  have hlo : ((Origin.radius (.inner 2)).limit .seventeen before other).lo = ((28256106478567/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 2)).limit .seventeen before other).hi = (5) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad3 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 3))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) ((4 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 3)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 3)).limit .seventeen before other).col = Column.radius (.inner 3) := by decide +kernel
  have hlo : ((Origin.radius (.inner 3)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 3)).limit .seventeen before other).hi = (4) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad4 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 4))∈Set.Icc (((28256106478567/23914631173811) : ℚ) : ℝ) ((3 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 4)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 4)).limit .seventeen before other).col = Column.radius (.inner 4) := by decide +kernel
  have hlo : ((Origin.radius (.inner 4)).limit .seventeen before other).lo = ((28256106478567/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 4)).limit .seventeen before other).hi = (3) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad5 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 5))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) ((4 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 5)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 5)).limit .seventeen before other).col = Column.radius (.inner 5) := by decide +kernel
  have hlo : ((Origin.radius (.inner 5)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 5)).limit .seventeen before other).hi = (4) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad6 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 6))∈Set.Icc (((28256106478567/23914631173811) : ℚ) : ℝ) ((3 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 6)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 6)).limit .seventeen before other).col = Column.radius (.inner 6) := by decide +kernel
  have hlo : ((Origin.radius (.inner 6)).limit .seventeen before other).lo = ((28256106478567/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 6)).limit .seventeen before other).hi = (3) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad7 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 7))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) ((4 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 7)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 7)).limit .seventeen before other).col = Column.radius (.inner 7) := by decide +kernel
  have hlo : ((Origin.radius (.inner 7)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 7)).limit .seventeen before other).hi = (4) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad8 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 8))∈Set.Icc (((28256106478567/23914631173811) : ℚ) : ℝ) ((3 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 8)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 8)).limit .seventeen before other).col = Column.radius (.inner 8) := by decide +kernel
  have hlo : ((Origin.radius (.inner 8)).limit .seventeen before other).lo = ((28256106478567/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 8)).limit .seventeen before other).hi = (3) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad9 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 9))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) ((4 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 9)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 9)).limit .seventeen before other).col = Column.radius (.inner 9) := by decide +kernel
  have hlo : ((Origin.radius (.inner 9)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 9)).limit .seventeen before other).hi = (4) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad10 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 10))∈Set.Icc (((28256106478567/23914631173811) : ℚ) : ℝ) ((3 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 10)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 10)).limit .seventeen before other).col = Column.radius (.inner 10) := by decide +kernel
  have hlo : ((Origin.radius (.inner 10)).limit .seventeen before other).lo = ((28256106478567/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 10)).limit .seventeen before other).hi = (3) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad11 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 11))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) ((4 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 11)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 11)).limit .seventeen before other).col = Column.radius (.inner 11) := by decide +kernel
  have hlo : ((Origin.radius (.inner 11)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 11)).limit .seventeen before other).hi = (4) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad12 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 12))∈Set.Icc (((28256106478567/23914631173811) : ℚ) : ℝ) ((3 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 12)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 12)).limit .seventeen before other).col = Column.radius (.inner 12) := by decide +kernel
  have hlo : ((Origin.radius (.inner 12)).limit .seventeen before other).lo = ((28256106478567/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 12)).limit .seventeen before other).hi = (3) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad13 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 13))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) ((4 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 13)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 13)).limit .seventeen before other).col = Column.radius (.inner 13) := by decide +kernel
  have hlo : ((Origin.radius (.inner 13)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 13)).limit .seventeen before other).hi = (4) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad14 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 14))∈Set.Icc (((28256106478567/23914631173811) : ℚ) : ℝ) ((5 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 14)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 14)).limit .seventeen before other).col = Column.radius (.inner 14) := by decide +kernel
  have hlo : ((Origin.radius (.inner 14)).limit .seventeen before other).lo = ((28256106478567/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 14)).limit .seventeen before other).hi = (5) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad15 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 15))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) ((4 : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.inner 15)) (by decide +kernel)
  have hcol : ((Origin.radius (.inner 15)).limit .seventeen before other).col = Column.radius (.inner 15) := by decide +kernel
  have hlo : ((Origin.radius (.inner 15)).limit .seventeen before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.inner 15)).limit .seventeen before other).hi = (4) := by decide +kernel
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
    (Contraction.Ray.phase H .outer)∈Set.Icc (((-6031/100000) : ℚ) : ℝ) (((6421/50000) : ℚ) : ℝ) :=
  other_actual H prior
theorem box (prior : Ready H before) (i : Fin lower.size) :
    (lower[i]:ℝ)≤coordinates H cols i.val ∧ coordinates H cols i.val≤(upper.getD i.val 0:ℝ) :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.sound H before other cols lower upper origins actual_check prior (other_actual H prior) i

end DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
