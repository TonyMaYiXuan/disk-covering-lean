module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Model
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block006
open Root (radius)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.Exact.LinearCertificate
open scoped BigOperators

def cols : Array Column := #[
  (Column.half 0), (Column.half 1), (Column.half 2), (Column.half 3), (Column.half 4), (Column.half 5), (Column.half 6), (Column.half 7), (Column.half 8), (Column.half 9),
  (Column.half 10), (Column.half 11), (Column.half 12), (Column.half 13), (Column.half 14), (Column.half 15), (Column.arc 0), (Column.arc 1), (Column.arc 2), (Column.arc 3),
  (Column.arc 4), (Column.arc 5), (Column.arc 6), (Column.arc 7), (Column.scalar (0)), (Column.scalar (0)), (Column.chord 0 2), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.chord 4 5), (Column.angle 4 5), (Column.chord 5 6), (Column.angle 5 6),
  (Column.scalar (0)), (Column.scalar (0)), (Column.x (.site 0)), (Column.y (.site 0)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)),
  (Column.x (.site 2)), (Column.y (.site 2)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 3)), (Column.y (.site 3)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 4)), (Column.y (.site 4)),
  (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 5)), (Column.y (.site 5)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 6)), (Column.y (.site 6)), (Column.scalar (-8)), (Column.scalar (-8)),
  (Column.x (.site 7)), (Column.y (.site 7)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 8)), (Column.y (.site 8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.witness (.central 1))), (Column.y (.witness (.central 1))),
  (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.witness (.central 4))), (Column.y (.witness (.central 4))), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)),
  (Column.x (.witness (.central 7))), (Column.y (.witness (.central 7))), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)),
  (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.radius (.inner 0)), (Column.scalar ((52170737652378/23914631173811))),
  (Column.scalar ((28256106478567/23914631173811))), (Column.scalar ((52170737652378/23914631173811))), (Column.radius (.inner 4)), (Column.scalar ((52170737652378/23914631173811))), (Column.radius (.inner 6)), (Column.scalar ((52170737652378/23914631173811))), (Column.radius (.inner 8)), (Column.scalar ((52170737652378/23914631173811))), (Column.radius (.inner 10)), (Column.scalar ((52170737652378/23914631173811))),
  (Column.radius (.inner 12)), (Column.scalar ((52170737652378/23914631173811))), (Column.radius (.inner 14)), (Column.scalar ((52170737652378/23914631173811))), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.chord 4 8), (Column.angle 4 8), (Column.chord 5 8), (Column.angle 5 8), (Column.chord 6 8), (Column.angle 6 8), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar ((1933/100000))), (Column.scalar ((147795247/5000000000))), (Column.scalar ((4637/100000))), (Column.scalar ((1123781587/10000000000))),
  (Column.scalar ((5547/50000))), (Column.scalar ((233345649/1000000000))), (Column.scalar ((17739/100000))), (Column.scalar ((268692633/625000000))), (Column.scalar ((22051/100000))), (Column.scalar ((1685997409/5000000000))), (Column.scalar ((14183/50000))), (Column.scalar ((632178859/1000000000))), (Column.phase (.inner 6)), (Column.product (.inner 6)),
  (Column.scalar ((42141/100000))), (Column.scalar ((9689016579/10000000000))), (Column.scalar ((4861/10000))), (Column.scalar ((53699467/62500000))), (Column.scalar ((3457/6250))), (Column.scalar ((791041111/625000000))), (Column.scalar ((1551/2500))), (Column.scalar ((279991173/250000000))), (Column.scalar ((17233/25000))), (Column.scalar ((3943306759/2500000000))),
  (Column.scalar ((9443/12500))), (Column.scalar ((1669059693/1250000000))), (Column.scalar ((82179/100000))), (Column.scalar ((18894513501/10000000000))), (Column.phase (.inner 14)), (Column.product (.inner 14)), (Column.scalar ((1199/1250))), (Column.scalar ((16700871/7812500))), (Column.scalar ((-463/100000))), (Column.scalar ((76085368826189/23914631173811))),
  (Column.scalar ((-463000000000/23914631173811))), (Column.scalar ((-215319/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((-4306380000000/23914631173811))), (Column.scalar ((-215319/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))),
  (Column.scalar ((-4306380000000/23914631173811))), (Column.scalar ((12639/100000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((961642976594202771/2391463117381100000))), (Column.scalar ((439781/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((8795620000000/23914631173811))), (Column.scalar ((439781/5000000))),
  (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((8795620000000/23914631173811))), (Column.scalar ((11633/50000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((885101095555056637/1195731558690550000))), (Column.scalar ((971131/5000000))), (Column.scalar (-5)), (Column.scalar (-5)),
  (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((2774660000000/3416375881973))), (Column.scalar ((971131/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((2774660000000/3416375881973))), (Column.scalar ((37041/100000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((2818278146690866749/2391463117381100000))),
  (Column.scalar ((1659881/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((33197620000000/23914631173811))), (Column.scalar ((1659881/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((33197620000000/23914631173811))),
  (Column.scalar ((12553/25000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((955099634875150517/597865779345275000))), (Column.scalar ((2318431/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((46368620000000/23914631173811))), (Column.scalar ((2318431/5000000))), (Column.scalar (-5)),
  (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((46368620000000/23914631173811))), (Column.scalar ((7979/12500))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((607085157864162031/298932889672637500))), (Column.scalar ((2999431/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))),
  (Column.scalar ((59988620000000/23914631173811))), (Column.scalar ((2999431/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((59988620000000/23914631173811))), (Column.scalar ((77079/100000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((5864584143753821931/2391463117381100000))), (Column.scalar ((3661781/5000000))),
  (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((73235620000000/23914631173811))), (Column.scalar ((3661781/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((73235620000000/23914631173811))), (Column.scalar ((4541/5000))),
  (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((345503659839724249/119573155869055000))), (Column.scalar ((4348831/5000000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((86976620000000/23914631173811))), (Column.scalar ((4348831/5000000))), (Column.scalar (-5)), (Column.scalar (-5)),
  (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((86976620000000/23914631173811)))]
def before : Array Limit := #[
  ⟨(Column.phase (.inner 0)), (1933/100000), (2949/100000)⟩,
  ⟨(Column.phase (.inner 1)), (4637/100000), (7261/100000)⟩,
  ⟨(Column.phase (.inner 2)), (5547/50000), (6953/50000)⟩,
  ⟨(Column.phase (.inner 3)), (17739/100000), (20363/100000)⟩,
  ⟨(Column.phase (.inner 4)), (22051/100000), (23067/100000)⟩,
  ⟨(Column.phase (.inner 5)), (14183/50000), (727/2500)⟩,
  ⟨(Column.phase (.inner 6)), (35371/100000), (18123/50000)⟩,
  ⟨(Column.phase (.inner 7)), (42141/100000), (42821/100000)⟩,
  ⟨(Column.phase (.inner 8)), (4861/10000), (3091/6250)⟩,
  ⟨(Column.phase (.inner 9)), (3457/6250), (56069/100000)⟩,
  ⟨(Column.phase (.inner 10)), (1551/2500), (787/1250)⟩,
  ⟨(Column.phase (.inner 11)), (17233/25000), (8711/12500)⟩,
  ⟨(Column.phase (.inner 12)), (9443/12500), (7639/10000)⟩,
  ⟨(Column.phase (.inner 13)), (82179/100000), (82859/100000)⟩,
  ⟨(Column.phase (.inner 14)), (44377/50000), (89629/100000)⟩,
  ⟨(Column.phase (.inner 15)), (1199/1250), (48317/50000)⟩,
  ⟨(Column.radius (.inner 0)), (76459/50000), (168501/100000)⟩,
  ⟨(Column.radius (.inner 1)), (242351/100000), (26197/10000)⟩,
  ⟨(Column.radius (.inner 2)), (42067/20000), (16399/6250)⟩,
  ⟨(Column.radius (.inner 3)), (15147/6250), (16373/6250)⟩,
  ⟨(Column.radius (.inner 4)), (76459/50000), (168501/100000)⟩,
  ⟨(Column.radius (.inner 5)), (44573/20000), (231969/100000)⟩,
  ⟨(Column.radius (.inner 6)), (180037/100000), (193009/100000)⟩,
  ⟨(Column.radius (.inner 7)), (229919/100000), (241143/100000)⟩,
  ⟨(Column.radius (.inner 8)), (11047/6250), (5873/3125)⟩,
  ⟨(Column.radius (.inner 9)), (228823/100000), (239527/100000)⟩,
  ⟨(Column.radius (.inner 10)), (180523/100000), (96847/50000)⟩,
  ⟨(Column.radius (.inner 11)), (228823/100000), (239527/100000)⟩,
  ⟨(Column.radius (.inner 12)), (176751/100000), (5873/3125)⟩,
  ⟨(Column.radius (.inner 13)), (229919/100000), (241143/100000)⟩,
  ⟨(Column.radius (.inner 14)), (180037/100000), (19301/10000)⟩,
  ⟨(Column.radius (.inner 15)), (13929/6250), (231969/100000)⟩,
  ⟨(Column.chord 0 1), (56693/100000), (81559/100000)⟩,
  ⟨(Column.chord 0 2), (92907/100000), (3853/4000)⟩,
  ⟨(Column.chord 0 7), (13269/20000), (7569/10000)⟩,
  ⟨(Column.chord 1 2), (14173/25000), (2039/2500)⟩,
  ⟨(Column.chord 2 3), (13269/20000), (7569/10000)⟩,
  ⟨(Column.chord 3 4), (7137/10000), (7731/10000)⟩,
  ⟨(Column.chord 4 5), (4541/6250), (19681/25000)⟩,
  ⟨(Column.chord 5 6), (4541/6250), (3149/4000)⟩,
  ⟨(Column.chord 6 7), (7137/10000), (7731/10000)⟩,
  ⟨(Column.path 0 1), (4263/50000), (2831/25000)⟩,
  ⟨(Column.path 0 2), (9639/50000), (831/4000)⟩,
  ⟨(Column.path 0 3), (16263/50000), (6823/20000)⟩,
  ⟨(Column.path 0 4), (5723/12500), (47441/100000)⟩,
  ⟨(Column.path 5 3), (39091/100000), (2549/6250)⟩,
  ⟨(Column.path 6 2), (12873/50000), (13633/50000)⟩,
  ⟨(Column.path 7 1), (63/500), (13943/100000)⟩,
  ⟨(Column.path 1 1), (4263/50000), (453/4000)⟩,
  ⟨(Column.path 1 2), (10829/50000), (24881/100000)⟩,
  ⟨(Column.path 1 3), (17441/50000), (38199/100000)⟩,
  ⟨(Column.path 1 4), (3019/6250), (3231/6250)⟩,
  ⟨(Column.path 6 3), (17441/50000), (38199/100000)⟩,
  ⟨(Column.path 7 2), (10829/50000), (12441/50000)⟩,
  ⟨(Column.path 2 1), (63/500), (13943/100000)⟩,
  ⟨(Column.path 2 2), (12873/50000), (13633/50000)⟩,
  ⟨(Column.path 2 3), (39091/100000), (2549/6250)⟩,
  ⟨(Column.path 2 4), (52559/100000), (6777/12500)⟩,
  ⟨(Column.path 7 3), (16263/50000), (6823/20000)⟩,
  ⟨(Column.path 3 1), (1599/12500), (3449/25000)⟩,
  ⟨(Column.path 3 2), (261/1000), (27357/100000)⟩,
  ⟨(Column.path 3 3), (19767/50000), (40851/100000)⟩,
  ⟨(Column.path 3 4), (13197/25000), (27057/50000)⟩,
  ⟨(Column.path 4 1), (3251/25000), (6979/50000)⟩,
  ⟨(Column.path 4 2), (6593/25000), (27521/100000)⟩,
  ⟨(Column.path 4 3), (19767/50000), (40851/100000)⟩,
  ⟨(Column.path 5 1), (2601/20000), (6979/50000)⟩,
  ⟨(Column.path 5 2), (261/1000), (27357/100000)⟩,
  ⟨(Column.path 6 1), (1599/12500), (3449/25000)⟩]
def after : Array Limit := #[
  ]
set_option maxHeartbeats 600000 in
def lower : Array ℚ := #[
  (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12),
  (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, (28256106478567/23914631173811), (52170737652378/23914631173811),
  (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811),
  (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, (1933/100000), (147795247/5000000000), (4637/100000), (1123781587/10000000000),
  (5547/50000), (233345649/1000000000), (17739/100000), (268692633/625000000), (22051/100000), (1685997409/5000000000), (14183/50000), (632178859/1000000000), (35371/100000), (6368088727/10000000000),
  (42141/100000), (9689016579/10000000000), (4861/10000), (53699467/62500000), (3457/6250), (791041111/625000000), (1551/2500), (279991173/250000000), (17233/25000), (3943306759/2500000000),
  (9443/12500), (1669059693/1250000000), (82179/100000), (18894513501/10000000000), (44377/50000), (7989501949/5000000000), (1199/1250), (16700871/7812500), (-463/100000), (76085368826189/23914631173811),
  (-463000000000/23914631173811), (-215319/5000000), -5, -5, (100000000000000/23914631173811), (-4306380000000/23914631173811), (-215319/5000000), -5, -5, (100000000000000/23914631173811),
  (-4306380000000/23914631173811), (12639/100000), (76085368826189/23914631173811), (961642976594202771/2391463117381100000), (439781/5000000), -5, -5, (100000000000000/23914631173811), (8795620000000/23914631173811), (439781/5000000),
  -5, -5, (100000000000000/23914631173811), (8795620000000/23914631173811), (11633/50000), (76085368826189/23914631173811), (885101095555056637/1195731558690550000), (971131/5000000), -5, -5,
  (100000000000000/23914631173811), (2774660000000/3416375881973), (971131/5000000), -5, -5, (100000000000000/23914631173811), (2774660000000/3416375881973), (37041/100000), (76085368826189/23914631173811), (2818278146690866749/2391463117381100000),
  (1659881/5000000), -5, -5, (100000000000000/23914631173811), (33197620000000/23914631173811), (1659881/5000000), -5, -5, (100000000000000/23914631173811), (33197620000000/23914631173811),
  (12553/25000), (76085368826189/23914631173811), (955099634875150517/597865779345275000), (2318431/5000000), -5, -5, (100000000000000/23914631173811), (46368620000000/23914631173811), (2318431/5000000), -5,
  -5, (100000000000000/23914631173811), (46368620000000/23914631173811), (7979/12500), (76085368826189/23914631173811), (607085157864162031/298932889672637500), (2999431/5000000), -5, -5, (100000000000000/23914631173811),
  (59988620000000/23914631173811), (2999431/5000000), -5, -5, (100000000000000/23914631173811), (59988620000000/23914631173811), (77079/100000), (76085368826189/23914631173811), (5864584143753821931/2391463117381100000), (3661781/5000000),
  -5, -5, (100000000000000/23914631173811), (73235620000000/23914631173811), (3661781/5000000), -5, -5, (100000000000000/23914631173811), (73235620000000/23914631173811), (4541/5000),
  (76085368826189/23914631173811), (345503659839724249/119573155869055000), (4348831/5000000), -5, -5, (100000000000000/23914631173811), (86976620000000/23914631173811), (4348831/5000000), -5, -5,
  (100000000000000/23914631173811), (86976620000000/23914631173811)]
set_option maxHeartbeats 600000 in
def upper : Array ℚ := #[
  (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12),
  (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (192169/2500000), (192169/2500000), (192169/2500000), (192169/2500000),
  (192169/2500000), (192169/2500000), (192169/2500000), (192169/2500000), 1, (1/2), 1, (1/2), 1, (1/2),
  1, (1/2), 1, (1/2), 1, (1/2), 1, (1/2), 1, (1/2),
  1, (1/2), 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, (168501/100000), (26197/10000),
  (16399/6250), (16373/6250), (168501/100000), (231969/100000), (193009/100000), (241143/100000), (5873/3125), (239527/100000), (96847/50000), (239527/100000),
  (5873/3125), (241143/100000), (19301/10000), (231969/100000), 1, (1/2), 1, (1/2), 1, (1/2),
  1, (1/2), 1, (1/2), 1, (1/2), 1, (1/2), (1/2), (1/2),
  (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2),
  (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (2949/100000), (496909449/10000000000), (7261/100000), (190216417/1000000000),
  (6953/50000), (114022247/312500000), (20363/100000), (333403399/625000000), (23067/100000), (3886812567/10000000000), (727/2500), (168641463/250000000), (18123/50000), (3497902107/5000000000),
  (42821/100000), (10325984403/10000000000), (3091/6250), (18153443/19531250), (56069/100000), (13430039363/10000000000), (787/1250), (76218589/62500000), (8711/12500), (2086519697/1250000000),
  (7639/10000), (44863847/31250000), (82859/100000), (19980867837/10000000000), (89629/100000), (1729929329/1000000000), (48317/50000), (11208046173/5000000000), (12361/100000), (100000000000000/23914631173811),
  (12361000000000/23914631173811), (810219/5000000), 5, 5, (100000000000000/23914631173811), (16204380000000/23914631173811), (810219/5000000), 5, 5, (100000000000000/23914631173811),
  (16204380000000/23914631173811), (25463/100000), (100000000000000/23914631173811), (25463000000000/23914631173811), (1465319/5000000), 5, 5, (100000000000000/23914631173811), (29306380000000/23914631173811), (1465319/5000000),
  5, 5, (100000000000000/23914631173811), (29306380000000/23914631173811), (1709/5000), (100000000000000/23914631173811), (34180000000000/23914631173811), (1901169/5000000), 5, 5,
  (100000000000000/23914631173811), (38023380000000/23914631173811), (1901169/5000000), 5, 5, (100000000000000/23914631173811), (38023380000000/23914631173811), (47921/100000), (100000000000000/23914631173811), (47921000000000/23914631173811),
  (2588219/5000000), 5, 5, (100000000000000/23914631173811), (51764380000000/23914631173811), (2588219/5000000), 5, 5, (100000000000000/23914631173811), (51764380000000/23914631173811),
  (61169/100000), (100000000000000/23914631173811), (61169000000000/23914631173811), (3250619/5000000), 5, 5, (100000000000000/23914631173811), (65012380000000/23914631173811), (3250619/5000000), 5,
  5, (100000000000000/23914631173811), (65012380000000/23914631173811), (18697/25000), (100000000000000/23914631173811), (10684000000000/3416375881973), (3931569/5000000), 5, 5, (100000000000000/23914631173811),
  (78631380000000/23914631173811), (3931569/5000000), 5, 5, (100000000000000/23914631173811), (78631380000000/23914631173811), (87959/100000), (100000000000000/23914631173811), (87959000000000/23914631173811), (4590119/5000000),
  5, 5, (100000000000000/23914631173811), (91802380000000/23914631173811), (4590119/5000000), 5, 5, (100000000000000/23914631173811), (91802380000000/23914631173811), (50867/50000),
  (100000000000000/23914631173811), (101734000000000/23914631173811), (5278869/5000000), 5, 5, (100000000000000/23914631173811), (105577380000000/23914631173811), (5278869/5000000), 5, 5,
  (100000000000000/23914631173811), (105577380000000/23914631173811)]
def targets : List Row := [
  ⟨#[], (-72740811/1000000000000)⟩]
def other : Limit := ⟨Column.scalar 0,0,0⟩
def origins : Array Origin := #[
  (Origin.half 0), (Origin.half 1), (Origin.half 2), (Origin.half 3), (Origin.half 4), (Origin.half 5),
  (Origin.half 6), (Origin.half 7), (Origin.half 8), (Origin.half 9), (Origin.half 10), (Origin.half 11),
  (Origin.half 12), (Origin.half 13), (Origin.half 14), (Origin.half 15), (Origin.arc 0), (Origin.arc 1),
  (Origin.arc 2), (Origin.arc 3), (Origin.arc 4), (Origin.arc 5), (Origin.arc 6), (Origin.arc 7),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.edge 0 2 (.central 0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.edge 4 5 (.central 5)), (Origin.angle 4 5), (Origin.edge 5 6 (.central 6)), (Origin.angle 5 6), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.coord (.site 0) true), (Origin.coord (.site 0) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 2) true), (Origin.coord (.site 2) false), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.coord (.site 3) true), (Origin.coord (.site 3) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 4) true), (Origin.coord (.site 4) false),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 5) true), (Origin.coord (.site 5) false), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.coord (.site 6) true), (Origin.coord (.site 6) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 7) true), (Origin.coord (.site 7) false),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 8) true), (Origin.coord (.site 8) false), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.coord (.witness (.central 1)) true), (Origin.coord (.witness (.central 1)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.coord (.witness (.central 4)) true), (Origin.coord (.witness (.central 4)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.coord (.witness (.central 7)) true), (Origin.coord (.witness (.central 7)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)), (Origin.scalar ((52170737652378/23914631173811))), (Origin.scalar ((28256106478567/23914631173811))), (Origin.scalar ((52170737652378/23914631173811))), (Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)), (Origin.scalar ((52170737652378/23914631173811))),
  (Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)), (Origin.scalar ((52170737652378/23914631173811))), (Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)), (Origin.scalar ((52170737652378/23914631173811))), (Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)), (Origin.scalar ((52170737652378/23914631173811))),
  (Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)), (Origin.scalar ((52170737652378/23914631173811))), (Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)), (Origin.scalar ((52170737652378/23914631173811))), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.edge 4 8 (.central 4)), (Origin.angle 4 8),
  (Origin.edge 5 8 (.central 5)), (Origin.angle 5 8), (Origin.edge 6 8 (.central 6)), (Origin.angle 6 8), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar ((1933/100000))), (Origin.scalar ((147795247/5000000000))), (Origin.scalar ((4637/100000))), (Origin.scalar ((1123781587/10000000000))), (Origin.scalar ((5547/50000))), (Origin.scalar ((233345649/1000000000))),
  (Origin.scalar ((17739/100000))), (Origin.scalar ((268692633/625000000))), (Origin.scalar ((22051/100000))), (Origin.scalar ((1685997409/5000000000))), (Origin.scalar ((14183/50000))), (Origin.scalar ((632178859/1000000000))),
  (Origin.previous 6), (Origin.product (.inner 6) (Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)) (Origin.previous 6)), (Origin.scalar ((42141/100000))), (Origin.scalar ((9689016579/10000000000))), (Origin.scalar ((4861/10000))), (Origin.scalar ((53699467/62500000))),
  (Origin.scalar ((3457/6250))), (Origin.scalar ((791041111/625000000))), (Origin.scalar ((1551/2500))), (Origin.scalar ((279991173/250000000))), (Origin.scalar ((17233/25000))), (Origin.scalar ((3943306759/2500000000))),
  (Origin.scalar ((9443/12500))), (Origin.scalar ((1669059693/1250000000))), (Origin.scalar ((82179/100000))), (Origin.scalar ((18894513501/10000000000))), (Origin.previous 14), (Origin.product (.inner 14) (Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)) (Origin.previous 14)),
  (Origin.scalar ((1199/1250))), (Origin.scalar ((16700871/7812500))), (Origin.scalar ((-463/100000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((-463000000000/23914631173811))), (Origin.scalar ((-215319/5000000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((-4306380000000/23914631173811))), (Origin.scalar ((-215319/5000000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((-4306380000000/23914631173811))), (Origin.scalar ((12639/100000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((961642976594202771/2391463117381100000))),
  (Origin.scalar ((439781/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((8795620000000/23914631173811))), (Origin.scalar ((439781/5000000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((8795620000000/23914631173811))), (Origin.scalar ((11633/50000))), (Origin.scalar ((76085368826189/23914631173811))),
  (Origin.scalar ((885101095555056637/1195731558690550000))), (Origin.scalar ((971131/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((2774660000000/3416375881973))),
  (Origin.scalar ((971131/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((2774660000000/3416375881973))), (Origin.scalar ((37041/100000))),
  (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((2818278146690866749/2391463117381100000))), (Origin.scalar ((1659881/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((33197620000000/23914631173811))), (Origin.scalar ((1659881/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((33197620000000/23914631173811))),
  (Origin.scalar ((12553/25000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((955099634875150517/597865779345275000))), (Origin.scalar ((2318431/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((46368620000000/23914631173811))), (Origin.scalar ((2318431/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((46368620000000/23914631173811))), (Origin.scalar ((7979/12500))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((607085157864162031/298932889672637500))), (Origin.scalar ((2999431/5000000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((59988620000000/23914631173811))), (Origin.scalar ((2999431/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((59988620000000/23914631173811))), (Origin.scalar ((77079/100000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((5864584143753821931/2391463117381100000))), (Origin.scalar ((3661781/5000000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((73235620000000/23914631173811))), (Origin.scalar ((3661781/5000000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((73235620000000/23914631173811))), (Origin.scalar ((4541/5000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((345503659839724249/119573155869055000))),
  (Origin.scalar ((4348831/5000000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((86976620000000/23914631173811))), (Origin.scalar ((4348831/5000000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((86976620000000/23914631173811)))]

theorem actual_check : (DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.check .distinct before other cols lower upper) (origins) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16} {P : CatalogPlacement C hB} (H : Chart P .distinct)

include H in
theorem t0 : theta P (Entrance.Family.gauge .distinct) 0=((27/56) + (-6/7)*P.X 0 + (-6/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t0 H
include H in
theorem t1 : theta P (Entrance.Family.gauge .distinct) 1=((27/56) + (1/7)*P.X 0 + (-6/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t1 H
include H in
theorem t2 : theta P (Entrance.Family.gauge .distinct) 2=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t2 H
include H in
theorem t3 : theta P (Entrance.Family.gauge .distinct) 3=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t3 H
include H in
theorem t4 : theta P (Entrance.Family.gauge .distinct) 4=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t4 H
include H in
theorem t5 : theta P (Entrance.Family.gauge .distinct) 5=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t5 H
include H in
theorem t6 : theta P (Entrance.Family.gauge .distinct) 6=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t6 H
include H in
theorem t7 : theta P (Entrance.Family.gauge .distinct) 7=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t7 H
include H in
theorem t8 : theta P (Entrance.Family.gauge .distinct) 8=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t8 H
include H in
theorem t9 : theta P (Entrance.Family.gauge .distinct) 9=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t9 H
include H in
theorem t10 : theta P (Entrance.Family.gauge .distinct) 10=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t10 H
include H in
theorem t11 : theta P (Entrance.Family.gauge .distinct) 11=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t11 H
include H in
theorem t12 : theta P (Entrance.Family.gauge .distinct) 12=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t12 H
include H in
theorem t13 : theta P (Entrance.Family.gauge .distinct) 13=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t13 H
include H in
theorem t14 : theta P (Entrance.Family.gauge .distinct) 14=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (6/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t14 H
include H in
theorem t15 : theta P (Entrance.Family.gauge .distinct) 15=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (6/7)*P.Y 6 + 1*P.X 7) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002.t15 H
theorem phase0 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 0))∈Set.Icc (((1933/100000) : ℚ) : ℝ) (((2949/100000) : ℚ) : ℝ) :=
  prior ⟨0,by decide⟩
theorem phase1 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 1))∈Set.Icc (((4637/100000) : ℚ) : ℝ) (((7261/100000) : ℚ) : ℝ) :=
  prior ⟨1,by decide⟩
theorem phase2 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 2))∈Set.Icc (((5547/50000) : ℚ) : ℝ) (((6953/50000) : ℚ) : ℝ) :=
  prior ⟨2,by decide⟩
theorem phase3 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 3))∈Set.Icc (((17739/100000) : ℚ) : ℝ) (((20363/100000) : ℚ) : ℝ) :=
  prior ⟨3,by decide⟩
theorem phase4 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 4))∈Set.Icc (((22051/100000) : ℚ) : ℝ) (((23067/100000) : ℚ) : ℝ) :=
  prior ⟨4,by decide⟩
theorem phase5 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 5))∈Set.Icc (((14183/50000) : ℚ) : ℝ) (((727/2500) : ℚ) : ℝ) :=
  prior ⟨5,by decide⟩
theorem phase6 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 6))∈Set.Icc (((35371/100000) : ℚ) : ℝ) (((18123/50000) : ℚ) : ℝ) :=
  prior ⟨6,by decide⟩
theorem phase7 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 7))∈Set.Icc (((42141/100000) : ℚ) : ℝ) (((42821/100000) : ℚ) : ℝ) :=
  prior ⟨7,by decide⟩
theorem phase8 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 8))∈Set.Icc (((4861/10000) : ℚ) : ℝ) (((3091/6250) : ℚ) : ℝ) :=
  prior ⟨8,by decide⟩
theorem phase9 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 9))∈Set.Icc (((3457/6250) : ℚ) : ℝ) (((56069/100000) : ℚ) : ℝ) :=
  prior ⟨9,by decide⟩
theorem phase10 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 10))∈Set.Icc (((1551/2500) : ℚ) : ℝ) (((787/1250) : ℚ) : ℝ) :=
  prior ⟨10,by decide⟩
theorem phase11 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 11))∈Set.Icc (((17233/25000) : ℚ) : ℝ) (((8711/12500) : ℚ) : ℝ) :=
  prior ⟨11,by decide⟩
theorem phase12 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 12))∈Set.Icc (((9443/12500) : ℚ) : ℝ) (((7639/10000) : ℚ) : ℝ) :=
  prior ⟨12,by decide⟩
theorem phase13 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 13))∈Set.Icc (((82179/100000) : ℚ) : ℝ) (((82859/100000) : ℚ) : ℝ) :=
  prior ⟨13,by decide⟩
theorem phase14 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 14))∈Set.Icc (((44377/50000) : ℚ) : ℝ) (((89629/100000) : ℚ) : ℝ) :=
  prior ⟨14,by decide⟩
theorem phase15 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 15))∈Set.Icc (((1199/1250) : ℚ) : ℝ) (((48317/50000) : ℚ) : ℝ) :=
  prior ⟨15,by decide⟩
theorem other_actual (_prior : Ready H before) : other.contains H := by
  exact ⟨le_rfl,le_rfl⟩
theorem rad0 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 0))∈Set.Icc (((76459/50000) : ℚ) : ℝ) (((168501/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .distinct before other).col = Column.radius (.inner 0) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .distinct before other).lo = ((76459/50000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .distinct before other).hi = ((168501/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad1 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 1))∈Set.Icc (((242351/100000) : ℚ) : ℝ) (((26197/10000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .distinct before other).col = Column.radius (.inner 1) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .distinct before other).lo = ((242351/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .distinct before other).hi = ((26197/10000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad2 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 2))∈Set.Icc (((42067/20000) : ℚ) : ℝ) (((16399/6250) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .distinct before other).col = Column.radius (.inner 2) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .distinct before other).lo = ((42067/20000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .distinct before other).hi = ((16399/6250)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad3 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 3))∈Set.Icc (((15147/6250) : ℚ) : ℝ) (((16373/6250) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .distinct before other).col = Column.radius (.inner 3) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .distinct before other).lo = ((15147/6250)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .distinct before other).hi = ((16373/6250)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad4 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 4))∈Set.Icc (((76459/50000) : ℚ) : ℝ) (((168501/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .distinct before other).col = Column.radius (.inner 4) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .distinct before other).lo = ((76459/50000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .distinct before other).hi = ((168501/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad5 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 5))∈Set.Icc (((44573/20000) : ℚ) : ℝ) (((231969/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .distinct before other).col = Column.radius (.inner 5) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .distinct before other).lo = ((44573/20000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .distinct before other).hi = ((231969/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad6 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 6))∈Set.Icc (((180037/100000) : ℚ) : ℝ) (((193009/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .distinct before other).col = Column.radius (.inner 6) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .distinct before other).lo = ((180037/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .distinct before other).hi = ((193009/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad7 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 7))∈Set.Icc (((229919/100000) : ℚ) : ℝ) (((241143/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .distinct before other).col = Column.radius (.inner 7) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .distinct before other).lo = ((229919/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .distinct before other).hi = ((241143/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad8 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 8))∈Set.Icc (((11047/6250) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .distinct before other).col = Column.radius (.inner 8) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .distinct before other).lo = ((11047/6250)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .distinct before other).hi = ((5873/3125)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad9 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 9))∈Set.Icc (((228823/100000) : ℚ) : ℝ) (((239527/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .distinct before other).col = Column.radius (.inner 9) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .distinct before other).lo = ((228823/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .distinct before other).hi = ((239527/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad10 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 10))∈Set.Icc (((180523/100000) : ℚ) : ℝ) (((96847/50000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .distinct before other).col = Column.radius (.inner 10) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .distinct before other).lo = ((180523/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .distinct before other).hi = ((96847/50000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad11 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 11))∈Set.Icc (((228823/100000) : ℚ) : ℝ) (((239527/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .distinct before other).col = Column.radius (.inner 11) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .distinct before other).lo = ((228823/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .distinct before other).hi = ((239527/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad12 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 12))∈Set.Icc (((176751/100000) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .distinct before other).col = Column.radius (.inner 12) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .distinct before other).lo = ((176751/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .distinct before other).hi = ((5873/3125)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad13 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 13))∈Set.Icc (((229919/100000) : ℚ) : ℝ) (((241143/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .distinct before other).col = Column.radius (.inner 13) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .distinct before other).lo = ((229919/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .distinct before other).hi = ((241143/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad14 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 14))∈Set.Icc (((180037/100000) : ℚ) : ℝ) (((19301/10000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .distinct before other).col = Column.radius (.inner 14) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .distinct before other).lo = ((180037/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .distinct before other).hi = ((19301/10000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad15 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 15))∈Set.Icc (((13929/6250) : ℚ) : ℝ) (((231969/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .distinct before other).col = Column.radius (.inner 15) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .distinct before other).lo = ((13929/6250)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .distinct before other).hi = ((231969/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem box (prior : Ready H before) (i : Fin lower.size) :
    (lower[i]:ℝ)≤coordinates H cols i.val ∧ coordinates H cols i.val≤(upper.getD i.val 0:ℝ) :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.sound H before other cols lower upper origins actual_check prior (other_actual H prior) i

end DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block006
