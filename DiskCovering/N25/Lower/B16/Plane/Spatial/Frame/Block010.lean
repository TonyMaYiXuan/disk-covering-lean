module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Model
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block010
open Root (radius)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.Exact.LinearCertificate
open scoped BigOperators

def cols : Array Column := #[
  (Column.half 0), (Column.half 1), (Column.half 2), (Column.half 3), (Column.half 4), (Column.half 5), (Column.half 6), (Column.half 7), (Column.half 8), (Column.half 9),
  (Column.half 10), (Column.half 11), (Column.half 12), (Column.half 13), (Column.half 14), (Column.scalar ((-1/12))), (Column.arc 1), (Column.arc 2), (Column.arc 3), (Column.arc 4),
  (Column.arc 5), (Column.arc 6), (Column.arc 7), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.chord 0 7), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.chord 4 5), (Column.angle 4 5), (Column.chord 5 6), (Column.angle 5 6), (Column.chord 6 7),
  (Column.scalar (0)), (Column.x (.site 0)), (Column.y (.site 0)), (Column.x (.witness (.outer 0))), (Column.y (.witness (.outer 0))), (Column.x (.site 1)), (Column.y (.site 1)), (Column.x (.witness (.outer 1))), (Column.y (.witness (.outer 1))), (Column.x (.site 2)),
  (Column.y (.site 2)), (Column.x (.witness (.outer 2))), (Column.y (.witness (.outer 2))), (Column.x (.site 3)), (Column.y (.site 3)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 4)), (Column.y (.site 4)), (Column.x (.witness (.outer 4))),
  (Column.y (.witness (.outer 4))), (Column.x (.site 5)), (Column.y (.site 5)), (Column.x (.witness (.outer 5))), (Column.y (.witness (.outer 5))), (Column.x (.site 6)), (Column.y (.site 6)), (Column.x (.witness (.outer 6))), (Column.y (.witness (.outer 6))), (Column.x (.site 7)),
  (Column.y (.site 7)), (Column.x (.witness (.outer 7))), (Column.y (.witness (.outer 7))), (Column.x (.site 8)), (Column.y (.site 8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.witness (.central 1))), (Column.y (.witness (.central 1))), (Column.scalar (-8)),
  (Column.scalar (-8)), (Column.x (.witness (.central 3))), (Column.y (.witness (.central 3))), (Column.x (.witness (.central 4))), (Column.y (.witness (.central 4))), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.witness (.central 7))),
  (Column.y (.witness (.central 7))), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)),
  (Column.scalar (-8)), (Column.scalar (-8)), (Column.scalar (-8)), (Column.x (.site 9)), (Column.y (.site 9)), (Column.radius (.inner 0)), (Column.scalar ((52170737652378/23914631173811))), (Column.scalar ((28256106478567/23914631173811))), (Column.radius (.inner 3)), (Column.radius (.inner 4)),
  (Column.radius (.inner 5)), (Column.radius (.inner 6)), (Column.scalar ((52170737652378/23914631173811))), (Column.radius (.inner 8)), (Column.radius (.inner 9)), (Column.radius (.inner 10)), (Column.radius (.inner 11)), (Column.radius (.inner 12)), (Column.radius (.inner 13)), (Column.radius (.inner 14)),
  (Column.radius (.inner 15)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.chord 4 8), (Column.angle 4 8), (Column.chord 5 8),
  (Column.angle 5 8), (Column.chord 6 8), (Column.angle 6 8), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0)), (Column.scalar (0)), (Column.scalar ((3/20000))), (Column.product (.inner 0)), (Column.scalar ((629/50000))), (Column.scalar ((16407696991672881/597865779345275000))), (Column.scalar ((8447/100000))), (Column.scalar ((695770943/5000000000))), (Column.scalar ((967/6250))),
  (Column.scalar ((10800423/31250000))), (Column.scalar ((10341/50000))), (Column.scalar ((782203581/2500000000))), (Column.scalar ((27581/100000))), (Column.scalar ((3023732611/5000000000))), (Column.scalar ((34331/100000))), (Column.scalar ((2862209801/5000000000))), (Column.scalar ((41329/100000))), (Column.scalar ((9152265721/10000000000))), (Column.scalar ((2383/5000))),
  (Column.scalar ((391438729/500000000))), (Column.scalar ((273/500))), (Column.scalar ((6033027/5000000))), (Column.scalar ((30611/50000))), (Column.scalar ((1291263813/1250000000))), (Column.scalar ((17081/25000))), (Column.scalar ((471623491/312500000))), (Column.scalar ((14947/20000))), (Column.scalar ((2438647891/2000000000))), (Column.scalar ((2551/3125))),
  (Column.scalar ((564018447/312500000))), (Column.scalar ((88079/100000))), (Column.scalar ((14531889973/10000000000))), (Column.scalar ((95431/100000))), (Column.scalar ((355621833207434637/170818794098650000))), (Column.scalar ((103831/1000000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((1128574275798861437/3416375881973000000))), (Column.scalar ((163493/2500000))), (Column.scalar (-5)),
  (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((6539720000000/23914631173811))), (Column.scalar ((163493/2500000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((6539720000000/23914631173811))), (Column.scalar ((235117/1000000))), (Column.scalar ((76085368826189/23914631173811))),
  (Column.scalar ((17888963662307079113/23914631173811000000))), (Column.scalar ((122927/625000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((2809760000000/3416375881973))), (Column.scalar ((122927/625000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))),
  (Column.scalar ((2809760000000/3416375881973))), (Column.scalar ((368407/1000000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((28030382473149810923/23914631173811000000))), (Column.scalar ((824933/2500000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((32997320000000/23914631173811))), (Column.scalar ((824933/2500000))),
  (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((32997320000000/23914631173811))), (Column.scalar ((504027/1000000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((38349080193357563103/23914631173811000000))), (Column.scalar ((1163983/2500000))), (Column.scalar (-5)), (Column.scalar (-5)),
  (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((46559320000000/23914631173811))), (Column.scalar ((1163983/2500000))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((46559320000000/23914631173811))), (Column.scalar ((639157/1000000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((48630496082840482673/23914631173811000000))),
  (Column.scalar ((93863/156250))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((8581760000000/3416375881973))), (Column.scalar ((93863/156250))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((8581760000000/3416375881973))),
  (Column.scalar ((772597/1000000))), (Column.scalar ((76085368826189/23914631173811))), (Column.scalar ((8397618242715306119/3416375881973000000))), (Column.scalar ((114713/156250))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((73416320000000/23914631173811))), (Column.scalar ((114713/156250))), (Column.scalar (-5)),
  (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((73416320000000/23914631173811))), (Column.phase (.outer)), (Column.radius (.outer)), (Column.scalar ((-338900000000/3416375881973))), (Column.scalar ((-4856/78125))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))),
  (Column.scalar ((-6215680000000/23914631173811))), (Column.scalar ((-4856/78125))), (Column.scalar (-5)), (Column.scalar (-5)), (Column.scalar ((100000000000000/23914631173811))), (Column.scalar ((-6215680000000/23914631173811))), (Column.scalar (0)), (Column.scalar (0)), (Column.chord 1 9), (Column.scalar (0)),
  (Column.scalar (0)), (Column.scalar (0))]
def before : Array Limit := #[
  ⟨(Column.phase (.inner 0)), (3/20000), (4061/100000)⟩,
  ⟨(Column.phase (.inner 1)), (629/50000), (1143/20000)⟩,
  ⟨(Column.phase (.inner 2)), (8447/100000), (11807/100000)⟩,
  ⟨(Column.phase (.inner 3)), (967/6250), (9181/50000)⟩,
  ⟨(Column.phase (.inner 4)), (10341/50000), (11867/50000)⟩,
  ⟨(Column.phase (.inner 5)), (27581/100000), (29977/100000)⟩,
  ⟨(Column.phase (.inner 6)), (34331/100000), (37301/100000)⟩,
  ⟨(Column.phase (.inner 7)), (41329/100000), (873/2000)⟩,
  ⟨(Column.phase (.inner 8)), (2383/5000), (25249/50000)⟩,
  ⟨(Column.phase (.inner 9)), (273/500), (14223/25000)⟩,
  ⟨(Column.phase (.inner 10)), (30611/50000), (31969/50000)⟩,
  ⟨(Column.phase (.inner 11)), (17081/25000), (8829/12500)⟩,
  ⟨(Column.phase (.inner 12)), (14947/20000), (77551/100000)⟩,
  ⟨(Column.phase (.inner 13)), (2551/3125), (83993/100000)⟩,
  ⟨(Column.phase (.inner 14)), (88079/100000), (4547/5000)⟩,
  ⟨(Column.phase (.inner 15)), (95431/100000), (48939/50000)⟩,
  ⟨(Column.radius (.inner 0)), (16623/12500), (7051/4000)⟩,
  ⟨(Column.radius (.inner 1)), (109077/50000), (277377/100000)⟩,
  ⟨(Column.radius (.inner 2)), (82369/50000), (284597/100000)⟩,
  ⟨(Column.radius (.inner 3)), (11169/5000), (268399/100000)⟩,
  ⟨(Column.radius (.inner 4)), (75641/50000), (189181/100000)⟩,
  ⟨(Column.radius (.inner 5)), (109631/50000), (246653/100000)⟩,
  ⟨(Column.radius (.inner 6)), (83371/50000), (209481/100000)⟩,
  ⟨(Column.radius (.inner 7)), (221449/100000), (64143/25000)⟩,
  ⟨(Column.radius (.inner 8)), (164263/100000), (103659/50000)⟩,
  ⟨(Column.radius (.inner 9)), (22099/10000), (255391/100000)⟩,
  ⟨(Column.radius (.inner 10)), (42183/25000), (21353/10000)⟩,
  ⟨(Column.radius (.inner 11)), (27611/12500), (63741/25000)⟩,
  ⟨(Column.radius (.inner 12)), (163153/100000), (102417/50000)⟩,
  ⟨(Column.radius (.inner 13)), (221097/100000), (127437/50000)⟩,
  ⟨(Column.radius (.inner 14)), (164987/100000), (10399/5000)⟩,
  ⟨(Column.radius (.inner 15)), (109077/50000), (30333/12500)⟩,
  ⟨(Column.chord 0 1), (883/2500), (41697/50000)⟩,
  ⟨(Column.chord 0 2), (5299/6250), (99011/100000)⟩,
  ⟨(Column.chord 0 7), (52601/100000), (80027/100000)⟩,
  ⟨(Column.chord 1 2), (11197/20000), (93513/100000)⟩,
  ⟨(Column.chord 2 3), (12191/20000), (5247/6250)⟩,
  ⟨(Column.chord 3 4), (64247/100000), (84593/100000)⟩,
  ⟨(Column.chord 4 5), (32623/50000), (10767/12500)⟩,
  ⟨(Column.chord 5 6), (65331/100000), (21417/25000)⟩,
  ⟨(Column.chord 6 7), (12673/20000), (41997/50000)⟩,
  ⟨(Column.path 0 1), (6111/100000), (10969/100000)⟩,
  ⟨(Column.path 0 2), (697/4000), (457/2000)⟩,
  ⟨(Column.path 0 3), (30703/100000), (9149/25000)⟩,
  ⟨(Column.path 0 4), (21961/50000), (12529/25000)⟩,
  ⟨(Column.path 5 3), (1138/3125), (529/1250)⟩,
  ⟨(Column.path 6 2), (23011/100000), (28439/100000)⟩,
  ⟨(Column.path 7 1), (9953/100000), (2879/20000)⟩,
  ⟨(Column.path 1 1), (49/500), (883/6250)⟩,
  ⟨(Column.path 1 2), (5771/25000), (14013/50000)⟩,
  ⟨(Column.path 1 3), (2273/6250), (2079/5000)⟩,
  ⟨(Column.path 1 4), (12533/25000), (13767/25000)⟩,
  ⟨(Column.path 6 3), (31501/100000), (35929/100000)⟩,
  ⟨(Column.path 7 2), (18663/100000), (10819/50000)⟩,
  ⟨(Column.path 2 1), (5759/50000), (7377/50000)⟩,
  ⟨(Column.path 2 2), (24387/100000), (28853/100000)⟩,
  ⟨(Column.path 2 3), (18951/50000), (21353/50000)⟩,
  ⟨(Column.path 2 4), (10319/20000), (7053/12500)⟩,
  ⟨(Column.path 7 3), (30289/100000), (34793/100000)⟩,
  ⟨(Column.path 3 1), (2831/25000), (14719/100000)⟩,
  ⟨(Column.path 3 2), (12239/50000), (1441/5000)⟩,
  ⟨(Column.path 3 3), (37891/100000), (42649/100000)⟩,
  ⟨(Column.path 3 4), (25691/50000), (56229/100000)⟩,
  ⟨(Column.path 4 1), (5837/50000), (1481/10000)⟩,
  ⟨(Column.path 4 2), (12377/50000), (29027/100000)⟩,
  ⟨(Column.path 4 3), (37947/100000), (42693/100000)⟩,
  ⟨(Column.path 5 1), (1169/10000), (14803/100000)⟩,
  ⟨(Column.path 5 2), (24611/100000), (1443/5000)⟩,
  ⟨(Column.path 6 1), (356/3125), (921/6250)⟩]
def after : Array Limit := #[
  ]
set_option maxHeartbeats 600000 in
def lower : Array ℚ := #[
  (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12),
  (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), (-1/12), 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
  -8, -8, -8, -8, -8, (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811),
  (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811), (52170737652378/23914631173811), (28256106478567/23914631173811),
  (52170737652378/23914631173811), 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, (3/20000), (49869/250000000), (629/50000), (16407696991672881/597865779345275000), (8447/100000), (695770943/5000000000), (967/6250),
  (10800423/31250000), (10341/50000), (782203581/2500000000), (27581/100000), (3023732611/5000000000), (34331/100000), (2862209801/5000000000), (41329/100000), (9152265721/10000000000), (2383/5000),
  (391438729/500000000), (273/500), (6033027/5000000), (30611/50000), (1291263813/1250000000), (17081/25000), (471623491/312500000), (14947/20000), (2438647891/2000000000), (2551/3125),
  (564018447/312500000), (88079/100000), (14531889973/10000000000), (95431/100000), (355621833207434637/170818794098650000), (103831/1000000), (76085368826189/23914631173811), (1128574275798861437/3416375881973000000), (163493/2500000), -5,
  -5, (100000000000000/23914631173811), (6539720000000/23914631173811), (163493/2500000), -5, -5, (100000000000000/23914631173811), (6539720000000/23914631173811), (235117/1000000), (76085368826189/23914631173811),
  (17888963662307079113/23914631173811000000), (122927/625000), -5, -5, (100000000000000/23914631173811), (2809760000000/3416375881973), (122927/625000), -5, -5, (100000000000000/23914631173811),
  (2809760000000/3416375881973), (368407/1000000), (76085368826189/23914631173811), (28030382473149810923/23914631173811000000), (824933/2500000), -5, -5, (100000000000000/23914631173811), (32997320000000/23914631173811), (824933/2500000),
  -5, -5, (100000000000000/23914631173811), (32997320000000/23914631173811), (504027/1000000), (76085368826189/23914631173811), (38349080193357563103/23914631173811000000), (1163983/2500000), -5, -5,
  (100000000000000/23914631173811), (46559320000000/23914631173811), (1163983/2500000), -5, -5, (100000000000000/23914631173811), (46559320000000/23914631173811), (639157/1000000), (76085368826189/23914631173811), (48630496082840482673/23914631173811000000),
  (93863/156250), -5, -5, (100000000000000/23914631173811), (8581760000000/3416375881973), (93863/156250), -5, -5, (100000000000000/23914631173811), (8581760000000/3416375881973),
  (772597/1000000), (76085368826189/23914631173811), (8397618242715306119/3416375881973000000), (114713/156250), -5, -5, (100000000000000/23914631173811), (73416320000000/23914631173811), (114713/156250), -5,
  -5, (100000000000000/23914631173811), (73416320000000/23914631173811), (-23723/1000000), (76085368826189/23914631173811), (-338900000000/3416375881973), (-4856/78125), -5, -5, (100000000000000/23914631173811),
  (-6215680000000/23914631173811), (-4856/78125), -5, -5, (100000000000000/23914631173811), (-6215680000000/23914631173811), 0, 0, 0, 0,
  0, 0]
set_option maxHeartbeats 600000 in
def upper : Array ℚ := #[
  (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (1/12),
  (1/12), (1/12), (1/12), (1/12), (1/12), (1/12), (192169/2500000), (192169/2500000), (192169/2500000), (192169/2500000),
  (192169/2500000), (192169/2500000), (192169/2500000), 1, (1/2), 1, (1/2), 1, (1/2), 1,
  (1/2), 1, (1/2), 1, (1/2), 1, (1/2), 1, (1/2), 1,
  (1/2), 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, (7051/4000), (277377/100000), (284597/100000), (268399/100000), (189181/100000),
  (246653/100000), (209481/100000), (64143/25000), (103659/50000), (255391/100000), (21353/10000), (63741/25000), (102417/50000), (127437/50000), (10399/5000),
  (30333/12500), 1, (1/2), 1, (1/2), 1, (1/2), 1, (1/2), 1,
  (1/2), 1, (1/2), 1, (1/2), (1/2), (1/2), (1/2), (1/2), (1/2),
  (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2),
  (1/2), (1/2), (1/2), (4061/100000), (28634111/400000000), (1143/20000), (317041911/2000000000), (11807/100000), (3360236779/10000000000), (9181/50000),
  (2464171219/5000000000), (11867/50000), (2245010927/5000000000), (29977/100000), (7393916981/10000000000), (37301/100000), (7813850781/10000000000), (873/2000), (55996839/50000000), (25249/50000),
  (2617286091/2500000000), (14223/25000), (3632426193/2500000000), (31969/50000), (682634057/500000000), (8829/12500), (562769289/312500000), (77551/100000), (7942540767/5000000000), (83993/100000),
  (10703815941/5000000000), (4547/5000), (47284253/25000000), (48939/50000), (1484466687/625000000), (226263/1000000), (100000000000000/23914631173811), (22626300000000/23914631173811), (330871/1250000), 5,
  5, (100000000000000/23914631173811), (26469680000000/23914631173811), (330871/1250000), 5, 5, (100000000000000/23914631173811), (26469680000000/23914631173811), (345533/1000000), (100000000000000/23914631173811),
  (34553300000000/23914631173811), (959917/2500000), 5, 5, (100000000000000/23914631173811), (5485240000000/3416375881973), (959917/2500000), 5, 5, (100000000000000/23914631173811),
  (5485240000000/3416375881973), (481203/1000000), (100000000000000/23914631173811), (48120300000000/23914631173811), (324773/625000), 5, 5, (100000000000000/23914631173811), (51963680000000/23914631173811), (324773/625000),
  5, 5, (100000000000000/23914631173811), (51963680000000/23914631173811), (613173/1000000), (100000000000000/23914631173811), (61317300000000/23914631173811), (1629017/2500000), 5, 5,
  (100000000000000/23914631173811), (65160680000000/23914631173811), (1629017/2500000), 5, 5, (100000000000000/23914631173811), (65160680000000/23914631173811), (747573/1000000), (100000000000000/23914631173811), (74757300000000/23914631173811),
  (1965017/2500000), 5, 5, (100000000000000/23914631173811), (78600680000000/23914631173811), (1965017/2500000), 5, 5, (100000000000000/23914631173811), (78600680000000/23914631173811),
  (883703/1000000), (100000000000000/23914631173811), (88370300000000/23914631173811), (1152671/1250000), 5, 5, (100000000000000/23914631173811), (92213680000000/23914631173811), (1152671/1250000), 5,
  5, (100000000000000/23914631173811), (92213680000000/23914631173811), (17593/1000000), (100000000000000/23914631173811), (1759300000000/23914631173811), (140067/2500000), 5, 5, (100000000000000/23914631173811),
  (5602680000000/23914631173811), (140067/2500000), 5, 5, (100000000000000/23914631173811), (5602680000000/23914631173811), 1, (1/2), 1, (1/2),
  1, (1/2)]
def targets : List Row := [
  ⟨#[], (-311496937/500000000000)⟩]
def other : Limit := ⟨(Column.phase (.outer)), (-23723/1000000), (17593/1000000)⟩
def origins : Array Origin := #[
  (Origin.half 0), (Origin.half 1), (Origin.half 2), (Origin.half 3), (Origin.half 4), (Origin.half 5),
  (Origin.half 6), (Origin.half 7), (Origin.half 8), (Origin.half 9), (Origin.half 10), (Origin.half 11),
  (Origin.half 12), (Origin.half 13), (Origin.half 14), (Origin.scalar ((-1/12))), (Origin.arc 1), (Origin.arc 2),
  (Origin.arc 3), (Origin.arc 4), (Origin.arc 5), (Origin.arc 6), (Origin.arc 7), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.edge 0 7 (.central 2)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.edge 4 5 (.central 5)),
  (Origin.angle 4 5), (Origin.edge 5 6 (.central 6)), (Origin.angle 5 6), (Origin.edge 6 7 (.central 7)), (Origin.scalar (0)), (Origin.coord (.site 0) true),
  (Origin.coord (.site 0) false), (Origin.coord (.witness (.outer 0)) true), (Origin.coord (.witness (.outer 0)) false), (Origin.coord (.site 1) true), (Origin.coord (.site 1) false), (Origin.coord (.witness (.outer 1)) true),
  (Origin.coord (.witness (.outer 1)) false), (Origin.coord (.site 2) true), (Origin.coord (.site 2) false), (Origin.coord (.witness (.outer 2)) true), (Origin.coord (.witness (.outer 2)) false), (Origin.coord (.site 3) true),
  (Origin.coord (.site 3) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.site 4) true), (Origin.coord (.site 4) false), (Origin.coord (.witness (.outer 4)) true),
  (Origin.coord (.witness (.outer 4)) false), (Origin.coord (.site 5) true), (Origin.coord (.site 5) false), (Origin.coord (.witness (.outer 5)) true), (Origin.coord (.witness (.outer 5)) false), (Origin.coord (.site 6) true),
  (Origin.coord (.site 6) false), (Origin.coord (.witness (.outer 6)) true), (Origin.coord (.witness (.outer 6)) false), (Origin.coord (.site 7) true), (Origin.coord (.site 7) false), (Origin.coord (.witness (.outer 7)) true),
  (Origin.coord (.witness (.outer 7)) false), (Origin.coord (.site 8) true), (Origin.coord (.site 8) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.witness (.central 1)) true),
  (Origin.coord (.witness (.central 1)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.witness (.central 3)) true), (Origin.coord (.witness (.central 3)) false), (Origin.coord (.witness (.central 4)) true),
  (Origin.coord (.witness (.central 4)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.coord (.witness (.central 7)) true),
  (Origin.coord (.witness (.central 7)) false), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)), (Origin.scalar (-8)),
  (Origin.scalar (-8)), (Origin.coord (.site 9) true), (Origin.coord (.site 9) false), (Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)), (Origin.scalar ((52170737652378/23914631173811))), (Origin.scalar ((28256106478567/23914631173811))),
  (Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)), (Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)), (Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)), (Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)), (Origin.scalar ((52170737652378/23914631173811))), (Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)),
  (Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)), (Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)), (Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)), (Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)), (Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)), (Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)),
  (Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.edge 4 8 (.central 4)), (Origin.angle 4 8), (Origin.edge 5 8 (.central 5)), (Origin.angle 5 8), (Origin.edge 6 8 (.central 6)),
  (Origin.angle 6 8), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar ((3/20000))), (Origin.product (.inner 0) (Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)) (Origin.previous 0)), (Origin.scalar ((629/50000))),
  (Origin.scalar ((16407696991672881/597865779345275000))), (Origin.scalar ((8447/100000))), (Origin.scalar ((695770943/5000000000))), (Origin.scalar ((967/6250))), (Origin.scalar ((10800423/31250000))), (Origin.scalar ((10341/50000))),
  (Origin.scalar ((782203581/2500000000))), (Origin.scalar ((27581/100000))), (Origin.scalar ((3023732611/5000000000))), (Origin.scalar ((34331/100000))), (Origin.scalar ((2862209801/5000000000))), (Origin.scalar ((41329/100000))),
  (Origin.scalar ((9152265721/10000000000))), (Origin.scalar ((2383/5000))), (Origin.scalar ((391438729/500000000))), (Origin.scalar ((273/500))), (Origin.scalar ((6033027/5000000))), (Origin.scalar ((30611/50000))),
  (Origin.scalar ((1291263813/1250000000))), (Origin.scalar ((17081/25000))), (Origin.scalar ((471623491/312500000))), (Origin.scalar ((14947/20000))), (Origin.scalar ((2438647891/2000000000))), (Origin.scalar ((2551/3125))),
  (Origin.scalar ((564018447/312500000))), (Origin.scalar ((88079/100000))), (Origin.scalar ((14531889973/10000000000))), (Origin.scalar ((95431/100000))), (Origin.scalar ((355621833207434637/170818794098650000))), (Origin.scalar ((103831/1000000))),
  (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((1128574275798861437/3416375881973000000))), (Origin.scalar ((163493/2500000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((6539720000000/23914631173811))), (Origin.scalar ((163493/2500000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((6539720000000/23914631173811))),
  (Origin.scalar ((235117/1000000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((17888963662307079113/23914631173811000000))), (Origin.scalar ((122927/625000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((2809760000000/3416375881973))), (Origin.scalar ((122927/625000))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((2809760000000/3416375881973))), (Origin.scalar ((368407/1000000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((28030382473149810923/23914631173811000000))), (Origin.scalar ((824933/2500000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((32997320000000/23914631173811))), (Origin.scalar ((824933/2500000))), (Origin.scalar (-5)), (Origin.scalar (-5)),
  (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((32997320000000/23914631173811))), (Origin.scalar ((504027/1000000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((38349080193357563103/23914631173811000000))), (Origin.scalar ((1163983/2500000))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((46559320000000/23914631173811))), (Origin.scalar ((1163983/2500000))), (Origin.scalar (-5)),
  (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((46559320000000/23914631173811))), (Origin.scalar ((639157/1000000))), (Origin.scalar ((76085368826189/23914631173811))), (Origin.scalar ((48630496082840482673/23914631173811000000))),
  (Origin.scalar ((93863/156250))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((8581760000000/3416375881973))), (Origin.scalar ((93863/156250))),
  (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((8581760000000/3416375881973))), (Origin.scalar ((772597/1000000))), (Origin.scalar ((76085368826189/23914631173811))),
  (Origin.scalar ((8397618242715306119/3416375881973000000))), (Origin.scalar ((114713/156250))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((73416320000000/23914631173811))),
  (Origin.scalar ((114713/156250))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((73416320000000/23914631173811))), (Origin.extra),
  (Origin.radius (.outer)), (Origin.scalar ((-338900000000/3416375881973))), (Origin.scalar ((-4856/78125))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))),
  (Origin.scalar ((-6215680000000/23914631173811))), (Origin.scalar ((-4856/78125))), (Origin.scalar (-5)), (Origin.scalar (-5)), (Origin.scalar ((100000000000000/23914631173811))), (Origin.scalar ((-6215680000000/23914631173811))),
  (Origin.scalar (0)), (Origin.scalar (0)), (Origin.edge 1 9 (.outer 0)), (Origin.scalar (0)), (Origin.scalar (0)), (Origin.scalar (0))]

theorem actual_check : (DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.check .paired before other cols lower upper) (origins) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16} {P : CatalogPlacement C hB} (H : Chart P .paired)

include H in
theorem t0 : theta P (Entrance.Family.gauge .paired) 0=((27/56) + (-6/7)*P.X 0 + (-6/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t0 H
include H in
theorem t1 : theta P (Entrance.Family.gauge .paired) 1=((27/56) + (1/7)*P.X 0 + (-6/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t1 H
include H in
theorem t2 : theta P (Entrance.Family.gauge .paired) 2=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t2 H
include H in
theorem t3 : theta P (Entrance.Family.gauge .paired) 3=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t3 H
include H in
theorem t4 : theta P (Entrance.Family.gauge .paired) 4=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t4 H
include H in
theorem t5 : theta P (Entrance.Family.gauge .paired) 5=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t5 H
include H in
theorem t6 : theta P (Entrance.Family.gauge .paired) 6=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t6 H
include H in
theorem t7 : theta P (Entrance.Family.gauge .paired) 7=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t7 H
include H in
theorem t8 : theta P (Entrance.Family.gauge .paired) 8=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t8 H
include H in
theorem t9 : theta P (Entrance.Family.gauge .paired) 9=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t9 H
include H in
theorem t10 : theta P (Entrance.Family.gauge .paired) 10=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t10 H
include H in
theorem t11 : theta P (Entrance.Family.gauge .paired) 11=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t11 H
include H in
theorem t12 : theta P (Entrance.Family.gauge .paired) 12=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t12 H
include H in
theorem t13 : theta P (Entrance.Family.gauge .paired) 13=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (-1/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t13 H
include H in
theorem t14 : theta P (Entrance.Family.gauge .paired) 14=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (6/7)*P.Y 6) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t14 H
include H in
theorem t15 : theta P (Entrance.Family.gauge .paired) 15=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (6/7)*P.Y 6 + 1*P.X 7) := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007.t15 H
theorem phase0 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 0))∈Set.Icc (((3/20000) : ℚ) : ℝ) (((4061/100000) : ℚ) : ℝ) :=
  prior ⟨0,by decide⟩
theorem phase1 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 1))∈Set.Icc (((629/50000) : ℚ) : ℝ) (((1143/20000) : ℚ) : ℝ) :=
  prior ⟨1,by decide⟩
theorem phase2 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 2))∈Set.Icc (((8447/100000) : ℚ) : ℝ) (((11807/100000) : ℚ) : ℝ) :=
  prior ⟨2,by decide⟩
theorem phase3 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 3))∈Set.Icc (((967/6250) : ℚ) : ℝ) (((9181/50000) : ℚ) : ℝ) :=
  prior ⟨3,by decide⟩
theorem phase4 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 4))∈Set.Icc (((10341/50000) : ℚ) : ℝ) (((11867/50000) : ℚ) : ℝ) :=
  prior ⟨4,by decide⟩
theorem phase5 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 5))∈Set.Icc (((27581/100000) : ℚ) : ℝ) (((29977/100000) : ℚ) : ℝ) :=
  prior ⟨5,by decide⟩
theorem phase6 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 6))∈Set.Icc (((34331/100000) : ℚ) : ℝ) (((37301/100000) : ℚ) : ℝ) :=
  prior ⟨6,by decide⟩
theorem phase7 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 7))∈Set.Icc (((41329/100000) : ℚ) : ℝ) (((873/2000) : ℚ) : ℝ) :=
  prior ⟨7,by decide⟩
theorem phase8 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 8))∈Set.Icc (((2383/5000) : ℚ) : ℝ) (((25249/50000) : ℚ) : ℝ) :=
  prior ⟨8,by decide⟩
theorem phase9 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 9))∈Set.Icc (((273/500) : ℚ) : ℝ) (((14223/25000) : ℚ) : ℝ) :=
  prior ⟨9,by decide⟩
theorem phase10 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 10))∈Set.Icc (((30611/50000) : ℚ) : ℝ) (((31969/50000) : ℚ) : ℝ) :=
  prior ⟨10,by decide⟩
theorem phase11 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 11))∈Set.Icc (((17081/25000) : ℚ) : ℝ) (((8829/12500) : ℚ) : ℝ) :=
  prior ⟨11,by decide⟩
theorem phase12 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 12))∈Set.Icc (((14947/20000) : ℚ) : ℝ) (((77551/100000) : ℚ) : ℝ) :=
  prior ⟨12,by decide⟩
theorem phase13 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 13))∈Set.Icc (((2551/3125) : ℚ) : ℝ) (((83993/100000) : ℚ) : ℝ) :=
  prior ⟨13,by decide⟩
theorem phase14 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 14))∈Set.Icc (((88079/100000) : ℚ) : ℝ) (((4547/5000) : ℚ) : ℝ) :=
  prior ⟨14,by decide⟩
theorem phase15 (prior : Ready H before) :
    (Contraction.Ray.phase H (.inner 15))∈Set.Icc (((95431/100000) : ℚ) : ℝ) (((48939/50000) : ℚ) : ℝ) :=
  prior ⟨15,by decide⟩
theorem other_actual (prior : Ready H before) : other.contains H := by
  change _≤Contraction.Owner.zeta H ∧ Contraction.Owner.zeta H≤_
  have u2:=abs_le.mp (exterior_turn H (by decide) 2 (by decide))
  have t2:=phase2 H prior
  change _≤theta P (Entrance.Family.gauge .paired) 2 ∧ theta P (Entrance.Family.gauge .paired) 2≤_ at t2
  norm_num [Contraction.Owner.wrap] at u2
  have u14:=abs_le.mp (exterior_turn H (by decide) 14 (by decide))
  have t14:=phase14 H prior
  change _≤theta P (Entrance.Family.gauge .paired) 14 ∧ theta P (Entrance.Family.gauge .paired) 14≤_ at t14
  norm_num [Contraction.Owner.wrap] at u14
  change (((-23723/1000000) : ℚ) : ℝ)≤Contraction.Owner.zeta H ∧ Contraction.Owner.zeta H≤(((17593/1000000) : ℚ) : ℝ)
  constructor
  · linarith only [u2.1,t2.1]
  · linarith only [u14.2,t14.2]
theorem rad0 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 0))∈Set.Icc (((16623/12500) : ℚ) : ℝ) (((7051/4000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .paired before other).col = Column.radius (.inner 0) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .paired before other).lo = ((16623/12500)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 0)) (Origin.previous 16)).limit .paired before other).hi = ((7051/4000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad1 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 1))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) (((277377/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .paired before other).col = Column.radius (.inner 1) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .paired before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 1)) (Origin.previous 17)).limit .paired before other).hi = ((277377/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad2 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 2))∈Set.Icc (((82369/50000) : ℚ) : ℝ) (((284597/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .paired before other).col = Column.radius (.inner 2) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .paired before other).lo = ((82369/50000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 2)) (Origin.previous 18)).limit .paired before other).hi = ((284597/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad3 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 3))∈Set.Icc (((11169/5000) : ℚ) : ℝ) (((268399/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .paired before other).col = Column.radius (.inner 3) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .paired before other).lo = ((11169/5000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 3)) (Origin.previous 19)).limit .paired before other).hi = ((268399/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad4 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 4))∈Set.Icc (((75641/50000) : ℚ) : ℝ) (((189181/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .paired before other).col = Column.radius (.inner 4) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .paired before other).lo = ((75641/50000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 4)) (Origin.previous 20)).limit .paired before other).hi = ((189181/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad5 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 5))∈Set.Icc (((109631/50000) : ℚ) : ℝ) (((246653/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .paired before other).col = Column.radius (.inner 5) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .paired before other).lo = ((109631/50000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 5)) (Origin.previous 21)).limit .paired before other).hi = ((246653/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad6 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 6))∈Set.Icc (((83371/50000) : ℚ) : ℝ) (((209481/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .paired before other).col = Column.radius (.inner 6) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .paired before other).lo = ((83371/50000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 6)) (Origin.previous 22)).limit .paired before other).hi = ((209481/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad7 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 7))∈Set.Icc (((221449/100000) : ℚ) : ℝ) (((64143/25000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .paired before other).col = Column.radius (.inner 7) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .paired before other).lo = ((221449/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 7)) (Origin.previous 23)).limit .paired before other).hi = ((64143/25000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad8 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 8))∈Set.Icc (((164263/100000) : ℚ) : ℝ) (((103659/50000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .paired before other).col = Column.radius (.inner 8) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .paired before other).lo = ((164263/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 8)) (Origin.previous 24)).limit .paired before other).hi = ((103659/50000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad9 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 9))∈Set.Icc (((22099/10000) : ℚ) : ℝ) (((255391/100000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .paired before other).col = Column.radius (.inner 9) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .paired before other).lo = ((22099/10000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 9)) (Origin.previous 25)).limit .paired before other).hi = ((255391/100000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad10 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 10))∈Set.Icc (((42183/25000) : ℚ) : ℝ) (((21353/10000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .paired before other).col = Column.radius (.inner 10) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .paired before other).lo = ((42183/25000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 10)) (Origin.previous 26)).limit .paired before other).hi = ((21353/10000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad11 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 11))∈Set.Icc (((27611/12500) : ℚ) : ℝ) (((63741/25000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .paired before other).col = Column.radius (.inner 11) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .paired before other).lo = ((27611/12500)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 11)) (Origin.previous 27)).limit .paired before other).hi = ((63741/25000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad12 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 12))∈Set.Icc (((163153/100000) : ℚ) : ℝ) (((102417/50000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .paired before other).col = Column.radius (.inner 12) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .paired before other).lo = ((163153/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 12)) (Origin.previous 28)).limit .paired before other).hi = ((102417/50000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad13 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 13))∈Set.Icc (((221097/100000) : ℚ) : ℝ) (((127437/50000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .paired before other).col = Column.radius (.inner 13) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .paired before other).lo = ((221097/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 13)) (Origin.previous 29)).limit .paired before other).hi = ((127437/50000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad14 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 14))∈Set.Icc (((164987/100000) : ℚ) : ℝ) (((10399/5000) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .paired before other).col = Column.radius (.inner 14) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .paired before other).lo = ((164987/100000)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 14)) (Origin.previous 30)).limit .paired before other).hi = ((10399/5000)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad15 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.inner 15))∈Set.Icc (((52170737652378/23914631173811) : ℚ) : ℝ) (((30333/12500) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)) (by decide +kernel)
  have hcol : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .paired before other).col = Column.radius (.inner 15) := by decide +kernel
  have hlo : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .paired before other).lo = ((52170737652378/23914631173811)) := by decide +kernel
  have hhi : ((Origin.meet (Origin.radius (.inner 15)) (Origin.previous 31)).limit .paired before other).hi = ((30333/12500)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem rad31 (prior : Ready H before) :
    (Contraction.Ray.rad (P:=P) (.outer))∈Set.Icc (((76085368826189/23914631173811) : ℚ) : ℝ) (((100000000000000/23914631173811) : ℚ) : ℝ) := by
  have h := DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Origin.sound H before other prior (other_actual H prior)
    (Origin.radius (.outer)) (by decide +kernel)
  have hcol : ((Origin.radius (.outer)).limit .paired before other).col = Column.radius (.outer) := by decide +kernel
  have hlo : ((Origin.radius (.outer)).limit .paired before other).lo = ((76085368826189/23914631173811)) := by decide +kernel
  have hhi : ((Origin.radius (.outer)).limit .paired before other).hi = ((100000000000000/23914631173811)) := by decide +kernel
  simpa only [Contraction.Limit.contains, hcol, hlo, hhi, Contraction.Column.val] using h
theorem phase31 (prior : Ready H before) :
    (Contraction.Ray.phase H .outer)∈Set.Icc (((-23723/1000000) : ℚ) : ℝ) (((17593/1000000) : ℚ) : ℝ) :=
  other_actual H prior
theorem box (prior : Ready H before) (i : Fin lower.size) :
    (lower[i]:ℝ)≤coordinates H cols i.val ∧ coordinates H cols i.val≤(upper.getD i.val 0:ℝ) :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.sound H before other cols lower upper origins actual_check prior (other_actual H prior) i

end DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block010
