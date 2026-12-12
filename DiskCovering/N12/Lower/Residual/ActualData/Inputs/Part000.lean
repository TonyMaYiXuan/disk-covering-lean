module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs.Common

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Inputs.Actual


namespace case_9_1_290

def edgesArray : Array (Fin 28 × Fin 28) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (19,9), (19,10), (19,18), (20,9), (20,17), (20,18), (21,10), (21,11), (21,18), (22,11), (22,12), (22,18), (23,12), (23,13), (23,18), (24,13), (24,14), (24,18), (25,14), (25,15), (25,18), (26,15), (26,16), (26,18), (27,16), (27,17), (27,18)]
def edges : Fin 45 → Fin 28 × Fin 28 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 28 × Fin 28 := anchorPairs9 28

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 28 45 36 :=
  ![⟨rationalVector 45 1000000000000000 "a5horcyok a5horcxp4 a5horcxsz a5horcxz3 a5horcxtm a5horcyhl a5horcyk7 a5horcyk1 a5horcyox a5horcy14 a5horcyci a5horcy4h a5horcy0o a5horcyga a5horcygp a5horcyg3 a5horcy9j a5horcydz 5eh251009 5eh25101a 89y8tz5pw 5eh2510eq 5eh251076 89y8tz5q3 5eh250zvs 5eh250zky 89y8tz5d3 5eh251058 5eh250zy4 89y8tz5jn 5eh25100o 5eh25102j 89y8tz5c3 5eh25101b 5eh2510b5 89y8tz5qs 5eh250zrw 5eh250zws 89y8tz5jn 5eh25109t 5eh251092 89y8tz61s 5eh25100e 5eh250zt1 89y8tz53e", rationalVector 36 1000000000000000000 "6zy71f6bhvv zzvzuctwir o6qjena2ml njk0s5jbms njk0s5js0t o6qjenaha1 zzvzucwqdy 6zy71f6uup0 6zy71f6faaq zzvzucv37m o6qjen9kiz njk0s5j5jy njk0s5iylf o6qjen9orb zzvzucugjo 6zy71f6vq8s zzvzucv48m o6qjen9swu njk0s5iqet njk0s5il3f o6qjen96hv 6zy71f6yf8q zzvzucw3zu o6qjena18b njk0s5j1rm njk0s5itsu 6zy71f6n2so zzvzucuku5 o6qjen9z4t njk0s5iwso 6zy71f6jpd8 zzvzucw7rj o6qjena7xx 6zy71f6ttnk zzvzucva3p 6zy71f6s1lh", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 1
  index := 290
  vertices := 28
  edgeCount := 45
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,9),(7,8,9)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_1_290

namespace case_9_2_2544

def edgesArray : Array (Fin 31 × Fin 31) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (20,9), (20,10), (20,18), (21,9), (21,17), (21,18), (22,10), (22,11), (22,18), (23,11), (23,12), (23,18), (24,12), (24,13), (24,18), (25,13), (25,14), (25,18), (26,14), (26,15), (26,18), (27,15), (27,16), (27,18), (28,16), (28,17), (28,19), (29,16), (29,18), (29,19), (30,17), (30,18), (30,19)]
def edges : Fin 51 → Fin 31 × Fin 31 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 31 × Fin 31 := anchorPairs9 31

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 31 51 36 :=
  ![⟨rationalVector 51 1000000000000000 "bnekh2m9t b38m3wvld 97p9rdked 9n57e2qzw am43tw3er a49v2sgn7 a49v2rpmf am43tvpfu 9n57e33hg 97p9rduk0 b38m3v8bm bnekh5fjb 8ppcphwqi 8bk0x5uqo c2r1yxtyo c2r1yxneo 8bk0x4qe5 8ppcpgcvy 2a3uy89ok 2kep25jmr 3q0wfblar 96k0r54q3 adddtuu5i f1989arrq 7p5796x5y 6tg1jztlp b4v0k5dm4 4isq8kxq4 53c13d99v 7d9nmbpkd 53c13f1s5 4isq8m52j 7d9nme1eq 6tg1jy9fr 7p5794i81 b4v0k2hhh 2kep26tvc 2a3uy8w2d 3q0wfdh5f 96k0r6d39 adddtvh6m f1989c486 0 @1,8", rationalVector 36 1000000000000000000 "71jm34f2dn6 19f3in3ko0h rusvsp0r96 omhspmcvpo tqn3i5fkm3 mbzh1he2ou 1mjxiy25eu2 6s99pzh52ak 6v8ghzcaeq8 wzcwfthqsw kti9f8s80u omhspms4e1 igpg1a58kh pvhh8xn8ih n2fxqq35wo 72q4g0e7x2r wzcwfzgiku rusvsro8rs ka3eag7b7x rt41xbb8f9 kmt67vyow8 6v8ghzd05a9 19f3imwbvsy kmt67xhzd1 rt41x9jh3u ka3eac412v 71jm3451t8n n2fxquqlev pvhh8y71po igpg17w0zs 6s99q0xrhtq 1mjxiy5sf3n mbzh1f25x0 6v6ntxpelre grt1z6v56j 6v6ntx4uehi", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 2
  index := 2544
  vertices := 31
  edgeCount := 51
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,9),(7,8,10),(7,9,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_2_2544

namespace case_9_2_2545

def edgesArray : Array (Fin 31 × Fin 31) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (20,9), (20,10), (20,18), (21,9), (21,17), (21,18), (22,10), (22,11), (22,18), (23,11), (23,12), (23,18), (24,12), (24,13), (24,18), (25,13), (25,14), (25,18), (26,14), (26,15), (26,18), (27,15), (27,16), (27,19), (28,15), (28,18), (28,19), (29,16), (29,17), (29,19), (30,17), (30,18), (30,19)]
def edges : Fin 51 → Fin 31 × Fin 31 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 31 × Fin 31 := anchorPairs9 31

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 31 51 36 :=
  ![⟨rationalVector 51 1000000000000000 "e2ci4n3sn d7sme5li4 8j476lur5 8f6f7aloe cmaid8tr3 cmai9u2bi 8f6f4a49z 8j47et9it d7smi2ihq e2ci2ra5r 9atlwuxuv 9hxy1ih6c f58zfk6nt 0 0 f58z6u1ru 9hxxnjulp 9atm5ti1g 0 0 0 d1erj6yrj ebfju4mxs lklodotdk b3enhl345 adyrrh8we g0wm6vluw 0 52hbt 0 adyrl04wi b3enkwhh2 g0wm5rgxr @f,3 d1erf3cx9 ebfk2jx2a lklohl3ns @6,3 @1,9", rationalVector 36 1000000000000000000 "79y9xwint10 1yr94k6pj63 ovw9eu1l6p 16ryt33kwt3 vd8yf93l2u plch7z812p 1tjbnihhzt4 7ryda9ccwam 70gor5l58nq eh76gwmeup ovw9cqyokk i8ye7xomrv ew078jat99 ew0735yjgj i8ye3zxt1q 70gopq6msoq 1yr94b7d7fx qvb3p8lrtq lx7xtlg26u lx7xlorogb qvb3jfwbdi 79ya2kqilhu i8yea0s1br ew07a8ki31 ew074v889p i8ye6317l5 7ryd6ntkf90 1tjbny6ddro plcgzizmne vd8y9fw9fy 7pzjbii8hod irm8xdbtrd n02knfko5v fb8d0egkpr irm90398s8 7pzj3i35oi1", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 2
  index := 2545
  vertices := 31
  edgeCount := 51
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,10),(6,9,10),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_2_2545

namespace case_9_2_2546

def edgesArray : Array (Fin 31 × Fin 31) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (20,9), (20,10), (20,18), (21,9), (21,17), (21,18), (22,10), (22,11), (22,18), (23,11), (23,12), (23,18), (24,12), (24,13), (24,18), (25,13), (25,14), (25,18), (26,14), (26,15), (26,19), (27,14), (27,18), (27,19), (28,15), (28,16), (28,19), (29,16), (29,17), (29,19), (30,17), (30,18), (30,19)]
def edges : Fin 51 → Fin 31 × Fin 31 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 31 × Fin 31 := anchorPairs9 31

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 31 51 36 :=
  ![⟨rationalVector 51 1000000000000000 "emxvouaqr c1ry4hwgy a71gdm9yo apytxwi09 apytxwi04 a71gdm9z2 c1ry4hwhk emxvouaqy bgh1s41hz btthz7qjt jfzj4dm5a 0 @1,3 jfzj4dm58 btthz7qjr bgh1s41i0 2gbb4bg17 2qhfhkx2d 3v9odo0rj czk9v549p jaqmdv8ez q8mxucrpy 6a9nyeixg 51f0126ju 7zrprf6nb 51f0126k6 6a9nyeixy 7zrprf6nw 2qhfhkx25 2gbb4bg10 3v9odo0r9 czk9v549s jaqmdv8f1 q8mxucrq0 @p,4 @1,b", rationalVector 36 1000000000000000000 "7z123okuqs6 14s6dgfa0en 12kigwkkgdo 12i2b1s45bd wpua7ty8ro 0 22dphjwxl6u 8t9mrxpkg6a 7cgvzmy9aml 14s6dgfa22d q3c8gicuw4 lymwvtahpm 0 mpbp9j5su3 v1wue731wb 7z123okv3ea v1wue731g5 mpbp9j5swb 0 lymwvtaht7 q3c8gicv5d 8t9mrxpkiss 22dphjwxmde 0 wpua7ty9ap 12i2b1s464n 9xn7fqfl677 0 xhsqejqybl 13edg0ejn8j 0 sh37h8lauu xhsqejqyhi 0 0 9xn7fqfl52f", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 2
  index := 2546
  vertices := 31
  edgeCount := 51
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,10),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_2_2546

namespace case_9_2_2547

def edgesArray : Array (Fin 31 × Fin 31) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (20,9), (20,10), (20,18), (21,9), (21,17), (21,18), (22,10), (22,11), (22,18), (23,11), (23,12), (23,18), (24,12), (24,13), (24,18), (25,13), (25,14), (25,19), (26,13), (26,18), (26,19), (27,14), (27,15), (27,19), (28,15), (28,16), (28,19), (29,16), (29,17), (29,19), (30,17), (30,18), (30,19)]
def edges : Fin 51 → Fin 31 × Fin 31 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 31 × Fin 31 := anchorPairs9 31

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 31 51 36 :=
  ![⟨rationalVector 51 1000000000000000 "jb8txri03 5vz2v78rg 407gzj113 407gzo3ru 5vz2vhe89 jb8txhifa dq16daaol fbuuamyuj sxjbexf5r 0 @1,5 sxjbf0z7h fbuuazzev dq16d9fly @6,3 hkoefx98e sssju808v 11ei1wv79t 3sbgnzgay 3sbgo5izr 4yna798fg @9,3 hkoefwxyb sssjttihg 11ei1wrnti @6,3 kvq8 @s,6 @1,8", rationalVector 36 1000000000000000000 "3elbmhx16bo 1avxmj5q7p4 17t5lh9acvd 1a8712r7f2f 0 0 32al0etldgd azg7ohiuhud 3elbmmp5w8u a4tz6y8phj aoytabfv7x 0 0 aoytack53x a4tz71heqw azg7oe43ygg 32al0e619pb 0 0 1a87130aco8 17t5lhrbos5 dybsrbm7k7t 0 0 1pu37bga8e6 1mlnt2q83qs 0 0 1t8xwvm3j4q 1pu37btlf1y 0 @1,4 dybsriovaq6", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 2
  index := 2547
  vertices := 31
  edgeCount := 51
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,10),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_2_2547

namespace case_9_3_20967

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,18), (28,15), (28,16), (28,18), (29,16), (29,17), (29,19), (30,16), (30,18), (30,19), (31,17), (31,18), (31,20), (32,17), (32,19), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "bnekh5cw9 b38m3zher 97p9rfkr2 9n57e3ri7 am43twf96 a49v2spyz a49v2qvoq am43tth3y 9n57e0cr5 97p9rbd3j b38m3swdf bnekh2fa2 8ppcpfoop 8bk0x5he1 c2r1yyjdr c2r1yz9w9 8bk0x72u1 8ppcpid0z 2a3uy8ob1 2kep25l0s 3q0wfd6sg 96k0r5pgf adddtvy9n f1989bug9 7p5797cda 6tg1k0441 b4v0k672l 4isq8l20i 53c13daq9 7d9nmbtwj 53c13exmd 4isq8ltr7 7d9nmdav9 6tg1jxohi 7p5794pbm b4v0k1wy0 2kep25xp9 2a3uy8ggf 3q0wfbfzf 96k0r5y2v adddtvgpu f1989bzvg 0 @1,e", rationalVector 36 1000000000000000000 "71jm366cd19 19f3in8wyo5 rusvsqeu8k omhsplkk7m tqn3i5stfs mbzh1iflw7 1mjxiyary4f 6s99q1acmop 6v8ghzw6a6o wzcwftu5cx kti9f7bgxw omhspm4419 igpg1a9sb5 pvhh91kd7f n2fxqv37v8 72q4g05gbeu wzcwfvj2zy rusvsoxetg ka3eaept0a rt41xdgy1x kmt67zpfgm 6v8ghxg8u5u 19f3impq0tj kmt67tspa3 rt41x8p8lw ka3eadpm3t 71jm328gmzs n2fxqoq2wn pvhh8vb2tn igpg17ssr2 6s99pz0iwk4 1mjxiy2r4nw mbzh1fxvku 6v6ntxoyyzq grt1z83owv 6v6ntyq15mp", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20967
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,9),(7,8,10),(7,9,10),(8,9,11),(8,10,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20967

namespace case_9_3_20968

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,18), (28,15), (28,16), (28,18), (29,16), (29,17), (29,19), (30,16), (30,18), (30,20), (31,16), (31,19), (31,20), (32,17), (32,18), (32,20), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "bnekh3si8 b38m3tixv 97p9rc2cb 9n57e1ixh am43tudt1 a49v2quvi a49v2ro9t am43tvv63 9n57e3fr8 97p9recdf b38m3wfqc bnekh6gaf 8ppcpj9kc 8bk0x6yt9 c2r1yyt4s c2r1yy22p 8bk0x50yb 8ppcphchz 2a3uy8u8f 2kep26osf 3q0wfcn8p 96k0r5x4p adddtuyy2 f1989bds4 7p57948xu 6tg1jxx5o b4v0k1wrk 4isq8llzs 53c13earu 7d9nmcwoz 53c13dvv8 4isq8ljd6 7d9nmcsen 6tg1jyx68 7p5794y8d b4v0k3em5 2kep26ytm 2a3uy97fj 3q0wfe6eg 96k0r6fc4 adddtv2y2 f1989bowa pla 0 8qg afu 0 0 2vf 0 @1,7", rationalVector 36 1000000000000000000 "71jm32rn2bb 19f3imrn7c0 rusvsobebg omhsplxg1i tqn3i5lvv4 mbzh1hhlf2 1mjxiy1rik3 6s99q051933 6v8ghy9r2f8 wzcwfui9ia kti9f7oagd omhsplyqqk igpg19i02y pvhh8vb5v1 n2fxqrkttj 72q4fzqmo5r wzcwfv41ih rusvsq1iah ka3eaf27dd rt41x7xr4h kmt67v5zp3 6v8ghzkx7e1 19f3in0it13 kmt67zchcw rt41xa72z5 ka3eae6e8v 71jm34qld1j n2fxqwycag pvhh8yz59m igpg19x1m6 6s99q1w8wez 1mjxiy7hfyu mbzh1i10oo 6v6ntylpcxx grt1z92gwl 6v6ntxf1ktw", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20968
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,9),(7,8,10),(7,9,11),(7,10,11),(8,9,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20968

namespace case_9_3_20969

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,18), (28,15), (28,16), (28,19), (29,15), (29,18), (29,19), (30,16), (30,17), (30,19), (31,17), (31,18), (31,20), (32,17), (32,19), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "e2ciitkbt d7slq3clx 8j46soyu2 8f6f8x4i1 cmaifmgy2 cmaivqeta 8f6fs0cwi 8j46kl8qh d7sluecm7 e2ci8roh3 9atm4c1zv 9hxy2n90o f58zjj6pm 0 0 f58z4pnux 9hxxlu59a 9atmf0wu3 0 6337i 16777 d1ervhgko ebfjt6swz lklon1w5x b3emy93uk adyrps7i5 g0wlojvek 0 0 0 adys3k3z9 b3en5x6t5 g0wm5pkp5 @6,3 d1erlkaaq ebfk4lycn lkloq327l @6,3 @1,f", rationalVector 36 1000000000000000000 "79y9lqfhqo2 1yr9440ow6c ovw92t9r4m 16rysep8mos vd8yjfq513 plch6n8bp6 1tjbnrhp4ek 7rydhajz20n 70gosru7i6o eh761dykjw ovw8jwgica i8ydzmhj4n ew06yzrry5 ew06ov281h i8ydvbj4jq 70gp4ntetf3 1yr95313w07 qvb4i3o220 lx7yd2tvxn lx7xy5trqs qvb4bricee 79y9jiugz8q i8yee7d32z ew07aw0j66 ew070raz1f i8ye9weoem 7rydb4uqrop 1tjbo667cd7 plcgq8ab6i vd8yd9g087 7pzjddj0etv irm93rcx25 n02l6f6yjx fb8d2rwfbh irm9c3pft7 7pzj2dst2ws", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20969
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,10),(6,9,10),(7,8,10),(8,9,11),(8,10,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20969

namespace case_9_3_20970

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,18), (28,15), (28,16), (28,19), (29,15), (29,18), (29,19), (30,16), (30,17), (30,20), (31,16), (31,18), (31,19), (32,16), (32,18), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "cx7srs41p ckqzqv1be 854qmypje 83e7ylqd6 cba3muqd5 cba3wzlxd 83e89wfua 854qhryw5 ckqzotjm2 cx7svejwu 8gf7a4ej8 8j3o57u4u dbtyqo1hk 70lpc6qh7 70lpbtmnp dbtyswkah 8j3o708z5 8gf773gjf 0 0 0 bp4enqdcp c6f17i7o4 ikdpmiqoo awmnz3mnm alfa225nf gbmxk1f77 @9,3 alfaam6ph awmnz9q7b gbmxrjbqb @6,3 bp4eo4knr c6f15aov2 ikdpm2ggh @6,3 @1,6 32yr64if0 32yr5v3fo 0 2i5mw68l2 2i5mvquf1 @9,4", rationalVector 36 1000000000000000000 "6vddokq1ozq 1wksb92oiml nd01lvjm7h 11pmrkuuitk ptvriprbyl thlnsptwpk 1t5lv6kcb5f 72kc91az7gm 6r98d3njbwo egyufykeg0 nd01dx0nir g00y5y6kbu i9mddoqcjj i9mdfgxii8 g00y66tn9m 6r98kcuss06 1wksbncjsw2 o5oywnz6hm rkvxpdaef9 rkvxs27u1r o5oyx10utk 6vddm4vv2a8 g00yd3zywx i9mdlv2h9q i9mdnn9n98 g00ydcn1ut 72kcbeqcilj 1t5lv5g8tzv thlnyqxkl7 ptvrlv3fj0 70xsr13juwn k74eib1335 howjc1lsrp 55m1lcv0rdj k74egmycet 70xssau1da2", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20970
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,10),(6,9,10),(7,8,11),(7,9,10),(7,9,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20970

namespace case_9_3_20971

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,18), (28,15), (28,16), (28,19), (29,15), (29,18), (29,19), (30,16), (30,17), (30,20), (31,16), (31,19), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "e2cifneb2 d7sm3ptb0 8j470ba5i 8f6f8q65n cmaieksl8 cmaihujdo 8f6fc99gn 8j46xtjsn d7sm4ahan e2cieqsfw 9atmbmrof 9hxxpn2z5 f58z819pq 0 0 f58z6fc9s 9hxxo4j3u 9atmcc3vq 0 2lnb3 1nfte d1errsb8r ebfjudfnq lklolz14l b3en9avhg adyrqzyf6 g0wlxnzbg 0 0 0 adyrtucss b3enbj4k8 g0wm1splu @6,3 d1erqqhc2 ebfjvtmyc lklomjdgh @6,3 @1,f", rationalVector 36 1000000000000000000 "79y9sljqvy4 1yr94kkyotm ovw96lsm8d 16ryt7q6rz1 vd8ymnuekj plch2crkui 1tjbnxavf67 7rydftznaym 70gosaclaz7 eh765zq2rs ovw94ws455 i8ye4iv9oz ew06yyp9aa ew06xl42by i8ye3vru8x 70gougl0clu 1yr94u48b83 qvb40x93hm lx7xt4su48 lx7xr3sapj qvb3zz8w2x 79y9rph8rje i8ye5ys58e ew0705227b ew06yrgv8u i8ye5bopsa 7rydfez91t2 1tjbnzq4tjr plch09l39r vd8ylwh297 7pzj4tcq74j irm90bbsq7 n02kzij0cy fb8cvtlvat irm91e2xhi 7pzj3r5wn5t", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20971
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,10),(6,9,10),(7,8,11),(7,10,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20971

namespace case_9_3_20972

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,18), (28,15), (28,16), (28,19), (29,15), (29,18), (29,19), (30,16), (30,17), (30,20), (31,16), (31,19), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "e2cihfwcv d7sm4bup0 8j46ykek5 8f6fa61g1 cmaig6ykz cmaiib89m 8f6fd61sq 8j46tgvk2 d7slzslp6 e2cijgk0t 9atmhlyd3 9hxxj4k5b f58z3h0pu 0 0 f58z6ynri 9hxxop8b1 9atmdfhzt 0 0 0 d1erstzxo ebfjvb0bj lklonzi2m b3enbqe2i adyrsrzkq g0wlztc7g @9,3 adyrtlcz0 b3en80s52 g0wlxu89v @6,3 d1ervmiqf ebfjslar8 lkloofq9u @6,3 @1,f", rationalVector 36 1000000000000000000 "79y9s1eag1s 1yr94xweaeu ovw92p2fl3 16rytc609sx vd8yqa27nc plch0z6c7f 1tjbo3b42gt 7rydgvdhoha 70got6ib6u5 eh76294k77 ovw94z4g8v i8ye4s5uem ew06wnmjtl ew06y4oyjp i8ye55mefp 70gouvxtntq 1yr94svzqjn qvb42l2v9e lx7xqs4lgm lx7xsy9i60 qvb434wc1y 79y9ooxce8u i8ye24otj8 ew06uhqb0z ew06vyspqv i8ye2i5dk9 7rydithrxx1 1tjbnz15lt0 plch24vul9 vd8yp8imix 7pzj0wluxnz irm91wgvfe n02l283r9y fb8cuiztmz irm90ff6lo 7pzj453b0lm", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20972
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,10),(6,9,10),(7,8,11),(7,10,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20972

namespace case_9_3_20973

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,18), (28,15), (28,16), (28,19), (29,15), (29,18), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,19), (32,17), (32,18), (32,20), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "e2cihxbzl d7sm171ar 8j46y2i33 8f6f6mpcw cmaid9s7d cmainfkna 8f6fj1wai 8j46q3ct3 d7slxx89i e2cic0rl1 9atm8pe83 9hxxuf136 f58zcltiz 0 0 f58z635dp 9hxxnr66c 9atmdwzpu 0 uvst 0 d1erucrke ebfjuj33u lklomx05q b3en8yrgd adyrq86y7 g0wlw13t4 0 0 0 adyrxl1pi b3en7qt82 g0wm2jtdg @6,3 d1erp1u3w ebfjzl8pa lklop9902 @6,3 @1,f", rationalVector 36 1000000000000000000 "79y9qvwguzx 1yr94p8dai0 ovw95vdshv 16ryszjehcp vd8yps6g56 plch85f7ut 1tjbo158ebc 7rydh0d3fem 70goqyddy4b eh7623ne6m ovw8u6x629 i8ye1z118z ew06yru6p1 ew06tfck3b i8ye0as2b3 70goynm8d54 1yr94s5ulsn qvb47g9czc lx7y18rlip lx7xtdcbx1 qvb44zjqq7 79y9morwwn9 i8ye7ygvou ew073nm4lr ew06yb4hya i8ye6a7wqe 7ryddhzat3m 1tjbo1q9329 plcgvcacf9 vd8yigyjyc 7pzj80egln1 irm925uq8q n02l3ouc05 fb8cz9vya9 irm976iq28 7pzj3jmywkg", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20973
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,9),(6,7,10),(6,9,11),(6,10,11),(7,8,10),(8,9,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20973

namespace case_9_3_20974

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,19), (28,14), (28,18), (28,19), (29,15), (29,16), (29,18), (30,15), (30,18), (30,19), (31,16), (31,17), (31,20), (32,16), (32,18), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "bf8e60ksr aq5p01yal 9ixef2z9b a45moidoo a45moaq3k 9ixeetk9g aq5p048w3 bf8e5q6t7 8w05pdtr7 8dpi3ahao bzmyvyg13 cctuch6eo 81y2zyzhr 81y2w8szo cctu8zc6q bzmyvqsra 8dpi3d4u5 8w05pbrp1 2vdmz8az6 3cg273za1 4rvcmrrfh 8phcsjvyf a70kedvpd ejdotozrl 6pia704te 5qsljozo0 9jxucxwmc 5qslk0lmd 6pia7i5oq 9jxudez32 3cg26m426 2vdmzexvb 4rvcmd3wv 8phcs64jd a70ked5j5 ejdot1zdn 0 @1,5 axnac2f04 axna9sxof gssyv7th4 @9,6 @1,6", rationalVector 36 1000000000000000000 "735baglywpf 13sg7m7l202 t49r6z28fh m11c2o2gkb udiqkybr1a kjncsejbq8 1kvsijzb3tw 6rthf3qsqu8 6uew920xz1j 13sg7nsphdz jv3zfgwld8 qx1y15qky2 i6d9kwqhvu rlu7xt1aop pmhpx7dtn7 735bacpc2x4 pmhpwa125n rlu7zqeb37 i6d9kgemuh qx1xxvg39h jv3zfa9q89 6rthf1o4j1x 1kvsim3whty kjncrzfob5 udiqhdrcyl m11c2lp5w3 6wx4xvconrw g2k0o94gf1 nr9pn190aq h7lgzgvbkc 6px7rbja3tn 1u1shr8z43d nr9ppr93x7 6px7ov47v6c g2k0oj7acu 6wx4xrfue1w", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20974
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,9),(6,9,10),(7,8,11),(7,9,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20974

namespace case_9_3_20975

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,19), (28,14), (28,18), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,19), (31,17), (31,18), (31,20), (32,17), (32,19), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "emxvouaqv c1ry4hwh9 a71gdm9ya apytxwhzz apytxwi0t a71gdm9yc c1ry4hwgb emxvouaqj bgh1s41hx btthz7qk1 jfzj4dm5i 0 @1,3 jfzj4dm5k btthz7qjx bgh1s41ho 2gbb4bg0j 2qhfhkx1g 3v9odo0qn czk9v54a4 jaqmdv8fe q8mxucrqk 6a9nyeiyi 51f0126kt 7zrprf6op 51f0126jg 6a9nyeix9 7zrprf6mv 2qhfhkx2f 2gbb4bg14 3v9odo0s0 czk9v549s jaqmdv8f7 q8mxucrq5 @p,4 @1,h", rationalVector 36 1000000000000000000 "7z123okunhz 14s6dgfa565 12kigwkkg6q 12i2b1s46n3 wpua7ty9ly 0 22dphjwxo18 8t9mrxpkd6p 7cgvzmy9f27 14s6dgf9xxv q3c8gicuny lymwvtahcc 0 mpbp9j5sfx v1wue72z4g 7z123okueug v1wue732nx mpbp9j5tme 0 lymwvtaiq9 q3c8gicvke 8t9mrxpkc1x 22dphjwxl2n 0 wpua7ty914 12i2b1s44vk 9xn7fqflcfy 0 xhsqejqzed 13edg0ejnjq 0 sh37h8lbix xhsqejqygl 0 0 9xn7fqfl9pq", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20975
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,10),(7,8,10),(8,9,11),(8,10,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20975

namespace case_9_3_20976

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,19), (28,14), (28,18), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,20), (31,16), (31,18), (31,19), (32,16), (32,18), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "c9jsd0qqp b1hklpeqt 9kwx4vf09 a80ro45vs abg5n1fpl 9x3o378t0 bgrc0fua7 czkjlg32w a4wwpf881 9v4gszmn3 ex5r6gc9b 0 0 dl2r0ef1x d9qd87fs7 e0r5rs2j9 99x77mlq3 9gzin0mh7 2gz012oma 2u88w2t9z 3znoal14v 9tak51qhw civ1jo8yn hdrf4pbu3 6gez0trm1 5ftdreab7 8tbpe2isx 5j9pia8o7 6s4ex7koj 98h40f15m 3fpj3veg1 305pgoaag 4ylt70pcy awn39y7oz e3c52727x jyptea25z 0 @1,b 1gmnqcus9 1gmnqbbb4 0 arw27fc47 arw27kcpi @9,4", rationalVector 36 1000000000000000000 "79yzobm2bbx 13reb55rqbk wwxq78mm2z rzpiyx3roz kk01ua6d8s h62ko9pp84 1u2g0aivbmc 79dao3vzodt 6z0w1hfs5ck 15et8dxe5et n9jv64irwe gv0ob7k02s e1ijb81dxm tc89zmnmpu pl8mn874cl 7k21fxsyrv8 u7qys208ok ifnd5bh65e epasrws2cg u0z58ktkw1 ligvasrt2i 7r9919gcfsm 1jwchwlvlof j39ccq4jwl 12xkyy4910y rifc47dzqf 7wtjcxfe7br gqd01gcwj9 y4cndzoh8m o3drfo4yzi cao6vr332z p2pgj2gb8i hpf6xhjsib 90oy5izgcsm eshb0cs3gz 7uh5jhgtqvk", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20976
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,10),(7,8,11),(7,9,10),(7,9,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20976

namespace case_9_3_20977

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,19), (28,14), (28,18), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,20), (31,16), (31,19), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "emxvoua2p c1ry4hw1n a71gdm9u1 apytxwita apytxwiog a71gdm9lr c1ry4hwew emxvou9zu bgh1s40uf btthz7qud jfzj4dmkm 0 @1,3 jfzj4dmkn btthz7qyw bgh1s4119 2gbb4bg0j 2qhfhkx6a 3v9odo15b czk9v53sy jaqmdv8rh q8mxucrl0 6a9nyeir6 51f0126f8 7zrprf6ic 51f0126zy 6a9nyejmh 7zrprf76s 2qhfhkwhf 2gbb4bfka 3v9odo0k1 czk9v543u jaqmdv8qm q8mxucrvg @p,4 @1,h", rationalVector 36 1000000000000000000 "7z123okni6t 14s6dgf91wm 12kigwkj0xh 12i2b1s2v3z wpua7txzup 0 22dphjwwb4t 8t9mrxp6lwl 7cgvzmysnf9 14s6dgfcdbh q3c8gidd36 lymwvtbikq 0 mpbp9j6rb3 v1wue73q2w 7z123oko54a v1wue71ot5 mpbp9j6aq3 0 lymwvtb3ak q3c8gid6od 8t9mrxp2z89 22dphjwxi0l 0 wpua7tyc1g 12i2b1s3pa1 9xn7fqfta0f 0 xhsqejr74a 13edg0ejd0m 0 sh37h8m8nh xhsqejrkr8 0 0 9xn7fqfvo4x", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20977
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,10),(7,8,11),(7,10,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20977

namespace case_9_3_20978

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,19), (28,14), (28,18), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,20), (31,16), (31,19), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "emxvouaip c1ry4hwk8 a71gdma3j apytxwi1c apytxwi23 a71gdma3x c1ry4hwln emxvouah7 bgh1s41dw btthz7ql4 jfzj4dm70 0 @1,3 jfzj4dm6s btthz7qm4 bgh1s41dz 2gbb4bg2z 2qhfhkx4i 3v9odo0x0 czk9v542j jaqmdv8ga q8mxucrmt 6a9nyeiy0 51f0126kn 7zrprf6nj 51f0126js 6a9nyeizc 7zrprf6mw 2qhfhkx3d 2gbb4bg3e 3v9odo0yb czk9v540o jaqmdv8em q8mxucrlq @p,4 @1,h", rationalVector 36 1000000000000000000 "7z123okxh4a 14s6dgfa4nb 12kigwkk2v9 12i2b1s3x7m wpua7ty5qi 0 22dphjwwyv5 8t9mrxpgkgx 7cgvzmyaqlu 14s6dgfa3jy q3c8gicyyb lymwvtanq3 0 mpbp9j5zf7 v1wue73a6r 7z123oky3ta v1wue738oi mpbp9j600w 0 lymwvtaor9 q3c8gid19s 8t9mrxpg0j9 22dphjwwsl1 0 wpua7ty5cq 12i2b1s3yaa 9xn7fqfm7wu 0 xhsqejqzbe 13edg0ejl4d 0 sh37h8lf26 xhsqejr0mz 0 0 9xn7fqfmkfi", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20978
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,10),(7,8,11),(7,10,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20978

namespace case_9_3_20979

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,19), (28,14), (28,18), (28,19), (29,15), (29,16), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,19), (32,16), (32,19), (32,20), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "emxvouan8 c1ry4hw6q a71gdm9qy apytxwido apytxwicy a71gdm9kn c1ry4hw7s emxvouakf bgh1s4195 btthz7qp6 jfzj4dmcj 0 @1,3 jfzj4dmbn btthz7qpo bgh1s41dp 2gbb4bfyp 2qhfhkx07 3v9odo0t7 czk9v549b jaqmdv8jn q8mxucrqs 6a9nyeiwf 51f0126kj 7zrprf6ng 51f0126qx 6a9nyej6t 7zrprf6ur 2qhfhkwqm 2gbb4bfr3 3v9odo0jh czk9v54ea jaqmdv8m8 q8mxucrxa @p,4 @1,h", rationalVector 36 1000000000000000000 "7z123okocsa 14s6dgf9ug3 12kigwkk1rk 12i2b1s3v8v wpua7tybjf 0 22dphjwxn2p 8t9mrxphl2d 7cgvzmyidjx 14s6dgfavwu q3c8gid153 lymwvtav70 0 mpbp9j625j v1wue732dp 7z123okm2n9 v1wue728m2 mpbp9j5x40 0 lymwvtam6q q3c8gicwuk 8t9mrxpeutd 22dphjwy51r 0 wpua7ty8zu 12i2b1s40ye 9xn7fqfp61j 0 xhsqejr2m6 13edg0ejncz 0 sh37h8lobi xhsqejra4u 0 0 9xn7fqfpet9", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20979
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,11),(6,10,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20979

namespace case_9_3_20980

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,19), (28,14), (28,18), (28,19), (29,15), (29,16), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "emxvouarv c1ry4hw7x a71gdm9ep apytxwieg apytxwilu a71gdm9fs c1ry4hw04 emxvouakn bgh1s41dh btthz7qmr jfzj4dm8o 0 @1,3 jfzj4dmi4 btthz7qsx bgh1s417o 2gbb4bfiz 2qhfhkwff 3v9odo038 czk9v54m3 jaqmdv8ox q8mxucs5k 6a9nyejey 51f0126uj 7zrprf75v 51f0126ll 6a9nyej2l 7zrprf6mx 2qhfhkwt2 2gbb4bfuv 3v9odo0qi czk9v54di jaqmdv8kh q8mxucrty @p,4 @1,h", rationalVector 36 1000000000000000000 "7z123okjv97 14s6dgfbmrf 12kigwkk8v4 12i2b1s48uf wpua7tyegz 0 22dphjwz9hh 8t9mrxpgq1r 7cgvzmyl9ji 14s6dgf9wfa q3c8gicqa6 lymwvtag38 0 mpbp9j5rdr v1wue71f2p 7z123okhvdm v1wue72q6n mpbp9j61s4 0 lymwvtazuw q3c8gid0nb 8t9mrxpge71 22dphjwxnym 0 wpua7tyfix 12i2b1s3rwc 9xn7fqfncb0 0 xhsqejrg2u 13edg0ejm5r 0 sh37h8lsal xhsqejr0bu 0 0 9xn7fqfs2ih", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20980
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,10),(6,7,11),(6,10,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20980

namespace case_9_3_20981

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,18), (27,14), (27,15), (27,19), (28,14), (28,18), (28,20), (29,14), (29,19), (29,20), (30,15), (30,16), (30,19), (31,16), (31,17), (31,19), (32,17), (32,18), (32,20), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "emxvoualu c1ry4hvqq a71gdm9ec apytxwiry apytxwiog a71gdm92c c1ry4hvxv emxvouage bgh1s411h btthz7qvd jfzj4dmkg 0 @1,3 jfzj4dmkt btthz7qvv bgh1s419i 2gbb4bftk 2qhfhkwwf 3v9odo0qr czk9v54ch jaqmdv8q5 q8mxucrws 6a9nyeiss 51f0126ib 7zrprf6iu 51f01271t 6a9nyejkk 7zrprf78m 2qhfhkwai 2gbb4bfh2 3v9odo07v czk9v54lm jaqmdv8uu q8mxucs5m @p,4 @1,h", rationalVector 36 1000000000000000000 "7z123okedz6 14s6dgf99u8 12kigwkjovk 12i2b1s3j34 wpua7tyam6 0 22dphjwy12m 8t9mrxpf59g 7cgvzmyqyvf 14s6dgfc3nu q3c8gid534 lymwvtb5em 0 mpbp9j6aos v1wue72uw4 7z123okbdcc v1wue7197w mpbp9j5y7c 0 lymwvtar3j q3c8gicvgu 8t9mrxpaia8 22dphjwz1m4 0 wpua7tyigf 12i2b1s422s 9xn7fqftrnf 0 xhsqejrdw9 13edg0ejqe1 0 sh37h8m61p xhsqejrma8 0 0 9xn7fqfufmb", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20981
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,9),(5,6,10),(5,9,11),(5,10,11),(6,7,10),(7,8,10),(8,9,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20981

namespace case_9_3_20982

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,18), (29,14), (29,18), (29,19), (30,15), (30,16), (30,18), (31,16), (31,17), (31,20), (32,16), (32,18), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "cax0ob4x3 caof91cb7 80kaaokze 80kaj2ylj caofn1sus cax287k6q 80s2c81g6 80uy9l22j cbd6v3ujq bl1u566x3 8tagfnq81 a79soetn5 a79srln6r 8tagclr7z bl1u5ocnn cbd8mbl78 80v09uh5l 80s0hsbrx 0 0 0 aus71p69i avbelapct gnyegt5kn au8k6qdbv au8kb0fcw gmf8qncqo 64jf3 0 iiad aus810ojq avbde6ptr gnyehqxjo @f,3 @1,3 9dbrb15ru 6f8ignfg3 cbmajvffy @6,3 6f8icmlir 9dbr8rxmo cbmabn7n4 @f,6 @1,3", rationalVector 36 1000000000000000000 "6pjpmegbtph 1vuq8vi1g5q mpctc29k03 wbguwanvva rf499x1p66 rf498pn2tj 1tfj0hziwz0 6poksny52kq 6pjpurtak5o esezpsrlss l1vbni4c8n huzx0d7mbb huzwzkxqv5 l1vcm6mwpd esezsshykr 6polymbcoof 1tfj079zht8 rf4ao8uqwe rf4an1g4hj wbgy0uup6r mpcumbvc5p 6o71c3peh6n hwa5n4us9s hwa5mcivmh l3dun0po8d etha5hzgj5 756fwaoars4 18ao2pjajf8 vmqybxja2t l3dtsjd08g 6q8w3f3t2lj 18ao3pfhstl hwa5qr80ok 756fwstodff hwa5pyw414 6o72mo9ty6h", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20982
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,9),(5,9,10),(6,7,9),(7,8,11),(7,9,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20982

namespace case_9_3_20983

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,18), (29,14), (29,18), (29,19), (30,15), (30,16), (30,20), (31,15), (31,18), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "e2ciy640s d7slo9m5e 8j46n6dbm 8f6fmp7fn cmaiozs38 cmaim97nw 8f6fh4y3z 8j46qlbr4 d7slwquwc e2ci6dlib 9atm2axeu 9hxy2cxdp f58zjb5i7 0 0 f58yqm5u6 9hxx7rqf9 9atmt99ys 0 abnu8 0 d1es63sq8 ebfjhoek5 lklopl9cs b3emwrrrq adyrudis3 g0wlrnxtu 0 0 0 adyrw7xgn b3en6jehw g0wlz96nl @6,3 @1,3 d1erldeeu ebfk5ta2y lklor0s5q @9,6 @1,9", rationalVector 36 1000000000000000000 "79y9jtqkzfk 1yr94hgb4k2 ovw94n258t 16rysubfrth vd8ywghpv6 plchjg08fg 1tjbnmj3adb 7rydr1i20qv 70gp15yq1n4 eh7605c2gy ovw8p112di i8ye4apfzk ew0742kvsb ew06j039tj i8ye0fstfv 70goxoky598 1yr94mswm2g qvb4e3mzf2 lx7yboed4l lx7xgnl97h qvb48f401y 79y9mi5ztnc i8ye8aznz7 ew077catb0 ew06m9t77m i8ye4g31en 7ryd9i9j5x7 1tjbo6k7plr plcg8sl1dl vd8yd1bbhr 7pzjd2lp0j8 irm8rwvkue n02l7eo3dz fb8cuesgiq irm9ei2rwm 7pziswcd2cf", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20983
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,9),(5,9,10),(6,7,11),(6,9,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20983

namespace case_9_3_20984

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,19), (31,17), (31,18), (31,20), (32,17), (32,19), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8ty37ep 5vz2uut94 407gza0jt 407gz8he1 5vz2unw63 jb8tyjprt dq16dttg0 fbuuarzto sxjbez9pn 0 @1,5 sxjbeoigi fbuua2mzb dq16dq97g @6,3 hkoegdgvu sssju3fdm 11ei1xdy7y 3sbgnpmzt 3sbgnlxax 4yna6ps8m @9,3 hkoeggshx sssju8qt6 11ei1xej1h @o,6 @1,4 o2f @b,a @1,3", rationalVector 36 1000000000000000000 "3elbmakuw2f 1avxmhydvwt 17t5li8p7m8 1a87136w36v 0 0 32al0g4nkjg azg7op2y2lo 3elbm85gudr a4tz63rq8l aoyt9a9sh8 0 0 aoyt9c5gez a4tz5yarxp azg7ox17lrb 32al0grknae 0 0 1a8713l1ma1 17t5lhqrgkz dybsrettqzq 0 0 1pu37cvthja 1mlnt3bzz48 0 0 1t8xww9vh0n 1pu37bnkgxe 0 @1,4 dybsqz2a51m", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20984
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,10),(7,8,10),(8,9,11),(8,10,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20984

namespace case_9_3_20985

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,20), (31,16), (31,18), (31,19), (32,16), (32,18), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "d5vk5jqnr cgjscpbwj 8fxlylzkg 8kgth5h2f d62tmeat9 f7extkpvn afw4kwp5p b7zxlkts0 jnpgmv5k7 0 @1,3 huc5jg0sw g6lavm2uf fp0pc169z 9h95m3zhh 9164xgfya @8,3 aqqnf8ets dpytskj7k ifj72arin 9284u5wjk 9wac0rwb9 dc5q9wgwv @9,3 enqbhw58h jw4pb6rid s2207b4av @o,4 @1,b i1wm9w37s i1wmchttw 0 0 51ofu @9,4", rationalVector 36 1000000000000000000 "728s0y35k26 1vrivwkal3q vcji2n84er tgr91p1wke 0 p8oiold2s0 291ivohqkkq 7elgq29vtvm 7dl3a5atrkg jqo94846ze ijzk69isa5 0 fw7yymcyyq qys7ctzpev e98sxhs3w0 8kpuy0qpo9m 2cha5hit86u 0 veioxgubyj 1h9y12ktlbw s600p9orrt 9kx8psashxc 0 rzowbkuspm 1bhkdnjusal p3typ5x62l 0 qb5ymj6qgc 18mvryzxrzg nljlpsr9qb 0 0 0 beugb1k5t2n k7qyytbsv7 8esmhqno1js", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20985
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,10),(7,8,11),(7,9,10),(7,9,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20985

namespace case_9_3_20986

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,20), (31,16), (31,19), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8u2c972 5vz2rv5sc 407gwv041 407gwemuo 5vz2prt87 jb8u1kviu dq16fxuak fbuua4ee3 sxjbfnszt 0 0 0 1nj1 0 0 sxjbec6nl fbuu820rk dq16hdgjh @9,3 hkoejkyc9 sssjt7p7o 11ei1z9poe 3sbgm3njw 3sbgksvps 4yna3y63p @9,3 hkoeilhso sssjv7d2a 11ei1zoi9z @6,3 @1,l", rationalVector 36 1000000000000000000 "3elbkd4shaq 1avxmaj03d3 17t5ln9norq 1a8718f001s 0 0 32al0rvh8um azg7r956c29 3elbjmcqg0h a4tz0mu269 aoyt3ht8ta 0 0 aoyt33ffe9 a4tz0ddu7j azg7qh6xro1 32al0oiuesi 0 0 1a87120dhwn 17t5lhp62vc dybsrb0632b 0 0 1pu37etfwef 1mlnt73orbd 0 0 1t8xwy7c4en 1pu37fiya78 0 @1,4 dybsq198fkl", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20986
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20986

namespace case_9_3_20987

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,20), (31,16), (31,19), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8ty7k0t 5vz2uu3ek 407gz9q4l 407gzak8v 5vz2uw0v9 jb8ty3nai dq16dlyyt fbuuamfjp sxjbez1ty 0 @1,5 sxjbetak1 fbuuacf2e dq16dr5ys @6,3 hkoegdrhg sssju4mrt 11ei1xazg9 3sbgnqqiz 3sbgntflo 4yna6vci1 @9,3 hkoeg9and sssju8j00 11ei1xavq2 @o,6 @1,i", rationalVector 36 1000000000000000000 "3elbma540mg 1avxmie2yah 17t5li0a13s 1a8713g92o8 0 0 32al0gazevj azg7orgmzit 3elbmau4j1i a4tz693jgx aoyt9k457f 0 0 aoyt9jknl4 a4tz67xjel azg7oovsjd9 32al0g1x0xp 0 0 1a8713b5qlo 17t5lhsmk2m dybsrblk3uq 0 0 1pu37c920u6 1mlnt35g9gl 0 0 1t8xwwblyvx 1pu37c52fv0 0 @1,4 dybsr5bset2", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20987
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20987

namespace case_9_3_20988

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,20), (30,15), (30,18), (30,19), (31,15), (31,18), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "effqvcktq dg3vt9nv2 8udd3oax5 8udd68fux dg3vwjh0l effrt44mn 9potaicki a4bvtogdr gpod3mb22 0 0 gvj7k4ms1 gvj7hyuu5 0 0 gpodq2uky a4bwl2opp 9posfbifu 0 0 0 ctxextzfe fit5baxlu m29rki05e ajijkt8j3 ajijlwhdg f8tupjt4c @9,3 ctxfm4q5m fit4vdziu m29ro4z91 @6,3 @1,9 heoex2rek heoezsppz 0 13pbleaww 13pbmddyf @c,7", rationalVector 36 1000000000000000000 "7iompkhxnyj 22p3wzy7dox uy6m2a7xkp qrx1q4px7d szc0n19bue szc0jbowwy 1x2y1d7xm83 82fzeh2g0tp 7ioms7rttgi i8mjsisscj fs2ibno2f1 h2veauc1zq h2ve8nmajk fs2ipcypbg i8mjqxg5lg 82g005pi2fj 1x2y2f021oh szc1h2sjye szc1dd84x4 qrx354ywy0 uy6mvnvt1k 8ekbgeecgtk mm6vj8ebll mm6vgc5yi9 kw7tmr5n49 o5hak9q36u jkdtvz41hh jkdttgxqsw i2ro5jx4q7 kw7t2s9440 at2l5g15bzn jkducys1yo mm6vh9a9c6 jkduaglr7x mm6ved1w94 8ekbxqdid8o", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20988
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,11),(6,9,10),(6,9,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20988

namespace case_9_3_20989

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,19), (32,16), (32,19), (32,20), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8u04wlc 5vz2rdrs6 407gwv070 407gwfr9t 5vz2qid41 jb8u40q2g dq16idyu6 fbuu7g6d8 sxjbdplmb 0 @1,5 sxjbftnw1 fbuua5c4e dq16fhc6a @6,3 hkoeht2fh sssjv1w2a 11ei1zgpaz 3sbgljp2g 3sbgkyhu4 4yna3sn2m @9,3 hkoekrfr4 sssjti2n9 11ei1zife4 @o,6 @1,4 i09 @b,a @1,3", rationalVector 36 1000000000000000000 "3elbk894nwl 1avxma83q6s 17t5li0dkp3 1a8711ighfg 0 0 32al0l5j33w azg7pwmi783 3elbjuro7q1 a4tz01z4kb aoyt2kicq9 0 0 aoyt3410cj a4tz04y78r azg7s3bfx1y 32al0vusdyf 0 0 1a8718wux7u 17t5ln5qm3x dybspltlb5f 0 0 1pu37gmvxlr 1mlnt7dnhui 0 0 1t8xwy7hr95 1pu37e064ho 0 @1,4 dybsrd6fq5p", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20989
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,11),(6,10,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20989

namespace case_9_3_20990

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8txg7zx 5vz2v7qmh 407gzs9q7 407gzgr9i 5vz2vib9c jb8tyaz0c dq16e08sl fbuua3sua sxjbej7s2 0 @1,4 1l5r sxjbf0o5x fbuuarwjo dq16d67ht @7,3 hkoefsc2n sssjue039 11ei1x4ul9 3sbgnwfq1 3sbgo12c0 4yna6wneq @9,3 hkoeggwwo sssjtrdo2 11ei1x005d @o,5 @1,j", rationalVector 36 1000000000000000000 "3elbmmd8gva 1avxmj9j2hr 17t5lgn7ec7 1a8711qkql7 0 0 32al0dtz0sx azg7obrmtur 3elbmkk2jsm a4tz6jm6t8 aoyt9sxah0 0 0 aoyt9zh6dw a4tz6kjkn7 azg7owmjt7u 32al0gdy2ps 0 0 1a8714ely47 17t5lijdpra dybsqzhulh5 0 0 1pu37ccluvr 1mlnt2ulegj 0 0 1t8xww1e35r 1pu37bgdj7f 0 @1,4 dybsre7mxb9", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20990
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20990

namespace case_9_3_20991

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8tz7p3t 5vz2ua0b3 407gyyl32 407gyx5xo 5vz2uex2q jb8tylfsb dq16e2sws fbuuadsu7 sxjbewv0o 0 0 0 1154 0 bv5 sxjbeft2p fbuu9sopw dq16ekaa1 @9,3 hkoeh5pej sssjtvb0h 11ei1xkh0b 3sbgnb894 3sbgnfk7c 4yna6dukp @9,3 hkoegnqwu sssju4vpx 11ei1xj9xz 0 62q 0 3xcr @a,3 @1,h", rationalVector 36 1000000000000000000 "3elblzy69lu 1avxmhixel7 17t5lizi3ki 1a87147xkux 0 0 32al0ipn351 azg7pcgjkgp 3elbm0bv3ff a4tz5b6jp1 aoyt8i4rcc 0 0 aoyt8exdid a4tz5a1kew azg7ozz69ei 32al0h31s2z 0 0 1a87132n684 17t5li4kzpc dybsr7njqd3 0 0 1pu37c4eo40 1mlnt3ru1x2 0 0 1t8xwvtbawi 1pu37cfzu5a 0 @1,4 dybsqtgj2ub", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20991
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20991

namespace case_9_3_20992

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,20), (29,14), (29,19), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,19), (32,16), (32,19), (32,20), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8tz42cx 5vz2t1sye 407gy4kd3 407gxscdl 5vz2slx2l jb8u1p6uv dq16gm9f8 fbuu9cgeq sxjbec5m3 0 @1,5 sxjbez96f fbuu9lu4u dq16ekmtb 0 0 22k7 hkoeh6dx3 sssjueuh4 11ei1yhuqw 3sbgmec0c 3sbglxi2j 4yna56jv5 @f,3 hkoeiujwa sssjtr0qr 11ei1yk822 @o,6 @1,b 3ppf @7,6", rationalVector 36 1000000000000000000 "3elbl9r0701 1avxmd1rm9y 17t5liv3z1r 1a87121rtnf 0 0 32al0iwz2jw azg7p8x2wv6 3elbl1km9zc a4tz2xg6n0 aoyt5inryy 0 0 aoyt5wnrgw a4tz2mlqqe azg7quwcteo 32al0o64b2w 0 0 1a8716evr73 17t5lk3rgvq dybsqo5jxhv 0 0 1pu37fukx7t 1mlnt5ps3jl 0 0 1t8xwwv44sm 1pu37brg92p 0 @1,4 dybsqu4e0zk", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20992
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,11),(5,10,11),(6,7,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20992

namespace case_9_3_20993

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,19), (28,14), (28,15), (28,20), (29,14), (29,19), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8txnurz 5vz2yl2wz 407h1swth 407h390vr 5vz312wna jb8to26w2 dq1669vnk fbuuc0on7 sxjbegt8h 0 1a8f9 0 18n0k 0 15ein sxjbezvx4 fbuucrpw0 dq16cjn5x 0 0 0 hkoeet14h sssjt9jrg 11ei1u7nnr 3sbgqbihc 3sbgrqzy7 4ynaas6cw @9,3 hkoe9nze3 sssju89qp 11ei1txdby @6,3 @1,4 7j7v 16et @6,4 des4 @e,7 @1,3", rationalVector 36 1000000000000000000 "3elbohbec63 1avxmso7iar 17t5lfzmfh6 1a8716sn7m0 0 0 32al0dkxwv6 azg7og2hn4m 3elbppac131 a4tzdf1wog aoytidw183 0 0 aoythkqn00 a4tzeelatt azg7iyaek2l 32akzpflnvx 0 0 1a870uaoiyy 17t5lbq8xra dybsrl5tdjx 0 0 1pu37270yjk 1mlnswxkupd 0 0 1t8xwtfqn8m 1pu37cwfk81 0 @1,4 dybsseztaux", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20993
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,10),(5,6,11),(5,10,11),(6,7,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20993

namespace case_9_3_20994

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,18), (26,13), (26,14), (26,19), (27,13), (27,18), (27,20), (28,13), (28,19), (28,20), (29,14), (29,15), (29,19), (30,15), (30,16), (30,19), (31,16), (31,17), (31,19), (32,17), (32,18), (32,20), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "jb8txo513 5vz2ups44 407gz6chn 407gzatax 5vz2uvppc jb8tykb19 dq16e15ve fbuua65j8 sxjbeo228 0 @1,4 61a sxjbf9rgf fbuuay0tj dq16dai9p @7,3 hkoefxls4 sssjuiw3w 11ei1xcsvs 3sbgnonls 3sbgnqq5g 4yna6uyqi @9,3 hkoegmu0m sssjtzx1j 11ei1xbvm0 0 0 by2 @r,5 @1,g", rationalVector 36 1000000000000000000 "3elbm76x98a 1avxmhupg9l 17t5lgyhszz 1a871266zb9 0 0 32al0er69t2 azg7ofwnve2 3elbmb0tg08 a4tz653dmk aoyt9eghjo 0 0 aoyt9k4bgj a4tz66qe7j azg7oz68h6f 32al0hcpfim 0 0 1a8714gqjtv 17t5liom0ko dybsr1cm7zu 0 0 1pu37cqkt56 1mlnt3c4tfz 0 0 1t8xwwld3dj 1pu37c3u8u6 0 @1,4 dybsrjjtva0", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20994
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,9),(4,5,10),(4,9,11),(4,10,11),(5,6,10),(6,7,10),(7,8,10),(8,9,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20994

namespace case_9_3_20995

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,18), (28,13), (28,18), (28,19), (29,14), (29,15), (29,18), (30,15), (30,16), (30,18), (31,16), (31,17), (31,20), (32,16), (32,18), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "b1p2v9lha a4wprzwbf a4wps58nr b1p2uq63t 98pbo9jny 8htp0elwx btvke8itf cbhyrsdox 81h4rf423 81rpamdv3 cc4dkpok4 cc4dm3dtz 81rpbx5ri 81h4plt1j cbhyqne3z btvkee62q 8htp0q4l2 98pbojt1m 3y693oogy 4wojz6ab2 6tiputfhr 7xjqxsn6e 9voroli8k dq4ia7mc8 4wojyty75 3y693kvmj 6tipuesdq 7xjqxgd5i 9vorofsvt dq4i9qkr4 0 @1,5 avm0fgjqj aw0b9flsx gpiqz328g @6,3 yvaw1oh yv9r1za 1hju86fi aw0bb48r8 avm0ep04e gpiqzua98 @i,6 @1,3", rationalVector 36 1000000000000000000 "767gxwc7wm8 v2qbxn4zbj tmb9l0z3do jnordu0d2b u5zpwo3k3y jnord6gt39 1glskswjbcc 6rhj2s6s2ts 6rhj2i5vi72 1glsks6esxe jnordfa9fu u5zpw1i32e jnorcrqpgs tmb9jynyog v2qbyc45qh 6ytiw5d704v ghdtlotccp pal301j4zb ghdtl52olb o0y3h66p8l ikrtp2b4fu 6p3gvsa3cpr 1ugectrs4o8 lqaaov9uyo vm7m07clp5 o0y3idwm2x 6qhaikqt0tm eyzn6roe9g lqaap7kc38 ghdtm8g0qc 6qhajfesef9 1ugecvcb8tw pal30vnkvc 6p3gup38r3r ghdtlopcyx 6ytiwbn29pf", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20995
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,9),(4,9,10),(5,6,9),(6,7,9),(7,8,11),(7,9,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20995

namespace case_9_3_20996

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,18), (28,13), (28,18), (28,19), (29,14), (29,15), (29,18), (30,15), (30,16), (30,20), (31,15), (31,18), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "cpnrcqonn b3iiahtem aqe2xer1i bea89vq6y 9me249apo 8uil74x1j c7e107mx5 cbiseytrf 9p7ie7xv8 bqx8eoxrr bq0yx6as2 ah6poon7w eeuqpk37s 0 0 enypcuu3h a1o1khc88 alnvt91at 45ugmiu9i 50ouebcyx 72kuyh3fq a0va2cxiy dh2eeh7e1 iot2yauvw 5529kkz3j 40ubearec 6wbk915bc 7irngruxt 9b99yqs5k cizbmkr24 0 0 0 31hp 0 0 9psn7gg98 702l27swf d1b4eh0b7 @9,3 8as8kqf37 d1dytafke h7bxi11cd @6,3 @1,9", rationalVector 36 1000000000000000000 "7szyilju806 xx2xxkokv8 ul953gz2dz uo9wi43b1z xjk30doik2 kbzpzmm2j4 1faw25w6v74 7uaps12yssb 727pxzkh2mm 1dmz0hkr3fh qr0xyhz459 t93j0alrxh hqd1qbel1c jkenagodpj 10cri8zdg0u 78qvek5fra6 lsxfr8hbb6 nuccrioskz egb1m7vjcf f24nupltt8 m7xckh1kai 7r90sk18lfc 1dh1wck3ziq jwdo726ync ipgfj0bvbz r8kpsso0hf 7twxntn63s3 16qy3que474 jeye2pwh2m s8hblgq705 86xqczazx4i l8bttgv0c9 uvjw6hx2ht cvbfdpifyp ipsnw1k26l 7zewixbwrsm", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20996
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,9),(4,9,10),(5,6,9),(6,7,11),(6,9,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20996

namespace case_9_3_20997

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,18), (28,13), (28,18), (28,19), (29,14), (29,15), (29,20), (30,14), (30,18), (30,20), (31,15), (31,16), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "eldwhlvh0 ast1587kq 9yyjuxsy0 bshv5kul2 a69khmxx2 8yzlcwszl cn6fkbw8v frgjyy95l at91sspso bjrzyc4xs jwyg4gkja 0 @1,3 jglce9oyr c2pu5goyj bvbxbs5k8 392cj1f8h 3q0apnewf 57n9rz44b cmhtortr0 j6q5hfm02 pv2kleudb 4mdl4xubv 3mq71h91h 5uw7kqw3l 6yaikttmh 8ujpg33bd b7s3mxc97 @j,4 0 0 f0dqd8o7s jwekob9ox s6cgnmj0i @9,6 @1,c", rationalVector 36 1000000000000000000 "7je1oujzcob wqyjz3i2gc 1302qed3m46 zghy9f0gju wnotelscch 0 1zd9z3r3ebe 8xd8dyp1mmn 7fd2jwaj5pc 1fwvexxee28 q11txuu9gi nz1rcufroy 0 nz8rurpodh zbojzd1yqc 7mh2iddi9c3 msv8ohkjov l01hd24plu 0 k4ntuz8xzm or9kds99id 8vbg92ggju4 2ce5ecg4bgs 0 y10tabwd24 15fvouuvcqw 9tu53y7oi19 0 vqgrlhxf5r 12miftgo216 0 t88oxfex86 zkp5qulnmt 0 0 a3a8z6q1uyo", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20997
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,9),(4,9,10),(5,6,11),(5,9,11),(6,7,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20997

namespace case_9_3_20998

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,18), (29,14), (29,18), (29,19), (30,15), (30,16), (30,20), (31,15), (31,18), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "dae4mh3pp bxv8d473b bxv8dckin dae4kudeg b4fiwg7cl aip5a23m1 f5zxb8occ 0 dq5s h7wr9pso8 ayns65z46 aynry0932 h7wr2cp4r 0 0 f5zxbq7l7 aip5asef1 b4fix3zg4 488h3nymi 58gaun99l 736xdqtmq 9lrbt8koe cqddfvb8f h4mu7yw54 58gau644g 488h3oora 736xd6k9g 9lrbrtx2f cqddeqcub h4mu5loio 0 0 0 c9va @4,3 0 0 h4kf7j1ts h4kf0w2lb rqlcjvqit @8,5 @1,a", rationalVector 36 1000000000000000000 "8n5eon1uhnj 13ne26cohei ksdfjolrd7 qna2cvshh0 xxfnmz7as4 qna246xx3v 1e22zy3x7hi 89n8l2ja6u5 89n8kagcoa2 1e22zs18o30 qna2axp4i4 xxfnkhycgz qna228uk5m ksdfjrn52x 13ne272zzf6 8ejimalydb8 nw13iafkfv uf296trvf4 nw13ahy91j hm9p4zcjwc qkfpy2aodi g1f6e8vkif kf7yy6xj2n g1f690k9jh bsyaf2zl31 hm9p5bd0yx 8wc2k25habb 1xsn20v270q g1f6fgmkh7 nw13kjyo8e 8wc2ev4okre kf7yzqmy7f uf299pl3dv g1f6a8b9hv nw13crhctb 8ejimp3pby8", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20998
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,9),(5,9,10),(6,7,11),(6,9,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20998

namespace case_9_3_20999

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,20), (31,16), (31,18), (31,19), (32,16), (32,18), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "exmebsrfp 0 0 h93pl4b02 clv1avv2k en9qqr0ed qanrns0tx 2vedfjokc 3bkf3uuhz 0 0 k6qdjmdo gjyp0emd o5mxll8t3 ko3wmj5i2 hw6a7unek ax3lqoy8w af4cqohiy 0 0 0 ac6xbpf4m dsq1wdebg gy5nbz6eg @6,3 g2mgqscgt qedbsnmd2 yq1w3tg4r 23dr6v9gz 214fhzswc 32wi1bns1 0 8w6pf @b,3 @1,4 c9vc807q ep9c241n jjny058q @6,3 p0oa4beup n0uagg6z4 2n025ocbl @f,6", rationalVector 36 1000000000000000000 "cicg2cwy2s l2suo6zwra m2ix1ozqn7 qlxxpe65r 4ho3rralb ibxyll82pu 1vod453ofw1 8d4a07ma6cb 9r33jd9pkh1 2ikyys74vt1 1veg8bj5rb 845b9d9fb t3yzsfxexy 15i87i9njwa iybzqig4np cyzxbdl6rto 75heoxkndg jmpj2wvj3 1es5ia6glwz 1zavkwewxqy vxompi04ee 29c4w017395 ykvmkv36r 1l93yuvvh47 25vkhz3qwyf xft6uiz72h bjj1pxfx1 4xsdfddtpv 4zo27kwicw 14beqkqw3u d7ehsiiyyw 1sce8kk1qu 6sy84iugx f5z1memelwj rrwfwwr9fh 9xa99rejznf", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 20999
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,10),(6,7,10),(7,8,11),(7,9,10),(7,9,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_20999

namespace case_9_3_21000

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,19), (30,16), (30,17), (30,20), (31,16), (31,19), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "cf87ta7qx 0 0 bzpu9au4n b0xv8ga4m hxmp4vbx2 hxmpybzdn b0xvanb11 bzpu89j87 0 0 cf88dorh5 9bocrsr3k aixh0ublc k2rt37cvx k2rtkh4hd aixhw0s41 9boc9dex7 0 0 0 7z2bv07q1 gtv2jqzgl ifrgc1f7e @6,3 6uhzpi1uh 7zyxrfx3o bchmawttt 7zywvcln7 6uhzdr55p bchl5320u cx1m1y0ef 81eccqsio 81ecwhks9 0 0 w9y2k @f,3 7z2c7zl07 gtv29om3h ifrg68sly @6,3 @1,9", rationalVector 36 1000000000000000000 "74m1q0uuw3 ktdam4a7mz fvjd82k2ye 1r77kxs6jo 1fyd17z0h5 2p7lu0tfze 1nkhufwu553 7dz0gq32k2m 88jk6nu4big vbdx4ogfcy 2pgjsa4taj 1r77qokmkz 3a94cmvr49 izj15hbauh dc571nmq65 bupjm1x4rei vbdu2kra4q fvjd5o1kmd tpe9bo1txb 26f56kfu67t 12y4vmu7buy 88jk977r5vz ktdbrke5xe 12y4vfpqesa 26f58nnxayo tpeb8qv6w1 74m1pyjic7 dc568jfmmv izj08y6vev 3a94911td5 7dz0tihhasa 1nkhwz9026t 2p7lzw5ts1 9yz7mn8xxht 51w2im4v5y 9yz86ffiz3y", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21000
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21000

namespace case_9_3_21001

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,20), (30,15), (30,18), (30,19), (31,15), (31,18), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "dhjt7phnq c3r92k1a8 cdmqk5rn1 erbvbbm1f cb8baco1t cefpo0d6a junzqrqjh 0 @1,3 m8ksj6mub kcst3jd2s 0 0 gfazo7etr ayvui4bgn b9c4qf19x 3mz079e2k 4lsvluff1 5v6ytmjlw 99fahxa3y d649ypmbz gpu0kgz1a 4kyhbdf92 3spmw3f2c 643jqbvki bu47dbxbl ijsslblpo o5fsllhst @n,4 @1,b 2fwx97sw2 2fwx99gw5 0 odkbt091k odkbt1lm3 @c,7", rationalVector 36 1000000000000000000 "8zdm9agq6rc 166wn0jv2ap rpz97417q2 0 z02alzpglo w1dwbezw4z 1ekmf5evi1e 8e89it8bq6t 9732p1adjcy 1xh15qs9500 0 13ya3jnmkak 10kijal1ova m809tiiz4v 130od2171h9 ae2xiav70mi 0 16fv5nfm81k 12uik4ovqju mfgrb6go4q vb0u5lmlpb 0 ybmj9zug8x vf0maobso4 i44agjt9ff p3p5eq7aa6 0 @1,3 dmmemk79au0 nylk61e2in x5o869mtja lxkjqy7ofv ucm6a3woni 8ykvjogmszu", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21001
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,10),(6,7,11),(6,9,10),(6,9,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21001

namespace case_9_3_21002

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,19), (32,16), (32,19), (32,20), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "0 @1,4 sxjbf4lq3 fbuuaurcs dq16d7q4e jb8txmllk 5vz2ux2bm 407gzdlxt 407gzeu05 5vz2v37qm jb8tyj856 dq16e1amn fbuua2dzd sxjbeki6h @h,5 @1,8 sssjuelfl hkoefvko8 11ei1x8tln @9,6 3sbgntwfr 3sbgnurdg 4yna6zjs4 @9,6 hkoeglmvo sssjtwtoq 11ei1x8201 @9,6", rationalVector 36 1000000000000000000 "0 @1,e dybsrgenp2z 32al0elqs0n aoyt9vh351 1a8714gntmq 1pu37cc3tew 1t8xww8iktl azg7oee16lb a4tz6h4eyq 17t5limxmzk 1mlnt2w9roh 1pu37bpeck5 3elbmchvm1d 1avxmilee5i 17t5lgzrqf4 1a8712998tg 3elbmf3s7dq a4tz6fyb65 aoyt9qbafp azg7oyz2e76 32al0hafn2k dybsqyldfcq", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21002
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21002

namespace case_9_3_21003

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "cyoad52y 59tu0iob 7nmuxvl4 22wh63y4o 1r9m4n16u pa9b07bfs e2tbm0t74 cfolxchgj hcks5p8eg f7dun4q1l aclzzvg92 ag9n3x7ge ft5qs6l5k 0 0 mc6gklg5q seozhgnks fhihi0mh 64me4npz 4k2dto29 6tvuehfx 3fyr0lri 3c3u0rn0 52pyfhhr 0 0 0 17nvjlqxg 1cxnulhjq 1vblne08m o8yt4v2xw f3udrzim1 v8lcgz7gr @9,3 @1,3 9u07wff35 ajfrf849d devo2pm61 @9,6 @1,3 xtwzg3qmm 1pyvv47jq wkunbx9mt @6,3", rationalVector 36 1000000000000000000 "4kh8mp1tqf sbbtiaat9 fmzokcrcf 9ddvimjlv 4gwh6hosz 3g4kro2ge ruua9c57x abjx5h0g6i 1eqs4w5grpi 4lqiuozp2b 1nt8qgwlmc mvetnex48 hn7synvzz 2ou9iogibc 46qya519ci cf45t5kn09s 2uw75dp5c8s pgho3m1rnd jn0speuwt2 1g2nwv0w9tb 1uw4lo58fki a7vcu66nsvh ooy9lj2xxk j1rzg8101s 1cvqtfti96f 1qjb59kr2j2 8wn9cme30c7 1krmammr44l 1bjrzu1e7dh 1op179yq1xb 8o67ghxvi8e padxsfgipw w9ndqjyjk5 jibac53csx ow5cisq07q g8w5qms7k49", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21003
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21003

namespace case_9_3_21004

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,19), (29,15), (29,16), (29,20), (30,15), (30,19), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "ego3hxvhy 0 0 djwt6jp8c blolli93p geudkb3qi qahun672e 0 0 al83a687c 7rmjqf9yg eiks9u0k8 kf504pjys 0 emzl rekfu7og0 cn9g54qhb arieqo2ez 0 0 0 avu19hbn5 pphf0yxi5 sz174jcdm @6,3 8je5khbhq cfpetnv6k fwr1no3vx @6,3 hm41hkjdh e8phaoisi 9ep4xxjr0 @6,3 4whyjd34i a0i6d8bix 9ep4xyvsg 0 5gpv ysi @9,3 @1,9", rationalVector 36 1000000000000000000 "92hwv17c84 p7n9628gxn ry8wdohb3u 1me8n8hcww 3jfpbq95kd 3b0l5r0p40 26zahxu41ro 8bvg7q4nkzi 8qo6wtim7ev 1fgpthkjmc6 1lp28tidcb 3hwralwig8 39l9tifb9p maf93fh283 h1a9c9xu9k djxt6umwne1 8o1xci9vt5 iwzps9bfn7 hnzxh9jjt8 1pyp14gq015 1bcwe2v7khe bornude51t pi8mtquq2t ntkjd4hq70 1wp0w2hp6ur 1gi3yf5bkja 6ji2cl32ybu 10glg3q39zi 3zim51ghu4 31osnkcod7 cdxefd11t92 8p72eawkbi 6ndffuqaxb 84i3vqa7xy 67k2ap73x3 c958y61ikjn", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21004
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21004

namespace case_9_3_21005

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,20), (29,14), (29,19), (29,20), (30,15), (30,16), (30,19), (31,15), (31,19), (31,20), (32,16), (32,17), (32,19), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "0 @1,4 twc127mkj gmfmsdytb fbznekcn6 l8w78a4mq 1agll95qr 1msmxbcvk 1msm8o55y 1agkzc2ya l8w6zt2ag fbzmveo5j gmfmv1zix twc1c4vum @h,5 @1,8 ti7v4seai j6gmvpjpo 134c4mh4zc @6,3 y1hlaidm 11bakzpcw 1f6p9sq7y 1260p @f,5 11ba3424b y1h1yo5e 1f6onvuoz @6,3 j6gn2lltp ti7vecnzl 134c50b2ng @6,3", rationalVector 36 1000000000000000000 "0 @1,e eyqro96irsa 33prpwnn5pj 4vgfexah6m 18q1otyxqvj 1vwhagtzwuk 1udc2t10glf c3fezllnpkv 6xdhp2yrw4 19r7g1csb2d 1xgwcz2wu87 1vwhbu89z9l 123tb484cjm u4xcilv5ja 19r7gmikb0v 18q1qb6sbss 123svbc8hka 6xdgdbhjtk 4vgf9ctzty c3feo5953nt 33prqgvoech eyqrqo11uc3", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21005
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,11),(5,10,11),(6,7,10),(6,10,11),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21005

namespace case_9_3_21006

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,20), (29,14), (29,19), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,19), (32,16), (32,19), (32,20), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "0 @1,4 treuynlhp gs7pguup5 fm9xn44is l5sc5wa7i 26isst37c 2r9cstopo 0 0 lry6ge7gf f4fkdx194 gjkh695bv u7160gl0e @h,5 @1,5 1tv7 0 l8v t7laml5fu it3enaha5 12jw9dzjr8 @9,3 1kocjwfgk 1qzoko0g9 2dx9yi6nv @l,9 k46d7zw3c tye9p71bp 147qd5ds4y @9,6", rationalVector 36 1000000000000000000 "0 @1,e f1l79ld0avy 32ju7y6rwwu 4dvirr5dyk 17ejjeocclp 1un9zpd503k 1umjzapc5jm c85jgyn75q1 7vjiwdjgqg 19eixkiwwtx 1xpt2c8ze65 1xp1usluuxq 1pu5w228p12 ubraqkahti 1ake1is7iuu 1ajvv8xp8sm 2hvxzser8z 3u0s0mpmhs 3tza5dp2lx c40vrq1kabu 373gdup3obg eyl02le526e", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21006
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21006

namespace case_9_3_21007

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,20), (29,14), (29,19), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "4yz09ln67 0 0 a3flow8j0 8b0msqwmj in874seoq htz65aup5 h1wdbdrom f71tz33l5 d2j29urf3 gz228oevi 0 @1,3 pslf3zvfy pebzcjolx 4ilavg1t4 @6,3 2tfrnv429 32uz3qef6 4gkab8fjx @6,3 5nwc3egsn 8bnu0ndnc a0xjdfifp dslndsae4 8usgg33yy hokzpeobw 44qai 0 0 91q6kzp88 aqcg54tfv dzgjlys0t @s,4 @1,8 x9q7edk0y 65dyd4hhl sq9u74ed1 @6,3", rationalVector 36 1000000000000000000 "2sordsohzz 6s3rycpozd 5ymdgp71sp 2bqb905hop 12uu8hfcc4 0 drnsmasa6d 3f064tkjzsk 6l43ym2xfd3 txi0r3bgvq 5h3kzuhzei 24vtm1694f 0 cptvwb588b f29qq20no1 cloaeprrqaw 1gm6egla810 gak7rpi4wf 0 1figveoekxs 1kvqypng0a9 bgtblo7e0ny 1jcn493no1w 0 235hf4vhzur 27ewposazci ag7z2xd4h6n 0 1fi4gqq2w1g 1gtpphf24fw 0 pcll4ltxyc pxvsvq7ds0 0 0 gr5j63yg693", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21007
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21007

namespace case_9_3_21008

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,20), (28,13), (28,19), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,19), (32,16), (32,19), (32,20), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "0 @1,4 ue7gimq5v gwcn03wwz fl5mbpu9o mnleja8ej 3s095 @8,3 mnlcnxchf fl5kqovg4 gwcovj4fc ue7i79977 @h,5 @1,8 tzphxie7p kxwcsksx1 14rjuvgh3e @g,d 0 0 kxwb8aro8 tzpj3fml2 14rjusk5k6 @9,6", rationalVector 36 1000000000000000000 "0 @1,e f7q88qcnsia 3aiyw9zbc10 0 1a7zdb9qun9 1xm4dje4d6y 1w0e94w16kg ckt89rxd3k0 0 1bb7qp5zonn 1z97jp5noca 1xm4femno9y 0 vevpjl4cqc 1bb7ufb6m0s 1a7zi6yuypg @i,3 ckt7525na5q 3aiyrvjx7gd f7q9izfgu9t", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21008
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21008

namespace case_9_3_21009

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,18), (25,12), (25,13), (25,19), (26,12), (26,18), (26,19), (27,13), (27,14), (27,20), (28,13), (28,19), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,19), (33,17), (33,19), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "c5l90vvw9 0 0 bjgevty4p 9d05y87no c2oskuzw3 j0triyxja j0trhc97k c2oshksy8 9d0656wpw bjgf3qmv8 0 0 c5l96ani3 b7bbh0xd0 ibu077slu ibtzz9i2z b7bbb37l5 0 0 0 6s6syqhl0 akutn4r08 dfhwntdvj @6,3 69d5wj44t dv9digwvt ewia66d8u 4h2uecp0i 4h2ui7d4d 6sboh70cu @9,3 dv9dl103x 69d60meo6 ewia8ov82 @6,3 @1,6 6s6swohiw akut8dvvn dfhwatm72 4rjo690dm 1o6yo4hu6 3f3fe17b7 4rjotfsli 3f3fpu0nw 1o6z2pzzx", rationalVector 36 1000000000000000000 "6ri5r243p7 f01ofcubz3 id6meet5rj 2xn4pur5uh z45mjjk14 2gthvuvl5y wm87j996n5 8dq209x09ct 7brt3hrwt9r 192d5yqryg5 2e11fnyv1w j6c7dsooh z45llpmhb bzjziv29ya hbmd1z06f2 ah61n5mcizq dzo93u23db 2e11i1ra84 2xn4p901tx vlfffjw10g 16pt0j2vu8v ah61l5cuvlb 192d6p7vu15 id6mayeawy 27m7s5qzxef 27m7rgas30h 7brt8qf806g f01ocqdwnb 16pt12amvwq vlffb9qoia 6ri5s2qgev hbmdfdyvvv bzjzlz9rwr 8dq251xhfpg wm86sgkv35 c5ixgti08bu", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21009
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,9),(3,4,10),(3,9,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21009

namespace case_9_3_21010

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,19), (25,11), (25,18), (25,19), (26,12), (26,13), (26,18), (27,12), (27,18), (27,19), (28,13), (28,14), (28,18), (29,14), (29,15), (29,18), (30,15), (30,16), (30,20), (31,15), (31,18), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "e2cifedui d7sm4ig8u 8j46ynlfx 8f6fadl0l cmaigfnw9 cmai6fzjg 8f6f00sy6 8j479f6tu d7smdhx30 e2cik79sf 9atmiq06i 9hxxby677 f58yvszpy 0 0 f58zcwpcs 9hxxvnjag 9atm9swap 0 0 0 d1ersc2xv ebfk18h1q lklorue27 b3enbk0tu adyrtr8j9 g0wm1k2y4 @9,3 @1,3 adyrms1v1 b3enh380j g0wm13kr3 @9,6 d1eruj17x ebfjkwwbg lklog9beb @9,6 @1,6", rationalVector 36 1000000000000000000 "79y9s549y06 1yr94pnvw05 ovw986w8hl 16rytoby0ep vd8ye103yd plcgo9c4zf 1tjbogq8bcb 7rydf1wi6ny 70got45jn56 eh766csfox ovw9dlw3jw i8ydysmo2t ew06q6rsuc ew073vby9u i8yea66wfa 70gomfn7dzf 1yr94ssikht qvb3m2xuud lx7xazfxcq lx7xv4oy3k qvb42tzfj9 79y9z2vgy26 i8ydywce84 ew06q9swo7 ew073yd23s i8yea9wmkn 7rydjh0glxi 1tjbnmkcohy plchhhqzkt vd8z4l6ccg 7pzivtqfwzb irm90hv8kj n02kxygae8 fb8crr36cm irm8uy7hxt 7pzj8lsrne8", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21010
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,10),(2,9,10),(3,4,9),(3,9,10),(4,5,9),(5,6,9),(6,7,11),(6,9,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21010

namespace case_9_3_21011

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,19), (25,11), (25,18), (25,19), (26,12), (26,13), (26,18), (27,12), (27,18), (27,19), (28,13), (28,14), (28,18), (29,14), (29,15), (29,20), (30,14), (30,18), (30,20), (31,15), (31,16), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "fwaco5f4j e0eu0ryfg 96d5kr5h0 92du4sqe6 de7bkkny8 9iyppv5qj 7pg263e4k e42vofwp2 cvfbqbmhf cmovaeijm jh6zmhkba 0 @1,3 ju8r34qxy bktg1mqzt avm81yaj6 @6,3 exunbs72v jl0910x6s rosfr21y0 aj3ess1xg 9swm4nmku ecaytv6m7 @g,4 0 0 6pvc7c4cq 5gri6i0n9 97h9wx76l @6,3 bkpxi6s48 j6pid0pu0 p9b0a8se6 @f,6 @1,9", rationalVector 36 1000000000000000000 "7wo1vegwsww 1t48vu0jqpr 10im30bdhms 1bjo825ap8n 1025xvhzs7j 0 2e2oxsejgia 90k055tu0q8 7hqv0degv3p j6a3mutgl6 oyrpdasaj1 ixn6do71ja 0 jjxr5sel32 let3w87nl7 69n9vo6xekg 198hia86jxn p0d16v1vch 0 nyn4y2sgh5 q8l8j82l4e 90pnhu54b0b 1rhlw30wf0i 0 svy5uhr2pg vmqmct805f afs13glkhqn 0 11m1swrp5go 156ofqhqksm 0 sixqjerxrb v8hp3x6mf9 0 0 9u16pyd0hey", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21011
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,10),(2,9,10),(3,4,9),(3,9,10),(4,5,9),(5,6,11),(5,9,11),(6,7,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21011

namespace case_9_3_21012

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,19), (25,11), (25,18), (25,19), (26,12), (26,13), (26,19), (27,13), (27,14), (27,18), (28,13), (28,18), (28,19), (29,14), (29,15), (29,18), (30,15), (30,16), (30,20), (31,15), (31,18), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "f8fluiycx f8flbitpy 9x1xiz9b4 9ynnbecnj fh99iv7w2 0 0 ezlr3pl77 bcp6aunc9 d9gwoh3ke d9gwp1sbz bcp6cf81e ezlr8820p 0 1cwsr fh99k0p5d 9ynnci0ya 9x1xw9gmq 0 0 0 dfz2lqw8v dqeg3ankp kud283dfn dfz28h02s dqeg29jh6 kud1xj50s @9,3 @1,6 cxz11cwtk 8re3x9ir7 hb6tx07t7 @6,3 8re3xtyib cxz11q5z0 hb6ty01y2 @i,9 @1,3", rationalVector 36 1000000000000000000 "8hblwiw3si8 1wlv2bcfu54 p7yi6msr90 1a1o96nriu0 1a1o97od1k0 p7yiajbfdi 1wlv309fanb 8hbm79fij5b 82shvuyfeow gicx3gmoxr u54onf34pz u54oo31lct gicx60m5e2 hq7f76ed6r mp26mobws5 cw9537vjhw njlftacy5u njlftt2m9e cw9557q4dx dui3z8tbir hq7fh0yj5q 8sw6u1teq0n 1apymv82csm e6l4d62jqa cw953mlb9b gicxd5o5ac 8yxtdkzmnjy 1apyn14rum5 njlfu185rr u54p54c2nz 8sw6w7v1sug njlfujxtvc u54p5sajb7 cw955mfw5e gicxfpnls5 82shx009217", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21012
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,10),(2,9,10),(3,4,10),(4,5,9),(4,9,10),(5,6,9),(6,7,11),(6,9,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21012

namespace case_9_3_21013

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,19), (25,11), (25,18), (25,19), (26,12), (26,13), (26,19), (27,13), (27,14), (27,18), (28,13), (28,18), (28,19), (29,14), (29,15), (29,20), (30,14), (30,18), (30,20), (31,15), (31,16), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "h3xzfrfc7 fsfvy55qd adscj0m0i aczq51rwc fo00mp7ct 0 0 icnfmtg50 c9u1ewg8l cvf9ebwa2 lpy4tcbl7 0 0 0 3gtk k2omig1l7 c2xxokwv6 bjxtbu2x4 @7,3 fc5rpjvt6 itwijpfut qpr46b88r c99ch5hcs c40uybppv hivp0d4f1 @9,3 @1,6 i8f4opusn m7b1v89vd x0mysdqrc @c,9 @1,9", rationalVector 36 1000000000000000000 "8yvl0q0ktvp 1spnodocbw0 10k4c1g68k9 1fb9allznlz 19bqkyuumqd 0 2grtd6pmm1p 9r8oidjdaii 8fq90u34wlc l4j2puq30o tng9h30ibg q6wu17c72n 0 m2v970f595 pa6717id50 fx4yjx4j9q mcfnvq78op jqkxq5abhv 0 gn0jrhm39m j1wpl5k6tr 9tbmsbj4b4q 2dvll85nptu 0 pew0ld4ok1 t3lq74cza1 ay18bhs168c 0 zo3s4bw7z1 14udlmp2r91 0 viadqqhqx6 102ttzeq3bg 0 0 a6nm3tbjxhd", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21013
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,10),(2,9,10),(3,4,10),(4,5,9),(4,9,10),(5,6,11),(5,9,11),(6,7,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21013

namespace case_9_3_21014

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,19), (25,11), (25,18), (25,19), (26,12), (26,13), (26,19), (27,13), (27,14), (27,19), (28,14), (28,15), (28,20), (29,14), (29,18), (29,19), (30,14), (30,18), (30,20), (31,15), (31,16), (31,20), (32,16), (32,17), (32,20), (33,17), (33,18), (33,20)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "hwzubovh0 hwztvyfwm bwo47sq81 ca4miyy0h k3iiw9jrs 0 @1,3 pc2g1pimb pc2fllwh4 @6,4 k3ii163ea ca4loantc bwo4p47ap @6,3 epglwy1km h9friup5u nu0pw6sf2 epglonyd8 h9fs1n5qd nu0q4f5ol @g,4 @1,b bim6elx5t bim6dcz56 0 mdk0xdxpi mdk0w3zo1 @f,a", rationalVector 36 1000000000000000000 "a9dylpuo24x 2fy2lzgf4ut 0 1r3fx6eodaa 1r3fw2b6oco 0 2fy2krxakoc a9dyw5ijswt acmohtnyf0i 0 17qi47wk6xa 17qi3g3yyiq 0 pj02t4pcr9 tyq2uwlowh 0 119dg1e5kfq 119dfdppu8c 0 lqxgpkc194 pj036855ss 0 @1,4 gf7mai56dwm 0 119df0cwya2 17qi3mvb5ey 0 119decoh8q8 17qi2v2pxdr 0 0 acmnvxkve8f", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21014
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,10),(2,9,10),(3,4,10),(4,5,10),(5,6,11),(5,9,10),(5,9,11),(6,7,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21014

namespace case_9_3_21016

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,19), (25,11), (25,18), (25,19), (26,12), (26,13), (26,19), (27,13), (27,14), (27,20), (28,13), (28,19), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,19), (31,15), (31,19), (31,20), (32,16), (32,17), (32,19), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "0 0 0 jhieidfi0 dknlb8ho9 eq5b8p186 es7namp1v byx9gyhjj f0eaunu5x 0 0 f0eauvubs byx9hesd7 es7na3ra6 eq5b8diut dknlc4bys jhiej8gkb @h,3 @1,7 iajc8hwsw ay3f7a4wc nszfrj0l8 @6,3 8ailus4go b9xb66oxr f2k6wgwx2 @i,9 b9xb6942n 8ailurpdu f2k6whbgh @6,3 ay3f6zm7t iajc91rct nszfrsjzk @6,3", rationalVector 36 1000000000000000000 "0 @1,7 b02jjmc7as1 1shpfpk81n1 hc1lmll8s3 ex1910edx4 w2bvi7gbq7 1147zvxr6g6 ofy885sexo a3oin3k86pt 1a4ovv2ex3x mnhwtuupdy 1cove5eahoe 1kd2uafwq1t 1147zwgw7bz 97gc4pefhox jkhl5t3pzg 1629hnb5ox2 1cove6l7lyb w2bvjg92o4 93r3lukz1j jkhl5mb4pf mnhwu6yezo ex191g28o8 97gc4y755f7 1a4ovve1c79 hc1ln1zvs3 a3oimul7eye 1shpfpmyjl9 b02jk96z5is", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21016
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,10),(2,9,10),(3,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,10),(6,10,11),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21016

namespace case_9_3_21017

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,9), (0,10), (1,10), (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,9), (21,9), (21,10), (21,18), (22,9), (22,17), (22,18), (23,10), (23,11), (23,18), (24,11), (24,12), (24,19), (25,11), (25,18), (25,19), (26,12), (26,13), (26,19), (27,13), (27,14), (27,20), (28,13), (28,19), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,19), (32,16), (32,19), (32,20), (33,17), (33,18), (33,19)]
def edges : Fin 57 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 36 → Fin 34 × Fin 34 := anchorPairs9 34

def gapPairs : Fin 36 → ℕ × ℕ := gapPairs9

def rows : Fin 1 → Row 34 57 36 :=
  ![⟨rationalVector 57 1000000000000000 "0 0 0 jgkakpprp ej2jl8ajx gqguqg2mk gqgurok01 ej2jil57b jgkagsccv 0 d7k8 0 0 mvvn4gs4g ed5l1p6uj ed5l5nnpy mvvn5kunf @h,3 @1,7 fxgge2yua am7g81hux kq0by6nuw @6,3 am7g4ek0f fxggceely kq0bt41uz 0 77mb 345w @l,9 n4y6kbpn4 n4y6kbefz 11pezke5a6 @9,6", rationalVector 36 1000000000000000000 "0 @1,7 bkheauholfm 1rw3849twco ktn0p3pb6g 0 qoj3h6fpp6 xhv4ogj113 qoj3g8a3jm bmsp8qymv88 1rw37q9tzxt 0 1btyfd9j30o 1o1rqhpdaoo 1btyfbkaqgu bkhe8lfo7ie 0 1btyfcmdkjk 1o1rqgwaw3f 1btyfax57zr 0 qoj3d0yfvs xhv4j8vanq qoj3c2stqd @p,3 c0u5v4vy6xo 2vuzfd55jdt c0u5x0xghdc", [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 9 1 36 202 :=
  .leaf 0 (trigIndices 36 "0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 36 "0 0 1 2 2 1 0 @1,3 @8,7 @7,6 @6,3 @5,4 @4,3 @j,3")

def certificate : Topology 202 where
  boundary := 9
  interior := 3
  index := 21017
  vertices := 34
  edgeCount := 57
  pairCount := 36
  rowCount := 1
  faces := [(0,1,9),(0,8,9),(1,2,9),(2,3,10),(2,9,10),(3,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_9_3_21017

namespace case_10_1_997

def edgesArray : Array (Fin 31 × Fin 31) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (21,10), (21,11), (21,12), (22,10), (22,12), (22,20), (23,10), (23,18), (23,19), (24,10), (24,18), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,20), (30,17), (30,18), (30,20)]
def edges : Fin 50 → Fin 31 × Fin 31 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 31 × Fin 31 := anchorPairs10 31

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 31 50 45 :=
  ![⟨rationalVector 50 1000000000000000 "d4y3a6nug 0 0 56h68xh69 gh5xdjnm6 bulw7fwtx 89xnjznkp 8uh9sj1l2 ald4uelhb 9kopb4cik 9kopb393m ald4ucn60 8uh9sgb7m 89xnjxbjx bulw7bqqw gh5xdc1df 56h68unkt 0 f1u d4y3arirx 0 0 0 fd304nljz hepicxtzh eo874r7cp @6,3 fd304f6tw hepicql81 eo874mhur @6,3 a44opmgen 7rhan48j4 dtm8ls2w0 3kuhxeac9 4gdne786a 64bwc482f 4gdne7n8i 3kuhxdu8q 64bwc4acj 7rhan34yc a44oplhbw dtm8lqh3x @f,3", rationalVector 45 1000000000000000000 "kapmy9fvdi 247m7cc04rl hoe02kll7s k996th1gaz k996texha2 hoe02hn4mu 247m7bet3yj kapmxxyvzm 6ehfy61tra0 4e2vmcp9oc0 5rfkti0u5q 6lpas4fc57 6lpas3qknl 5rfkth24x2 cz89cpwg07 2vx4bajcgx kapmz5o2lw 70g65jpmtqe 1m6zfchp828 z5c2ouhsw6 tuyjy5yt5n 1oxpuyfxck3 cz89co578j 247m7fp0cvh 6gbombu42ry slptmo6lha hs36pvk4xu tuyjy2g5lq 5rfktfi2w3 hoe03co0yx 6rw4qbxrw5b slptmmsydo z5c2oodj9y 6lpas1jc3e k996ud7c9g 6gboma2qzxy 1m6zfbzz5fk 6lpas0ukls k996ub3d8j 70g65h430og 5rfktejdnf hoe039pkdz 4e2vma7hwzd 247m7ertc2e kapmyu7380", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 1
  index := 997
  vertices := 31
  edgeCount := 50
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_1_997

namespace case_10_1_1002

def edgesArray : Array (Fin 31 × Fin 31) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (21,10), (21,11), (21,12), (22,10), (22,12), (22,20), (23,10), (23,19), (23,20), (24,12), (24,13), (24,20), (25,13), (25,14), (25,20), (26,14), (26,15), (26,20), (27,15), (27,16), (27,20), (28,16), (28,17), (28,20), (29,17), (29,18), (29,20), (30,18), (30,19), (30,20)]
def edges : Fin 50 → Fin 31 × Fin 31 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 31 × Fin 31 := anchorPairs10 31

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 31 50 45 :=
  ![⟨rationalVector 50 1000000000000000 "0 0 0 1yz9 kdc0eh99s b4wwot491 7kbdzw729 7z6e4flle adeyyuh9o 9lf97q054 8f7u79mv8 8y8kqrojr 8y8kqs2tv 8f7u6f3tn 9lf97od83 adeyz185u 7z6e4u9sp 7kbdzfq3s b4wwpx6d2 kdc0fds12 @k,3 kdc0fosws kdc0eawkp h0j1peydq @6,3 @1,3 a5kaqnoy6 8ez044rfr en20k5apn 2n35apdd0 33bnhaupc 4ha0j5a13 69uaq5t12 5a7af6dda 8zi8cm6vm 5a7aeg7dy 69uaqjjca 8zi8cshho 33bngp3yl 2n35b02e5 4ha0hmzls 8ez049x4b a5karc9kd en20kt036", rationalVector 45 1000000000000000000 "0 @1,8 22lhf0 298fe 2ul8e 2g5o4 2g5o4 2ul8e 298fe jtu92 6kh9ifmpubq 1wbj9lcsw0m 11th5dawipt 1168w05mlz8 177inxcexzq y7mikfnybt 6ckibogi7po 60y5ioiiouf mhszhuutul hfikf0ygdp jw0iiuyicp fqa5fweo20 y7min5q0fe 689lfr8vzu1 z1qlr76v42 q0geytmp09 jw0iixzman 177io0ynewy 5z2ugukpfi5 z1qlrwkbkr hfikfv7jg4 1168w4vhla8 689lffady7a mhszhag7tq 11th5eg4mn6 60y5iv07kfs 1wbj9qqqc22 6kh9ik6vk5e", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 1
  index := 1002
  vertices := 31
  edgeCount := 50
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_1_1002

namespace case_10_1_1003

def edgesArray : Array (Fin 31 × Fin 31) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (21,10), (21,11), (21,20), (22,10), (22,19), (22,20), (23,11), (23,12), (23,20), (24,12), (24,13), (24,20), (25,13), (25,14), (25,20), (26,14), (26,15), (26,20), (27,15), (27,16), (27,20), (28,16), (28,17), (28,20), (29,17), (29,18), (29,20), (30,18), (30,19), (30,20)]
def edges : Fin 50 → Fin 31 × Fin 31 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 31 × Fin 31 := anchorPairs10 31

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 31 50 45 :=
  ![⟨rationalVector 50 1000000000000000 "6e4pao71i 6e4p7n8kf accxb47xo accxby7sn 6e4p9aunq 6e4p8scgx accxd1ied accxaoz9q 6e4p7tiov 6e4pa6y1i accxcpcyq accxc6vn2 6e4p8hnst 6e4p9aavx accxcv4x4 accxcnbfb 6e4p9vsip 6e4p7lsaq accxce6er accxctgj1 accxatat5 accx8xnvz gqhmffw79 3kvvs 2282m 520w9 3idd0 16fzx 2czml accx9vou7 accx9aavo gqhmcxbjq 2xkgt 10xxg 2uyl1 accxbdwl0 accx93z7z gqhmgxwy6 4pkkx 1j270 4y8dx accx9pgqp accx73858 gqhmciu34 232fb 12th7 0 accx9u0hh accxa94d1 gqhmfluq0", rationalVector 45 1000000000000000000 "5ayyth53vil bqzmbr111h j0esu8dikc bqzmbl9ok0 j0esu1tg3f bqzm72ogab j0espn4k4b bqzmc7pgts 5ayyv2zbxhw 5ayyuf45u2u 1o4vfobfr9f j0essikv7i ureelnq8pr j0esku02ac ureedm3qxy j0eso6jdbf 1o4vfm9vlsg 5ayyugvdgzn bqzmb8bch1 j0esqagr14 bqzm4iojn0 j0eskx5ts0 bqzm684pgb j0ess2283t 5ayyte7ta77 1o4vfm7k0tz j0esnazg1l ureegpyxxc j0espipqbl ureergab6a 5ayyuum2ohc bqzmahd96q j0espxntvi bqzm8zigtf j0esw0wl7d 5ayyu2kl3my 1o4vfj64bbw j0esqfv2pg ureerzdsq3 5ayyus4auv1 bqzm80827d j0espbkpe9 5ayyur3xofw 1o4vfn8yohu 5ayytpv806l", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 1
  index := 1003
  vertices := 31
  edgeCount := 50
  pairCount := 45
  rowCount := 1
  faces := [(0,1,10),(0,9,10),(1,2,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_1_1003

namespace case_10_2_9617

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,20), (29,15), (29,16), (29,20), (30,16), (30,17), (30,20), (31,17), (31,18), (31,21), (32,17), (32,20), (32,21), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "d4y36mknt 0 0 56h6cvxw2 gh5xewle8 bulw9aosg 89xnlirpg 8uh9qeloi ald4r7mhb 9kopb1gwz 9kopay7u5 ald4rn8o2 8uh9qfbr2 89xnlq2vn bulw91g4d gh5xejcar 56h6c1a3t 0 0 d4y39p8kk 0 0 0 fd3046pv1 hepiehw9u eo8758eb0 @6,3 fd3033skr hepidjw8n eo874d617 @6,3 a44oqbj5n 7rhalinkt dtm8l4ak2 3kuhxoc4h 4gdndy5hf 64bwbk6k4 4gdne7m95 3kuhxlfbc 64bwbusuw 7rhalxese a44oqczee dtm8lruhl @f,3 @1,6", rationalVector 45 1000000000000000000 "kapn7bj7ia 247m6vob4kh hodzy9k7zf k996m96vob k996mt4pmg hodzyr8qw8 247m6twa5uv kapn3wcxey 6ehfwlm01g9 4e2vpa2t6zf 5rfkx9138e 6lpavocf8u 6lpavuuei6 5rfkxeskey cz89ljllru 2vx4epqz9k kapnc2ifev 70g66pkbeqf 1m6zf5wd3j5 z5c2ml5h08 tuyjzg0htv 1oxpv0r2kpn cz89jn9iz3 247m7dia7xu 6gbokiqr9me slptknlm4b hs36pqrvtw tuyjy6ghc5 5rfkwbdocn hoe02egwd9 6rw4q4vkylq slptkl3qiw z5c2l4wkq7 6lpauls8d3 k996qztto8 6gboknvrclr 1m6zf6lixgk 6lpausa7md k996rjrnmi 70g66pilqrp 5rfkwh55j7 hoe02w5fa5 4e2voovem9q 247m7bq997u kapn8nc5aq", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9617
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9617

namespace case_10_2_9619

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,20), (29,15), (29,16), (29,20), (30,16), (30,17), (30,21), (31,16), (31,20), (31,21), (32,17), (32,18), (32,20), (33,17), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "aum6rt67o 0 0 4qcli870w gr1amsads c6h8froho 7qhm9jdwg 7nlg2ggvw bqdbka1uv bnoaavwld 7l5bw7clw 7n0qevxql by3g0prx2 axcqpv9pk 9vqsgpgnp f9eyennv3 6mp8dhvfb 0 0 eyaupkwae 0 0 0 fyldwopwi hpfcfcr4k etqnsegvt @6,3 dux1wiu80 fkds1r8qt d89k0gmi8 @6,3 avs80yodt acs4xupv4 gau8hdbrx @6,3 a6lhbfz97 aiw1jfpk4 fstggbdb4 @6,3 @1,3 8nase7ynm 2oq0tguiq 9thf2mxc7 @6,3", rationalVector 45 1000000000000000000 "fybes5cr8n 1uuwwv2ys3r d0y0p4rkc1 jji86qhapb cprujdqc4e iyg8hybxg9 1i1jd7vmacn jyy3jgcu1i 657oy5dwybt 438vwky0zki 4r50gaft65 74qop59tyz 4n28ptb19q 6nc6mazyg4 akv14mygg5 3f6uj38j8r lzgf1xvuzq 6ou6a302e8g 22ff8ebw632 rb4nr1uzo2 12yaslr2qjs 1kgn73fe81a hopv66rvpg 2k4xc3vo3ce 6dgk1b9p0qc dndwni17y2 jc8vjxfg4n nui8zrevzf 6znyp5xp65 hy8t9avbxr 6byem3184mx 1oy3rylw4l5 zrx8a1l9ma ahjnu8jqze qxhmk5l557 6d6zd7njywj na1zjcg3x3 6to4sreshc hiul5u66oz 7ofvhgshiqz erc0rp6bqk q4h1vmiuwg 54b7uwmbehn 22h40j6k3oh rirnuoorzz", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9619
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,10),(7,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9619

namespace case_10_2_9620

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,20), (29,15), (29,16), (29,20), (30,16), (30,17), (30,21), (31,16), (31,20), (31,21), (32,17), (32,18), (32,21), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "eyw9c9ur2 0 0 5ecoiwgqm gltekxubm cipd1ssjg 85xnp6x0k 86sr82hw8 cnj1uca9k dc2w8wi40 8t55ggxhj 91uztdqza eovwtrisq 0 0 kjxdvjtdm 5tht6dh6o 0 0 e33fojiyg 0 0 0 fsyiu0d96 h5j0tkv3v div22lryx @6,3 iav82lhp6 m5p2scizv jr3izj581 @6,3 afqaeh1ps alf21az4v fo8i78f1c 0 0 9z1u c5wuq6pys drfoyjfpd kao2fkmbj @c,3 @1,9", rationalVector 45 1000000000000000000 "miqwnn701q 2b0rdtxbraj i04eb02xv0 u2zo4r6t7g lyz1vav8a4 idm7hlz0gm 2d8s2xtcshe o4uyhzvhp6 743te2dmvs6 4kdzdh0purm 51loiz7g2r 8fg9178gft 65mn2bf524 55dsycic3g bkrxi9k1xf 3a01lu457h l6wkdc2bdh 6zsmt5d3max 2531bz28u2j vs7whpapd1 ql3bvd7xlo 1g5kypouijh erlihlkk3m 264e3letmft 6y3mtosvdry gtmw3w0doa e2l7yehm6u lnxgvyf9cz 64tjfbn8nm gxvj9hsa8z 7c9nbss91u0 1pxgqdrefs6 1078j26z047 a8zf425v48 sb2z8c9sln 7eiq47wsgfa qftz64l2je 7hhomtzwz7 koapu7fwsm m462tg7co3 69f24u0fex hakoeb2v6s 4xwj1v9l3fa 287oszim3z8 mpl5vxquj9", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9620
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9620

namespace case_10_2_9622

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,20), (29,15), (29,16), (29,21), (30,15), (30,20), (30,21), (31,16), (31,17), (31,20), (32,16), (32,20), (32,21), (33,17), (33,18), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "d2wel2b6k 0 0 55rtvnbfz gguxdhf1d bm6tq97m0 8lmp4yvxf 9r38zub5v 9s2wice2f 8cr933bsx awlzd5x9x bsc8sbla8 7pwls3l6k 7t8wpf5wl cauvbac56 gg3cf67ma 55okypobz 0 2tksh d3296u8br 0 0 0 fbn04mcl2 he021cpri eltirnj4f @6,3 fb51avbyn hd0n9mujp ekl7mcf8h @6,3 9myjfqe6b 6ckyayamp ciqtp9fp6 5w4kw8rii 8i3xmnyun b3u625s7d @9,3 @1,3 aejsa3and b0ep7w9m0 ggbt4qnyk @9,6", rationalVector 45 1000000000000000000 "k6qju98c7m 23fxn7m6tm9 j4xm98adye iftda1gvdw lod0s7bxow fx23r3xw2q 25226hpx1ch k6f9u3teht 6ddbj9yf67s 4dfxs085xzw 68nb03mx2j 60gg4w1jmj 72gkd51ral 56v24xz0ii da0c8gyzx9 2v3oztficz k6zkv61jtv 77h7vlrroid 1dlxfaehva3 11l5ie3l82k qgen2j24g5 1ppthz6z6wq cq82wl3f02 23gvdvsoqab 6f77bctgl8q 14sgkymi8ow h6dxsk4sdp xlcab2ojaz 68d9a2p712 j566dh9f8m 6qz73861hbt gjua8dgvqj wd8zflu1yr 606rlmyono ig1m5vhdy4 6dcozrom5hf 1yphmgjqlac 7256myyqgk lompshvqhv 6qvrqqtgk4e 56mp95ruir fx981p130h 4dw4slja0rd 2530n5rhvo1 k6oapz1par", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9622
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,10),(5,6,11),(5,10,11),(6,7,10),(6,10,11),(7,8,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9622

namespace case_10_2_9623

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,20), (29,15), (29,16), (29,21), (30,15), (30,20), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,20), (33,17), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "atod2k0ir 0 0 4nea5llyr h6s5ot6gi c7wop9pmx 9dzbd40t7 b61qyp9mw b5bcfxwse 9vdz2fchx dkghobk5g 0 0 dg4ljuk8d bt50v7kh6 heezqa4q1 7ahjjjikj 0 0 fioywyx30 0 0 0 g73n1rdn7 hrpac5r0o d9mfu8hzm @6,3 et21ehsq2 hggn3eqyc ee28ovkf9 @6,3 9vr287ri5 6uy009aj0 d3942if4a 7o4qna60n c045u0uw8 fqebc9dsh @9,3 @1,6 cbxsutkxa 3hg9xqiql e14em4hs8 @6,3", rationalVector 45 1000000000000000000 "fflxgxqvzl 1u4nb59sgom hhzy2aeu8a ik7mveox2c b2lsltf2cb c4oq5feqyb 1orl0oxijrw kzz2ee525l 674qduqkz55 42fpqc90wxe 61aedod8ua 6egvo9unva 3thaqy492g 3vqu3750y1 bvjixr1ebq 3jqaoem6za m4lhk47uk0 7tljy8b9i3a 1lz98t71azi oopsd2fovd n06fny7okb 1ssvnljd8md iosqwfgkxp 2mt7xadaqxn 7evdmmx1bln 138l8x2cpao gon8m44k1j 14afcpfmne0 aqr0obs9k4 p39218i4x3 7pin03ef993 hp2tyg9b63 16qek68n4n3 be7jioa6kl qm1fjdiayk ak17ghhkrn php3i5biq5 6sp7n28cwr fvhtfxtz85 8ogl0ildmmd d3tfgk3wap he3ded8j8s 5rjkvfhmv38 2f4f1jfum59 u3v7zyn15p", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9623
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,10),(7,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9623

namespace case_10_2_9624

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,20), (29,15), (29,16), (29,21), (30,15), (30,20), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,21), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "g1z6m5a1y 0 0 581ug885i gktr8gyrv cax7ief4f 9yiffujnx chql0gpr6 cd7sj5dhk bt3kkcryn hs1lxpbri 0 @1,3 qpq85w527 67wobggg7 0 0 eb8hrtsmi @8,3 fippuq11z gfgej4g9p al5l0c895 @6,3 l0uj7euz6 swbg4mfb6 pu66r0e2m @6,3 8hwebc6nb 6e3kw8mib b7xhvjx7i 9jruuotka gzzreuum3 lpbbawq96 @u,4 @1,b", rationalVector 45 1000000000000000000 "mlobflc8yw 2bogtxixac4 ri3f5ujo18 xsohxi2vlo oazz2bw4w5 0 34bxmpdmm79 q5i0jv5c5x 7co4b3jamgw 4h6hq2ninxx 68jw33dbzf 7nxwoob6kb 5ig5tl88i4 0 dq80srkamx 372avbvolb k5cjcq11zu 85expnqvann 1lqtrnh0xwr ucl0pxzmya 0 1q0hd02kjbi efrfg3jksj 22lgcejagby 8cg76gpu9o2 1i9o488pyag 0 16gilun2rf8 9vv6ixax5d oim7guk6wu 9nigan1my8x 0 1g6bkhyusal c5b1raqlhb u4lt0p7g0q 0 11itx37ul3e 8qhx16ztiv lo0jmxbmkh 0 0 0 5kw86n8g431 2s4y93ywpze nbapec47x8", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9624
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9624

namespace case_10_2_9628

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,21), (29,14), (29,20), (29,21), (30,15), (30,16), (30,21), (31,16), (31,17), (31,20), (32,16), (32,20), (32,21), (33,17), (33,18), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "d2h0ql98u 0 0 5akqhjcle hjav4c6rj e0t8u4izq 90p9bfebw 92l47ur6y ebb93lv6s 0 0 ebb8v15o6 92l3u9nue 90p95muz9 e0t8i05ma hjaulbcli 5akqc7c4w 0 0 d2h20xsnc 0 0 0 fomo1wq6i i53i40ipg dq1ppwgdl @6,3 fomnhjfr7 i53hofvqb dq1pjv86a @6,3 d2zvoibi2 dfdqxokq9 kujum470g @6,3 @1,6 dfdqpu14b d2zvlbab4 kujuer87f @9,6", rationalVector 45 1000000000000000000 "kd77ukkrwh 29zid941a8k issatjs1jr exdnppeieo exdnlpo93b issagn17ai 29ziavgpiac kd77858tyw 6axtlslepp8 4lmmx084i08 66j9am4n2y 4wp2l4w1xv 4wp2jtmp5v 66j96dbcn5 e5wm5qni4v 2u1lr1xo7b kd79usvtj1 7sutgolhp5v 1wkdl5s9h13 ting7gwayg 116bndn1the 23mrbvs4z0e e5wm5lfoz1 29zilbvm11n 7boyt7wmqy7 h60vtoe8rc lmco77snb5 116bni43ul7 66j96vcbqn issco80ep8 dmpzdtj5rh h60vmhat9f tinfyna5gb 4wp2i5v8gx exdp6n86pl 7boykswgigo 1wkdk01g1f9 4wp2gulvpq exdp2nhx02 7sut98fbvpp 66j92mj1de isscbb9j66 4lmmrth9ub0 29ziiy8a0no kd798djtdx", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9628
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,10),(6,10,11),(7,8,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9628

namespace case_10_2_9629

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,21), (29,14), (29,20), (29,21), (30,15), (30,16), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,20), (33,17), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "9ke7j067f 0 0 48kq8q4xt idbrl05rx fdf228nq4 a8xs56um4 as8zamemi igqbxekh1 0 0 0 2r1is hfyaaijag e7d9gxnup ismyd0va2 7qlpmztav 0 0 fvakh6ifc @b,3 gnr7hnuz6 iiy9xd1k7 b4m0efz4s @6,3 en1a1323i hwc25p32j cug2xr5a0 @6,3 es4kzilrm ier25qziu qpz38pgss @6,3 @1,9 hj7mgi6rj 4g2iqzc51 js680sxg3 0 wh0p 0", rationalVector 45 1000000000000000000 "cuskoxbdeg 1v67oxiyg1q g47z62t62g eiueyum7h7 0 efmzqi3ive 1m6oizdzw7j j48op8x4dc 5pawxy4faug 3w1u0lhl98h 5iiwm408c3 4yw5yxbv4p 0 4lpeyvuxiv bj04lm9bvk 37bbo5qnlz lbp4ib0181 8rz8psxidn9 2hit241ve8l 0 12vnkstupff 2efpw887ma1 mjxivgup0t 33fexfjdy4r 93t42kuju8y 0 qn06q2ju49 1fbrm22x5ct c795rbw8gq qqhol2s7u5 0 o0669m9f2b 1a91netkbhb aztfnx5aom o3b9d95kmo 0 @1,3 avnvcvpn8k5 i6vmkdjyvt nxzsj1hb3i 69atfqqxn5n 2oiq7t13uu6 vpoeledab0", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9629
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,10),(7,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9629

namespace case_10_2_9630

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,20), (28,14), (28,15), (28,21), (29,14), (29,20), (29,21), (30,15), (30,16), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,21), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "dr7eh6pur 0 0 44a55phl1 hbg1ojb0r ft1fe8v62 b9nhkoz4k cq9rcau73 ou04p0hdf 0 @1,5 yqxl3sc2p 6ij7tgfjh 0 0 f2vbr2k82 @8,3 fs732zb1f ghm9dcryk 5m1jvi56n @6,3 lyxd13qgk 10yd60wfxb utb439umd @6,3 eaomy7n34 os9m6nx25 vlac1t6bw @t,6 @1,7 yjry @5,4", rationalVector 45 1000000000000000000 "gjthkz5t2q 2eg46thfcs0 rn2sotiyzu uh1tasgtlr 0 0 3aa0rhsaig7 m6bo1uv4x8 6pxvi55mth0 3tm3f6walfz 4mnos863gf 53qiowt1zs 0 0 cek732rk9g 2bq2vdht5m i561nlmi2v 99i8lht5sci 2vzwy2ablnu 0 0 2mjqt5sxyc5 hq5p4nuu4b 2mrnwjrxbno bkzk6x3ezw0 0 0 1xhvw66vf25 d12ki53c5q uautcfttfs 0 0 24m9si3lwtv ed5218vzbh xen6aw8olt 0 @1,6 69os4gcj7i7 3lnv4go18hb ob5x50o4uo", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9630
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9630

namespace case_10_2_9636

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,21), (28,13), (28,20), (28,21), (29,14), (29,15), (29,21), (30,15), (30,16), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,20), (33,17), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "ajdt2jd7f 0 0 3qj0pz27z ij3r326bi i1qh6mufz ff4b99ihj 7ma1y477g 8r35vwjts 0 0 8r3634e5r 7ma28hfpz ff4b9hkzx i1qh42it2 ij3qzi68h 3qj0qf7cd 0 0 ajdtcnva7 0 0 0 f52fui6dq iayhoomd9 8mbvmxxfn @6,3 f52frpy9h iayhmjbig 8mbvmo1k0 @6,3 5p34yoyof 4wyijiilv 7sq2fdiyl gfv8ieujx ddddmbzc2 4av33br2j @9,3 0 8sgoc 0 4wyiih0y2 5p34xs6ea 7sq2efcg6 @8,3 gfv8kdiig ddddmep3g 4av34jsju", rationalVector 45 1000000000000000000 "ekoqbcgnil 2fkrk75w8og erz9plylx0 1ye9qgssg3 1ye9q3mxyv erz9rcmct6 2fkrjqpcbqn ekoqcs9i32 4tuls2911f6 3m5wrq9hsge 40cbg2zwgr j3mgupp27 j3mgr54kx 40cbgjzycj c6isl3oqa9 1macq3ie77 ekoqpckgwu bbotav6rouz qmiqx6n1oi c19ulc35g2 1lfm1mnq017 37d4yteb0u5 c6isoobf2h 2fkrmjazral 5ttkvz6ejbi bf0m2fdr5k 160royzyl9h 1lfm19w56yz 40cbgu7g7q erza3t2nz5 3vvlz27cnq bf0m6hwalv c19umo5zm0 j3mgybbhc 1ye9scfniq 5ttl2t5uujd qmiqp1pz3g j3mguqr01 1ye9rz9t15 bbota82woba 40cbhb7i3m erza5jqewz 3m5wrxoto9f 2fkrm2uftwz ekoqqsdbip", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 y 9 @7,4 8 @6,4 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9636
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,11),(3,10,11),(4,5,11),(5,6,11),(6,7,11),(7,8,10),(7,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9636

namespace case_10_2_9637

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,20), (27,13), (27,14), (27,21), (28,13), (28,20), (28,21), (29,14), (29,15), (29,21), (30,15), (30,16), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,21), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 j7f26u7aw k3bt43a84 bz9hs2ipy 998r52c8o bkw4icqfd 2u1cpddux 1z7b0v0mk 9bw5a0bcx 8vn8a1y4e awkec51t2 cdf5z0m0b gxfbyfajt bxfiiqb8z 0 0 inzm5hakl @j,3 iw3ctk92s j7f27m0mb z9n5rxpw @6,3 ag0bi1cb3 cz9tffmkf 576a7a2g8 @6,3 e4nkildra 9lrd6y4th ixw7wvumf 8mo16ymv3 4zuk22oaz 4vhvsk1px @9,3 1md0djp9p 1qdwxavhb 22uhltfn5 45ng5qejp 4q5pfws7b 68cmbaif9 8cfgu6v8j cwi37hrp8 huxhv8x7c @c,3", rationalVector 45 1000000000000000000 "0 @1,g aaptpt74fhz 1m1901s5yve eox63b34l8 105mo00mbvy 2ihhl74g2th 185nqo9lfvk 6foqqe6325m 72eph8nszyt d6mme6gt91 v7irdm0n0u 1j5pccrluaq m98m48w4tg fcrlee5p0a 1tn8xerhzex na9brolkmx tai2iw7pdi b3qv7qgcae 5c1kjbp91t 6edwqm8wm0k swyd7zzgt5 6vx8rycr51 2u43t8vw99 8adr136jdxr t95ft22pbk a772t6q5sv 8dnx6piaupb 2daixuxmm45 1hrg8bjas59", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 q @z,3 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "y r s t u m n o p @9,4 l @9,3 @8,3 k @8,3 y r j @7,3 y i @6,3 h @5,3 q r s q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "y r s t u v n o p @9,5 m n o @8,4 l m n @7,3 k l m y r j k l y i j k h i j q r q") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 @9,3 2 @9,4 @8,7 1 5 3 2 0 0 4 5 3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 y 9 a 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3"))))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9637
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,10),(3,4,11),(3,10,11),(4,5,11),(5,6,11),(6,7,11),(7,8,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9637

namespace case_10_2_9640

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,20), (26,12), (26,13), (26,21), (27,12), (27,20), (27,21), (28,13), (28,14), (28,21), (29,14), (29,15), (29,21), (30,15), (30,16), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,21), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "8vwhak5ms 0 0 7n55jnqzo hclf85dr5 coiezmkzc ay2tznex2 8xzdotgi0 8nbhu3txu 83h0iquwq 83h0q95sq 8nbi2pzo3 8xzdotv1h ay2tz2bkh coifcvf80 hclg1q6aq 7n54p01be 0 0 8vwfum29l 90ettag6v 0 90ets2yeg 4dkfg15g3 4dkff1l47 0 683mhrhuc 683mgda97 0 75vnp7fqk 75vnptwmb 0 cgxl0ul2f 92jccq13n ijoj51w9s 0 0 0 5i747lixb 4igpiwoov 7jieinzge 2zqnrckn6 2sme0dyn7 3ttdha96e 2smdpjxw6 2zqng1f9u 3ttd4g2no 4igpxdvbb 5i74r02fp 7jifaal9x 92jc2hdqa cgxkikpgx ijoii595x @i,3", rationalVector 45 1000000000000000000 "nj896z1ysx 1ny4xck0w0y 7l45wqz77h 389tbvsohf 389tfxxtyf 7l45z14386 1ny53cfsmng nj87zpz64u 48jenptleik 61iademevv0 k70tqswxf1 6p3g1bjvka 68exfvnnw8 a6fbrrb3y4 mi1wa8pv42 6lc264f3y6 nj85deapm9 8fa3juppw54 13dn05lt72w rcou6ka80b 17b0hvx65un 2auxz83iuia mi1smn7wq8 1ny4nm3xdu6 66kblgzgmhx pu9nu30gak s4ca2a81ko 17b0irfe5jn a6faatrt41 7l44oee21x 5rbux8togug pu9m4quzkr rcotvbaw29 68ewc4dt9f 389st034jd 66kbokrx1i7 13dn2ycqsvz 6p3farnf8e 389sx289cn 8fa3otklp5p k70qp490sm 7l44qoixp9 61i9y4lnbwr 1ny4tlzo5eo nj846583z1", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 q @z,3 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "y r s t u m n o p @9,4 l @9,3 @8,3 k @8,3 y r j @7,3 y i @6,3 h @5,3 q r s q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 @7,6 @6,5 y 9 a b 8 9 a 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9640
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,10),(2,3,11),(2,10,11),(3,4,11),(4,5,11),(5,6,11),(6,7,11),(7,8,11),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9640

namespace case_10_2_9653

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,21), (26,10), (26,20), (26,21), (27,12), (27,13), (27,20), (28,13), (28,14), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,20), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "2961ai5bt 0 0 1r9n1e1ky lrurlxi7k by2g2vzmf 7hgo281q2 7cbmsgw4g b4yrsd7l3 ay8z6jnrq 7i0mizl6b 7vyeu08kq bi1n23lu2 c5dnlurtj 9erglsqjj a6jr3gy22 b25ny25s3 0 0 mb2r6v01o 0 0 0 ni03tubr0 mjdqh825h lei6fojdc 3fk0ys0jc 3fk0ymzo1 0 k4dr4us3 k4dqd3jw @b,3 @1,4 aearrm18f 9g22a9jcs ez80kpyux @6,3 91uexxinr 967lzpjlx dq3qr3b9f 1i7bvaaab 1nmllp4i4 2gzum6hu0 aun5nn0r4 b83m3gyn4 hx2qo1b0u @c,3", rationalVector 45 1000000000000000000 "1gwtifs66i k4livflblv 2cg2zzl57h 3e5osow0n0 2fjlv9v0jg 49twcpis2i 5lodixh8pf 42w9l9pip6 221tcqqqo6n 1qal4fb6u9x 1ua9bnzrql 2nvkxe2uxi 1wnh34jicr 376y7co01j 2zzdw7kto0 1t8t3djqxq ejidflvxrv 6pgd5cls836 26micp5283r y0e2kpn1sk 1kuwtxjcftq 1fkg7fnn3au uej2rhc25g 5j57cvns8j1 62hmris7yob cp6l0j0u6t l1wzm600qp hm8f3rr1wl 9pztg86uue n7ipzqtxwd 65w5plszn4f 1m4hpk0mbt2 pub4btc4zw e3ktqla79w xkmxk09c12 6g194mgrftg kz3cxs4uxb aclz7sczmb o265aeggb6 7ddl0qnwhc6 152u3hwmjfb 16a07xlkx9r 6iyo2bu2guc 1jfehhusxmj 14deci1os5l", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9653
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,11),(0,10,11),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9653

namespace case_10_2_9654

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,21), (26,10), (26,20), (26,21), (27,12), (27,13), (27,20), (28,13), (28,14), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,21), (33,17), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "ck8f5c73a 0 0 4wwsei676 jhjq2gvi0 b4m2p6hvf 7pqhn4c99 82ixqbdn3 9kw4dqgwb 8w03k97wp 9ajmu6kwx bdi19rtqa 9jrop0ois 9pkctkcdo ftu5psqbh e9npccgbh 38eagwyvs 0 0 dahoternn 0 0 0 moubpiyfy l9pod3p9r mr5kp4987 ayaig0ah2 ayaifbynq 0 1y50hyqic 1y50exfl3 @b,3 @1,4 88hwu5cjy 63rqo6t1d adx3tlw8u 2rudqupla 3l6wlq947 4izkdslkd 3j8hjwdmf 2zq0nlkbk 4uxd3gdph 9po46eqew fnhsic9aq kovfgtrvh @i,6", rationalVector 45 1000000000000000000 "jo0c3mgxoi 2e8js1pyv4n c9qmqkrwtq dwqha38xyu hr9vds87ic jfm84vedui 28kkodmyp5y eljfj2k1vg 66u551h6whv 49d6u1zw9ct 58w5jdzf8j 5y4c48mhbr 7ld05roo6i 8b5xftvzcr cx66zthxvw 1d2pwsg881 kt48cbq6tu 6rqmvusfdxu 1i8u0a6dc9l 16whodad45u 1a2wzg5s1wc 1sni2awbz8p 5z6vycdp1z 2j8syzhk0xl 5xfoczvts04 pi37rmfbic jqryjofbjk jzg4gefomz umadkc0gb czdyqsjx5k 6jybumi07rd t7oscxrxh1 nludyy6uef ypi35tgwm ept4lijuak 7021p26git6 1o3e72kg4k7 18b7andxyd ise3g5a2iz 89ds1pq1e0h 1chs1mhhs8 kk8kwepfsx 34l67uaqbb7 2d8zim4x350 fg1xb8svhm", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9654
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,11),(0,10,11),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9654

namespace case_10_2_9655

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,21), (26,10), (26,20), (26,21), (27,12), (27,13), (27,20), (28,13), (28,14), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,21), (32,16), (32,20), (32,21), (33,17), (33,18), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "edvsyx7ey 0 0 4rgm0oldy k0e97ljul aqvesfit0 7by1poadn 78np6nco6 ajeyft93j cm7zhagva 92nvfi4im abx31dzah kdw0dxtut 0 0 hslt7vpjj 3mtnerlov 0 0 hc8i9ykfe 0 0 0 skc8qmegr lohpxn94d q8g4kf7tu 8dfxtocsq 8dfxtuy51 0 7xadxaagx 7xadycast @b,3 @1,4 6mtv4h2xn 6gabrxpxc 8db5sz10s @6,3 bf7j281y1 kg4rfywe9 pvfk4txyl @g,7 0 0", rationalVector 45 1000000000000000000 "kdrp9x8fvy 2lctdj5d4sa afadvlycjl loaf2jxe5j nmk0g61r0l qin9wq85gi 26lbnpm6fd2 g1stfa9qz3 7pyur9bwwip 43eqmzphp8n 3qdlxp68ey 7re814mmge 8gjzg08qvt 9htr2f4kez 6y2itlilfd 1f2hd5ou97 okgg2rxmex 6g8k47jmpx4 1vbpcchyk34 1a31u6ivnes 1fq323sf0gt vtdeyfxpz1 6hwmnkoz91 34iztrq8zfi 65u5u8ktm19 e8h7m5fz87 fz70mjrji7 3jwd60fx6m q4aox5rec ckcvwrx6sb 7853rsl4jxr 24e2ogxksyt 7dx9p9vxs3 1ib1f4c866 q4j30ra5bc 9cw5f45zut0 81vcyl2wm2 1n73e9kj01 sh85n1l3x8 91cfn3ik0q 1ufwa2xh2e vyoyjmj3zu 3ixi3xy6wj2 2mqcsq8wnyo jcghhhv07k", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 y 9 @8,5 8 @7,5 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3"))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9655
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,11),(0,10,11),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9655

namespace case_10_2_9656

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,19), (25,10), (25,18), (25,21), (26,10), (26,20), (26,21), (27,12), (27,13), (27,20), (28,13), (28,14), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,21), (31,15), (31,20), (31,21), (32,16), (32,17), (32,21), (33,17), (33,18), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "ialv8d2e5 0 0 4yrny4ezo iftl3j44n 0 0 cgy6lwdjc azzsn38fa g8ansp2zb g8ansyfaj azzsma79y cgy6kpw9j 0 0 iftl0me9a 4yrny4gzd 0 0 ialvke41q 0 0 0 oea03pm1w imyba9745 g2qgt3evj @6,3 oe9zz947e imyb7frdu g2qgpsm2y @6,3 @1,4 4rgl 0 7jjd0suzx 9vr7187wq d7qzfvniy 9vr70iofk 7jjd09k15 d7qzea7ha 5hzbp8p8k 3c132lt2d 3c131gl6a @h,6", rationalVector 45 1000000000000000000 "osoznj5hu9 2k2ufrwl8oe cvb3pjhrpj 16w9aut1v4q 16w9au3pe7f cvb3nwav25 2k2ufas5g8f osozmu8sn3 9bjjowwv8i1 48jgalzfisa 3ymy2t06hf a4x6t9mb57 7xe0bplafs 1ggvpyct9y 78cnorbajt 1y42oxtcwt osp03u44rb epnmdgucqd 11n2dxfbqzd tfqiy2m0fb 5etzonu8xx qurj9mfswl 78cnpwgqo9 2k2uhgg5qf1 8bleztrlmf2 xsq07k6ujp 3ei0h79z03 5etzo95rfr 1ggvq2p1qx cvb3y04kn5 ar0e0qc8lsy xsq04pci80 tfqismhxrc 7xe0bhvwx2 16w9bn0ffsi 8blez5alog3 11n2dqyivic a4x6t4lsnk 16w9bmb2yur epnmakxxz8 3ymy2nkih6 cvb3wcxnyo 48jgahfeniu 2k2ugzbpxns osp0357fjo", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 q @z,3 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "y r s t u m n o p @9,4 l @9,3 @8,3 k @8,3 y r j @7,3 y i @6,3 h @5,3 q r s q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 @7,6 @6,5 y 9 a b 8 9 a 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9656
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,9),(0,8,11),(0,10,11),(2,3,10),(3,4,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9656

namespace case_10_2_9662

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,18), (24,20), (25,10), (25,18), (25,21), (26,10), (26,19), (26,21), (27,12), (27,13), (27,20), (28,13), (28,14), (28,20), (29,14), (29,15), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "d4y3n4x1i 0 0 56h67647i gh5xc4dga bulw5f7kl 89xnj65ga 8uh9osa43 ald4qg8uh 9kop9ecmo 9kopapeik ald4s0rs5 8uh9rlwzv 89xnlvtqq bulwalxwf gh5xjdtbf 56h6alrq8 0 0 d4y31efjm 0 0 0 fd302hha0 hepibondh eo87271au fd30bdegp hepij1e76 eo876twlh @9,3 @1,6 a44oorq5s 7rhal7rmj dtm8k0ofz 3kuhx974t 4gdnee8ix 64bwblbtl 4gdndiusk 3kuhxhmah 64bwb4ik7 7rham78pq a44oq7r93 dtm8lh888 @i,6", rationalVector 45 1000000000000000000 "kapn9xv7io 247m93jt3pc hoe0g9rue2 k9978fpx9y k997a4ahx1 hoe0j9k4a4 247ma0grz32 kapnnyr35y 6ehfz40b68c 4e2vl0mey6j 5rfkqr5d99 6lpaoqhxug 6lpapa8pbr 5rfkrqa5j0 cz89bvc7ev 2vx4b5vc12 kapmccwt0z 70g64f3u7cb 1m6zex40nc2 z5c2ittmyg tuyjwgsmg1 1oxpv8kmm3j cz89f3tnyb 247m5lgit2f 6gbojk5c4op slpthqyxmc hs36nnknq2 tuyjzwyvp2 5rfktvs05d hodzn0vhb0 6rw4pfrt1x5 slptiyg9k4 z5c2pmlxfd 6lpasbk98p k996ax6aj1 6gbol9a2moc 1m6zfewfqvt 6lpasvb0qc k996clqv3c 70g67h3rqdl 5rfkuuwsfn hodzq0nr23 4e2vnwa5064 247m6idhmxp kapmqdso11", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9662
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,8,10),(0,8,11),(0,9,11),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,10),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9662

namespace case_10_2_9755

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,20), (30,17), (30,18), (30,20), (31,18), (31,19), (31,21), (32,18), (32,20), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "d3ydy 0 0 0 k9gwqokmn bb62zexwi 7467t49uw 72afx1bs9 b0k5z15te avigbkp1e 6xj9hns52 6xj9fmyvx avig9udu2 b0k6014lw 72afye7yq 7467r0fou bb62yb6mq a08amkllw a2rdy9w9s keldgp9ht @j,3 keldikfno k9gwque0o hcwoh56nk 8tn2a 1d557fxx6 1d55bte41 @9,3 am2h91tzj a9ksdnpr4 geh2zt87c @6,3 9y4mfbkc3 9y4mdqkqp fgqo6b4f8 @6,3 a9ksdermc am2h6uk61 geh2y6mqt @6,3 @1,3 77g9zyt10 77ga1eymm 0", rationalVector 45 1000000000000000000 "0 3nlnw12 dtvexp l1zg7c d7f9dz l1zg5v dtvew1 jmas16 dq4mids 0 @1,7 69q25ktkdlx 27c6vnal6ak uejm8x9gc1 1ch2jkcy0qg vu86rxpuj1 1962r2dmf0p 68mrmg2w81j 5uwnm1omnuy cgxzxe79wa jvrmnkiye6 d2550nexhq iiyk8lzbpj tn8f4yg1wr 5rzqd8fzued 1o66qcu9a6s jvrmmk3tks s7et56yfbm 194t20b4cx0 5rzqbzach9m cgxzvw3lrm hovxy1oeds sb42jwjgeg 5uwnmsl77wr 1n2j51q2kvd 194t1x5zpe7 5weshtx77vf tn8f1du1bx 7jxclldsnxd", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9755
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,10),(8,9,11),(8,10,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9755

namespace case_10_2_9757

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,20), (30,17), (30,18), (30,21), (31,17), (31,20), (31,21), (32,18), (32,19), (32,20), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 kbdfec9wb azmzbzhsf 7oiid9sg3 8bafddizo a0s0asnol 91ws2dai3 8zoyr7jm8 9t0xsw2vx 85akmnjts 7hc5yeyki aldjo7tta b7abswetl 770lcfp4e 78q7c7qng bgvd8rknt kc7hpmrfp @j,3 kc7hpcy0m kbdfdzv87 gy59aub7z @q,4 0 0 9vvb7frag 7obaztmxz dvj62734c 3nllr326a 4kkaeg0je 6g18oyeez 4l7eu3f5f 3mlyuv16o 6eug3d8x6 79vr6cblr 97wzjc10s cvnu6asaw @i,6 agde71fm4 aro1jvr7o gosenx8xf @6,3", rationalVector 45 1000000000000000000 "0 @1,g 6mtk34p4v6g 1rnvgyk0piu 14v252go2y4 x8paz6p1c2 19gtgfse27w ved7tl7k76 6d04fcm4l0e 60wbvcmj72r rgz6dct92z g9efnx3y6a lu0n6wqq00 f1wrie1dw7 zz60k13ojv 6b6aliuv1eq r4frc59m1t qjb81zgoz1 hoaof6u35w 168r1iytklo 5wel3fkgxnh 1apl15o6wy5 h8f8x11m52 156tbk3o1zn 641ansppwdz ec9eo1yxlo y9v6tozwqj 5y2knjrjn28 268319xmnnt 6dft0b41t5k", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9757
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9757

namespace case_10_2_9758

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,20), (30,17), (30,18), (30,21), (31,17), (31,20), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 l9u5dpobh aw7dg5eti 7ogkh1caf 8cntb7umd a11tdbw4i 9cqsh5hpy 9ny22nb0o b5t9tjzf0 99eub9vvv 8snxtfcor d71cyyu1l 0 0 cfzb6b3gw c8nfol85r ms4fq8jf8 @j,3 ms4fp2w20 l9u5cwvu1 j71119evv 0 adap87ek9 adap3o8p7 @9,3 92gc1i2gc 74l12e7j4 cen1nro4n 3ovts8n54 4saijtftc 6j7i77k8r 4pkhavlta 3ucekkvps 6q3n0udt4 99b89gb6k cubki67hf hyel3gj7d @18,4 @1,5 27bnm7mts 27bnjho7z 0", rationalVector 45 1000000000000000000 "0 @1,g 6o25zays4uo 1qtzeupwxdy 1ba0r80m9qx 16kfda8z4w3 u9t84aqftn rrrywi05pf 6wx2nsij4mt 62dga5ti0it tca3qibv0o j3grnxqzkd ddutc3fsgq c8njegjcan 11qrp0m41pt 6pakq6l6o9n vgjigv5rfo hel8vqtyyd ezgkq21yjs 1a7fx918lgz 6qvst4ohcm5 19v7v202po2 gzoq1lv5p2 1ge5k1o9jus 6yrbecf4ann flwbwt5lws 1c4mnsiojj6 b3wgx09vzx y93xz9tl2j 8gnnu31h0s5", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9758
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9758

namespace case_10_2_9761

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,21), (30,16), (30,20), (30,21), (31,17), (31,18), (31,20), (32,17), (32,20), (32,21), (33,18), (33,19), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "vd02 0 0 0 k9m51x6cc bffc5h6l7 77z6t4rz8 76f1qwaux b6ooly4wo b19jyrwoz 71bpnjngv 70w5bk5wj ayubj77zt absuhnm3z 7u2h8f9vt 97vnczdbp 97skmjv9k 7zsvqiddy arc700fc4 ka4cwq2tv @j,3 ka4cx4nlv k9m52bapy gvs8ijhx6 @6,3 @1,3 apk9csx7l af9grts6i glqgz06na @6,3 a2z0r1s0j a047x5mbo fls66r0v6 @f,6 8ruhy1gmk 5yld2n7lv boskpva3d @6,3 67vadd6g9 9ga7uvnab cjc917469", rationalVector 45 1000000000000000000 "0 8ss56w x5erh 1eglyh vknm6 19vo7c 13fa1y 14c1fb wwohu1 0 @1,7 6cmucy3b902 284r0xb22hg ulz0l6f2uh 18h9v6qblml 127yzvq9thf 133qdqbsous 6b4dy4k6i9c 5ylynkf09t3 ct8ialohyu im7z2k4mxm fzx4lu032e gd7p3ziwii ur6w2pa8wl 5vgwemumglz 1misrlhxj2m ocnzhymgwp owwgqrsjvv 1atd8ms23lo 5t1jn682vex f8j4z7g4fj fl6y5qfpc0 tajcnzxyj1 6a6yiiblous 13llhll0yho 183mr8qdkgb 5zxx79v2zl0 1ido44cuazh 6u3taiiq026", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9761
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9761

namespace case_10_2_9762

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,21), (30,16), (30,20), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,20), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "rh7zm 0 0 0 kcawqyaq3 bnjrryywk 7j6esqqez 7ll9a9sbr c16oicxx7 clwqci9an 858r8tzj3 8anmci8ld dgivxitkv 0 0 dq97mbx0u 8hb4s1cl2 8czdm0y6z d1sj8b0zk l1caae5ku @j,3 l1cakc7bb kcawp3l50 fzjdrs8v0 @6,3 @1,3 acqq87sa4 asshkffhp g9443irqw @6,3 c3sgr8ev2 d3th9w4lz k4j6eyq5g @f,6 @1,3 domq9z37u cvuailnyr lgo08gubd @6,3", rationalVector 45 1000000000000000000 "0 7njkw8z rtm7un 1b8hqpq wwkqtk r7fs5w sevuqv ylp59w t8ugfc4 0 @1,7 6kfsfp9i3kf 2ctbu6pc3z6 10jg11xmo3j u7n6zzvaro vjw26x76iq 12fbix5bjk5 6oiccx7kofh 6g2jfwlddw1 fwzbraizbt d5r7j2s1ay dqrr3vlzfs gqjnwnjolg y6a3fq08bi 6slbhdl7psf 1mnuerfyh2a nbzuskyz63 seyyp9aso2 1m0pe0wj7wi 6pcq6xadr0d g95ba6fic4 jslxyl6ejt 14f0acjpxwp dftcj13l5j gd7cgwxpkh xf1dqhmvhp 6u47ns2gy65 20fxoyrp5lt 7cyqr0cxy4m", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9762
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9762

namespace case_10_2_9763

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,21), (30,16), (30,20), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 kqpetjz37 b83oemrnq 7d30t34ih 7hcutwy9l bx1w1sw5k dnarma7mj 95p6h36sg 9tklb7m7s hkbjx5ril @d,4 gg5gnkpb1 exv5hd5s3 nmjk25xob @6,3 nmjjwg535 kqpet32v8 i0cx0hali bq8lw ggpecm4h3 ggpef7272 @9,3 8zxokwhr4 9t5q1q2dm drhuw595l @6,3 dsf5rnd0f idbcy4vl8 qiyopx4nl @s,4 @1,8 1zfoqux8d 1zfoq17eq 0", rationalVector 45 1000000000000000000 "0 @1,g 6f7nhf2p70f 2bme4ug94e1 18eis77meyi 16cigt1bcjp 0 1301nj0c7oy 780qls188mg 6fpygjc14qs hdq721l00y gkr9so7gm6 0 f9lnpfxria zhxdpyyzkc 7hq8j6l0pis 24a6ndi5j6b 0 u0qdtwd4zg 1xswo206vhv 8bq6hptwyim 0 pac1ircyvf 1msp624etyv 0 o46r4esovi 1k2p6p53axm 0 0 arta2oqqzhb", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9763
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9763

namespace case_10_2_9769

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,21), (29,15), (29,20), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,20), (32,17), (32,20), (32,21), (33,18), (33,19), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "9qqsm 0 0 0 k8r5xsxdl beg7ihssd 8r845b89s ajmn5avej akd70fj7v 99mao5esz cqwgbtzpf 0 0 cqwg9hrpg 99marxcu3 akd7765bi ajmn9s9vu 8r847ylgv beg7n36oj k8r5w7t2o @j,3 k8r5zk2e8 k8r5y2qk2 fdfxf2uhz @6,3 @1,3 9wq4wytpm 6u3d4ayes dex6nj2pt 7lawoaxxm c00v2i3p4 g0z5ft46u @c,6 0 9h8uj 0 c00uwu2br 7lawokk2e g0z5b3b7h @8,3 6u3d85ibc 9wq502uhr dex6rpowj", rationalVector 45 1000000000000000000 "0 2qr73ux dk676a eechrj 8lqbmw 8lqbhq eechuv dk6793 a9e3bmg 0 @1,7 7f96ytp052j 1r3cxi448pe s8p74uxevi qfovr17f60 188oxewt3zw 15nz50n69nv 6ax73o7ofv8 6y2zg69eu4f 11qfh4mycip geqxn76ix1 rgn1qebg0e pv35y5eyy9 15nz4p9uxvv 75v1iu2e7kq hf9herxsp2 t5qzwqw91n rgn1pprvyz 188ox1qnk8l aet99l562l hf9htcc0zs geqy0idtuu qfow59i0co 75v1ka2af25 11qfgs6cgk0 s8p6mxk7d0 6y2zkc4q5cg 1r3cy3na9j1 7f971aor5di", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9769
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9769

namespace case_10_2_9770

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,21), (29,15), (29,20), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,20), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "2n693 0 0 0 jnofmj42e bfff3w0zf 9718ezxx7 bpdlysiz4 brtf3t5sl b40rea39t gprxqg6bx @a,3 0 hv53enw1z a69dsg8gk 9knykvlvr ed6ol6wfh kg7t4mlxy @8,3 kg7t46mil jnofmzygl daxhb1a5d @f,4 0 0 8v2pyxz34 6lq5fyr0x c28w8ahlh 9ef6qbhco gy716n2vf m29za0kow @c,6 0 7v9w2 @5,4 irrjb6o63 eo7p4fc1c rnkz7ole4 @6,3", rationalVector 45 1000000000000000000 "0 qjv0nv 3jpmxm 4c5k2s 33cona 0 3i059g 3rqu8t 2u2lgfy 0 @1,7 7nwhypkeodp 1trotkob4kf 100k2yexbxr 0 12h2jjuq8ss 15g5gragdaf 6ipin2k3lob 7t296z5nb6j 1g0tun6qmc9 0 rs02dmsit9 txb9lnbknx 1clxjz39juf 8zr89zqto0t 0 xyphomn8cj 10l8iyv7zxa 1nfnh88377l 0 o7whuiwsw0 q3b662pjov 16drmus697t @p,3 8l8ll0convj 2l875dcohqj 8abvog4cmtf", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9770
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9770

namespace case_10_2_9771

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,21), (29,15), (29,20), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 hp4akvjrd 9vtsnnz8v 8910lkj82 ara48ehss bfuvnyhb1 cxixstlmk i7lfoevoz 71zsu0unu 7vd8cvqaj 0 e4gk 29yky6nlv 21w4jjxm0 jengt8x9y henay405c ktc3j4poh @j,3 ktc3ivxrv hp4ak309m cr3sb8awf @q,4 0 0 5ok0yrrb9 4z4wy1m4s 7npn8018x 8y8wr9sts igfcna3yi n84n970zh 49a0n4fbg 45enkka1n 672pb22vr @d,4 dac 0 0 28qu 0 179410ydg 17e13h979 1s4yrusd1 nymq25jwy kokf56vsg 4rc9o8nvy", rationalVector 45 1000000000000000000 "0 @1,g 6vbtun1rvtu 1nnoli10y3h 12gd4mxrj0x 3ed59gmfif z403258j4 11zzri6tf7u 6d1xus9152t 7goerktpd41 1fpe0zui20b 3azqawct16 r05cgqtyz qwmyo21bxl 1cl66k145zi a7cfzgif95v fxy9c9mfjw 1zeqtwef70 1azeaeqg7qf 282xzg1jdfq 5fc87bbi1ku 35ko30zodm 1b12ddipxsj 1zwcvbq5mkh 1axq55p7z7 a0q6w68w6z aut8xmgfpt 1ka4h6f3xjx 63mz4wjqkb ciqy8zeotec", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.split 1 (.leaf 0 (trigIndices 45 "10 0 1 2 3 4 5 6 7 10 9 a b c d e f @g,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @g,a @7,6 @6,3 @5,4 @4,3 @j,3")) (.split 2 (.leaf 0 (trigIndices 45 "10 9 1 2 3 4 5 6 7 0 9 a b c d e f 10 @8,6 0 @n,5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @8,a @n,6 @6,3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "h i j k l m n o p y r s t u v w x @8,7 q @7,5 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "0 9 1 2 3 4 5 6 7 10 0 @9,6 10 9 a b c d e @e,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 @9,9 4 5 3 5 4 @e,8 @6,3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 y r s t u v w q @7,5 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3"))) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 q @z,3 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "y r s t u m n o p @9,4 l @9,3 @8,3 k @8,3 y r j @7,3 y i @6,3 h @5,3 q r s q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 @7,6 @6,5 y 9 a b 8 9 a 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9771
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9771

namespace case_10_2_9780

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,21), (28,14), (28,20), (28,21), (29,15), (29,16), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,20), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 ig0j4npj1 enjbt32gq ag3aci48z c0681j9wm ohyvk258n 0 0 11wa8z 0 ti6vp 0 ohytue923 c067jxm5s ag3a5kuoe enjc03co9 ig0iwl8g1 @j,3 ig0iyo5em ig0j2kpyj 8t0rfqekj @q,4 0 0 ejb24i8l8 pxtj5brae xv13qzrpf @9,6 @1,9 pxti5c8mx ejb2ce7z8 xv13hdxxs @6,3", rationalVector 45 1000000000000000000 "0 @1,g 8mhg8707xq9 32p3tmfgj6x 0 0 1minaiavnhn 1epcf4zadrj 6hrhqolq1k5 b0fnfby90pd 0 0 1d5dgciaqmy 16l3w1zyt4t 1epcgbg1erj 0 0 1kq1uytct5d 1d5di6tb7hw 1mine298t0f @p,7 b0fmri21jsq 32p3qds9m0a 8mhg6okv0ux", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 y 9 @8,5 8 @7,5 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3"))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9780
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9780

namespace case_10_2_9781

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,21), (28,14), (28,20), (28,21), (29,15), (29,16), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 f6kfbklzh 7nxo0ijoa 725b2u9dh gwq5rrs2l bc9uwgva2 8m2xc3y2b asozilmki 8ys0he5hj 63z87zot1 63jzesnkp 8w713yohb aa81rl8gt 8hngnbj0w bocitav5u iwv8xvh5t g165jqta8 @j,3 g165hxo5c f6kfda7th 3kcwkot8h @q,4 0 0 41v6v849x 4soz160ko 6o897qhqm g9kxymf4r a54qlq5vh ly3osm2hp 1ivd9du5s qrranl8l 1162n7hio 0 piacs 0 5dcydr6up 5acqhq2io 6o72szbg0 @i,3 90oq3b212 c7rjqi59o hann1o62k avpmxrmih 62frw1u6t 6o21le7ow", rationalVector 45 1000000000000000000 "0 @1,g 5qmabi4mt1e n16e0y6mz4 6px1q3nxtn 29jap9oguj 5baqxaqloi ewz1y049cd 5wb1gpemo0w 8z7e4g4er35 1mrqbwpbpx9 cqy2ietsg5 q55wpghvu7 16fmpvnik9p 1q99eos4ede 6nesch8xviy ddtsxwmvs3 r2dhk9ctyp 14cmszjwjy3 1f6f073vozw 57zvwypn22g 15pgkfox7jg teurtcqf58 x9b5g6oprq 56hwlw2fbwe df29c9wwks eun4cn0kca 6i2y7e9rr1d 1lql2aondog 9q6mvsobf64", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.split 1 (.leaf 0 (trigIndices 45 "10 0 1 2 3 4 5 6 7 10 9 a b c d e f @g,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @g,a @7,6 @6,3 @5,4 @4,3 @j,3")) (.split 2 (.leaf 0 (trigIndices 45 "10 9 1 2 3 4 5 6 7 0 9 a b c d e f 10 @8,6 0 @n,5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @8,a @n,6 @6,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "10 9 a 2 3 4 5 6 7 0 1 a b c d e f 0 9 @8,5 @o,3 @7,3 0 1 @t,3 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,3 4 5 3 5 4 @8,a @7,4 0 0 @t,3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "h i j k l m n o p y r s t u v w x @8,7 @7,6 q @6,4 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3"))))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "0 9 1 2 3 4 5 6 7 10 0 @9,6 10 9 a b c d e @e,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 @9,9 4 5 3 5 4 @e,8 @6,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "0 9 a 2 3 4 5 6 7 10 9 1 @9,5 @h,3 b c d e 10 @7,5 0 @k,4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,4 @9,7 4 5 3 5 4 @7,6 @k,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 y r s t u v w @7,6 q @6,4 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")))) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 q @z,3 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "y r s t u m n o p @9,4 l @9,3 @8,3 k @8,3 y r j @7,3 y i @6,3 h @5,3 q r s q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "y r s t u v n o p @9,5 m n o @8,4 l m n @7,3 k l m y r j k l y i j k h i j q r q") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 @9,3 2 @9,4 @8,7 1 5 3 2 0 0 4 5 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "y r s t u v w o p @9,6 n o @8,5 m n @7,4 l m @6,3 k l y r j k y i j h i q") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 5 3 0 0 4 5 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "y r s t u v w x p @9,7 o @8,6 n @7,5 m @6,4 l @5,3 k y r j y i h") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,8 @8,4 1 @7,5 2 @6,5 @5,3 5 0 0 @q,4")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 y z y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3"))))))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9781
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9781

namespace case_10_2_9783

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,21), (27,13), (27,20), (27,21), (28,14), (28,15), (28,21), (29,15), (29,16), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 eaz7i91cu h37pxzgmv 9mp60cy4o 91yk9frlx bhke5u8tr 96ya8xm48 7mzt7oty7 7y2vue4xt 7y2vy6zys 7mzt8awvu 96ya65ck5 bhke7zi9u 91ykebqx1 9mp5zt27i h37pywn6z eaz7diyoe 6psb54b1w 0 6psb688cq 7l6w97alh 7l6wake2x @p,4 @1,3 i7w1gqfjz b2jewnxzr omx82h4iy @6,3 1yoz29beu 26zzsf5ny 35yotaj5z 50umbzfj6 3x0nz70fk 6e5yvqklt 3x0nsklop 50um4thnb 6e5yk03hv 26zzzm0xr 1yoz5sype 35yp1pr8o b2jewiv4z i7w1fzaix omx7zrh0k @i,3", rationalVector 45 1000000000000000000 "0 @1,g 8a8bsj2ofpq 1tixqw1avi5 jr8flljh9n j4tqijphj1 u6fdrr6zdk wewbx4lhgc 6d40bqwvkou 6u9zrcdpl71 ocqymcagxk kl0bf9z71w w5odiwqj9x yiwxzqkaha wewbs1yf74 5ysadr8f1io uyc4vh2f6d upuiutxc5b w5odo90dh0 u6fds0c11m 5dklfud2wbu uyc41b2kse kl0bbm6qxt j4tqbxggkl 5ysadd1to46 ocqz6qt4vz jr8fsvpz6k 6u9ztsqb7vb 1tixqttkcxj 8a8bsuqxdnb", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 y 9 @8,5 8 @7,5 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3"))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9783
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,11),(3,10,11),(4,5,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9783

namespace case_10_2_9786

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,21), (26,12), (26,20), (26,21), (27,13), (27,14), (27,20), (28,13), (28,20), (28,21), (29,14), (29,15), (29,20), (30,15), (30,16), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 0 0 16wnb kdc0e44ad b4wwb6ytx 7kbdpght0 7z6ekuypi adez0w6hy 9lf8wvvpo 8f7ukt0tl 8y8l4s2vz 8y8kfd8bm 8f7tz69ay 9lf9ievl3 adeyxfvqp 7z6ds610z 7kbe1qg8c b4wwtzm8j kdc0fzmjj @k,3 kdc0fi9n2 kdc0dgu7s h0j1nyoaa @6,3 @1,6 a5kadxdra 8eyzui89s en202d5c9 @6,3 2n35u9l20 33bofee6t 4ha1tbnmr 69u9rwa4m 5a79m9rfv 8zi6vg6v9 5a7b7f844 69ubfux4m 8zi9lnrrg 33bmuog39 2n34vfa4k 4h9zlle4u 8ez0ebfen a5kayaq7q en210pclz", rationalVector 45 1000000000000000000 "0 @1,8 193dg6i 1d3td4 1q0k26 1hahex 1hahb2 1q0k40 1d3tby bzikwp 6kh9bguwqpj 1wbj78wl28n 11th6jjlkak 1168ue264px 177io3810rc y7mhqbpve7 6ckib2wdu7x 60y5oybjqnr mht1zmslut hfik4szko2 jw0j3pf46f fqa5g8zf80 y7mj8ux4sz 689liccqltu z1qi43cpxv q0gf1602wg jw0i13a6ai 177inp0yafk 5z2ui4347bl z1qpfin8r3 hfikx4zpja 1168xu7hqib 689lf9juvbm mhsxlg6hgz 11th4cv46r9 60y5dpojhqs 1wbjbjdlqf5 6kh9jf27tcb", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9786
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,11),(2,10,11),(3,4,10),(3,10,11),(4,5,10),(5,6,10),(6,7,10),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9786

namespace case_10_2_9789

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,21), (26,12), (26,20), (26,21), (27,13), (27,14), (27,21), (28,14), (28,15), (28,20), (29,14), (29,20), (29,21), (30,15), (30,16), (30,20), (31,16), (31,17), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "2zd16 0 0 0 or8w1x6jr 0 0 dvvocj287 8f28argxb 86nzuei9o ck932hmce bp25wa4g3 7cztfu3rg 79ddiwbrd b4j9cg928 b6ps73s9q 7bcrur1zr 7fuu5y88o bw82cs53o n86im7ry9 @j,3 n86injihp or8w1my9h m3tchhk8s @6,3 @1,9 dtgptpp1p c9fw1z4bc l0ppinl16 @9,6 aakk8mva7 9mf7si0dz f4v9mwbl0 @6,3 9rg776dux algjmzmj2 fjwbi6wmv", rationalVector 45 1000000000000000000 "0 t0okzl 3f431c 41408r 5itadk 346gyf 4q8gbl 36jj0m 34nvlha 0 @1,7 se0692awkd xgm6g2yemx 19uez6jv4mg pv8nsxd2r8 1396a8s99wz qeuqytredh 6vkatqves2i 6u9f561l1aa 1o3rycexbhb d24d4258sy jtf14jdbxt dc0tjvsvso 11ijjoijn2z 6rwfwky4ivb fe4eevhpcg ncw27cja4f fpsjqutdzk 187uuzdw3pc 695vlu36uwo 1qynl2ipfkd lj6gt9fy25 1okyrxajj8l 60l9a3dmrvr c5e40emcl2 y6ln8ftybp 61rnog4i8fl 2b9td2vsgrm 6p43eqy4e8f", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9789
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,11),(2,10,11),(3,4,11),(4,5,10),(4,10,11),(5,6,10),(6,7,10),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9789

namespace case_10_2_9792

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,21), (26,12), (26,20), (26,21), (27,13), (27,14), (27,21), (28,14), (28,15), (28,21), (29,15), (29,16), (29,20), (30,15), (30,20), (30,21), (31,16), (31,17), (31,20), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 v1p23yq9j @5,4 he7kga6a5 ajxm1lul6 aejys6pyc ccich97ui 9z21m2b9u 9eea5yqah 9ycvsmsn4 8dpz3a89i 7vi2pi8al b8uetxevc pbxj2ynup @e,3 pbxj2t6gd v1p27o1n9 sj5oz1qdy @l,4 @1,b i1yq01ugm b3y3xcz1y obden2kw2 @6,3 3jkw39oe9 46h7jz9i2 5xey5oqio 49j7qcnj5 387g0py65 5h3tnpbhy 6e4c6gu8l 8dykqz5h7 arqxjyiyg", rationalVector 45 1000000000000000000 "0 @1,h 1cvcw6i72ar 1mdyniqcro9 1i0dipg6bsu 14s52g62a3v xylo1dp08r 85ksun76xp8 @c,6 8roe8sypbs4 1pmjcjsslu8 lqab0f3kfa h6tjixkaso 1ezuxf2f9hl 7k3gcwhijy8 wjyv1qfr3g ksh7tagwyj 1oybp9jffi1 6wg87d0omsd rnhfftj3v3 1l9qw52lwwv 63r369xq9xi 1s7084niy31 713odkaqmbu", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9792
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,11),(2,10,11),(3,4,11),(4,5,11),(5,6,10),(5,10,11),(6,7,10),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9792

namespace case_10_2_9794

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,21), (26,12), (26,20), (26,21), (27,13), (27,14), (27,21), (28,14), (28,15), (28,21), (29,15), (29,16), (29,21), (30,16), (30,17), (30,20), (31,16), (31,20), (31,21), (32,17), (32,18), (32,20), (33,18), (33,19), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "10ztqf 0 0 0 12uym50xl6 @4,3 @1,3 of25xyq6z bjgv7fxtm 9vnu61fe4 dorwa7r1h b2f72kfoz 7d4ptwcx7 7bwcyw2f7 auyp7111v p34stprp8 @c,3 p34tdmf46 12uylvzlie y8dicjpvj @l,6 @1,c pyl4fookl dkhtdntsv x99hwpsdm @7,4 1bbj8u 0 77k4cjcdi 6yvapw62t 987nb073b", rationalVector 45 1000000000000000000 "0 cl6boic 0 0 2i7qh4t 22g4g9t 1ucms3s tczff8 119qhk2g 0 @1,9 2mrg758334z 26784avrfbi 1xp1h31x8cd uu9k0o8ilr 95xc5rvhnm0 @f,a 0 anrjfju6pqu 2jfl33aj7c2 icrj8j7bwa 22mzas5n6ly 7pr7mhcjuvw f5a5edf9wp 1pldf433627 6ajq8ag06qe 29ms2cfc3db 6jblbzlewpf", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 q @z,3 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "y r s t u m n o p @9,4 l @9,3 @8,3 k @8,3 y r j @7,3 y i @6,3 h @5,3 q r s q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "y r s t u v n o p @9,5 m n o @8,4 l m n @7,3 k l m y r j k l y i j k h i j q r q") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 @9,3 2 @9,4 @8,7 1 5 3 2 0 0 4 5 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "y r s t u v w o p @9,6 n o @8,5 m n @7,4 l m @6,3 k l y r j k y i j h i q") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 5 3 0 0 4 5 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 y 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9794
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,11),(2,10,11),(3,4,11),(4,5,11),(5,6,11),(6,7,10),(6,10,11),(7,8,10),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9794

namespace case_10_2_9796

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,21), (26,12), (26,20), (26,21), (27,13), (27,14), (27,21), (28,14), (28,15), (28,21), (29,15), (29,16), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,20), (32,17), (32,20), (32,21), (33,18), (33,19), (33,20)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "1fpmn 0 0 aqk8 rzz9cxsnd e7257w85a 8rakpiign 7ba9pmi23 9b7uv5ahr 4secewkiq 3qono8c1f 8kh44w0b8 9pn00yh5z fevempjn5 fuvgiyj8j 9qinbc64t 8s1o7mc9z 33nq7vlzn 41m5bsbai i1usvlm0f 0 0 0 i1usw10j1 ppco1c01l gfd1uplda @6,3 5c68zy1mv 4erl96n96 8h5dadpsv @6,3 8t5l7a5n9 5ma44taf8 acqkntw30 @6,3 29ga343n8 2wgq80txu 393b7zynh 4hmlupz3b 5kirzj4ul 7yt3qcawx 4xmsiz594 49bokcalr 76m0j3fji eepzzd6mg 8glsaw3u9 8ypzjt2m4 2jrx63ik4 1xavlomph 2ryorj7d5", rationalVector 45 1000000000000000000 "6 icrx66 sxl8g e0qud emuvk 2lqrpy 3ewc59 19e2y4 1gkhini bvfetc d523i 5dxbc 50wf0 n75dk r5q4b 8xhsd 2e9zin 8193xxdwygx 1cwjzy2g7el pejam0u124 2jvgxodkw3x 2msouirjfnw qc6elgnb79 6lgi9z226qw 5rhypj9mq2n bw8p1tu99y u6dpjyzhtj mwg47g3cxv 2to6pg3gcr aqcnsrrwal 350d2rbr59g rvy3pa1jsr epgcygrxu8 1o6xn2yr0d 59cqekhqa5 6fzv3j4v630 oiukorbe0k 253u8k2bwm 5j7tzsnkgr a885jb3sy05 lwlxnwguwb 106i6cz1bhi 6k11utlme5d 1ixugceuctk 2xslzer9l8d", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.split 1 (.leaf 0 (trigIndices 45 "10 0 1 2 3 4 5 6 7 10 9 a b c d e f @g,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @g,a @7,6 @6,3 @5,4 @4,3 @j,3")) (.split 2 (.leaf 0 (trigIndices 45 "10 9 1 2 3 4 5 6 7 0 9 a b c d e f 10 @8,6 0 @n,5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @8,a @n,6 @6,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "10 9 a 2 3 4 5 6 7 0 1 a b c d e f 0 9 @8,5 @o,3 @7,3 0 1 @t,3 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,3 4 5 3 5 4 @8,a @7,4 0 0 @t,3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "10 9 a b 3 4 5 6 7 0 1 2 b c d e f 0 1 a @8,4 0 @o,3 c d @u,4 c @q,3 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 1 5 3 5 4 @8,3 4 @8,6 @7,4 @6,5 @q,3 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "10 9 a b c 4 5 6 7 0 1 2 3 c d e f @8,3 b @8,3 0 1 @o,3 d 0 @u,4 @z,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,4 5 @8,5 @o,3 5 @6,5 @5,4 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "h i j k l m n o p y r s t u v w x @8,7 @7,6 @6,5 @5,4 q r s q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3"))))))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "0 9 1 2 3 4 5 6 7 10 0 @9,6 10 9 a b c d e @e,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 @9,9 4 5 3 5 4 @e,8 @6,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "0 9 a 2 3 4 5 6 7 10 9 1 @9,5 @h,3 b c d e 10 @7,5 0 @k,4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,4 @9,7 4 5 3 5 4 @7,6 @k,5 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "0 9 a b 3 4 5 6 7 10 9 a 2 @9,4 0 1 a b c d e @o,4 c d @l,3 b c 0 1 2 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 4 1 @9,6 4 5 3 5 4 @7,6 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 9 a b c 4 5 6 7 10 @9,3 3 @9,3 0 1 2 b c d e 0 1 @o,3 d @u,5 @q,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 2 @9,5 1 5 3 5 4 @o,5 5 @6,5 @5,4 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 y r s t u v w @7,6 @6,5 @5,4 q r s q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")))))) (.split 2 (.split 3 (.leaf 0 (trigIndices 45 "0 1 a 2 3 4 5 6 7 0 9 1 @9,5 10 0 @8,5 10 9 a b c d @c,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,4 @9,8 @8,6 4 5 3 5 @c,5 @5,4 @4,3 @p,3")) (.split 4 (.leaf 0 (trigIndices 45 "0 1 a b 3 4 5 6 7 0 9 a 2 @9,4 10 9 1 @8,4 @f,3 b c d 10 @6,4 0 @h,3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 4 1 @9,7 @8,6 4 5 3 5 @6,5 @h,4 @4,3 @p,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 1 a b c 4 5 6 7 0 9 a b 3 @9,3 10 9 a 2 @8,3 @o,5 d @l,4 c @i,3 b 0 1 2 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 2 @9,5 4 1 @8,5 @o,3 5 @6,5 @5,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 a b c d 5 6 7 0 9 @9,3 4 5 6 10 @8,3 3 4 5 0 1 2 @o,3 @u,5 @q,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 1 0 @1,3 @9,3 2 @9,4 4 5 2 @8,4 1 @o,3 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 a b c d e 6 7 0 9 @9,4 5 6 10 @8,4 4 5 0 1 2 3 c d @6,3 b c @z,4 @u,3 10 9 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 1 2 3 5 @6,3 5 3 @i,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 a b c d e f 7 0 9 @9,5 6 10 @8,5 5 0 1 2 3 4 d @6,4 c @5,3 b @13,3 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 @8,4 1 0 0 1 2 2 5 @6,4 3 @5,3 @9,3 @q,4")) (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 y r s t u v @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")))))))) (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "0 1 2 b 3 4 5 6 7 0 1 a 2 @9,4 0 9 1 @8,4 10 @p,3 3 4 10 9 a b c @a,4 @4,3 0 1 0") (curvatureValues 45 "0 0 1 5 2 2 1 0 @1,3 4 1 @9,7 @8,7 @7,3 @l,3 5 3 @a,4 @4,3 @i,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 1 2 b c 4 5 6 7 0 1 a b 3 @9,3 0 9 a 2 @8,3 10 9 1 @7,3 @d,3 b c 10 @5,3 @13,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 5 2 @9,5 4 1 @8,6 @7,3 @l,4 3 @5,4 @e,3 @i,3")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 2 b c d 5 6 7 0 1 a b c 4 5 6 0 9 a b 3 4 5 10 9 a 2 3 4 @l,5 @i,4 @f,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 5 1 0 @1,3 4 5 3 2 @9,4 4 5 2 @8,4 4 1 2 2 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 b c d e 6 7 0 1 a @9,3 5 6 0 9 @8,3 4 5 10 @7,3 3 4 @u,5 @q,4 @m,3 10 9 0") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,3 1 @8,6 2 @8,3 4 5 2 2 @u,5 @b,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 b c d e f 7 0 1 a @9,4 6 0 9 @8,4 5 10 @7,4 4 @u,3 3 c @z,4 @u,3 0 9 10") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,7 @8,4 1 @7,5 2 @u,3 2 3 @z,4 @f,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 b c d e f 11 0 1 a @9,5 0 9 @8,5 10 @7,5 @u,3 3 4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 2 @5,4 @4,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "12 13 14 15 16 17 18 19 1a y 1b 1c 1d 1e 1f 1g 1h y 1i @8,5 h @7,5 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 6 7 8 2 1 0 @1,3 4 5 3 9 6 @8,a @7,4 0 0 1 2 8 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1m z 14 15 16 17 18 19 1a 12 13 1n @9,5 y 1i 1c 1d 1e 1f 1g h @7,5 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 6 7 8 2 1 0 @1,3 a @9,7 4 5 3 9 6 @7,6 0 0 1 2 8 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 14 15 16 17 18 19 1a 1m z 1n @9,5 12 1p @8,5 h 1i 1c 1d 1e 1f y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 6 7 8 2 1 0 @1,3 a @9,7 @8,7 4 5 3 9 0 0 1 2 8 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 15 16 17 18 19 1a 1m 1o 1n @9,5 1m 1q @8,5 1r 1p @7,4 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 1 7 8 2 1 0 @1,3 a @9,7 @8,7 @7,4 @u,3 2 8 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s k l m n o 1a 1m 1o 1t @9,4 1u 1m 1v j @8,4 1w 1x @7,4 y r s t u @5,4 @4,3 y r y") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")))))))))))) (.split 4 (.split 5 (.leaf 0 (trigIndices 45 "0 1 2 3 c 4 5 6 7 @9,3 b 3 @9,3 0 1 a 2 @8,3 0 9 @p,3 4 10 @v,4 10 9 a b @8,3 0 1 0") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 2 @9,5 4 1 @8,6 @7,3 @6,5 @i,3 5 @8,3 @c,3")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 2 3 c d 5 6 7 @9,3 b c 4 5 6 0 1 a b 3 4 5 0 9 a 2 3 4 10 9 @v,3 @b,3 b 10 9 a 0 1 0") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 1 5 3 2 @9,4 4 5 2 @8,4 4 1 2 2 @m,4 @5,3 4 5 @4,3 @c,3")) (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 @z,4 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")))) (.split 5 (.split 6 (.leaf 0 (trigIndices 45 "0 1 2 3 4 d 5 6 7 @9,4 c 4 5 6 @8,3 b 3 4 5 0 1 a @p,3 0 9 @m,3 10 @j,3 10 9 a 0 1 0") (curvatureValues 45 "0 0 1 2 2 5 1 0 @1,3 1 2 3 2 @9,4 1 5 2 @8,4 4 @p,3 @m,5 @5,4 @f,3 @7,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 3 4 d e 6 7 @9,4 c d 5 6 @8,3 b c 4 5 0 1 a b 3 4 0 9 a 2 3 10 9 1 2 @9,3 10 9 0") (curvatureValues 45 "0 0 1 2 2 5 4 0 @1,3 1 2 3 5 1 @8,4 5 3 2 @8,3 4 5 2 2 @6,3 1 @5,3 0 @f,4 @7,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 3 4 d e f 7 @9,4 c d e 6 @8,3 b c d 5 0 1 a b c 4 0 9 a b 3 10 9 a 2 @f,3 0 9 10") (curvatureValues 45 "0 0 1 2 2 5 4 0 @1,3 1 2 3 @9,5 1 5 3 5 1 0 0 4 5 3 2 @6,4 @5,4 @f,4 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 3 4 d e f 11 @9,4 c @9,3 @8,3 b @8,3 0 1 a @7,3 0 9 @6,3 10 @5,3 @m,3 0 1 0") (curvatureValues 45 "0 0 1 2 2 5 4 0 @1,3 1 2 3 @9,5 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "12 13 14 1y 1z 17 18 19 1a y 1b 1j 1k 1e 1f 1g 1h @8,3 1d @8,3 y 1b 1c @7,3 y 1i @6,3 h @5,3 @m,3 y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 2 3 9 6 @8,4 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1m z 14 1y 1z 17 18 19 1a 12 13 14 1y 16 @9,3 y 1b 1j 1d 1e 1f 1g y 1b 1c @7,3 y 1i @6,3 h @5,3 @m,3 y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 9 8 @9,5 1 5 3 9 6 0 0 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1z 17 18 19 1a 1m z 14 1y 16 @9,3 12 13 14 15 @8,3 y 1b 1c 1d 1e 1f y 1i @6,3 h @5,3 y 1b 1j y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 9 8 @9,5 6 7 @8,5 4 5 3 9 @6,5 @5,4 0 0 @q,4")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 17 18 19 1a 1m 1o 14 1y 16 @9,3 1m z 14 15 @8,3 12 13 1n @7,3 y 1i 1c 1d 1e h @5,3 y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 9 8 @9,5 6 7 @8,5 a @7,3 0 0 4 5 3 @5,4 @13,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 17 18 19 1a @9,3 1y 16 @9,3 1m 1o 14 15 @8,3 1m z 1n @7,3 12 1p @6,3 h 1i 1c 1d y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 9 8 @9,5 6 7 @8,5 a @7,3 @6,5 0 0 4 5 @u,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 17 18 19 1a @9,4 16 @9,3 @8,3 15 @8,3 1m 1o 1n @7,3 1m 1q @6,3 1r 1p 1n 15 y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 2 8 2 1 0 @1,3 @9,8 1 7 @8,5 a @7,3 @6,5 @5,4 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u m n o 1a @9,4 l m n 1u @8,3 k @8,3 1m 1o 1t @7,3 1m 1v j k l 1w 1x j k y r s y r y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")))))))))))) (.split 6 (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 e 6 7 @9,5 d 5 6 @8,4 c 4 5 @7,3 b 3 4 0 1 a 2 3 0 9 1 2 10 0 1 10 9 0") (curvatureValues 45 "0 0 1 2 2 1 4 0 @1,3 @9,3 5 1 @8,5 3 2 @8,3 1 5 2 2 0 0 4 1 @5,3 0 @n,4 @1,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 e f 7 @9,5 d e 6 @8,4 c d 5 @7,3 b c 4 0 1 a b 3 0 9 a 2 10 9 1 0 9 10") (curvatureValues 45 "0 0 1 2 2 1 4 0 @1,3 @9,3 5 @9,4 1 2 3 5 1 @7,3 5 3 2 0 0 4 5 @5,4 @f,3 @1,4")) (.leaf 0 (trigIndices 45 "y r s t u v n o p @9,5 m n o @8,4 l m n @7,3 k l m y r j k l y i j k h i j y r y") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 @9,3 2 @9,4 @8,7 1 5 3 2 0 0 4 5 3 @5,4 @4,3 @q,3")))) (.split 7 (.leaf 0 (trigIndices 45 "y r s t u v w o p @9,6 n o @8,5 m n @7,4 l m @6,3 k l y r j k y i j h i q") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 5 3 0 0 4 5 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "y r s t u v w x p @9,7 o @8,6 n @7,5 m @6,4 l @5,3 k y r j y i h") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,8 @8,4 1 @7,5 2 @6,5 @5,3 5 0 0 @q,4")) (.split 9 (.leaf 0 (trigIndices 45 "y r s t u v w x 20 @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "12 21 1c 1d 1e 1f 1g 22 1a y z 14 1y 1z 23 24 25 @8,7 @7,6 @6,5 @5,4 @4,3 y z y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 2 3 9 6 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1m z 26 1d 1e 1f 1g 22 1a 12 21 1c @9,4 1u y z 14 1y 1z 23 27 @7,6 @6,5 @5,4 @4,3 y z y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 1 2 3 9 6 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 14 1d 16 17 18 19 1a 1m z 1c 15 @9,4 12 1v 1n @8,4 12 1v 1c 1d 1e 1f 12 13 14 1y 1z y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 6 5 8 2 1 0 @1,3 4 7 @9,6 a @8,6 4 5 3 9 @u,3 9 3 0 0 1 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 28 k l m n o 1a 1m z 1t @9,4 1u 12 1v @8,5 12 z a b c d 1m 29 s t u y r s t @4,3 y r y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 4 @9,7 @8,7 6 9 3 9 0 0 1 2 3 @5,4 @4,3 @q,3"))) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 28 b l m n o 1a 1m z 28 k @9,3 1u 12 z 1t @8,4 1m z a b c d 12 21 @6,3 y r s t @4,3 y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 5 @9,6 4 @8,6 @o,3 9 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 28 b c m n o 1a 1m z 28 b l m n 1u 12 z 28 k @8,3 @o,5 d 1m z a b c 12 21 a b y r s y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 6 5 @8,5 @f,3 9 @6,5 @5,4 0 0 @q,4")) (.leaf 0 (trigIndices 45 "1m 1o 28 2a 1e 1f 1g 22 1a 1m z @9,5 1u 12 @8,5 2b 1m 1o 1s 1y 1z 23 1m 1o 2c 1y 1z 1m 29 14 1y y z 14 y z y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 9 @6,5 @5,4 @4,3 @q,3"))))) (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1s b l m n o 1a 1m 1o 28 k @9,3 1u 1m z 1t @8,4 12 1v j @7,3 12 21 a b c y r s t @4,3 y r y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 5 @9,6 4 @8,6 @7,4 @l,3 9 3 @z,3 @9,3 @q,4")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1s b c m n o 1a 1m 1o 28 b l m n 1u 1m z 28 k @8,3 12 z 1t @7,3 1m z a b c 12 21 a b y r s y r y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 @9,7 6 5 @8,5 4 @7,3 @l,5 @5,4 @13,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2a 1e 1f 1g 22 1a 1m 1o 28 @9,4 1u 1m z @8,4 2b 12 z 28 1d 1e 1f 1m 1o 2c 1y 1z 1m 29 14 1y y z 14 y z y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")))) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 1e 1f 1g 22 1a @9,3 2a @9,3 1u 1m 1o 28 1d 1e 1f 2b 1m z 26 @7,3 12 21 1c 1d 1e y z 14 1y @4,3 y z y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 9 @9,6 6 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 1z 1f 1g 22 1a @9,4 1e 1f 1g 1u @8,3 2a 1e 1f 2b 1m 1o 28 1d 1e 1f 1m z 26 1d 1e 12 21 1c 1d y z 14 y z y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 9 @8,5 6 @7,3 @6,5 @5,4 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 2e d e 22 1a @9,6 2f 1u @8,4 c d 2b @7,3 2g c 2h 1m 1o 2c b c 1m 29 28 b y z a y z y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))))))))))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9796
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,11),(2,10,11),(3,4,11),(4,5,11),(5,6,11),(6,7,11),(7,8,10),(7,10,11),(8,9,10)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9796

namespace case_10_2_9797

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,21), (26,12), (26,20), (26,21), (27,13), (27,14), (27,21), (28,14), (28,15), (28,21), (29,15), (29,16), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,20), (33,18), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 lt9bd6qdj fsmnbfrsm a8uy90d0a 84qj560wx af7qdnqaq 9eon78l3d 6ah2hh5bc 6c0svpnlu 9o28qifrz bvuygpuil 8hfz4y5a9 9t6hnmnq2 kdjk5lcgc 0 0 i5g1sk92y a6e34e5jw 0 a6e36g7rm 7z1yrhwnk 7z1ytfwmb @p,4 9n6swh81j 6zv3hkl04 eseu1tdju @6,3 ban8a8zdi 8ybxmnq8q g4kc60j7r @6,3 6b4cxug2h 6m1pd4nvw 8ljc4ur6d @6,3 bxmxmtc3t lr1zo1cga sc7xm3euk @6,3 1f9cgp 5w3q2 1detm5", rationalVector 45 1000000000000000000 "0 @1,g 8ysy1uhtz85 1x52nh2rl7o mmvywpa0gv 1eckx981n8d 1i6gyxvxrsh 1rtxljtgqxi 6gqux2xar3l 6bh513i0n6r crmiadzogi secx4qdiu7 uk4tcw7y04 100447s0om7 cd18qyahql 5at0kz1hkp5 1be3scqf6lv pcwu6ldhps tvjgoqijf8 5wgtr9i2st 5fqcogatfnv dzj2jhj4ks gh89tb1ewm 2wygpgsaff 6oyfu1aseo1 27kf6gh2it5 6hgk1vt3ai 9022bn2ivfq 6z7xah2rwz 87z15udzmh", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 q @z,3 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "y r s t u m n o p @9,4 l @9,3 @8,3 k @8,3 y r j @7,3 y i @6,3 h @5,3 q r s q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "y r s t u v n o p @9,5 m n o @8,4 l m n @7,3 k l m y r j k l y i j k h i j q r q") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 @9,3 2 @9,4 @8,7 1 5 3 2 0 0 4 5 3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 y 9 a 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3"))))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9797
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,11),(2,10,11),(3,4,11),(4,5,11),(5,6,11),(6,7,11),(7,8,11),(8,9,10),(8,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9797

namespace case_10_2_9798

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,20), (25,12), (25,13), (25,21), (26,12), (26,20), (26,21), (27,13), (27,14), (27,21), (28,14), (28,15), (28,21), (29,15), (29,16), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 0 0 busnt gkbuwts2c dcs1hx35o akbbpyo9c 9wgwoem4j 9g0t3yhw0 81kf5loyo 8rwuop2co 90sf3u8yw 73cnwx6x6 6zyjk00ju a0uvvviye bx98bimh9 8eo5dleay 8z0pp55ey fy6jtpa20 epkzw9x5q alr7z2jpo 0 alr7ysksa 43trwd5u6 43trwzbdn @p,3 0 5d4fq9ryo 5ync3jny1 9rx0gv3dd @6,3 9kvoo8dn3 6uwt43ykb dia4o8wq1 526oku2io 5dbk0j2l4 7xhcwbnv6 27jfp6bkl 1v5d1ndef 2yehm4zs7 66lxxxeh7 7ganwln3f 9yn87bibt oztyzdgb noelk7r0 11j2uzgi5 bycaxksdg gw5fo5btu o0m3kfdv5 @l,3", rationalVector 45 1000000000000000000 "0 @1,8 co58qnm nimzqp 8uico9 790q96 5rfhj9 ac3bs8 9fulr3 3tc3ti8 8cywgik8g0f 1b37pszhw3q req519w1bi l3ej2wzveu 11t01x2xgbf yizrkrz4qd 6580g1xyk6h 6jxc89jcvnd 110skymrn0r jtanz8p0ya z2avkuxtit vzv95f10xi 13w941mobeh 5we7yqcickl j2tsxohzts qrnsp2jvww nzqjha7tpy qa27zqkbcp 5e8xr1lxl96 188yvttvwls lsvxfxyq56 ngntcpq401 5tqce6rms34 ihl3i42ruf iy5bhc15z1 6pg0khdvhiz 1z9nl5qtowq 7qc6nvbetnw", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9798
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,10),(2,3,11),(2,10,11),(3,4,11),(4,5,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9798

namespace case_10_2_9799

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,12), (23,10), (23,12), (23,20), (24,10), (24,19), (24,21), (25,10), (25,20), (25,21), (26,12), (26,13), (26,21), (27,12), (27,20), (27,21), (28,13), (28,14), (28,21), (29,14), (29,15), (29,21), (30,15), (30,16), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,21), (33,18), (33,19), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "1rirc 0 0 0 g8tk3fbwv dn7on8gz5 9tutjm7xh 972o6byhd ab7b65jmc 8xulqzaod 7zsmnsh42 8379zzscu 837a06kta 7zsmniz3m 8xulrc4sz ab7b6k5mc 972o6nvqj 9tutkro9b dn7oo19j6 g8tk3jx0t aqqmkjahf 0 aqqmkkn2k 42n4uilx5 42n4uhqxx 0 3t50dpdb0 435jj84k3 6s9n6suxc @s,3 3t50d0b4n 435ji0kss 6s9n4vkri @6,3 bchtr1tmv 8lwcbq3jb gehc95v1f 3b525884r 3f1k8rkca 55z5jq2zn 4pmjcnghd 42p43lvgk 6g5dkjr35 42p43qdmf 4pmjd0hbo 6g5dl3zd9 3f1k81yot 3b524mzm3 55z5j2kr5 8lwcc0elx bchtq75cn gehc8skyg", rationalVector 45 1000000000000000000 "0 kdfwb0 1rf525 1a15vh xgj5w xk94a 1dbhwb 2q8jtg 1wnh52w 0 @1,7 7z4516dqyaw 1jsj6x88npi oq06oo8yss nzing5i21f we72c632i7 139zo4mkpsd 62c84dwcn6t 6lv5yz7u83u ry96zmnisx lcsnp4bzxv s3iwhctj62 vcisvjc0mr 139zo3d6r86 5wj894w4d4b typf8jdt78 pv56xdvg6r s3iwi8tx7i we72cscdbm 5hx9zhtbohp typf9kp7u4 lcsnq7yjih nzinh7ts4t 5wj896g8rzc ry96ylly11 oq06osuxfx 6lv5zbcg7vs 1jsj6yapw7f 7z451y52ks4", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9799
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,2),(0,2,10),(0,9,11),(0,10,11),(2,3,11),(2,10,11),(3,4,11),(4,5,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9799

namespace case_10_2_9867

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,20), (23,10), (23,12), (23,20), (24,10), (24,12), (24,21), (25,10), (25,19), (25,21), (26,11), (26,12), (26,20), (27,12), (27,13), (27,21), (28,13), (28,14), (28,21), (29,14), (29,15), (29,21), (30,15), (30,16), (30,21), (31,16), (31,17), (31,21), (32,17), (32,18), (32,21), (33,18), (33,19), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "0 @1,3 kdc0eao6j b4wwprh4k 7kbe0chkb 7z6e2exqv adeyx6w8f 9lf98yfws 8f7u72tiz 8y8kodnaw 8y8krvr4m 8f7u9jjao 9lf973xnc adeyzhdgq 7z6e5z9nf 7kbdxioxd b4wwm6t22 kdc0dgt9e 0 3tlh9 @m,4 kdc0dgh3j kdc0dtxtp h0j1ory8y @7,4 @1,5 a5karzpay 8ez04ij8x en20lsc1l 2n358yemz 33bney558 4ha0fgic8 69uaszbgh 5a7aihbh4 8zi8i0jcs 5a7abdvr0 69ualt3ra 8zi86gqyi 33bnn3rv9 2n35e7790 4ha0q4lma 8ez03bj15 a5kaoyhlj en20irw3b", rationalVector 45 1000000000000000000 "0 @1,g 6kh9iq341yx 1wbj9ov2jr4 11th5a50hd6 1168wcsrcbs 177io2kpkf9 y7mingpsuw 6ckib5w281l 60y5hf9fagh mhszaqs93y hfikj6nfbw jw0ijdbsvj fqa5ft8kbv y7mig586a6 689lfwx5lp0 z1qm72oagv q0gf0pet7r jw0ijysjj0 177inui4wvd 5z2ughh6n9h z1qle21drk hfikezkptl 1168vv5korh 689lgjgnh1x mhszwcjs0b 11th5l37mer 60y5jac0vrv 1wbj9ggc6x1 6kh9gqfzkzf", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9867
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,10),(0,2,10),(0,2,11),(0,9,11),(1,2,10),(2,3,11),(3,4,11),(4,5,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9867

namespace case_10_2_9871

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,20), (23,10), (23,19), (23,20), (24,11), (24,12), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,20), (30,17), (30,18), (30,20), (31,18), (31,19), (31,21), (32,18), (32,20), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "accxcqtgt accx3gy0j 6e4p7v0ga 6e4p90ufh accx6te7m accx6459p 6e4p7qj3i 6e4paibft accxcd4dz accx90lwc 6e4p8je0i 6e4pc4s2j accxaleil accxaeukn 6e4pawfuq 6e4p6xyvd accx9doha accxgqxr8 6e4pcswq8 6e4p4vf7q 0 bhg80 qhqdz accxbmvub accxflabf gqhmk89w1 accwxoguz accx0himb gqhlx2u3r 9cz03 58gpy b6gxe accx5hciw accxaah04 gqhmcprkv 4cii6 99cks ad4ww accx3pqup accx70dva gqhm93tex 832rk bh3g6 i4lu2 accx2cpic accx84umd gqhm4usjs 0 @1,8", rationalVector 45 1000000000000000000 "5ayyrez8np3 1o4ve09zk7i j0esv8kp0d ureemjotxl j0esy9qeyv ureekvc96o j0esp9728r 1o4vg0k8wcu 5ayysl6p5c6 5ayyt6tewbu bqzmndtjpo j0esydoayd bqzmgsq3n1 j0esvwcof4 bqzmb85dzy j0esv7m2h6 bqzmayoycw 5ayys4oli9j 1o4vewnhc7c j0est50xpg ureeai4bm5 j0esip3x9t uree95bbsc j0esi9t38o 5ayyuytwbwo bqzmo5hywc j0esvpgz2n bqzma8558x j0estlcpc2 bqzm9yoplt 5ayytiil9jh 1o4vez7rf4o j0essvcqn7 ureemkws0s j0esqcqgxu 5ayyv7c8ng2 bqzmpch0qx j0et0bzto9 bqzmcu3jxm 5ayyujreego 1o4vf7aj5zp j0esphkt5n 5ayyt25jly3 bqzm79iuch 5ayywoz909h", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9871
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,10),(0,9,10),(1,2,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,10),(8,9,11),(8,10,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9871

namespace case_10_2_9872

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,20), (23,10), (23,19), (23,20), (24,11), (24,12), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,20), (30,17), (30,18), (30,21), (31,17), (31,20), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "b4sdsyb4w 9z0kv47ij 7sr6gld8v 7zen4a521 8utps8x92 88rieg60n 88rieqidj 8utpspalm 7zen4uhwr 7sr6h8vej 9z0kw6944 b4sdt92zz 831xkwk1o 7vo1426fi cjgvts3l2 0 0 cjgvtsixq 7vo13xr9d 831xklrpr 2c0ygcap9 2monva6rj 42i94o2a1 aqkaau2gk ddoh49rfu k7oiheubi 7xjwhbdsd 6ji5b7lzk bmrx8dsyh 3z2pxhjye 4ju8jun3y 6qtvyqhx3 4ju8jmw14 3z2pxh5pw 6qtvykbye 6ji5bo09l 7xjwhygtm bmrx98m3n 2monvb18g 2c0ygf3pb 42i94vodf aqkaateqt ddoh45d3j k7oih69a0 0 @1,b", rationalVector 45 1000000000000000000 "60erxp75vyo 16jbueyifro qawa8fxh5g o918eoz1d7 xy5tjmz0fn qq8mxfpfv7 ksga2j9mj8 1ex66jqrppr 681o29mp5ll 5jhpjgseeyl qyl3df8010 hotvun5w96 o918e9tklt j2cc2qfo8m etu38bphz8 ffnvk6gg82 n1a5voed0g 5mmuilamxgw qyl3dhlbu9 qawa8k2lwn k2rjyaxg3x flsszkx6wh fnn6vopnoz keuafbbe85 5jhpjuhhgl5 16jbuif2ub9 keuag8bq5p fnn6w09tfd flst0dr0i8 k2rjyu18as 60eryb3axz2 n1a5x1rx62 ffnvkt2hi9 etu39f3skk j2cc3nz6y5 681o2itavw0 1ex66kaxtox ksga3pgrdg qq8my9yxpi 68gf50o1sta gdc70o060q l1obkpwh6l cqeh9r3a1c gdc709b9f7 68gf4y13box", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .leaf 0 (trigIndices 45 "8 9 a b c d e f g @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9872
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,10),(0,9,10),(1,2,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,10),(7,8,11),(7,10,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9872

namespace case_10_2_9873

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,20), (23,10), (23,19), (23,20), (24,11), (24,12), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,20), (29,16), (29,17), (29,21), (30,16), (30,20), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "cuwzkfxlg b11jp5ze7 6hjhcgodh 6aigxorti 9u1sffgbl 9u1sgjoey 6aih0ndpw 6hjhm5st4 b11k6i44z cuwzhscci 8eokopgbg 91wo6pave guhiiiqfp 0 @1,3 guhincsvh 91wocya4i 8eoknkko4 @6,3 efmhgcfsc j2f4ej5p9 ssyx2k55r aawagmdus 8wvhwt6mu ewjghg8a3 @9,3 8wvi29doj aawau82l2 ewjgvjl30 @6,3 efmhe03nv j2f46b93j ssywrgbuk @s,4 @1,b", rationalVector 45 1000000000000000000 "5majn2j8ns8 1oblpj8b4v3 kkz125322s 1739mmg7w2q ys1ng1mbxw ybov9sud2u 0 24ysxmybnw5 6u87qs0dgww 55eazxzu2vo 9txhwv49sd kkz0pq6hhi gm1psgd9ld ge8hax0yy7 0 ge8hg8tyr6 gm1pyis46t 55eb1jel7r8 1oblqkdva6t p1zg66529c oq7a9ihpj7 0 oq7ahjrxex p1zgfbjxm8 5majvwok82o gm1q9j1dqg ge8hrro17b 0 ge8hx3h15r gm1qflg8i4 6u87qpvovdl 24ysxhuh4rj 0 ybovzj5d0k ys1o7ikoq1 7nhy7d10gya 0 rpc9lzmiec s2jhbqkseu 0 rcb9ed9qbs rpc9n3rh89 0 0 7nhyb7ckkyt", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.leaf 0 (trigIndices 45 "h i j k l m n o p q r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "y i j k l m n o p h @9,7 q r s t u v w @7,6 @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "y r j k l m n o p y i @9,6 h @8,6 q r s t u v @6,5 @5,4 @4,3 q r q") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "y r s k l m n o p y r j @9,5 y i @8,5 h @7,5 q r s t u @5,4 @4,3 q r q") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "y r s t l m n o p @9,3 k @9,4 y r j @8,4 y i @7,4 h @6,4 q @z,3 @4,3 q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y z a b c d e f g @9,8 @8,7 @7,6 y 9 @6,3 8 @5,3 @4,3 8 9 8") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3"))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9873
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,10),(0,9,10),(1,2,10),(2,3,10),(3,4,10),(4,5,10),(5,6,10),(6,7,11),(6,10,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9873

namespace case_10_2_9874

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,20), (23,10), (23,19), (23,20), (24,11), (24,12), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,20), (28,15), (28,16), (28,21), (29,15), (29,20), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "a0wp18nu1 7ut8jfwcb 65g7bn808 64x5rb5s3 6spwxyr6e 6tb0czqe1 79odz5l4b 99xqt63db 9f2ek9vv3 bew7cgp20 iqjbwwp5g 3ssxok919 2uxu9y75d 5g58ld7ef 5951dk6ru 5jpvxx81g 6pcd4l021 irz9bto1d amgtwvwv0 8rlxbfd7q 25596ia67 24loi7dgw 3d1ge8d6f aov0my92k i73nlgcjr pekpdooko 4u22hbqnh 3yxnd4ntl 6ep3c2zug 2juje5psh 33uiazn7j 448rh3lmr 3s3a7h9px 3t224p2j8 5z1fphswb 94gonzim4 fj3obheze lojvii5op i 0 8 8de98hvp4 6atmadrxj 3dklazx8n 1j7qmjc6v 12nm2gnfg 1fdem4wqr 1e2trwgcj 1zj3t6nfv 1ujw8efmb o2qyp1fc o2qyp1fm zlenkhjl 4spkcx8jb 3lz6dilf5 1xnxoqtj3", rationalVector 45 1000000000000000000 "4ro1dzh9uu4 rreb97fseq njx77odffy xz3913c25o w91w03r82f 1py2wp344b 2gj3t2yhqm 1rjmqe2wo50 67qfa11r52f 4b79ebia5ol jt9awylm9g jki8uu81yo i8b1yvdaa7 vm2x139tu 17av9b88vv jdgx2svtqh lxm09fvpuo 4ue9xcyoohb tbgrmirghp l747v968ey z8abgkeev 1c5j974pad kvolj4nkem kaxr5tbxv9 67xe1uuu2oa 1hxh7xpeiwa 1lx88dcpik 26nxaqzlgm ut4okd67w2 tevjngzyiw 9chhd90760i 4c8gkh60vk 5r7b14mmtp 1chyivuffse 189e95kbpuk 2j99kqcdn7a dxpd51ngsk 1ehsayyqjsh 178p7x5yt4m 3wnqnpn81sd dmzvr48alx 3n98ymv2tw 4ljtwhrk13n 5yotouamqa 8z1s3v2eby3", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.split 1 (.leaf 0 (trigIndices 45 "10 0 1 2 3 4 5 6 7 10 9 a b c d e f @g,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @g,a @7,6 @6,3 @5,4 @4,3 @j,3")) (.split 2 (.leaf 0 (trigIndices 45 "10 9 1 2 3 4 5 6 7 0 9 a b c d e f 10 @8,6 0 @n,5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @8,a @n,6 @6,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "10 9 a 2 3 4 5 6 7 0 1 a b c d e f 0 9 @8,5 @o,3 @7,3 0 1 @t,3 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,3 4 5 3 5 4 @8,a @7,4 0 0 @t,3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "10 9 a b 3 4 5 6 7 0 1 2 b c d e f 0 1 a @8,4 0 @o,3 c d @u,4 c @q,3 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 1 5 3 5 4 @8,3 4 @8,6 @7,4 @6,5 @q,3 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "10 9 a b c 4 5 6 7 0 1 2 3 c d e f @8,3 b @8,3 0 1 @o,3 d 0 @u,4 @z,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,4 5 @8,5 @o,3 5 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "10 9 a b c d 5 6 7 0 1 2 3 4 d e f @8,4 c d e @7,3 @o,3 0 1 @u,3 0 @z,3 @13,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 1 0 @1,3 1 2 2 5 4 @8,5 3 @8,4 1 @o,3 @u,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "10 9 a b c d e 6 7 0 1 2 3 4 5 e f @8,5 d e @7,4 c d @6,3 b c 0 1 a b 0 9 a 10 9 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 1 2 2 1 @9,4 @8,3 @h,4 1 2 3 5 @6,3 5 3 @z,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "10 9 a b c d e f 7 0 1 2 3 4 5 6 f @8,6 e @7,5 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 1 2 2 1 @8,8 @h,3 @7,3 5 @6,4 3 @5,3 @9,3 @z,4")) (.split 9 (.leaf 0 (trigIndices 45 "10 9 a b c d e f 11 0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 1 2 2 1 @8,b @7,6 @6,3 @5,4 @4,3 @j,3")) (.leaf 0 (trigIndices 45 "h i j k l m n o 1a y r s t u v w x @8,7 @7,6 @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3"))))))))))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "0 9 1 2 3 4 5 6 7 10 0 @9,6 10 9 a b c d e @e,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 @9,9 4 5 3 5 4 @e,8 @6,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "0 9 a 2 3 4 5 6 7 10 9 1 @9,5 @h,3 b c d e 10 @7,5 0 @k,4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,4 @9,7 4 5 3 5 4 @7,6 @k,5 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "0 9 a b 3 4 5 6 7 10 9 a 2 @9,4 0 1 a b c d e @o,4 c d @l,3 b c 0 1 2 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 4 1 @9,6 4 5 3 5 4 @7,6 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 9 a b c 4 5 6 7 10 @9,3 3 @9,3 0 1 2 b c d e 0 1 @o,3 d @u,5 @q,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 2 @9,5 1 5 3 5 4 @o,5 5 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "0 9 a b c d 5 6 7 10 @9,4 4 5 6 0 1 2 3 c d e @7,3 @o,3 0 1 @l,3 @z,4 @u,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 1 0 @1,3 @9,3 2 @9,4 1 2 3 5 4 @7,3 @o,3 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 9 a b c d e 6 7 10 @9,5 5 6 0 1 2 3 4 d e @7,4 c d @6,3 b c 0 1 a b @13,3 10 9 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,4 1 @8,3 1 2 2 @h,4 1 2 3 5 @6,3 5 3 @q,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 9 a b c d e f 7 10 @9,6 6 0 1 2 3 4 5 e @7,5 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 1 2 2 1 @8,3 @7,3 5 @6,4 3 @5,3 @9,3 @q,4")) (.split 9 (.leaf 0 (trigIndices 45 "0 9 a b c d e f 11 10 @9,7 0 1 2 3 4 5 6 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 1 2 2 1 @7,9 @6,3 @5,4 @4,3 @j,3")) (.leaf 0 (trigIndices 45 "y i j k l m n o 1a h @9,7 y r s t u v w @7,6 @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")))))))))) (.split 2 (.split 3 (.leaf 0 (trigIndices 45 "0 1 a 2 3 4 5 6 7 0 9 1 @9,5 10 0 @8,5 10 9 a b c d @c,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,4 @9,8 @8,6 4 5 3 5 @c,5 @5,4 @4,3 @p,3")) (.split 4 (.leaf 0 (trigIndices 45 "0 1 a b 3 4 5 6 7 0 9 a 2 @9,4 10 9 1 @8,4 @f,3 b c d 10 @6,4 0 @h,3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 4 1 @9,7 @8,6 4 5 3 5 @6,5 @h,4 @4,3 @p,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 1 a b c 4 5 6 7 0 9 a b 3 @9,3 10 9 a 2 @8,3 @o,5 d @l,4 c @i,3 b 0 1 2 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 2 @9,5 4 1 @8,5 @o,3 5 @6,5 @5,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 a b c d 5 6 7 0 9 @9,3 4 5 6 10 @8,3 3 4 5 0 1 2 @o,3 @u,5 @q,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 1 0 @1,3 @9,3 2 @9,4 4 5 2 @8,4 1 @o,3 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 a b c d e 6 7 0 9 @9,4 5 6 10 @8,4 4 5 0 1 2 3 c d @6,3 b c @z,4 @u,3 10 9 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 1 2 3 5 @6,3 5 3 @i,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 a b c d e f 7 0 9 @9,5 6 10 @8,5 5 0 1 2 3 4 d @6,4 c @5,3 b @13,3 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 @8,4 1 0 0 1 2 2 5 @6,4 3 @5,3 @9,3 @q,4")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 a b c d e f 11 0 9 @9,6 10 @8,6 0 1 2 3 4 5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 @8,7 1 2 2 1 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y r j k l m n o 1a y i @9,6 h @8,6 y r s t u v @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3"))))))))) (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "0 1 2 b 3 4 5 6 7 0 1 a 2 @9,4 0 9 1 @8,4 10 @p,3 3 4 10 9 a b c @a,4 @4,3 0 1 0") (curvatureValues 45 "0 0 1 5 2 2 1 0 @1,3 4 1 @9,7 @8,7 @7,3 @l,3 5 3 @a,4 @4,3 @i,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 1 2 b c 4 5 6 7 0 1 a b 3 @9,3 0 9 a 2 @8,3 10 9 1 @7,3 @d,3 b c 10 @5,3 @13,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 5 2 @9,5 4 1 @8,6 @7,3 @l,4 3 @5,4 @e,3 @i,3")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 2 b c d 5 6 7 0 1 a b c 4 5 6 0 9 a b 3 4 5 10 9 a 2 3 4 @l,5 @i,4 @f,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 5 1 0 @1,3 4 5 3 2 @9,4 4 5 2 @8,4 4 1 2 2 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 b c d e 6 7 0 1 a @9,3 5 6 0 9 @8,3 4 5 10 @7,3 3 4 @u,5 @q,4 @m,3 10 9 0") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,3 1 @8,6 2 @8,3 4 5 2 2 @u,5 @b,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 b c d e f 7 0 1 a @9,4 6 0 9 @8,4 5 10 @7,4 4 @u,3 3 c @z,4 @u,3 0 9 10") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,7 @8,4 1 @7,5 2 @u,3 2 3 @z,4 @f,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 b c d e f 11 0 1 a @9,5 0 9 @8,5 10 @7,5 @u,3 3 4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 2 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "y r s k l m n o 1a y r j @9,5 y i @8,5 h @7,5 @u,3 t u @5,4 @4,3 y r y") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")))))))) (.split 4 (.split 5 (.leaf 0 (trigIndices 45 "0 1 2 3 c 4 5 6 7 @9,3 b 3 @9,3 0 1 a 2 @8,3 0 9 @p,3 4 10 @v,4 10 9 a b @8,3 0 1 0") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 2 @9,5 4 1 @8,6 @7,3 @6,5 @i,3 5 @8,3 @c,3")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 2 3 c d 5 6 7 @9,3 b c 4 5 6 0 1 a b 3 4 5 0 9 a 2 3 4 10 9 @v,3 @b,3 b 10 9 a 0 1 0") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 1 5 3 2 @9,4 4 5 2 @8,4 4 1 2 2 @m,4 @5,3 4 5 @4,3 @c,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 3 c d e 6 7 @9,3 b c d 5 6 0 1 a b c 4 5 0 9 a b 3 4 10 9 a 2 3 @i,4 @f,3 10 9 0") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 5 3 5 1 @8,3 4 5 3 2 @8,3 4 5 2 2 @6,3 1 @5,4 5 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 3 c d e f 7 @9,3 b @9,3 6 0 1 a @8,3 5 0 9 @7,3 4 10 @6,3 3 @q,4 @m,3 0 9 10") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 5 @9,6 4 @8,3 1 @7,5 2 @6,4 @5,3 1 5 @9,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 3 c d e f 11 @9,3 b @9,4 0 1 a @8,4 0 9 @7,4 10 @6,4 @z,4 @4,3 0 1 0") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "12 13 14 1y 16 17 18 19 1a y 1b 1j 1d 1e 1f 1g 1h y 1b 1c @8,4 y 1i @7,4 h @6,4 @q,3 1k @4,3 y 1b y") (curvatureValues 45 "0 0 6 9 8 2 1 0 @1,3 1 5 3 9 6 @8,3 4 @8,6 @7,4 @6,5 @q,3 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 29 s t l m n o 1a y r s k @9,3 1u y r j @8,4 y i @7,4 h @6,4 @q,3 t @4,3 y r y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")))))))) (.split 5 (.leaf 0 (trigIndices 45 "y r s t u m n o p @9,4 l @9,3 @8,3 k @8,3 y r j @7,3 y i @6,3 h @5,3 q r s q r q") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 e 6 7 @9,5 d 5 6 @8,4 c 4 5 @7,3 b 3 4 0 1 a 2 3 0 9 1 2 10 0 1 10 9 0") (curvatureValues 45 "0 0 1 2 2 1 4 0 @1,3 @9,3 5 1 @8,5 3 2 @8,3 1 5 2 2 0 0 4 1 @5,3 0 @n,4 @1,3")) (.leaf 0 (trigIndices 45 "y r s t u v n o p @9,5 m n o @8,4 l m n @7,3 k l m y r j k l y i j k h i j y r q") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 @9,3 2 @9,4 @8,7 1 5 3 2 0 0 4 5 3 @5,4 @4,3 @q,3"))) (.split 7 (.leaf 0 (trigIndices 45 "y r s t u v w o p @9,6 n o @8,5 m n @7,4 l m @6,3 k l y r j k y i j h i q") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 5 3 0 0 4 5 @4,3 @q,3")) (.split 8 (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 6 7 11 @9,7 f @8,6 e @7,5 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 1 2 2 1 0 @1,4 @9,8 @8,4 4 @7,5 5 @6,4 3 @5,3 @9,3 @i,3 0")) (.split 0 (.leaf 0 (trigIndices 45 "12 13 14 1y 1z 23 24 2i 1a y 1b 1j 1k 1l 2j 2k 1h @8,6 1g @7,5 1f @6,4 1e @5,3 1d y 1b 1c y 1i h") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 1 2 8 7 a @8,7 6 @7,5 9 @6,4 3 @5,3 5 0 0 @z,4")) (.leaf 0 (trigIndices 45 "1m 29 s t u v w x 1a y r @9,5 1u @8,6 n @7,5 m @6,4 l @5,3 k y r j y i h") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,8 @8,4 1 @7,5 2 @6,5 @5,3 5 0 0 @q,4")))) (.split 9 (.leaf 0 (trigIndices 45 "y r s t u v w x 20 @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 0 (.split 1 (.leaf 0 (trigIndices 45 "12 1v j k l m n o 1a 12 21 a b c d e 25 y r s t u v w @7,6 @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 6 9 3 9 6 @8,3 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "12 z 1t k l m n o 1a 1m z a b c d e 25 12 21 @8,5 y r s t u v @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 6 9 3 9 6 @8,a 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "12 z 28 k l m n o 1a 1m 1o 28 b c d e 25 1m z a @8,4 12 21 @7,4 y r s t u @5,4 @4,3 y r y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 6 9 3 9 6 @8,a @7,4 0 0 1 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "12 z 28 b l m n o 1a 1m 1o 1s b c d e 25 1m 1o 28 @8,4 1m z a @7,3 12 21 @6,3 y r s t @4,3 y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 9 3 9 6 @8,3 @h,3 @8,4 @7,4 @6,5 @q,3 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "12 z 28 2a 1e 1f 1g 22 1a 1m 1o 1s 2d 1z 23 24 25 @8,3 1y 1z 23 27 1m 1o 2c @7,3 1m 29 14 1y 1z y z 14 1y @4,3 y z y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 2 3 9 6 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")))))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "1m z 1t k l m n o 1a 12 1v j @9,4 1u 12 21 a b c d e y r s t u v @6,5 @5,4 @4,3 y r y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 6 9 3 9 6 0 0 1 2 3 5 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m z 28 k l m n o 1a 12 z 1t @9,4 1u 1m z a b c d e 12 21 @7,4 y r s t u @5,4 @4,3 y r y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 4 @9,7 6 9 3 9 6 @7,6 0 0 1 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m z 28 b l m n o 1a 12 z 28 k @9,3 1u 1m 1o 28 b c d e 1m z a @7,3 12 21 @6,3 y r s t @4,3 y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 5 @9,6 @h,3 9 6 @7,6 @6,5 0 0 1 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m z 28 2a 1e 1f 1g 22 1a 12 @9,6 1u 1m 1o 1s 1y 1z 23 27 1m 1o 2c @7,3 1m 29 14 1y 1z y z 14 1y @4,3 y z y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 1 2 3 9 6 @7,6 @6,5 @5,4 @4,3 @q,3"))))) (.split 2 (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 28 k l m n o 1a 1m z 1t @9,4 1u 12 1v j @8,4 12 21 a b c d y r s t u @5,4 @4,3 y r y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 4 @9,7 @8,7 6 9 3 9 0 0 1 2 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 28 b l m n o 1a 1m z 28 k @9,3 1u 12 z 1t @8,4 1m z a b c d 12 21 @6,3 y r s t @4,3 y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 5 @9,6 4 @8,6 @o,3 9 @6,5 0 0 1 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 28 2a 1e 1f 1g 22 1a 1m z @9,5 1u 12 z 28 1d 1e 1f 2b 1m 1o 2c 1y 1z 23 1m 29 14 1y 1z y z 14 1y @4,3 y z y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 9 @6,5 @5,4 @4,3 @q,3")))) (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1s b l m n o 1a 1m 1o 28 k @9,3 1u 1m z 1t @8,4 12 1v j @7,3 12 21 a b c y r s t @4,3 y r y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 5 @9,6 4 @8,6 @7,4 @l,3 9 3 @z,3 @9,3 @q,4")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2a 1e 1f 1g 22 1a 1m 1o 28 @9,4 1u 1m z 28 1d 1e 1f 2b 12 z 26 @7,3 1m 29 14 1y 1z y z 14 1y @4,3 y z y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3"))) (.split 4 (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1s t c m n o 1a @9,3 b l m n 1u 1m 1o 28 k @8,3 1m z 1t @7,3 12 1v j k l 12 21 a b y r s y r y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 9 @9,6 6 5 @8,5 4 @7,3 @6,5 @i,3 9 @u,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1s t c d n o 1a @9,3 b c m n 1u 1m 1o 28 b l m n 1m z 28 k l m 12 z 1t k l 1m z a b 12 21 a y r y") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 1 9 3 2 @9,4 6 @8,6 6 5 3 2 0 0 4 5 3 @i,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 1e 1f 1g 22 1a @9,3 2a @9,3 1u 1m 1o 28 @8,3 2b 1m z @7,4 12 z 28 1d 1e 1m 1o 2c 1y 1m 29 14 y z y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 9 @9,6 6 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")))) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 1z 1f 1g 22 1a @9,4 1e 1f 1g 1u @8,3 2a 1e 1f 2b 1m 1o 28 1d 1e 1f 1m z 26 1d 1e 12 21 1c 1d y z 14 y z y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 9 @8,5 6 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 1z 23 1g 22 1a @9,5 1f 1g 1u @8,4 1e 1f 2b @7,3 2a 1e 1f 1m 1o 28 1d 1e 1m z 26 1d 12 21 1c y z y") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 @9,3 2 @9,4 @8,7 1 9 3 2 0 0 6 9 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 1z 23 24 22 1a @9,6 1g 1u @8,5 1f 2b @7,4 1e 1f @6,3 2a 1e 1m 1o 28 1d 1m z 26 12 21 y") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 9 3 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 2e d 2f 22 1a @9,7 1u @8,6 2b @7,5 2h @6,4 c @5,3 2g 1m 1o 2c 1m 29 y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))))))))))))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9874
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,10),(0,9,10),(1,2,10),(2,3,10),(3,4,10),(4,5,10),(5,6,11),(5,10,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9874

namespace case_10_2_9875

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,10), (0,11), (1,11), (1,12), (2,12), (2,13), (3,13), (3,14), (4,14), (4,15), (5,15), (5,16), (6,16), (6,17), (7,17), (7,18), (8,18), (8,19), (9,19), (9,10), (22,10), (22,11), (22,20), (23,10), (23,19), (23,20), (24,11), (24,12), (24,20), (25,12), (25,13), (25,20), (26,13), (26,14), (26,20), (27,14), (27,15), (27,21), (28,14), (28,20), (28,21), (29,15), (29,16), (29,21), (30,16), (30,17), (30,21), (31,17), (31,18), (31,21), (32,18), (32,19), (32,21), (33,19), (33,20), (33,21)]
def edges : Fin 56 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 45 → Fin 34 × Fin 34 := anchorPairs10 34

def gapPairs : Fin 45 → ℕ × ℕ := gapPairs10

def rows : Fin 1 → Row 34 56 45 :=
  ![⟨rationalVector 56 1000000000000000 "61jvmf2fq 58f2c9i6c 6zcohilr4 6zcoh5epc 58f2bux98 61jvobfzq 97su8el1z ef58uge2n ef58tnemw 97su6egb5 61jvlv9vw 58f2ciqp6 6zcoi3oq5 6zcohsvo4 58f2cc266 61jvnpo3t 97su84c0f ef58ubjy8 ef58txltz 97su6vsku 5urw2mqjv 4i2vg0o9z 7awt6wbag 2og8soeai 3gsloq5ag 55ok2i95d 0 0 0 4i2vfzc0y 5urw2z779 7awt7hyot 2og8t9ji2 3gslpmyhv 55ok4ap6h 3gslof5xb 2og8sbfly 55ok1v2me gm7547oob 9g65hq2d2 9g65kj790 5urw2yy4i 4i2vg7346 7awt7k8o9 @i,3 4i2vga6vs 5urw3h3l9 7awt8bhzw 2og8sjehb 3gsloor8x 55ok2zx13 gm754lnrj 9g65k75lf 9g65ipcox", rationalVector 45 1000000000000000000 "46rdlasdq0z 8ja3bgsghu kf3jyeu1zx f13sxrmxcl 2ow5nxmmwm 2nsmno3npu 2rynh4la9p jyw0rlf4wa 54dglwqv6uj 46rdl2cfc9x 11puol6aojq frrdyschka 2nsmneqh5n 2lwrlro8h9 2nsmnthvtm frre0dli7z 11puol0k7rd 54dgn77vcis jyw0toh22a 2rynh6oaql 2nsmo4jb9s 2ow5ot0q12 f13t1plibs kf3k0wpccg 9fj99jj1gq0 jyw0r17qma frre1vlz8q f13t1meag3 1hhestyno17 1mgacowsfbx 54dglhycbk5 11puonac7uq kf3k0c0inu 1mgacng9scw 1hhesm3rb1m 46rdlkkccus 8ja3baevva kf3jxzzdwg f13sxtkm13 46rdlfs7as5 11puoo0mn68 frre07o94k 54dgmugadk1 jyw0s4scds 9fj99lcgl31", [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 10 1 45 202 :=
  .split 0 (.split 1 (.leaf 0 (trigIndices 45 "10 0 1 2 3 4 5 6 7 10 9 a b c d e f @g,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @g,a @7,6 @6,3 @5,4 @4,3 @j,3")) (.split 2 (.leaf 0 (trigIndices 45 "10 9 1 2 3 4 5 6 7 0 9 a b c d e f 10 @8,6 0 @n,5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 4 5 3 5 4 @8,a @n,6 @6,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "10 9 a 2 3 4 5 6 7 0 1 a b c d e f 0 9 @8,5 @o,3 @7,3 0 1 @t,3 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,3 4 5 3 5 4 @8,a @7,4 0 0 @t,3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "10 9 a b 3 4 5 6 7 0 1 2 b c d e f 0 1 a @8,4 0 @o,3 c d @u,4 c @q,3 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 1 5 3 5 4 @8,3 4 @8,6 @7,4 @6,5 @q,3 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "10 9 a b c 4 5 6 7 0 1 2 3 c d e f @8,3 b @8,3 0 1 @o,3 d 0 @u,4 @z,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,4 5 @8,5 @o,3 5 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "10 9 a b c d 5 6 7 0 1 2 3 4 d e f @8,4 c d e @7,3 @o,3 0 1 @u,3 0 @z,3 @13,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 1 0 @1,3 1 2 2 5 4 @8,5 3 @8,4 1 @o,3 @u,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "10 9 a b c d e 6 7 0 1 2 3 4 5 e f @8,5 d e @7,4 c d @6,3 b c 0 1 a b 0 9 a 10 9 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 1 2 2 1 @9,4 @8,3 @h,4 1 2 3 5 @6,3 5 3 @z,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "10 9 a b c d e f 7 0 1 2 3 4 5 6 f @8,6 e @7,5 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 1 2 2 1 @8,8 @h,3 @7,3 5 @6,4 3 @5,3 @9,3 @z,4")) (.split 9 (.leaf 0 (trigIndices 45 "10 9 a b c d e f 11 0 1 2 3 4 5 6 7 @8,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 1 2 2 1 @8,b @7,6 @6,3 @5,4 @4,3 @j,3")) (.split 0 (.leaf 0 (trigIndices 45 "1r 1p 1n 15 16 17 18 19 1a y 1b 1j 1k 1l 2j 2k 2l @8,7 @7,6 @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 1 2 8 7 a @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1w 1q 1n 15 16 17 18 19 1a 12 13 14 1y 1z 23 24 2i y 1b 1j 1k 1l 2j 2k @7,6 @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 6 9 3 5 4 @8,3 1 2 8 7 a @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "1w 1v 1n 15 16 17 18 19 1a 1m z 14 1y 1z 23 24 2i 12 13 @8,5 y 1b 1j 1k 1l 2j @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 6 9 3 5 4 @8,a 1 2 8 7 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1w 1v 1c 15 16 17 18 19 1a 1m 1o 14 1y 1z 23 24 2i 1m z @8,5 12 13 @7,4 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 4 7 8 2 1 0 @1,3 6 9 3 5 4 @8,a @7,4 0 0 1 2 8 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1w 1v 1c 1d 16 17 18 19 1a 1m 1o 1j 1y 1z 23 24 2i 1m 1o 14 @8,4 1m z @7,4 12 13 @6,3 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 4 5 8 2 1 0 @1,3 1 9 3 5 4 @8,3 6 @8,6 @7,4 @6,5 @q,3 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1w 1v 1c 1d 1e 17 18 19 1a 1m 1o 1j 1k 1z 23 24 2i @8,3 1y @8,3 1m 1o 14 @7,3 1m z @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,4 9 @8,5 6 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1w 1v 1c 1d 1e 1f 18 19 1a 1m 1o 1j 1k 1l 23 24 2i @8,4 1z 23 24 @7,3 1y 1z 23 1m 1o 14 1y 1z 1m z 14 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 4 5 3 9 1 0 @1,3 1 2 8 5 4 @8,5 3 @8,4 1 9 3 5 0 0 6 9 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1w 1v 1c 1d 1e 1f 1g 19 1a 1m 1o 1j 1k 1l 2j 24 2i @8,5 23 24 @7,4 1z 23 @6,3 1y 1z 1m 1o 14 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 1 2 8 7 4 @8,6 5 @8,3 1 2 3 5 @6,3 9 3 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1w 1v 1t k l m n o 1a 1m 1o 1s t u v w 2m @8,7 @7,6 @6,5 @5,4 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3"))))))))))))))))))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "0 9 1 2 3 4 5 6 7 10 0 @9,6 10 9 a b c d e @e,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 @9,9 4 5 3 5 4 @e,8 @6,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "0 9 a 2 3 4 5 6 7 10 9 1 @9,5 @h,3 b c d e 10 @7,5 0 @k,4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,4 @9,7 4 5 3 5 4 @7,6 @k,5 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "0 9 a b 3 4 5 6 7 10 9 a 2 @9,4 0 1 a b c d e @o,4 c d @l,3 b c 0 1 2 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 4 1 @9,6 4 5 3 5 4 @7,6 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 9 a b c 4 5 6 7 10 @9,3 3 @9,3 0 1 2 b c d e 0 1 @o,3 d @u,5 @q,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 2 @9,5 1 5 3 5 4 @o,5 5 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "0 9 a b c d 5 6 7 10 @9,4 4 5 6 0 1 2 3 c d e @7,3 @o,3 0 1 @l,3 @z,4 @u,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 1 0 @1,3 @9,3 2 @9,4 1 2 3 5 4 @7,3 @o,3 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 9 a b c d e 6 7 10 @9,5 5 6 0 1 2 3 4 d e @7,4 c d @6,3 b c 0 1 a b @13,3 10 9 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,4 1 @8,3 1 2 2 @h,4 1 2 3 5 @6,3 5 3 @q,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 9 a b c d e f 7 10 @9,6 6 0 1 2 3 4 5 e @7,5 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 1 2 2 1 @8,3 @7,3 5 @6,4 3 @5,3 @9,3 @q,4")) (.split 9 (.leaf 0 (trigIndices 45 "0 9 a b c d e f 11 10 @9,7 0 1 2 3 4 5 6 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 1 2 2 1 @7,9 @6,3 @5,4 @4,3 @j,3")) (.split 0 (.split 1 (.leaf 0 (trigIndices 45 "12 0 1 2 3 4 5 6 7 1r i j k l m n o @g,7 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 a 7 8 9 6 @g,a @7,6 @6,3 @5,4 @4,3 @j,3")) (.leaf 0 (trigIndices 45 "12 1q 1n 15 16 17 18 19 1a 1w 1i 1c 1d 1e 1f 1g 1h y 1b 1j 1k 1l 2j 2k @7,6 @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 4 5 3 9 6 @8,3 1 2 8 7 a @7,6 @6,5 @5,4 @4,3 @q,3"))) (.split 1 (.leaf 0 (trigIndices 45 "1m 1q 1n 15 16 17 18 19 1a 1r 1p @9,6 y 1b 1j 1k 1l 2j 2k @7,6 @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 @9,8 1 2 8 7 a @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "1m 1v 1n 15 16 17 18 19 1a 1w 1q @9,6 12 13 14 1y 1z 23 24 y 1b 1j 1k 1l 2j @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 @9,8 6 9 3 5 4 0 0 1 2 8 7 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1v 1c 15 16 17 18 19 1a 1w 1v 1n @9,5 1m z 14 1y 1z 23 24 12 13 @7,4 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 4 7 8 2 1 0 @1,3 a @9,7 6 9 3 5 4 @7,6 0 0 1 2 8 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1v 1c 1d 16 17 18 19 1a 1w 1v 1c 15 @9,4 1m 1o 14 1y 1z 23 24 1m z @7,4 12 13 @6,3 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 4 5 8 2 1 0 @1,3 4 7 @9,6 6 9 3 5 4 @7,6 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1v 1c 1d 1e 17 18 19 1a 1w @9,3 16 @9,3 1m 1o 1j 1y 1z 23 24 1m 1o 14 @7,3 1m z @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 8 @9,5 1 9 3 5 4 0 0 6 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1v 1c 1d 1e 1f 18 19 1a 1w @9,4 17 18 19 1m 1o 1j 1k 1z 23 24 @7,3 1y 1z 23 1m 1o 14 1y 1z 1m z 14 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 4 5 3 9 1 0 @1,3 @9,3 2 @9,4 1 2 3 5 4 @7,3 9 3 5 0 0 6 9 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1v 1c 1d 1e 1f 1g 19 1a 1w @9,5 18 19 1m 1o 1j 1k 1l 23 24 @7,4 1z 23 @6,3 1y 1z 1m 1o 14 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 @9,4 1 @8,3 1 2 8 5 4 @7,4 3 5 @6,3 9 3 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1v 1t k l m n o 1a 1w @9,6 1u 1m 1o 1s t u v w @7,6 @6,5 @5,4 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3")))))))))))))))))) (.split 2 (.split 3 (.leaf 0 (trigIndices 45 "0 1 a 2 3 4 5 6 7 0 9 1 @9,5 10 0 @8,5 10 9 a b c d @c,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,4 @9,8 @8,6 4 5 3 5 @c,5 @5,4 @4,3 @p,3")) (.split 4 (.leaf 0 (trigIndices 45 "0 1 a b 3 4 5 6 7 0 9 a 2 @9,4 10 9 1 @8,4 @f,3 b c d 10 @6,4 0 @h,3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 2 2 1 0 @1,3 4 1 @9,7 @8,6 4 5 3 5 @6,5 @h,4 @4,3 @p,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 1 a b c 4 5 6 7 0 9 a b 3 @9,3 10 9 a 2 @8,3 @o,5 d @l,4 c @i,3 b 0 1 2 0 1 0") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 2 @9,5 4 1 @8,5 @o,3 5 @6,5 @5,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 a b c d 5 6 7 0 9 @9,3 4 5 6 10 @8,3 3 4 5 0 1 2 @o,3 @u,5 @q,4 @m,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 1 0 @1,3 @9,3 2 @9,4 4 5 2 @8,4 1 @o,3 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 a b c d e 6 7 0 9 @9,4 5 6 10 @8,4 4 5 0 1 2 3 c d @6,3 b c @z,4 @u,3 10 9 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 1 2 3 5 @6,3 5 3 @i,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 a b c d e f 7 0 9 @9,5 6 10 @8,5 5 0 1 2 3 4 d @6,4 c @5,3 b @13,3 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 @8,4 1 0 0 1 2 2 5 @6,4 3 @5,3 @9,3 @q,4")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 a b c d e f 11 0 9 @9,6 10 @8,6 0 1 2 3 4 5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 @8,7 1 2 2 1 @6,5 @5,4 @4,3 @q,3")) (.split 0 (.split 1 (.leaf 0 (trigIndices 45 "12 9 1 2 3 4 5 6 7 12 i j k l m n o 10 9 a b c d e 0 @n,5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 a 7 8 9 6 @8,3 4 5 3 5 4 @n,8 @6,3 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "12 r 1 2 3 4 5 6 7 1m i j k l m n o 1r @8,6 0 @n,5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 0 a 7 8 9 6 @8,a @n,6 @6,3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "12 z 1n 15 16 17 18 19 1a 1m 1v 1c 1d 1e 1f 1g 1h 1w 1i @8,5 y 1b 1j 1k 1l 2j @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 4 5 3 9 6 @8,a 1 2 8 7 @6,5 @5,4 @4,3 @q,3")))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "1m r 1 2 3 4 5 6 7 12 0 @9,6 1r i j k l m n @e,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 0 1 2 2 1 @7,3 @9,9 a 7 8 9 6 @e,8 @6,3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m z 1n 15 16 17 18 19 1a 12 1q @9,6 1w 1i 1c 1d 1e 1f 1g y 1b 1j 1k 1l 2j @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 @9,8 4 5 3 9 6 0 0 1 2 8 7 @6,5 @5,4 @4,3 @q,3"))) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 1n 15 16 17 18 19 1a 1m 1q @9,6 1r 1p @8,5 y 1b 1j 1k 1l 2j @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 @9,8 @8,7 1 2 8 7 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1c 15 16 17 18 19 1a 1m 1v 1n @9,5 1w 1q @8,5 12 13 14 1y 1z 23 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 4 7 8 2 1 0 @1,3 a @9,7 @8,7 6 9 3 5 0 0 1 2 8 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1c 1d 16 17 18 19 1a 1m 1v 1c 15 @9,4 1w 1v 1n @8,4 1m z 14 1y 1z 23 12 13 @6,3 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 4 5 8 2 1 0 @1,3 4 7 @9,6 a @8,6 6 9 3 5 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1c 1d 1e 17 18 19 1a 1m 1v 1c 1d 16 @9,3 1w 1v 1c 15 @8,3 1m 1o 14 1y 1z 23 1m z @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 8 @9,5 4 7 @8,5 6 9 3 5 @6,5 @5,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1c 1d 1e 1f 18 19 1a 1m 1v @9,3 17 18 19 1w @8,3 16 17 18 1m 1o 1j 1y 1z 23 1m 1o 14 1y 1z 1m z 14 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 4 5 3 9 1 0 @1,3 @9,3 2 @9,4 4 5 8 @8,4 1 9 3 5 0 0 6 9 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1c 1d 1e 1f 1g 19 1a 1m 1v @9,4 18 19 1w @8,4 17 18 1m 1o 1j 1k 1z 23 @6,3 1y 1z 1m 1o 14 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 @9,4 1 @8,6 2 @8,3 1 2 3 5 @6,3 9 3 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1t k l m n o 1a 1m 1v @9,5 1u 1w @8,6 1m 1o 1s t u v @6,5 @5,4 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3"))))))))))))))))) (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "0 1 2 b 3 4 5 6 7 0 1 a 2 @9,4 0 9 1 @8,4 10 @p,3 3 4 10 9 a b c @a,4 @4,3 0 1 0") (curvatureValues 45 "0 0 1 5 2 2 1 0 @1,3 4 1 @9,7 @8,7 @7,3 @l,3 5 3 @a,4 @4,3 @i,3")) (.split 5 (.leaf 0 (trigIndices 45 "0 1 2 b c 4 5 6 7 0 1 a b 3 @9,3 0 9 a 2 @8,3 10 9 1 @7,3 @d,3 b c 10 @5,3 @13,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 5 2 @9,5 4 1 @8,6 @7,3 @l,4 3 @5,4 @e,3 @i,3")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 2 b c d 5 6 7 0 1 a b c 4 5 6 0 9 a b 3 4 5 10 9 a 2 3 4 @l,5 @i,4 @f,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 5 1 0 @1,3 4 5 3 2 @9,4 4 5 2 @8,4 4 1 2 2 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 b c d e 6 7 0 1 a @9,3 5 6 0 9 @8,3 4 5 10 @7,3 3 4 @u,5 @q,4 @m,3 10 9 0") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,3 1 @8,6 2 @8,3 4 5 2 2 @u,5 @b,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 b c d e f 7 0 1 a @9,4 6 0 9 @8,4 5 10 @7,4 4 @u,3 3 c @z,4 @u,3 0 9 10") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,7 @8,4 1 @7,5 2 @u,3 2 3 @z,4 @f,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 b c d e f 11 0 1 a @9,5 0 9 @8,5 10 @7,5 @u,3 3 4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 1 5 3 5 4 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 2 @5,4 @4,3 @q,3")) (.split 0 (.split 1 (.leaf 0 (trigIndices 45 "12 9 a 2 3 4 5 6 7 12 r j k l m n o 0 9 a b c d e 10 @7,5 0 1 @t,3 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,3 a 7 8 9 6 @8,3 4 5 3 5 4 @7,6 0 0 @t,3 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "12 r a 2 3 4 5 6 7 1m r j k l m n o 12 i @8,5 10 9 a b c d 0 1 @t,3 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,3 a 7 8 9 6 @8,a 4 5 3 5 0 0 @t,3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "12 r s 2 3 4 5 6 7 1m 1 j k l m n o 1m i @8,5 1r @7,5 0 1 @t,3 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 6 1 2 2 1 0 @1,3 a 7 8 9 6 @8,a @7,4 0 0 @t,3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "12 z 14 15 16 17 18 19 1a 1m 1o 1c 1d 1e 1f 1g 1h 1m 1v @8,5 1w 1i @7,4 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 6 7 8 2 1 0 @1,3 4 5 3 9 6 @8,a @7,4 0 0 1 2 8 @5,4 @4,3 @q,3"))))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "1m r a 2 3 4 5 6 7 12 9 1 @9,5 12 i j k l m n 10 9 a b c d 0 @k,4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 1 2 2 1 0 @1,4 @9,7 a 7 8 9 6 @o,3 5 3 5 @k,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m r s 2 3 4 5 6 7 12 r 1 @9,5 1m i j k l m n 1r @7,5 0 @k,4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 6 1 2 2 1 0 @1,4 @9,7 a 7 8 9 6 @7,6 @k,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m z 14 15 16 17 18 19 1a 12 z 1n @9,5 1m 1v 1c 1d 1e 1f 1g 1w 1i @7,4 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 6 7 8 2 1 0 @1,3 a @9,7 4 5 3 9 6 @7,6 0 0 1 2 8 @5,4 @4,3 @q,3")))) (.split 2 (.split 3 (.leaf 0 (trigIndices 45 "1m 1 s 2 3 4 5 6 7 1m r 1 @9,5 12 0 @8,5 1r i j k l m @c,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 6 1 2 2 1 0 @1,4 @9,8 @8,6 a 7 8 9 @c,5 @5,4 @4,3 @p,3")) (.leaf 0 (trigIndices 45 "1m 1o 14 15 16 17 18 19 1a 1m z 1n @9,5 12 1q @8,5 1w 1i 1c 1d 1e 1f y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 6 7 8 2 1 0 @1,3 a @9,7 @8,7 4 5 3 9 0 0 1 2 8 @5,4 @4,3 @q,3"))) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 15 16 17 18 19 1a 1m 1o 1n @9,5 1m 1q @8,5 1r 1p @7,4 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 1 7 8 2 1 0 @1,3 a @9,7 @8,7 @7,4 @u,3 2 8 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1j 1d 16 17 18 19 1a 1m 1o 1c 15 @9,4 1m 1v 1n @8,4 1w 1q @7,4 12 13 14 1y 1z y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 1 5 8 2 1 0 @1,3 4 7 @9,6 a @8,6 @7,4 0 0 6 9 3 @z,3 @9,3 @q,4")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1d 1e 17 18 19 1a 1m 1o 1c 1d 16 @9,3 1m 1v 1c 15 @8,3 1w 1v 1n @7,3 1m z 14 1y 1z 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 5 8 @9,5 4 7 @8,5 a @7,3 0 0 6 9 3 @5,4 @13,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1d 1e 1f 18 19 1a 1m 1o 1c 1d 1e 17 18 19 1m 1v 1c 1d 16 17 18 1w 1v 1c 15 16 17 1m 1o 14 1y 1z 1m z 14 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 1 5 3 9 1 0 @1,3 4 5 3 2 @9,4 4 5 8 @8,4 4 7 8 2 0 0 6 9 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1d 1e 1f 1g 19 1a 1m 1o 1c @9,3 18 19 1m 1v @8,3 17 18 1w @7,3 16 17 @u,3 1y 1z 1m 1o 14 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 1 5 3 9 6 0 @1,3 4 @9,3 1 @8,6 2 @8,3 4 5 8 2 @u,3 9 3 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s k l m n o 1a 1m 1o 1t @9,4 1u 1m 1v @8,5 1w @7,5 @u,3 t u @5,4 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 1 5 3 2 1 0 @1,3 4 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")))))))))))))))) (.split 4 (.split 5 (.leaf 0 (trigIndices 45 "0 1 2 3 c 4 5 6 7 @9,3 b 3 @9,3 0 1 a 2 @8,3 0 9 @p,3 4 10 @v,4 10 9 a b @8,3 0 1 0") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 2 @9,5 4 1 @8,6 @7,3 @6,5 @i,3 5 @8,3 @c,3")) (.split 6 (.leaf 0 (trigIndices 45 "0 1 2 3 c d 5 6 7 @9,3 b c 4 5 6 0 1 a b 3 4 5 0 9 a 2 3 4 10 9 @v,3 @b,3 b 10 9 a 0 1 0") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 1 5 3 2 @9,4 4 5 2 @8,4 4 1 2 2 @m,4 @5,3 4 5 @4,3 @c,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 3 c d e 6 7 @9,3 b c d 5 6 0 1 a b c 4 5 0 9 a b 3 4 10 9 a 2 3 @i,4 @f,3 10 9 0") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 5 3 5 1 @8,3 4 5 3 2 @8,3 4 5 2 2 @6,3 1 @5,4 5 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 3 c d e f 7 @9,3 b @9,3 6 0 1 a @8,3 5 0 9 @7,3 4 10 @6,3 3 @q,4 @m,3 0 9 10") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 5 @9,6 4 @8,3 1 @7,5 2 @6,4 @5,3 1 5 @9,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 3 c d e f 11 @9,3 b @9,4 0 1 a @8,4 0 9 @7,4 10 @6,4 @z,4 @4,3 0 1 0") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "12 13 14 1y 16 17 18 19 1a y 1b 1j 1d 1e 1f 1g 1h y 1b 1c @8,4 y 1i @7,4 h @6,4 @q,3 1k @4,3 y 1b y") (curvatureValues 45 "0 0 6 9 8 2 1 0 @1,3 1 5 3 9 6 @8,3 4 @8,6 @7,4 @6,5 @q,3 2 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1m z 14 1y 16 17 18 19 1a 12 13 14 15 @9,4 y 1b 1c 1d 1e 1f 1g y 1i @7,4 h @6,4 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 6 9 8 2 1 0 @1,3 6 7 @9,6 4 5 3 9 6 @7,6 @6,5 0 0 1 2 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 16 17 18 19 1a 1m z 14 15 @9,4 12 13 1n @8,4 y 1i 1c 1d 1e 1f h @6,4 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 6 9 8 2 1 0 @1,3 6 7 @9,6 a @8,6 4 5 3 9 @6,5 0 0 1 2 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 16 17 18 19 1a 1m 1o 14 15 @9,4 1m z 1n @8,4 12 1p @7,4 h 1i 1c 1d 1e y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 1 9 8 2 1 0 @1,3 6 7 @9,6 a @8,6 @7,4 0 0 4 5 3 @z,3 @9,3 @q,4")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 16 17 18 19 1a @9,3 15 @9,4 1m 1o 1n @8,4 1m 1q @7,4 1r 1p @6,3 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 1 2 8 2 1 0 @1,3 1 7 @9,6 a @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1e 17 18 19 1a @9,3 1d 16 @9,3 1m 1o 1c 15 @8,3 1m 1v 1n @7,3 1w 1q @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 8 @9,5 4 7 @8,5 a @7,3 @6,5 0 0 6 9 @u,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1e 1f 18 19 1a @9,3 1d 1e 17 18 19 1m 1o 1c 1d 16 17 18 1m 1v 1c 15 16 17 1w 1v 1n 15 16 1m z 14 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 1 5 3 2 @9,4 4 5 8 @8,4 4 7 8 2 0 0 a 7 8 0 0 6 9 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1e 1f 1g 19 1a @9,3 1d 1e 1f 18 19 1m 1o 1c 1d 1e 17 18 1m 1v 1c 1d 16 17 1w 1v 1c 15 16 1m 1o 14 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 1 5 3 9 1 @8,3 4 5 3 2 @8,3 4 5 8 2 @6,3 7 8 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t l m n o 1a @9,3 k @9,3 1u 1m 1o 1t @8,4 1m 1v @7,4 1w @6,4 @z,4 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 5 @9,6 4 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3"))))))))))))))) (.split 5 (.split 6 (.leaf 0 (trigIndices 45 "0 1 2 3 4 d 5 6 7 @9,4 c 4 5 6 @8,3 b 3 4 5 0 1 a @p,3 0 9 @m,3 10 @j,3 10 9 a 0 1 0") (curvatureValues 45 "0 0 1 2 2 5 1 0 @1,3 1 2 3 2 @9,4 1 5 2 @8,4 4 @p,3 @m,5 @5,4 @f,3 @7,3")) (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 3 4 d e 6 7 @9,4 c d 5 6 @8,3 b c 4 5 0 1 a b 3 4 0 9 a 2 3 10 9 1 2 @9,3 10 9 0") (curvatureValues 45 "0 0 1 2 2 5 4 0 @1,3 1 2 3 5 1 @8,4 5 3 2 @8,3 4 5 2 2 @6,3 1 @5,3 0 @f,4 @7,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 3 4 d e f 7 @9,4 c d e 6 @8,3 b c d 5 0 1 a b c 4 0 9 a b 3 10 9 a 2 @f,3 0 9 10") (curvatureValues 45 "0 0 1 2 2 5 4 0 @1,3 1 2 3 @9,5 1 5 3 5 1 0 0 4 5 3 2 @6,4 @5,4 @f,4 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 3 4 d e f 11 @9,4 c @9,3 @8,3 b @8,3 0 1 a @7,3 0 9 @6,3 10 @5,3 @m,3 0 1 0") (curvatureValues 45 "0 0 1 2 2 5 4 0 @1,3 1 2 3 @9,5 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "12 13 14 1y 1z 17 18 19 1a y 1b 1j 1k 1e 1f 1g 1h @8,3 1d @8,3 y 1b 1c @7,3 y 1i @6,3 h @5,3 @m,3 y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 2 3 9 6 @8,4 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1m z 14 1y 1z 17 18 19 1a 12 13 14 1y 16 @9,3 y 1b 1j 1d 1e 1f 1g y 1b 1c @7,3 y 1i @6,3 h @5,3 @m,3 y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 9 8 @9,5 1 5 3 9 6 0 0 4 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1z 17 18 19 1a 1m z 14 1y 16 @9,3 12 13 14 15 @8,3 y 1b 1c 1d 1e 1f y 1i @6,3 h @5,3 y 1b 1j y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 9 8 @9,5 6 7 @8,5 4 5 3 9 @6,5 @5,4 0 0 @q,4")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 17 18 19 1a 1m 1o 14 1y 16 @9,3 1m z 14 15 @8,3 12 13 1n @7,3 y 1i 1c 1d 1e h @5,3 y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 9 8 @9,5 6 7 @8,5 a @7,3 0 0 4 5 3 @5,4 @13,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 17 18 19 1a @9,3 1y 16 @9,3 1m 1o 14 15 @8,3 1m z 1n @7,3 12 1p @6,3 h 1i 1c 1d y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 9 8 @9,5 6 7 @8,5 a @7,3 @6,5 0 0 4 5 @u,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 17 18 19 1a @9,4 16 @9,3 @8,3 15 @8,3 1m 1o 1n @7,3 1m 1q @6,3 1r 1p 1n 15 y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 2 8 2 1 0 @1,3 @9,8 1 7 @8,5 a @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 1f 18 19 1a @9,4 1e 17 18 19 @8,3 1d 16 17 18 1m 1o 1c 15 16 17 1m 1v 1n 15 16 1w 1q 1n 15 12 13 14 y 1b y") (curvatureValues 45 "0 0 1 2 8 9 1 0 @1,3 1 2 3 2 @9,4 1 5 8 @8,4 4 7 8 2 0 0 a 7 8 @5,4 0 0 6 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 1f 1g 19 1a @9,4 1e 1f 18 19 @8,3 1d 1e 17 18 1m 1o 1c 1d 16 17 1m 1v 1c 15 16 1w 1v 1n 15 1m z 14 12 13 y") (curvatureValues 45 "0 0 1 2 8 9 6 0 @1,3 1 2 3 9 1 @8,4 5 3 2 @8,3 4 5 8 2 @6,3 7 8 0 0 a 7 0 0 @z,4")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u m n o 1a @9,4 l m n 1u @8,3 k @8,3 1m 1o 1t @7,3 1m 1v @6,3 1w @5,3 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 5 @8,5 4 @7,3 @6,5 @5,4 @m,3 @q,3")))))))))))))) (.split 6 (.split 7 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 e 6 7 @9,5 d 5 6 @8,4 c 4 5 @7,3 b 3 4 0 1 a 2 3 0 9 1 2 10 0 1 10 9 0") (curvatureValues 45 "0 0 1 2 2 1 4 0 @1,3 @9,3 5 1 @8,5 3 2 @8,3 1 5 2 2 0 0 4 1 @5,3 0 @n,4 @1,3")) (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 e f 7 @9,5 d e 6 @8,4 c d 5 @7,3 b c 4 0 1 a b 3 0 9 a 2 10 9 1 0 9 10") (curvatureValues 45 "0 0 1 2 2 1 4 0 @1,3 @9,3 5 @9,4 1 2 3 5 1 @7,3 5 3 2 0 0 4 5 @5,4 @f,3 @1,4")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 e f 11 @9,5 d e f @8,4 c d e @7,3 b c d 0 1 a b c 0 9 a b 10 9 a 0 1 0") (curvatureValues 45 "0 0 1 2 2 1 4 0 @1,3 @9,3 5 @9,4 1 2 3 @8,4 1 5 3 5 0 0 4 5 3 @5,4 @4,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "12 13 14 1y 1z 23 18 19 1a y 1b 1j 1k 1l 1f 1g 1h @8,4 1e 1f 1g @7,3 1d 1e 1f y 1b 1c 1d 1e y 1i 1c 1d h 1i 1c y 1b y") (curvatureValues 45 "0 0 6 9 3 5 1 0 @1,3 1 2 8 9 6 @8,5 3 @8,4 1 5 3 9 0 0 4 5 3 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1m z 14 1y 1z 23 18 19 1a 12 13 @9,3 17 18 19 y 1b 1j 1k 1e 1f 1g @7,3 1d 1e 1f y 1b 1c 1d 1e y 1i 1c 1d h 1i 1c y 1b y") (curvatureValues 45 "0 0 6 9 3 5 1 0 @1,3 @9,3 2 @9,4 1 2 3 9 6 @7,3 5 3 9 0 0 4 5 3 @5,4 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1z 23 18 19 1a 1m z @9,3 17 18 19 12 13 14 1y 16 17 18 y 1b 1j 1d 1e 1f y 1b 1c 1d 1e y 1i 1c 1d h 1i 1c y 1b y") (curvatureValues 45 "0 0 6 9 3 5 1 0 @1,3 @9,3 2 @9,4 6 9 8 @8,4 1 5 3 9 0 0 4 5 3 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 18 19 1a 1m 1o 14 1y 1z 17 18 19 1m z 14 1y 16 17 18 12 13 14 15 16 17 y 1b 1c 1d 1e y 1i 1c 1d h 1i 1c y 1b y") (curvatureValues 45 "0 0 1 9 3 5 1 0 @1,3 6 9 3 2 @9,4 6 9 8 @8,4 6 7 8 2 0 0 4 5 3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 18 19 1a @9,3 1y 1z 17 18 19 1m 1o 14 1y 16 17 18 1m z 14 15 16 17 12 13 1n 15 16 y 1i 1c 1d h 1i 1c y 1b y") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 1 9 3 2 @9,4 6 9 8 @8,4 6 7 8 2 0 0 a 7 8 0 0 4 5 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 18 19 1a @9,4 1z 17 18 19 @8,3 1y 16 17 18 1m 1o 14 15 16 17 1m z 1n 15 16 12 1p 1n 15 h 1i 1c y 1b y") (curvatureValues 45 "0 0 1 2 8 5 1 0 @1,3 1 2 3 2 @9,4 1 9 8 @8,4 6 7 8 2 0 0 a 7 8 @5,4 0 0 4 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 18 19 1a @9,5 17 18 19 @8,4 16 17 18 @7,3 15 16 17 1m 1o 1n 15 16 1m 1q 1n 15 1r 1p 1n y 1b y") (curvatureValues 45 "0 0 1 2 8 7 1 0 @1,3 @9,3 2 @9,4 @8,7 1 7 8 2 0 0 a 7 8 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 1g 19 1a @9,5 1f 18 19 @8,4 1e 17 18 @7,3 1d 16 17 1m 1o 1c 15 16 1m 1v 1n 15 1w 1q 1n 12 13 y") (curvatureValues 45 "0 0 1 2 8 7 6 0 @1,3 @9,3 9 1 @8,5 3 2 @8,3 1 5 8 2 0 0 4 7 8 0 0 a 7 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u v n o 1a @9,5 m n 1u @8,4 l m n @7,3 k l m 1m 1o 1t k l 1m 1v 1t k 1w 1v j 1m 29 y") (curvatureValues 45 "0 0 1 2 3 5 1 0 @1,3 @9,3 2 @9,4 @8,7 1 5 3 2 0 0 4 5 3 @5,4 @4,3 @q,3"))))))))))))) (.split 7 (.split 8 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 6 f 7 @9,6 e 6 @8,5 d 5 @7,4 c 4 @6,3 b 3 0 1 a 2 0 9 1 10 0 10") (curvatureValues 45 "0 0 1 2 2 1 0 @1,4 @9,4 4 @8,6 5 @i,3 1 2 3 2 @6,3 5 @5,3 4 @x,6 0")) (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 6 f 11 @9,6 e f @8,5 d e @7,4 c d @6,3 b c 0 1 a b 0 9 a 10 9 0") (curvatureValues 45 "0 0 1 2 2 1 0 @1,4 @9,4 4 @8,6 5 @8,3 1 2 3 5 @6,3 5 3 0 0 4 @9,3 @q,4")) (.split 0 (.leaf 0 (trigIndices 45 "12 13 14 1y 1z 23 24 19 1a y 1b 1j 1k 1l 2j 1g 1h @8,5 1f 1g @7,4 1e 1f @6,3 1d 1e y 1b 1c 1d y 1i 1c h 1i y") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 1 2 8 7 6 @8,6 9 @8,3 1 2 3 9 @6,3 5 3 0 0 4 5 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1m z 14 1y 1z 23 24 19 1a 12 13 @9,4 18 19 y 1b 1j 1k 1l 1f 1g @7,4 1e 1f @6,3 1d 1e y 1b 1c 1d y 1i 1c h 1i y") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 @9,4 1 @8,3 1 2 8 9 6 @7,4 3 9 @6,3 5 3 0 0 4 5 @4,3 @q,3")) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1z 23 24 19 1a 1m z @9,4 18 19 12 13 @8,3 17 18 y 1b 1j 1k 1e 1f @6,3 1d 1e y 1b 1c 1d y 1i 1c h 1i y") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 1 2 3 9 @6,3 5 3 0 0 4 5 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 24 19 1a 1m 1o 14 @9,3 18 19 1m z @8,3 17 18 12 13 14 1y 16 17 y 1b 1j 1d 1e y 1b 1c 1d y 1i 1c h 1i y") (curvatureValues 45 "0 0 1 9 3 5 4 0 @1,3 6 @9,3 1 @8,6 2 @8,3 6 9 8 2 @u,3 5 3 0 0 4 5 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 24 19 1a @9,3 1y 1z 23 18 19 1m 1o 14 1y 1z 17 18 1m z 14 1y 16 17 12 13 14 15 16 y 1b 1c 1d y 1i 1c h 1i y") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 9 3 5 1 @8,3 6 9 3 2 @8,3 6 9 8 2 @6,3 7 8 0 0 4 5 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 24 19 1a @9,4 1z 23 18 19 @8,3 1y 1z 17 18 1m 1o 14 1y 16 17 1m z 14 15 16 12 13 1n 15 y 1i 1c h 1i y") (curvatureValues 45 "0 0 1 2 8 5 4 0 @1,3 1 2 3 5 1 @8,4 9 3 2 @8,3 6 9 8 2 @6,3 7 8 0 0 a 7 0 0 @z,4")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 24 19 1a @9,5 23 18 19 @8,4 1z 17 18 @7,3 1y 16 17 1m 1o 14 15 16 1m z 1n 15 12 1p 1n h 1i y") (curvatureValues 45 "0 0 1 2 8 7 4 0 @1,3 @9,3 5 1 @8,5 3 2 @8,3 1 9 8 2 0 0 6 7 8 0 0 a 7 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 2k 19 1a @9,6 18 19 @8,5 17 18 @7,4 16 17 @6,3 15 16 1m 1o 1n 15 1m 1q 1n 1r 1p y") (curvatureValues 45 "0 0 1 2 8 7 a 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 7 8 0 0 a 7 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u v w o 1a @9,6 n 1u @8,5 m n @7,4 l m @6,3 k l 1m 1o 1t k 1m 1v j 1w 1x y") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 5 3 0 0 4 5 @4,3 @q,3")))))))))))) (.split 8 (.split 9 (.leaf 0 (trigIndices 45 "0 1 2 3 4 5 6 7 11 @9,7 f @8,6 e @7,5 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 1 2 2 1 0 @1,4 @9,8 @8,4 4 @7,5 5 @6,4 3 @5,3 @9,3 @i,3 0")) (.split 0 (.split 1 (.leaf 0 (trigIndices 45 "12 9 a b c d e f 7 12 r s t u v w o 0 1 2 3 4 5 e @7,5 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 6 9 8 7 a @8,3 1 2 2 1 @h,3 @7,3 5 @6,4 3 @5,3 @9,3 @z,4")) (.split 2 (.leaf 0 (trigIndices 45 "12 r a b c d e f 7 1m r s t u v w o 12 @8,5 n 0 1 2 3 4 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 6 9 8 7 a @8,7 6 0 0 1 2 2 5 @6,4 3 @5,3 @9,3 @z,4")) (.split 3 (.leaf 0 (trigIndices 45 "12 r s b c d e f 7 1m 1 s t u v w o 1m r @8,4 n @o,3 t u m 0 1 2 3 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 6 5 3 5 4 0 @1,3 6 9 8 7 a @8,7 6 @7,5 9 0 0 1 2 3 @5,3 5 0 0 @z,4")) (.split 4 (.leaf 0 (trigIndices 45 "12 r s t c d e f 7 1m 1 2 t u v w o 1m 1 s @8,3 n 1m @o,3 u m @u,4 l 0 1 2 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 1 9 8 7 a @8,3 6 @8,3 6 @7,5 9 @6,5 @q,3 5 0 0 @z,4")) (.split 5 (.leaf 0 (trigIndices 45 "12 r s t u d e f 7 1m 1 2 3 u v w o @8,3 t u v n 1m 1 @o,3 m 1m @u,3 l @z,3 k 0 1 a 0 9 10") (curvatureValues 45 "0 0 6 9 8 5 4 0 @1,3 1 2 8 7 a @8,4 9 8 7 6 @o,5 9 @6,5 @5,3 7 0 0 @z,4")) (.leaf 0 (trigIndices 45 "12 z 14 1y 1z 23 24 2i 1a 1m 1o 1j 1k 1l 2j 2k 1h @8,6 1g @7,5 1f @6,4 1e 1m 1b 1j 1d y 1b 1c y 1i h") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 1 2 8 7 a @8,7 6 @7,5 9 @6,4 3 @5,3 5 0 0 @z,4"))))))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "1m r a b c d e f 7 12 9 @9,5 6 12 r s t u v n 0 1 2 3 4 d @6,4 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 6 9 8 7 6 0 0 1 2 2 5 @6,4 3 @5,3 @9,3 @q,4")) (.split 3 (.leaf 0 (trigIndices 45 "1m r s b c d e f 7 12 r a @9,4 6 @h,3 t u v n 12 @7,4 m 0 1 2 3 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 6 5 3 5 4 0 @1,3 4 @9,7 6 9 8 7 6 @7,5 9 0 0 1 2 3 @5,3 5 @u,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m r s t c d e f 7 12 r s b @9,3 6 1m 1 s t u v n @o,4 u m @l,3 t l 0 1 2 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 6 5 @9,6 6 9 8 7 6 @7,5 9 @6,5 0 0 1 5 0 0 @q,4")) (.leaf 0 (trigIndices 45 "1m z 14 1y 1z 23 24 2i 1a 12 @9,6 19 1m 1o 1j 1k 1l 2j 1g @7,5 1f 1m 1b 1j 1k 1e y 1b 1j 1d y 1b 1c y 1i h") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 @9,8 1 2 8 7 6 @7,5 9 @6,4 3 @5,3 5 0 0 @q,4"))))) (.split 2 (.split 3 (.leaf 0 (trigIndices 45 "1m 1 s b c d e f 7 1m r a @9,4 6 12 9 @8,4 5 12 r s t u m 0 1 2 3 c @5,3 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 6 5 3 5 4 0 @1,3 4 @9,7 @8,4 1 @o,3 9 8 9 0 0 1 2 3 @5,3 5 @m,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1 s t c d e f 7 1m r s b @9,3 6 12 r a @8,3 5 @f,3 t u m 12 @6,3 l 0 1 2 b 0 1 a 0 9 10") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 6 5 @9,6 4 @8,3 1 @o,4 8 9 @6,5 0 0 1 5 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1z 23 24 2i 1a 1m z @9,5 19 12 @8,5 18 1m 1o 1j 1k 1l 1f 1m 1b 1j 1k 1e y 1b 1j 1d y 1b 1c y 1i h") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 @9,8 @8,4 1 0 0 1 2 8 9 @6,4 3 @5,3 5 0 0 @q,4")))) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 24 2i 1a 1m 1o 14 @9,4 19 1m z @8,4 18 12 13 @7,3 17 y 1b 1j 1k 1e @5,3 1d y 1b 1c y 1i h") (curvatureValues 45 "0 0 1 9 3 5 4 0 @1,3 6 @9,7 @8,4 1 @7,5 2 @u,3 2 3 @5,3 5 0 0 @q,4")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 24 2i 1a @9,3 1y @9,3 19 1m 1o 14 @8,3 18 1m z @7,3 17 12 13 14 1y 16 y 1b 1j 1d y 1b 1c y 1i h") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 9 @9,6 6 @8,3 1 @7,5 2 @6,4 8 @q,3 5 0 0 @q,4")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 24 2i 1a @9,4 1z 23 24 19 @8,3 1y 1z 23 18 1m 1o 14 1y 1z 17 1m z 14 1y 16 12 13 14 15 y 1b 1c y 1i h") (curvatureValues 45 "0 0 1 2 8 5 4 0 @1,3 1 2 3 @9,5 1 9 3 5 1 0 0 6 9 3 2 @6,4 8 @5,3 7 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 24 2i 1a @9,5 23 24 19 @8,4 1z 23 18 @7,3 1y 1z 17 1m 1o 14 1y 16 1m z 14 15 12 13 1n y 1i h") (curvatureValues 45 "0 0 1 2 8 7 4 0 @1,3 @9,3 5 @9,4 1 2 3 5 1 @7,3 9 3 2 0 0 6 9 8 @5,3 7 0 0 a @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 2k 2i 1a @9,6 24 19 @8,5 23 18 @7,4 1z 17 @6,3 1y 16 1m 1o 14 15 1m z 1n 12 1p h") (curvatureValues 45 "0 0 1 2 8 7 a 0 @1,3 @9,4 4 @8,6 5 1 @7,4 3 2 @6,3 9 8 0 0 6 7 0 0 @z,4")) (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 2k 2l 1a @9,7 19 @8,6 18 @7,5 17 @6,4 16 @5,3 15 1m 1o 1n 1m 1q 1r") (curvatureValues 45 "0 0 1 2 8 7 a 0 @1,3 @9,8 @8,4 1 @7,5 2 @6,5 @5,3 7 0 0 @q,4")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u v w 2m 1a @9,7 1u @8,6 n @7,5 m @6,4 l @5,3 k 1m 1o 1t 1m 1v 1w") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,8 @8,4 1 @7,5 2 @6,5 @5,3 5 0 0 @q,4")))))))))))) (.split 9 (.split 0 (.split 1 (.leaf 0 (trigIndices 45 "12 9 a b c d e f 11 12 r s t u v w x 0 1 2 3 4 5 6 @7,6 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 6 9 8 7 a @8,3 1 2 2 1 @7,9 @6,3 @5,4 @4,3 @j,3")) (.split 2 (.leaf 0 (trigIndices 45 "12 r a b c d e f 11 1m r s t u v w x 12 @8,6 0 1 2 3 4 5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 6 9 8 7 a @8,a 1 2 2 1 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "12 r s b c d e f 11 1m 1 s t u v w x 1m r @8,5 @o,3 @7,3 0 1 2 3 4 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 6 5 3 5 4 0 @1,3 6 9 8 7 a @8,a @7,4 0 0 1 2 2 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "12 r s t c d e f 11 1m 1 2 t u v w x 1m 1 s @8,4 1m @o,3 u v @u,4 u 0 1 2 3 @4,3 0 1 0") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 1 9 8 7 a @8,3 6 @8,6 @7,4 @6,5 @q,3 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "12 z 14 1y 1z 23 24 2i 20 1m 1o 1j 1k 1l 2j 2k 2l @8,7 @7,6 1m 1b @6,3 y @5,3 @4,3 y 1b y") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 1 2 8 7 a @8,a @7,4 @6,5 @5,4 @4,3 @q,3")))))) (.split 1 (.split 2 (.leaf 0 (trigIndices 45 "1m r a b c d e f 11 12 9 @9,6 12 r s t u v w 0 1 2 3 4 5 @6,5 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 4 5 3 5 4 0 @1,3 @9,8 6 9 8 7 a 0 0 1 2 2 1 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m z 14 1y 1z 23 24 2i 20 12 @9,7 1m 1b 1j 1k 1l 2j 2k y @7,5 @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 @9,8 1 2 8 7 a @7,6 @6,5 @5,4 @4,3 @q,3"))) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1z 23 24 2i 20 1m z @9,6 12 13 @8,5 y 1b 1j 1k 1l 2j @6,5 @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 6 9 3 5 4 0 @1,3 @9,8 @8,7 1 2 8 7 @6,5 @5,4 @4,3 @q,3")) (.split 3 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 24 2i 20 1m 1o 14 @9,5 1m z @8,5 12 13 @7,4 y 1b 1j 1k 1l @5,4 @4,3 y 1b y") (curvatureValues 45 "0 0 1 9 3 5 4 0 @1,3 6 @9,7 @8,7 @7,4 @u,3 2 8 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 24 2i 20 @9,3 1y @9,4 1m 1o 14 @8,4 1m z @7,4 12 13 @6,3 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 9 @9,6 6 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 24 2i 20 @9,4 1z @9,3 @8,3 1y @8,3 1m 1o 14 @7,3 1m z @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 2 8 5 4 0 @1,3 1 2 3 @9,5 1 9 @8,5 6 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 24 2i 20 @9,5 23 24 2i @8,4 1z 23 24 @7,3 1y 1z 23 1m 1o 14 1y 1z 1m z 14 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 1 2 8 7 4 0 @1,3 @9,3 5 @9,4 1 2 3 @8,4 1 9 3 5 0 0 6 9 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 2k 2i 20 @9,6 24 2i @8,5 23 24 @7,4 1z 23 @6,3 1y 1z 1m 1o 14 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 1 2 8 7 a 0 @1,3 @9,4 4 @8,6 5 @8,3 1 2 3 5 @6,3 9 3 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u v w x 20 @9,7 2m @8,7 @7,6 @6,5 @5,4 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))))))) (.split 0 (.split 1 (.split 2 (.split 3 (.leaf 0 (trigIndices 45 "12 9 j 2 3 4 5 6 7 @9,3 k l m n o 12 9 a b c d e 12 r s t u v 0 1 @t,3 @5,4 @4,3 0 1 0") (curvatureValues 45 "0 0 a 1 2 2 1 0 @1,3 a 7 8 9 6 @8,3 4 5 3 5 4 0 0 6 9 8 7 0 0 @t,3 @5,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "12 9 j k 3 4 5 6 7 12 9 a k l m n o 12 r a b c d e 1m r s t u v 12 @6,4 0 1 2 3 @4,3 0 1 0") (curvatureValues 45 "0 0 a 7 2 2 1 0 @1,3 4 7 8 9 6 @8,4 5 3 5 4 0 0 6 9 8 7 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "12 9 j k l 4 5 6 7 12 9 a b l m n o 12 r s b c d e 1m 1 s t u v 1m r @6,3 @i,3 t 0 1 2 0 1 0") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 4 5 8 9 6 @8,3 6 5 3 5 4 @7,3 9 8 7 @6,5 @5,4 0 0 @z,4")) (.leaf 0 (trigIndices 45 "12 1v 1n 15 16 17 18 19 1a 12 1v 1c 1d 1e 1f 1g 1h 12 z 14 1y 1z 23 24 1m 1o 1j 1k 1l 2j @6,5 1m 1b 1j 1k y 1b 1j y 1b y") (curvatureValues 45 "0 0 a 7 8 2 1 0 @1,3 4 5 3 9 6 @8,3 6 9 3 5 4 0 0 1 2 8 7 @6,5 @5,4 @4,3 @q,3"))))) (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "12 9 a k 3 4 5 6 7 12 r a k l m n o 1m r a b c d e @o,3 @7,3 12 r s t u 0 1 2 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 7 2 2 1 0 @1,3 4 7 8 9 6 @8,4 5 3 5 4 @7,6 0 0 6 9 8 0 0 1 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "12 1v 1c 15 16 17 18 19 1a 12 z 1c 1d 1e 1f 1g 1h 1m z 14 1y 1z 23 24 12 @7,5 1m 1b 1j 1k 1l y @5,3 @4,3 y 1b y") (curvatureValues 45 "0 0 4 7 8 2 1 0 @1,3 4 5 3 9 6 @8,3 6 9 3 5 4 @7,6 0 0 1 2 8 @5,4 @4,3 @q,3"))) (.split 4 (.leaf 0 (trigIndices 45 "12 1v 1c 1d 16 17 18 19 1a 12 z 14 1d 1e 1f 1g 1h 1m 1o 14 1y 1z 23 24 1m z @7,4 12 13 @6,3 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 4 5 8 2 1 0 @1,3 6 5 3 9 6 @8,4 9 3 5 4 @7,6 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "12 1v 1c 1d 1e 17 18 19 1a 12 z 14 1y 1e 1f 1g 1h 1m 1o 1j 1y 1z 23 24 1m 1o 14 @7,3 1m @l,3 1z 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 6 9 3 9 6 @8,3 1 9 3 5 4 @f,5 5 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "12 1v 1c 1d 1e 1f 18 19 1a 12 z 14 1y 1z 1f 1g 1h 1m 1o 1j 1k 1z 23 24 @7,3 1y 1z 23 1m 1o @l,3 1m @q,3 12 13 14 y 1b y") (curvatureValues 45 "0 0 4 5 3 9 1 0 @1,3 6 9 3 9 6 @8,3 1 2 3 5 4 @7,3 9 3 5 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "12 1v 1c 1d 1e 1f 1g 19 1a 12 z 14 1y 1z 23 1g 1h 1m 1o 1j 1k 1l 23 24 @7,4 1z 23 @6,3 1y 1z 1m 1o 14 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 6 9 3 5 @9,4 1 2 8 5 4 @7,4 3 5 @6,3 9 3 @q,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "12 1v 1c 1d 1e 1f 1g 1h 1a 12 z 14 1y 1z 23 24 1h 1m 1o 1j 1k 1l 2j 24 @7,5 23 @6,4 1z @5,3 1y 1m 1o 14 1m z 12") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 6 9 3 5 4 @8,3 1 2 8 7 @8,3 @7,3 5 @6,4 3 @5,3 9 @u,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "12 1v 1c 1d 1e 1f 1g 22 2n 12 z 14 1y 1z 23 24 2o 1m 1o 1j 1k 1l 2j 2k @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 6 9 3 5 4 @8,3 1 2 8 7 a @7,6 @6,5 @5,4 @4,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "2p 2q 2r 2s 2t 2u 2v 2w 2x 12 z 28 2y 2z 30 31 32 1m 1o 1s 33 34 35 36 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 b c 3 2 1 0 @1,3 6 9 3 d e @8,3 1 2 3 c b @7,6 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "37 38 39 3a l m 2v 2w 2x 12 z 28 b c 3b 3c 3d 1m 1o 1s t u 3e 3f @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 6 9 3 9 6 @8,3 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3"))))))))))) (.split 2 (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "12 r a k 3 4 5 6 7 1m @9,3 l m n o 12 9 j @8,4 12 9 a b c d 12 r s t u 0 1 2 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 7 2 2 1 0 @1,3 4 7 8 9 6 @8,3 a @8,6 4 5 3 5 0 0 6 9 8 0 0 1 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "12 z 1c 15 16 17 18 19 1a 1m z 1c 1d 1e 1f 1g 1h 12 1v @8,5 12 z 14 1y 1z 23 1m 1b 1j 1k 1l y @5,3 @4,3 y 1b y") (curvatureValues 45 "0 0 4 7 8 2 1 0 @1,3 4 5 3 9 6 @8,a 6 9 3 5 0 0 1 2 8 @5,4 @4,3 @q,3"))) (.split 4 (.leaf 0 (trigIndices 45 "12 z 1c 1d 16 17 18 19 1a 1m z 14 1d 1e 1f 1g 1h @h,4 @8,3 @f,3 1y 1z 23 12 13 @6,3 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 4 5 8 2 1 0 @1,3 6 5 3 9 6 @8,3 4 @8,6 6 9 3 5 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "12 z 1c 1d 1e 17 18 19 1a 1m z 14 1y 1e 1f 1g 1h 12 z 14 1d @8,3 1m 1o 14 1y 1z 23 @l,4 1z 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 6 9 3 9 6 @8,4 5 @8,5 @f,3 5 @6,5 @5,4 0 0 @z,4")) (.split 6 (.leaf 0 (trigIndices 45 "12 z 1c 1d 1e 1f 18 19 1a 1m z 14 1y 1z 1f 1g 1h 12 @8,3 1e 1f 1g 1m 1o 1j 1y 1z 23 1m 1o @l,3 @q,4 12 13 14 y 1b y") (curvatureValues 45 "0 0 4 5 3 9 1 0 @1,3 6 9 3 9 6 @8,a 1 9 3 5 @d,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "12 z 1c 1d 1e 1f 1g 19 1a 1m z 14 1y 1z 23 1g 1h 12 @8,4 1f 1g 1m 1o 1j 1k 1z 23 @6,3 1y 1z 1m 1o 14 1y @u,3 12 13 y") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 6 9 3 5 @9,4 @8,3 @h,4 1 2 3 5 @6,3 9 3 @i,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "12 z 1c 1d 1e 1f 1g 1h 1a 1m z 14 1y 1z 23 24 1h 12 @8,5 1g 1m 1o 1j 1k 1l 23 @6,4 1z @5,3 1y 1m 1o 14 1m z 12") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 6 9 3 5 4 @8,7 @h,3 1 2 8 5 @6,4 3 @5,3 9 @m,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "12 z 1c 1d 1e 1f 1g 22 2n 1m z 14 1y 1z 23 24 2o 12 @8,6 1m 1o 1j 1k 1l 2j @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 6 9 3 5 4 @8,a 1 2 8 7 @6,5 @5,4 @4,3 @q,3")) (.split 0 (.leaf 0 (trigIndices 45 "2p 3g 2r 2s 2t 2u 2v 2w 2x 1m z 28 2y 2z 30 31 32 12 @8,6 1m 1o 1s 33 34 35 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 b c 3 2 1 0 @1,3 6 9 3 d e @8,a 1 2 3 c @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "37 3h 39 3a l m 2v 2w 2x 1m z 28 b c 3b 3c 3d 12 @8,6 1m 1o 1s t u 3e @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 6 9 3 9 6 @8,a 1 2 3 5 @6,5 @5,4 @4,3 @q,3")))))))))) (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "12 z 14 1d 16 17 18 19 1a 1m 1o 14 1d 1e 1f 1g 1h 1m z 1c @8,4 12 1v @7,4 12 13 14 1y 1z y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 6 5 8 2 1 0 @1,3 6 5 3 9 6 @8,3 4 @8,6 @7,4 @l,3 9 3 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "12 z 14 1d 1e 17 18 19 1a 1m 1o 14 1y 1e 1f 1g 1h 1m @h,4 1f 1g 12 z 1c @7,3 @d,3 1y 1z 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 6 9 3 9 6 @8,4 5 @8,5 4 @7,3 @l,5 @5,4 0 0 @z,4")) (.split 6 (.leaf 0 (trigIndices 45 "12 z 14 1d 1e 1f 18 19 1a 1m 1o 14 1y 1z 1f 1g 1h 1m z 14 1y 1e 1f 1g @o,6 @l,5 @i,4 12 13 14 y 1b y") (curvatureValues 45 "0 0 6 5 3 9 1 0 @1,3 6 9 3 9 6 @8,a @o,4 @d,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "12 z 14 1d 1e 1f 1g 19 1a 1m 1o 14 1y 1z 23 1g 1h 1m z @8,3 1f 1g @o,3 1y 1e 1f 1m 1o 1j 1y 1z @q,4 @m,3 12 13 y") (curvatureValues 45 "0 0 6 5 3 9 6 0 @1,3 6 9 3 5 @9,4 @8,3 @h,4 @7,4 0 0 1 9 3 @b,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "12 z 14 1d 1e 1f 1g 1h 1a 1m 1o 14 1y 1z 23 24 1h 1m z @8,4 1g @o,3 1y 1z 1f 1m 1o 1j 1k 1z @5,3 1y @u,3 1m z 12") (curvatureValues 45 "0 0 6 5 3 9 6 0 @1,3 6 9 3 5 4 @8,7 @h,3 @7,3 9 0 0 1 2 3 @5,3 @9,3 @z,4")) (.leaf 0 (trigIndices 45 "12 z 28 k l m n 1u 1a 1m 1o 28 b c d e 25 1m z @8,5 @o,3 @7,3 1m 1o 1s t u @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 6 9 3 9 6 @8,a @7,4 0 0 1 2 3 @5,4 @4,3 @q,3"))))))) (.split 4 (.split 5 (.leaf 0 (trigIndices 45 "12 z 14 1y 1e 17 18 19 1a 1m 1o 1j 1y 1e 1f 1g 1h 1m 1o 14 1d @8,3 1m z 1c @7,3 12 1v @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 9 3 9 6 @8,3 6 5 @8,5 4 @7,3 @6,5 @z,4 @u,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "12 z 14 1y 1e 1f 18 19 1a 1m 1o 1j 1y 1z 1f 1g 1h 1m 1o @h,4 1g 1m z 14 1d 1e 1f 12 z 1c 1d 1e @b,3 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 6 9 3 9 1 0 @1,3 1 @9,3 6 @8,3 @h,4 @8,3 6 5 3 9 0 0 4 5 3 @i,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "12 z 28 b l m n o 1a 1m 1o 1s b c d e 25 1m 1o 28 @8,4 1m @o,3 c d @u,4 c 1m 1o s t 1m 29 s y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 9 3 9 6 @8,3 @h,3 @8,4 @7,4 @6,5 @q,3 2 @4,3 @q,3")))) (.split 5 (.leaf 0 (trigIndices 45 "12 z 28 b c m n o 1a 1m 1o 1s t c d e 25 @8,3 b @8,3 1m 1o @o,3 d 1m z a b c 12 21 a b y r s y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 2 3 9 6 @8,4 9 @8,5 @o,3 9 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "12 z 28 b c d n o 1a 1m 1o 1s t u d e 25 @8,4 c d e @7,3 @o,3 1m 1o @u,3 1m z a b 12 21 a y r y") (curvatureValues 45 "0 0 6 9 3 9 1 0 @1,3 1 2 3 9 6 @8,a 1 @o,3 @u,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "12 z 28 b c d e o 1a 1m 1o 1s t u v e 25 @8,5 d e @7,4 c d @6,3 b c 1m 1o 28 b 1m z a 12 21 y") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 1 2 3 5 @9,4 @8,3 @h,4 @7,4 @6,3 9 3 @z,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "12 z 28 b c d e 25 1a 1m 1o 1s t u v w 25 @8,6 e @7,5 d @6,4 c @5,3 b 1m 1o 28 1m z 12") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 1 2 3 5 4 @8,7 @h,3 @7,3 9 @6,5 @5,3 @9,3 @z,4")) (.split 9 (.split 0 (.leaf 0 (trigIndices 45 "2p 3g 3i 3j 3k 3l 2f 22 2n 1m 1o 1s 33 34 35 36 3m @8,7 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 e d 3 9 6 0 @1,3 1 2 3 c b @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "37 3h 3n 3o c d 2f 22 2n 1m 1o 1s t u 3e 3f 3p @8,7 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 1 2 3 5 4 @8,a @7,4 @6,5 @5,4 @4,3 @q,3"))) (.split 0 (.leaf 0 (trigIndices 45 "2p 3g 3i 3q 3r 3s 2v 2w 2x 1m 1o 1s 2d 3t 3u 31 32 @8,7 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 e d 3 2 1 0 @1,3 1 2 3 d e @8,a @7,4 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "37 3h 3n 3o 3v 3s 2v 2w 2x 1m 1o 1s 2d 3w 3b 3c 3d @8,7 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 1 2 3 9 6 @8,a @7,4 @6,5 @5,4 @4,3 @q,3")))))))))))) (.split 1 (.split 2 (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "1m r a k 3 4 5 6 7 12 9 j 2 @9,4 @8,3 k l m n 12 9 a b c d 12 r s t u 0 1 2 3 @4,3 0 1 0") (curvatureValues 45 "0 0 4 7 2 2 1 0 @1,3 a 1 @9,6 a 7 8 9 6 @o,3 5 3 5 0 0 6 9 8 0 0 1 2 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m z 1c 15 16 17 18 19 1a 12 1v 1n @9,5 12 1v 1c 1d 1e 1f 1g 12 z 14 1y 1z 23 1m 1b 1j 1k 1l y @5,3 @4,3 y 1b y") (curvatureValues 45 "0 0 4 7 8 2 1 0 @1,3 a @9,7 4 5 3 9 6 0 0 6 9 3 5 0 0 1 2 8 @5,4 @4,3 @q,3"))) (.split 4 (.leaf 0 (trigIndices 45 "1m z 1c 1d 16 17 18 19 1a 12 1v 1c 15 @9,4 12 @h,3 1e 1f 1g 1m z 14 1y 1z 23 12 13 @6,3 y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 4 5 8 2 1 0 @1,3 4 7 @9,6 4 5 3 9 6 0 0 6 9 3 5 @6,5 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m z 1c 1d 1e 17 18 19 1a 12 1v 1c 1d 16 @9,3 12 z 14 1d 1e 1f 1g 1m 1o 14 1y 1z 23 1m z @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 4 5 8 @9,5 6 5 3 9 6 @7,3 9 3 5 @6,5 @5,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "1m z 1c 1d 1e 1f 18 19 1a 12 1v @9,3 17 18 19 12 z 14 1y 1e 1f 1g 1m 1o 1j 1y 1z 23 1m 1o 14 1y 1z 1m @i,3 12 13 14 y 1b y") (curvatureValues 45 "0 0 4 5 3 9 1 0 @1,3 @9,3 2 @9,4 6 9 3 9 6 0 0 1 9 3 5 @d,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m z 1c 1d 1e 1f 1g 19 1a 12 1v @9,4 18 19 12 z 14 1y 1z 1f 1g 1m 1o 1j 1k 1z 23 @6,3 1y 1z 1m 1o 14 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 @9,4 1 @8,3 6 9 @h,5 1 2 3 5 @6,3 9 3 @i,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "1m z 1c 1d 1e 1f 1g 1h 1a 12 1v @9,5 19 12 z 14 1y 1z 23 1g 1m 1o 1j 1k 1l 23 @6,4 1z @5,3 1y 1m 1o 14 1m z 12") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 @9,8 6 9 3 5 @8,3 1 2 8 5 @6,4 3 @5,3 9 @m,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m z 1c 1d 1e 1f 1g 22 2n 12 1v @9,6 12 z 14 1y 1z 23 24 1m 1o 1j 1k 1l 2j @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 4 5 3 9 6 0 @1,3 @9,8 6 9 3 5 4 0 0 1 2 8 7 @6,5 @5,4 @4,3 @q,3")) (.split 1 (.leaf 0 (trigIndices 45 "1m 3g 2r 2s 2t 2u 2v 2w 2x 2p 2q @9,6 12 z 28 2y 2z 30 31 1m 1o 1s 33 34 35 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 b c 3 2 1 0 @1,3 @9,8 6 9 3 d e 0 0 1 2 3 c @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 3h 39 3a l m 2v 2w 2x 37 38 @9,6 12 z 28 b c 3b 3c 1m 1o 1s t u 3e @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 4 5 3 2 1 0 @1,3 @9,8 6 9 3 9 6 0 0 1 2 3 5 @6,5 @5,4 @4,3 @q,3")))))))))) (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "1m z 14 1d 16 17 18 19 1a 12 z 1c 15 @9,4 1m z 1c 1d 1e 1f 1g 12 1v @7,4 12 13 14 1y 1z y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 6 5 8 2 1 0 @1,3 4 7 @9,6 4 5 3 9 6 @7,6 @u,3 9 3 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m z 14 1d 1e 17 18 19 1a 12 z 1c 1d 16 @9,3 @h,5 1f 1g @f,4 1e 1f @d,3 1y 1z 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 4 5 8 @9,5 @h,3 9 6 @f,4 3 9 @d,3 9 3 @5,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "1m z 14 1d 1e 1f 18 19 1a 12 z 1c 1d 1e 17 18 19 @h,3 1y 1e 1f 1g 12 @o,5 1m 1o 14 1y 1z @i,4 12 13 14 y 1b y") (curvatureValues 45 "0 0 6 5 3 9 1 0 @1,3 4 5 3 2 @9,4 6 9 3 9 6 @o,6 @d,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m z 14 1d 1e 1f 1g 19 1a 12 z 1c @9,3 18 19 @h,3 1y 1z 1f 1g 12 @7,3 1e 1f 1m 1o 1j 1y 1z 1m 1o 14 1y @m,3 12 13 y") (curvatureValues 45 "0 0 6 5 3 9 6 0 @1,3 4 @9,3 1 @8,3 6 9 @h,5 @7,4 0 0 1 9 3 @b,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m z 28 k l m n o 1a 12 z 1t @9,4 1u @h,3 b c d e 12 @7,5 1m 1o 1s t u @5,4 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 4 @9,7 6 9 3 9 6 @7,6 0 0 1 2 3 @5,4 @4,3 @q,3")))))) (.split 4 (.split 5 (.leaf 0 (trigIndices 45 "1m z 14 1y 1e 17 18 19 1a 12 z 14 1d 16 @9,3 1m 1o 14 1d 1e 1f 1g 1m z 1c @7,3 12 1v @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 5 8 @9,5 6 5 3 9 6 0 0 4 @7,3 @6,5 @z,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "1m z 14 1y 1e 1f 18 19 1a 12 z 14 1d 1e 17 18 19 1m 1o @h,4 1g @o,3 1d 1e 1f 12 z 1c 1d 1e @z,4 12 13 14 y 1b y") (curvatureValues 45 "0 0 6 9 3 9 1 0 @1,3 6 5 3 2 @9,4 @h,4 6 @f,5 9 0 0 4 5 3 @i,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m z 28 b l m n o 1a 12 z 28 k @9,3 1u 1m 1o 28 b c d e @o,4 c d @l,3 b c 1m 1o s t 1m 29 s y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 5 @9,6 @h,3 9 6 @7,6 @6,5 0 0 1 2 @4,3 @q,3")))) (.split 5 (.leaf 0 (trigIndices 45 "1m z 28 b c m n o 1a 12 @9,3 l m n 1u 1m 1o 1s b c d e 1m 1o @o,3 d 1m z a b c 12 21 a b y r s y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 1 9 3 9 6 @f,5 9 @6,5 @5,4 @m,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m z 28 b c d n o 1a 12 @9,4 m n 1u 1m 1o 1s t c d e @7,3 @o,3 1m 1o @l,3 1m z a b 12 21 a y r y") (curvatureValues 45 "0 0 6 9 3 9 1 0 @1,3 @9,3 2 @9,4 1 2 3 9 6 @7,3 @o,3 @l,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m z 28 b c d e o 1a 12 @9,5 n 1u 1m 1o 1s t u d e @7,4 c d @6,3 b c 1m 1o 28 b 1m z a 12 21 y") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 @9,4 1 @8,3 1 2 @h,5 @7,4 @6,3 9 3 @q,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "1m z 28 b c d e 25 1a 12 @9,6 1u 1m 1o 1s t u v e @7,5 d @6,4 c @5,3 b 1m 1o 28 1m z 12") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 @9,8 1 2 3 5 @8,3 @7,3 9 @6,5 @5,3 @9,3 @q,4")) (.split 9 (.split 1 (.leaf 0 (trigIndices 45 "1m 3g 3i 3j 3k 3l 2f 22 2n 2p @9,7 1m 1o 1s 33 34 35 36 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 e d 3 9 6 0 @1,3 @9,8 1 2 3 c b @7,6 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 3h 3n 3o c d 2f 22 2n 37 @9,7 1m 1o 1s t u 3e 3f @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 @9,8 1 2 3 5 4 @7,6 @6,5 @5,4 @4,3 @q,3"))) (.split 1 (.leaf 0 (trigIndices 45 "1m 3g 3i 3q 3r 3s 2v 2w 2x 2p @9,7 1m 1o 1s 2d 3t 3u 31 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 e d 3 2 1 0 @1,3 @9,8 1 2 3 d e @7,6 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 3h 3n 3o 3v 3s 2v 2w 2x 37 @9,7 1m 1o 1s 2d 3w 3b 3c @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 1 2 3 9 6 @7,6 @6,5 @5,4 @4,3 @q,3"))))))))))) (.split 2 (.split 3 (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 14 1d 16 17 18 19 1a 1m z 1c 15 @9,4 12 1v 1n @8,4 12 1v 1c 1d 1e 1f 12 13 14 1y 1z y 1b 1j 1k @4,3 y 1b y") (curvatureValues 45 "0 0 6 5 8 2 1 0 @1,3 4 7 @9,6 a @8,6 4 5 3 9 @u,3 9 3 0 0 1 2 @4,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 14 1d 1e 17 18 19 1a 1m z 1c 1d 16 @9,3 12 1v 1c 15 @8,3 12 @f,3 1e 1f 1m z 14 1y 1z 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 4 5 8 @9,5 4 7 @8,5 4 5 3 9 @u,3 9 3 @5,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 14 1d 1e 1f 18 19 1a 1m z 1c 1d 1e 17 18 19 12 1v 1c 1d 16 17 18 12 z @o,4 @u,3 1y 1z 1m z 14 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 6 5 3 9 1 0 @1,3 4 5 3 2 @9,4 4 5 8 @8,4 @o,4 @6,3 9 3 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 14 1d 1e 1f 1g 19 1a 1m z 1c @9,3 18 19 12 1v @8,3 17 18 12 z 14 1y 1e 1f 1m 1o 1j 1y 1z @z,3 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 6 5 3 9 6 0 @1,3 4 @9,3 1 @8,6 2 @8,3 6 9 3 9 0 0 1 9 3 @b,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 28 k l m n o 1a 1m z 1t @9,4 1u 12 1v @8,5 12 z 28 b c d 1m 1o 1s t u @5,4 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 6 5 3 2 1 0 @1,3 4 @9,7 @8,7 6 9 3 9 0 0 1 2 3 @5,4 @4,3 @q,3")))))) (.split 4 (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1e 17 18 19 1a 1m z 14 1d 16 @9,3 12 z 1c 15 @8,3 1m z 1c 1d 1e 1f 12 1v @6,3 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 5 8 @9,5 4 7 @8,5 4 5 3 9 @6,5 @z,4 0 0 @q,4")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1e 1f 18 19 1a 1m z 14 1d 1e 17 18 19 12 z 1c 1d 16 17 18 @f,5 1f @d,4 1e @b,3 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 6 9 3 9 1 0 @1,3 6 5 3 2 @9,4 4 5 8 @8,4 @f,3 9 @d,4 3 @z,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 28 b l m n o 1a 1m z 28 k @9,3 1u 12 z 1t @8,4 @f,3 b c d 12 @6,4 1m 1o s t 1m 29 s y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 6 5 @9,6 4 @8,6 @o,3 9 @6,5 0 0 1 2 @4,3 @q,3")))) (.split 5 (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 14 1y 1z 1f 18 19 1a 1m z 14 1y 1e 17 18 19 12 z 14 1d 16 17 18 @o,3 1d 1e 1f 1m z 1c 1d 1e 12 1v 1c 1d 12 13 14 y 1b y") (curvatureValues 45 "0 0 6 9 3 9 1 0 @1,3 @9,3 2 @9,4 6 5 8 @8,4 6 5 3 9 0 0 4 5 3 @5,4 @f,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 28 b c m n o 1a 1m z 28 b l m n 1u 12 z 28 k @8,3 @o,5 d @l,4 c 12 z a b 1m 29 s y r y") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 6 5 @8,5 @f,3 9 @6,5 @5,4 0 0 @q,4"))) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 28 b c d n o 1a 1m z @9,3 m n 1u 12 @8,3 l m n 1m 1o 1s @o,3 @u,5 1m z a b 12 21 a y r y") (curvatureValues 45 "0 0 6 9 3 9 1 0 @1,3 @9,3 2 @9,4 @8,7 1 @o,3 @d,5 @5,4 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 28 b c d e o 1a 1m z @9,4 n 1u 12 @8,4 m n 1m 1o 1s t c d @6,3 b c @z,4 1m z a 12 21 y") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 @9,4 1 @8,6 2 @8,3 1 2 3 9 @6,3 9 3 @i,4 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 28 b c d e 25 1a 1m z @9,5 1u 12 @8,5 n 1m 1o 1s t u d @6,4 c @5,3 b @13,3 1m z 12") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 @9,8 @8,4 1 0 0 1 2 3 9 @6,5 @5,3 @9,3 @q,4")) (.split 9 (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 3i 3j 3k 3l 2f 22 2n 1m 3g @9,6 2p @8,6 1m 1o 1s 33 34 35 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 e d 3 9 6 0 @1,3 @9,8 @8,7 1 2 3 c @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 3n 3o c d 2f 22 2n 1m 3h @9,6 37 @8,6 1m 1o 1s t u 3e @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 6 9 3 9 6 0 @1,3 @9,8 @8,7 1 2 3 5 @6,5 @5,4 @4,3 @q,3"))) (.split 2 (.leaf 0 (trigIndices 45 "1m 1o 3i 3q 3r 3s 2v 2w 2x 1m 3g @9,6 2p @8,6 1m 1o 1s 2d 3t 3u @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 e d 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 d @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 3n 3o 3v 3s 2v 2w 2x 1m 3h @9,6 37 @8,6 1m 1o 1s 2d 3w 3b @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 6 9 3 2 1 0 @1,3 @9,8 @8,7 1 2 3 9 @6,5 @5,4 @4,3 @q,3")))))))))) (.split 3 (.split 4 (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1e 17 18 19 1a 1m 1o 14 1d 16 @9,3 1m z 1c 15 @8,3 12 1v 1n @7,3 12 1v 1c 1d 1e 12 13 14 1y y 1b 1j y 1b y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 5 8 @9,5 4 7 @8,5 a @7,3 @d,3 5 3 @q,3 9 @13,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1e 1f 18 19 1a 1m 1o 14 1d 1e 17 18 19 1m z 1c 1d 16 17 18 12 1v 1c 15 16 17 12 @d,3 1e 1m z 14 1y 12 13 14 y 1b y") (curvatureValues 45 "0 0 1 9 3 9 1 0 @1,3 6 5 3 2 @9,4 4 5 8 @8,4 4 7 8 2 @d,4 3 @q,3 9 @4,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1e 1f 1g 19 1a 1m 1o 14 1d 1e 1f 18 19 1m z 1c 1d 1e 17 18 12 1v 1c 1d 16 17 12 z @l,3 @q,3 1y 1m z 14 12 13 y") (curvatureValues 45 "0 0 1 9 3 9 6 0 @1,3 6 5 3 9 1 @8,3 4 5 3 2 @8,3 4 5 8 2 @l,5 @5,3 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s b l m n o 1a 1m 1o 28 k @9,3 1u 1m z 1t @8,4 12 1v @7,4 12 z 28 b c @z,3 t 1m 1o s 1m 29 y") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 5 @9,6 4 @8,6 @7,4 @l,3 9 3 @z,3 @9,3 @q,4"))))) (.split 5 (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 1f 18 19 1a 1m 1o 14 1y 1e 17 18 19 1m z 14 1d 16 17 18 12 z 1c 15 16 17 1m z 1c 1d 1e 12 1v 1c 1d 12 13 14 y 1b y") (curvatureValues 45 "0 0 1 9 3 9 1 0 @1,3 6 9 3 2 @9,4 6 5 8 @8,4 4 7 8 2 @6,3 5 3 @5,4 @m,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 1f 1g 19 1a 1m 1o 14 1y 1e 1f 18 19 1m z 14 1d 1e 17 18 12 z 1c 1d 16 17 @d,5 @b,4 @9,3 12 13 y") (curvatureValues 45 "0 0 1 9 3 9 6 0 @1,3 6 @9,3 1 @8,4 5 3 2 @8,3 4 5 8 2 @d,5 @b,4 @9,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 1f 1g 1h 1a 1m 1o 14 1y 1e 1f 1g 19 1m z 14 1d 1e 1f 18 12 z 1c 1d 1e 17 @d,3 1y 1e 12 @i,3 @u,3 1m z 12") (curvatureValues 45 "0 0 1 9 3 9 6 0 @1,3 6 @9,7 6 5 3 9 1 0 0 4 5 3 2 @l,5 @i,4 @4,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 1f 1g 22 2n 1m 1o 14 1y 1e @9,3 1m z 14 1d @8,3 12 z 1c @7,3 @d,3 1y 1z 12 @5,3 @13,3 1m 1o 1m") (curvatureValues 45 "0 0 1 9 3 9 6 0 @1,3 6 @9,7 6 5 @8,5 4 @7,3 @l,5 @5,4 @13,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s b c m 2v 2w 2x 1m 1o 28 b l @9,3 1m z 28 k @8,3 12 z 1t @7,3 @d,3 b c 12 @5,3 @13,3 1m 1o 1m") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 @9,7 6 5 @8,5 4 @7,3 @l,5 @5,4 @13,3 @q,3")))))) (.split 6 (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 1g 19 1a 1m 1o 14 1y 1z 1f 18 19 1m z 14 1y 1e 17 18 12 z 14 1d 16 17 @l,3 1d 1e 1m z 1c 1d 12 1v 1c 12 13 y") (curvatureValues 45 "0 0 1 9 3 5 6 0 @1,3 6 9 3 9 1 @8,6 2 @8,3 6 5 8 2 @6,4 3 0 0 4 5 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 1g 1h 1a 1m 1o 14 1y 1z 1f 1g 19 1m z 14 1y 1e 1f 18 12 z 14 1d 1e 17 @l,4 1e @i,3 1d 12 z 1c 1m z 12") (curvatureValues 45 "0 0 1 9 3 5 6 0 @1,3 6 9 3 9 @9,4 @8,4 1 @7,3 5 3 2 @d,5 @b,4 0 0 4 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 1g 22 2n 1m 1o 14 1y 1z 1f 1g 22 1m z 14 1y 1e 1f 1g 12 z 14 1d 1e 1f @l,5 @i,4 @f,3 1m 1o 1m") (curvatureValues 45 "0 0 1 9 3 5 6 0 @1,3 6 9 3 9 @9,4 @8,7 6 5 3 9 @d,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s b c d 2v 2w 2x 1m 1o 28 b c m 2v 2w 1m z 28 b l m 2v 12 z 28 k l m @l,5 @i,4 @f,3 1m 1o 1m") (curvatureValues 45 "0 0 1 9 3 9 1 0 @1,3 6 9 3 2 @9,4 @8,7 6 5 3 2 @d,5 @5,4 @4,3 @q,3"))))) (.split 7 (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 24 1h 1a 1m 1o 14 @9,3 1g 19 1m z @8,3 1f 18 12 @7,3 1e 17 @u,4 1e @q,3 1d 1m z 1c 12 1v 12") (curvatureValues 45 "0 0 1 9 3 5 4 0 @1,3 6 @9,3 6 @8,6 9 1 @7,5 2 @u,5 @b,3 5 0 0 @z,4")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1y 1z 23 24 22 2n 1m 1o 14 @9,3 1g 22 1m z @8,3 1f 1g 12 @7,3 1e 1f @u,5 @q,4 @m,3 12 z 1m") (curvatureValues 45 "0 0 1 9 3 5 4 0 @1,3 6 @9,3 6 @8,6 9 @8,3 @7,4 @u,5 @b,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s b c d 2f 2w 2x 1m 1o 28 @9,3 2v 2w 1m z @8,3 m 2v 12 @7,3 l m @u,5 @q,4 @m,3 12 z 1m") (curvatureValues 45 "0 0 1 9 3 9 6 0 @1,3 6 @9,3 1 @8,6 2 @8,3 @7,4 @u,5 @b,4 @4,3 @q,3")))) (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1s b c d e 25 1a 1m 1o 28 @9,4 1u 1m z @8,4 n 12 @7,4 m @u,3 t c @z,4 @u,3 1m z 12") (curvatureValues 45 "0 0 1 9 3 9 6 0 @1,3 6 @9,7 @8,4 1 @7,5 2 @u,3 2 3 @z,4 @f,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1s b c d 2f 22 2n 1m 1o 28 @9,5 1m z @8,5 12 @7,5 @u,3 t u @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 1 9 3 9 6 0 @1,3 6 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2a 1e 3s 2v 2w 2x 1m 1o 28 @9,5 1m z @8,5 12 @7,5 @u,3 2d 1z @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 1 9 3 2 1 0 @1,3 6 @9,7 @8,7 @7,4 @u,3 2 3 @5,4 @4,3 @q,3")))))))) (.split 4 (.split 5 (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 1f 18 19 1a @9,3 1y 1e 17 18 19 1m 1o 14 1d 16 17 18 1m z 1c 15 16 17 12 1v 1n 15 16 12 1v 1c 1d 12 13 14 y 1b y") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 1 9 3 2 @9,4 6 5 8 @8,4 4 7 8 2 0 0 a 7 8 @b,3 5 @m,3 @q,3")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 1f 1g 19 1a @9,3 1y 1e 1f 18 19 1m 1o 14 1d 1e 17 18 1m z 1c 1d 16 17 12 1v 1c 15 16 12 @b,3 1m z 14 12 13 y") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 1 9 3 9 1 @8,3 6 5 3 2 @8,3 4 5 8 2 @6,3 7 8 @b,4 @m,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 1f 1g 1h 1a @9,3 1y 1e 1f 1g 19 1m 1o 14 1d 1e 1f 18 1m z 1c 1d 1e 17 12 1v 1c 1d 16 12 z 14 1d @m,3 1m z 12") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 1 9 @9,6 6 5 3 9 1 0 0 4 5 3 2 @6,4 8 @i,4 @4,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 1f 1g 22 2n @9,3 1y 1e @9,3 1m 1o 14 1d @8,3 1m z 1c @7,3 12 1v @6,3 12 z 14 1y @u,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 1 9 @9,6 6 5 @8,5 4 @7,3 @6,5 @i,3 @9,3 1 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1s 33 3k 2u 2v 2w 2x @9,3 3j 2t @9,3 1m 1o 3i 2s @8,3 1m 3g 2r @7,3 2p 2q @6,3 12 z 28 2y @u,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 d @9,6 e c @8,5 b @7,3 @6,5 0 0 6 9 @u,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t c m 2v 2w 2x @9,3 3o l @9,3 1m 1o 3n 3a @8,3 1m 3h 39 @7,3 37 38 @6,3 12 z 28 b @u,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 9 @9,6 6 5 @8,5 4 @7,3 @6,5 @i,3 9 @u,3 @q,3"))))))) (.split 6 (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 1g 19 1a @9,3 1y 1z 1f 18 19 1m 1o 14 1y 1e 17 18 1m z 14 1d 16 17 12 z 1c 15 16 1m z 1c 1d 12 1v 1c 12 13 y") (curvatureValues 45 "0 0 1 2 3 5 6 0 @1,3 1 9 3 9 1 @8,3 6 9 3 2 @8,3 6 5 8 2 0 0 4 7 8 @5,3 5 @4,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 1g 1h 1a @9,3 1y 1z 1f 1g 19 1m 1o 14 1y 1e 1f 18 1m z 14 1d 1e 17 12 z 1c 1d 16 @b,4 @9,3 1m z 12") (curvatureValues 45 "0 0 1 2 3 5 6 0 @1,3 1 9 3 9 @9,4 6 @8,3 1 @7,3 5 3 2 0 0 4 5 8 @b,4 @9,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 1g 22 2n @9,3 1y 1z 1f 1g 22 1m 1o 14 1y 1e 1f 1g 1m z 14 1d 1e 1f 12 z 1c 1d 1e @b,3 1y 12 z 14 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 5 6 0 @1,3 1 9 3 9 @9,4 6 @8,6 6 5 3 9 0 0 4 5 3 @i,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1s 33 3k 3l 2v 2w 2x @9,3 3j 3k 2u 2v 2w 1m 1o 3i 3j 2t 2u 2v 1m 3g 3i 2s 2t 2u 2p 3g 2r 2s 2t 1m z 28 2y 12 z 28 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 1 d 3 2 @9,4 e @8,6 e c 3 2 0 0 b c 3 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t c d 2v 2w 2x @9,3 3o c m 2v 2w 1m 1o 3n 3o l m 2v 1m 3h 3n 3a l m 37 3h 39 3a l 1m z 28 b 12 z 28 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 1 9 3 2 @9,4 6 @8,6 6 5 3 2 0 0 4 5 3 @i,4 @4,3 @q,3")))))) (.split 7 (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 24 1h 1a @9,3 1y 1z 23 1g 19 1m 1o 14 1y 1z 1f 18 1m z 14 1y 1e 17 12 z 14 1d 16 @i,3 1d 1m z 1c 12 1v 12") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 9 3 5 6 @8,3 6 9 3 9 1 @7,5 2 @6,3 5 8 @5,4 0 0 @z,4")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 24 22 2n @9,3 1y 1z 23 1g 22 1m 1o 14 1y 1z 1f 1g 1m z 14 1y 1e 1f 12 z 14 1d 1e @i,4 @f,3 12 z 1m") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 9 3 5 6 @8,3 6 9 3 9 @8,3 @7,4 @6,3 5 3 @b,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1s 33 3k 3l 2f 2w 2x @9,3 3j 3k 3l 2v 2w 1m 1o 3i 3j 3k 2u 2v 1m 3g 3i 3j 2t 2u 2p 3g 3i 2s 2t 1m 1o 28 2y 1m z 28 12 z 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 1 d 3 9 1 @8,3 e d 3 2 @8,3 @7,4 @6,3 c 3 0 0 6 9 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t c d 2f 2w 2x @9,3 3o c d 2v 2w 1m 1o 3n 3o c m 2v 1m 3h 3n 3o l m 37 3h 3n 3a l 1m 1o 28 b 1m z 28 12 z 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 1 9 3 9 1 @8,3 6 9 3 2 @8,3 @7,4 @6,3 5 3 @b,4 @4,3 @q,3"))))) (.split 8 (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1z 23 24 2o 2n @9,3 1y @9,3 22 1m 1o 14 @8,3 1g 1m z @7,3 1f 12 @6,3 1e @q,4 @m,3 1m z 12") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 1 9 @9,6 6 @8,3 6 @7,5 9 @6,5 @q,4 @9,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t c d 2f 22 2x @9,3 b @9,3 2w 1m 1o 28 @8,3 2v 1m z @7,3 m 12 @6,3 l @q,4 @m,3 1m z 12") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 1 9 @9,6 6 @8,3 1 @7,5 2 @6,5 @q,4 @9,3 @q,3"))) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1s t c d 2f 22 2n @9,3 b @9,4 1m 1o 28 @8,4 1m z @7,4 12 @6,4 @z,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 1 9 @9,6 6 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.split 4 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3r 3s 2v 2w 2x @9,3 3q @9,4 1m 1o 3i @8,4 1m 3g @7,4 2p @6,4 @z,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 d @9,6 e @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3v 3s 2v 2w 2x @9,3 3o @9,4 1m 1o 3n @8,4 1m 3h @7,4 37 @6,4 @z,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 1 9 @9,6 6 @8,6 @7,4 @6,5 @z,4 @4,3 @q,3")))))))) (.split 5 (.split 6 (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 1g 19 1a @9,4 1z 1f 18 19 @8,3 1y 1e 17 18 1m 1o 14 1d 16 17 1m z 1c 15 16 12 1v 1n 15 12 1v 1c 12 13 y") (curvatureValues 45 "0 0 1 2 8 5 6 0 @1,3 1 2 3 9 1 @8,4 9 3 2 @8,3 6 5 8 2 0 0 4 7 8 0 0 a 7 @9,3 @q,3")) (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 1g 1h 1a @9,4 1z 1f 1g 19 @8,3 1y 1e 1f 18 1m 1o 14 1d 1e 17 1m z 1c 1d 16 12 1v 1c 15 12 z 1c 1m z 12") (curvatureValues 45 "0 0 1 2 8 5 6 0 @1,3 1 2 3 9 @9,4 1 9 3 9 1 0 0 6 5 3 2 0 0 4 5 8 @5,3 7 @4,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 1g 22 2n @9,4 1z 1f 1g 22 @8,3 1y 1e 1f 1g 1m 1o 14 1d 1e 1f 1m z 1c 1d 1e 12 1v 1c 1d 12 z 14 1m 1o 1m") (curvatureValues 45 "0 0 1 2 8 5 6 0 @1,3 1 2 3 9 @9,4 1 9 @8,5 6 5 3 9 0 0 4 5 3 @5,4 @f,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1s 33 34 3l 2v 2w 2x @9,4 3k 2u 2v 2w @8,3 3j 2t 2u 2v 1m 1o 3i 2s 2t 2u 1m 3g 2r 2s 2t 2p 2q 2r 2s 12 z 28 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 @9,3 2 @9,4 1 d @8,5 e c 3 2 0 0 b c 3 @5,4 0 0 6 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u d 2v 2w 2x @9,4 c m 2v 2w @8,3 3o l m 2v 1m 1o 3n 3a l m 1m 3h 39 3a l 37 38 39 3a 12 z 28 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 @9,3 2 @9,4 1 9 @8,5 6 5 3 2 0 0 4 5 3 @5,4 @f,3 @q,3")))))) (.split 7 (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 24 1h 1a @9,4 1z 23 1g 19 @8,3 1y 1z 1f 18 1m 1o 14 1y 1e 17 1m z 14 1d 16 12 z 1c 15 1m z 1c 12 1v 12") (curvatureValues 45 "0 0 1 2 8 5 4 0 @1,3 1 2 3 5 6 @8,4 9 3 9 1 0 0 6 9 3 2 @6,3 5 8 0 0 4 7 @4,3 @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 24 22 2n @9,4 1z 23 1g 22 @8,3 1y 1z 1f 1g 1m 1o 14 1y 1e 1f 1m z 14 1d 1e 12 z 1c 1d @9,3 12 z 1m") (curvatureValues 45 "0 0 1 2 8 5 4 0 @1,3 1 2 3 5 6 @8,4 9 3 9 @8,3 6 @7,3 @6,3 5 3 0 0 4 5 @9,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1s 33 34 3l 2f 2w 2x @9,4 3k 3l 2v 2w @8,3 3j 3k 2u 2v 1m 1o 3i 3j 2t 2u 1m 3g 3i 2s 2t 2p 3g 2r 2s 1m z 28 12 z 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 @9,4 1 @8,4 d 3 2 @8,3 e @7,3 @6,3 c 3 0 0 b c 0 0 @z,4")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u d 2f 2w 2x @9,4 c d 2v 2w @8,3 3o c m 2v 1m 1o 3n 3o l m 1m 3h 3n 3a l 37 3h 39 3a 1m z 28 12 z 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 @9,4 1 @8,4 9 3 2 @8,3 6 @7,3 @6,3 5 3 0 0 4 5 @9,3 @q,3"))))) (.split 8 (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 23 24 2o 2n @9,4 1z 23 24 22 @8,3 1y 1z 23 1g 1m 1o 14 1y 1z 1f 1m z 14 1y 1e 12 z 14 1d @f,3 1m z 12") (curvatureValues 45 "0 0 1 2 8 5 4 0 @1,3 1 2 3 @9,5 1 9 3 5 6 0 0 6 9 3 9 @6,5 @5,3 5 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u d 2f 22 2x @9,4 c d 2f 2w @8,3 b c d 2v 1m 1o 28 b c m 1m z 28 b l 12 z 28 k @f,3 1m z 12") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 @9,8 1 9 3 9 1 0 0 6 9 3 2 @6,5 @5,3 5 @4,3 @q,3"))) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1s t u d 2f 22 2n @9,4 c @9,3 @8,3 b @8,3 1m 1o 28 @7,3 1m z @6,3 12 @5,3 @m,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 @9,8 1 9 @8,5 6 @7,3 @6,5 @5,4 @m,3 @q,3")) (.split 5 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3t 3s 2v 2w 2x @9,4 3r @9,3 @8,3 3q @8,3 1m 1o 3i @7,3 1m 3g @6,3 2p @5,3 @m,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 d @8,5 e @7,3 @6,5 @5,4 @m,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3w 3s 2v 2w 2x @9,4 3v @9,3 @8,3 3o @8,3 1m 1o 3n @7,3 1m 3h @6,3 37 @5,3 @m,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 1 9 @8,5 6 @7,3 @6,5 @5,4 @m,3 @q,3"))))))) (.split 6 (.split 7 (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 24 1h 1a @9,5 23 1g 19 @8,4 1z 1f 18 @7,3 1y 1e 17 1m 1o 14 1d 16 1m z 1c 15 12 1v 1n 12 1v 12") (curvatureValues 45 "0 0 1 2 8 7 4 0 @1,3 @9,3 5 6 @8,5 3 9 1 @7,3 9 3 2 0 0 6 5 8 0 0 4 7 0 0 a @q,3")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 24 22 2n @9,5 23 1g 22 @8,4 1z 1f 1g @7,3 1y 1e 1f 1m 1o 14 1d 1e 1m z 1c 1d 12 1v 1c 12 z 1m") (curvatureValues 45 "0 0 1 2 8 7 4 0 @1,3 @9,3 5 6 @8,5 3 9 @8,3 1 9 3 9 0 0 6 5 3 0 0 4 5 @4,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1s 33 34 35 2f 2w 2x @9,5 3l 2v 2w @8,4 3k 2u 2v @7,3 3j 2t 2u 1m 1o 3i 2s 2t 1m 3g 2r 2s 2p 2q 2r 12 z 1m") (curvatureValues 45 "0 0 1 2 3 c 6 0 @1,3 @9,3 9 1 @8,6 2 @8,3 1 d 3 2 0 0 e c 3 0 0 b c @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u 3e 2f 2w 2x @9,5 d 2v 2w @8,4 c m 2v @7,3 3o l m 1m 1o 3n 3a l 1m 3h 39 3a 37 38 39 12 z 1m") (curvatureValues 45 "0 0 1 2 3 5 6 0 @1,3 @9,3 9 1 @8,6 2 @8,3 1 9 3 2 0 0 6 5 3 0 0 4 5 @4,3 @q,3"))))) (.split 8 (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1j 1k 1l 2j 24 2o 2n @9,5 23 24 22 @8,4 1z 23 1g @7,3 1y 1z 1f 1m 1o 14 1y 1e 1m z 14 1d 12 z 1c 1m z 12") (curvatureValues 45 "0 0 1 2 8 7 4 0 @1,3 @9,3 5 @9,4 1 2 3 5 6 @7,3 9 3 9 0 0 6 9 3 @5,3 5 0 0 @q,4")) (.leaf 0 (trigIndices 45 "1m 1o 1s t u v 2f 22 2x @9,5 d 2f 2w @8,4 c d 2v @7,3 b c m 1m 1o 28 b l 1m z 28 k 12 z 1t 1m z 12") (curvatureValues 45 "0 0 1 2 3 5 6 0 @1,3 @9,3 9 @9,4 @8,4 1 @7,3 9 3 2 0 0 6 9 3 @5,3 5 0 0 4 @q,3"))) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1s t u v 2f 22 2n @9,5 d 2f 22 @8,4 c d 2f @7,3 b c d 1m 1o 28 b c 1m z 28 b 12 z 28 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 5 6 0 @1,3 @9,3 9 @9,4 @8,7 1 9 3 9 0 0 6 9 3 @5,4 @4,3 @q,3")) (.split 6 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3t 3u 2v 2w 2x @9,5 3s 2v 2w @8,4 3r 3s 2v @7,3 3q 3r 3s 1m 1o 3i 3q 3r 1m 3g 3i 3q 2p 3g 3i 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 d 1 0 @1,3 @9,3 2 @9,4 @8,7 1 d 3 2 0 0 e d 3 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3w 3b 2v 2w 2x @9,5 3s 2v 2w @8,4 3v 3s 2v @7,3 3o 3v 3s 1m 1o 3n 3o 3v 1m 3h 3n 3o 37 3h 3n 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 1 0 @1,3 @9,3 2 @9,4 @8,7 1 9 3 2 0 0 6 9 3 @5,4 @4,3 @q,3")))))) (.split 7 (.split 8 (.leaf 0 (trigIndices 45 "1m 1o 1s t u v w 25 1a @9,6 e 1u @8,5 d n @7,4 c m @6,3 b l 1m 1o 28 k 1m z 1t 12 1v 12") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,4 6 @8,6 9 1 @7,5 2 @6,3 9 3 0 0 6 5 0 0 @z,4")) (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1s t u v 3x 22 2n @9,6 2f 22 @8,5 d 2f @7,4 c d @6,3 b c 1m 1o 28 b 1m z 28 12 z 1m") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,4 6 @8,6 9 @8,3 @7,4 @6,3 9 3 0 0 6 @9,3 @q,4")) (.split 7 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3t 3u 31 2w 2x @9,6 2v 2w @8,5 3s 2v @7,4 3r 3s @6,3 3q 3r 1m 1o 3i 3q 1m 3g 3i 2p 3g 1m") (curvatureValues 45 "0 0 1 2 3 d e 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 d 3 0 0 e d @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3w 3b 3c 2w 2x @9,6 2v 2w @8,5 3s 2v @7,4 3v 3s @6,3 3o 3v 1m 1o 3n 3o 1m 3h 3n 37 3h 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 @9,4 1 @8,6 2 @8,3 @7,4 @6,3 9 3 0 0 6 9 @4,3 @q,3"))))) (.split 8 (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1s t u v 3x 2o 2n @9,7 22 @8,6 2f @7,5 d @6,4 c @5,3 b 1m 1o 28 1m z 12") (curvatureValues 45 "0 0 1 2 3 5 4 0 @1,3 @9,8 @8,4 6 @7,5 9 @6,5 @5,3 @9,3 @i,3 0")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 1z 3y 2f 22 2x @9,7 2w @8,6 2v @7,5 3s @6,4 1e @5,3 2a 1m 1o 28 1m z 12") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 @9,8 @8,4 1 @7,5 2 @6,5 @5,3 9 0 0 @q,4"))) (.split 9 (.split 9 (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3t 3u 31 32 3z @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 d e 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 3w 3b 3c 3d 40 @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 9 6 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3"))) (.leaf 0 (trigIndices 45 "1m 1o 1s 2d 41 3s 2v 2w 2x @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 1m 1o 1m") (curvatureValues 45 "0 0 1 2 3 2 1 0 @1,3 @9,8 @8,7 @7,4 @6,5 @5,4 @4,3 @q,3")))))))))))))))))))))

def certificate : Topology 202 where
  boundary := 10
  interior := 2
  index := 9875
  vertices := 34
  edgeCount := 56
  pairCount := 45
  rowCount := 1
  faces := [(0,1,10),(0,9,10),(1,2,10),(2,3,10),(3,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_10_2_9875

namespace case_11_1_328

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,11), (0,12), (1,12), (1,13), (2,13), (2,14), (3,14), (3,15), (4,15), (4,16), (5,16), (5,17), (6,17), (6,18), (7,18), (7,19), (8,19), (8,20), (9,20), (9,21), (10,21), (10,11), (23,11), (23,12), (23,13), (24,11), (24,13), (24,14), (25,11), (25,14), (25,15), (26,11), (26,15), (26,16), (27,11), (27,16), (27,22), (28,11), (28,21), (28,22), (29,16), (29,17), (29,22), (30,17), (30,18), (30,22), (31,18), (31,19), (31,22), (32,19), (32,20), (32,22), (33,20), (33,21), (33,22)]
def edges : Fin 55 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 55 → Fin 34 × Fin 34 := anchorPairs11 34

def gapPairs : Fin 55 → ℕ × ℕ := gapPairs11

def rows : Fin 1 → Row 34 55 55 :=
  ![⟨rationalVector 55 1000000000000000 "0 @1,9 2gm8ex7ch6 @b,a 2gm8ex7f5t @a,9 2ghh7ql22c 0 2ghh7qktec 4r76ls1k 4r76l4gl @p,a @1,9", rationalVector 55 1000000000000000000 "0 @1,17 y6ssv8zn2m7 @b,a", [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 11 1 55 202 :=
  .leaf 0 (trigIndices 55 "8 1q 1 2 3 4 5 6 42 g @a,9 @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 1q 8") (curvatureValues 55 "0 0 1 2 3 3 2 1 0 @1,3 @a,9 @9,8 @8,5 @7,6 @6,5 @5,4 @4,3 @y,3")

def certificate : Topology 202 where
  boundary := 11
  interior := 1
  index := 328
  vertices := 34
  edgeCount := 55
  pairCount := 55
  rowCount := 1
  faces := [(0,1,2),(0,2,3),(0,3,4),(0,4,5),(0,5,11),(0,10,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_11_1_328

namespace case_11_1_966

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,11), (0,12), (1,12), (1,13), (2,13), (2,14), (3,14), (3,15), (4,15), (4,16), (5,16), (5,17), (6,17), (6,18), (7,18), (7,19), (8,19), (8,20), (9,20), (9,21), (10,21), (10,11), (23,11), (23,12), (23,13), (24,11), (24,13), (24,14), (25,11), (25,14), (25,15), (26,11), (26,15), (26,21), (27,15), (27,16), (27,22), (28,15), (28,21), (28,22), (29,16), (29,17), (29,22), (30,17), (30,18), (30,22), (31,18), (31,19), (31,22), (32,19), (32,20), (32,22), (33,20), (33,21), (33,22)]
def edges : Fin 55 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 55 → Fin 34 × Fin 34 := anchorPairs11 34

def gapPairs : Fin 55 → ℕ × ℕ := gapPairs11

def rows : Fin 1 → Row 34 55 55 :=
  ![⟨rationalVector 55 1000000000000000 "0 @1,7 2gm8ex5o2a @9,8 0 0 2gm8exsgyy @b,a 0 0 2bnvtiifig 2bnvtin4hr @5,3 4ycle7v5l 4yclefzes @j,c @1,4", rationalVector 55 1000000000000000000 "0 @1,11 y6ssv8zn2m6 @h,g", [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 11 1 55 202 :=
  .leaf 0 (trigIndices 55 "8 1q 1 2 3 4 5 6 42 g @a,9 @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 1q 8") (curvatureValues 55 "0 0 1 2 3 3 2 1 0 @1,3 @a,9 @9,8 @8,5 @7,6 @6,5 @5,4 @4,3 @y,3")

def certificate : Topology 202 where
  boundary := 11
  interior := 1
  index := 966
  vertices := 34
  edgeCount := 55
  pairCount := 55
  rowCount := 1
  faces := [(0,1,2),(0,2,3),(0,3,4),(0,4,10),(4,5,11),(4,10,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_11_1_966

namespace case_11_1_1208

def edgesArray : Array (Fin 34 × Fin 34) := #[(0,11), (0,12), (1,12), (1,13), (2,13), (2,14), (3,14), (3,15), (4,15), (4,16), (5,16), (5,17), (6,17), (6,18), (7,18), (7,19), (8,19), (8,20), (9,20), (9,21), (10,21), (10,11), (23,11), (23,12), (23,13), (24,11), (24,13), (24,14), (25,11), (25,14), (25,15), (26,11), (26,15), (26,22), (27,11), (27,21), (27,22), (28,15), (28,16), (28,22), (29,16), (29,17), (29,22), (30,17), (30,18), (30,22), (31,18), (31,19), (31,22), (32,19), (32,20), (32,22), (33,20), (33,21), (33,22)]
def edges : Fin 55 → Fin 34 × Fin 34 := fun e => edgesArray.getD e.val (0, 0)

def anchorPairs : Fin 55 → Fin 34 × Fin 34 := anchorPairs11 34

def gapPairs : Fin 55 → ℕ × ℕ := gapPairs11

def rows : Fin 1 → Row 34 55 55 :=
  ![⟨rationalVector 55 1000000000000000 "0 @1,7 1ikisww3nl @5,4 i2d13l57j ca85hafou ca85f10jc i2d12ho3z @8,4 1ikisumurp @m,8 0 1ikisvw0vw 1ikiswwfny mp57qo9uc @9,6 3tuz @4,3 y7mt i89a f1ots9g12 f1otr9sve mp57q5710 4vk6 @f,5", rationalVector 55 1000000000000000000 "0 @1,y 1gy4nh2t1pl 2007xf2921v 1gy4ndn70vv 0 ikysj5zgi3x @a,5 a3d4ymkukpr 1vhovvbt0t7 0 1gy4nfhq5xu a3d4xgr0fla 0 2007xcwmjhj 0 1gy4nc24548 0", [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]⟩]

def tree : ForestTree 11 1 55 202 :=
  .leaf 0 (trigIndices 55 "8 1q 1 2 3 4 5 6 42 g @a,9 @9,8 @8,7 @7,6 @6,5 @5,4 @4,3 8 1q 8") (curvatureValues 55 "0 0 1 2 3 3 2 1 0 @1,3 @a,9 @9,8 @8,5 @7,6 @6,5 @5,4 @4,3 @y,3")

def certificate : Topology 202 where
  boundary := 11
  interior := 1
  index := 1208
  vertices := 34
  edgeCount := 55
  pairCount := 55
  rowCount := 1
  faces := [(0,1,2),(0,2,3),(0,3,4),(0,4,11),(0,10,11),(4,5,11),(5,6,11),(6,7,11),(7,8,11),(8,9,11),(9,10,11)]
  edges := edges
  anchorPairs := anchorPairs
  gapPairs := gapPairs
  rows := rows
  tree := tree


end case_11_1_1208

end DiskCovering.N12.Lower.Residual.ActualData.Inputs.Actual
