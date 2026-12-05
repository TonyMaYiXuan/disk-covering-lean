module

public import DiskCovering.N21.Lower.Residual.Certificate
meta import DiskCovering.N21.Lower.Residual.Certificate
public import DiskCovering.N21.Lower.Residual.B12Input
meta import DiskCovering.N21.Lower.Residual.B12Input
public import DiskCovering.N21.Lower.Residual.PhysicalGraphs
meta import DiskCovering.N21.Lower.Residual.PhysicalGraphs

@[expose] public section

/-! Generated directly from the original B12 certificate. Five checked
41-vertex role networks replace 38 repetitions of physical Schur elimination.
Every original record retains its weight index and its complete 12-anchor
simplex. The same map identifies anchor roles, rods, owners and face witnesses.
The 38 lower responses are cheap derived arrays, never independent witnesses. -/

namespace DiskCovering.N21.Residual.B12Data
open scoped BigOperators

-- Original certificate SHA256: 723d0d02b5fcfffbf25a2e9d880c8a9577bd300798fa2d5f652c4b0c3dab4594
def payload : CompactData.Payload := ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 h2829 j3ob6 lulol kz16c j0fyl nhtug mk7j2 k86wt k871f mk7nm nhttq j0fxw kz16c luloi j3obk h282n 6au4j 4rd70 44me0 gy2mo halwh dla2e b2q6x dla2e 66g2c 718u7 66g2b 9izeh 718ub 9izeh 66g2a b2q6p 66g2a dla2a gy2mn dla2a halwg 6au4k 44me0 4rd70 gsly0 1 gsly0 1 17 1 1 oxuwg ms6ee l4v4a om6n0 pnd0y itzeo j3v29 j6ipb iwfmo qbszc qvczw kzht7 ggd2i jsfmu 1 1 1 gp1yz f88nw d6muy al4f0 d6muy 7fnir elj7h 7fnir hsz55 c5bh6 hsz55 hmpax f1ksj hmpax 6lgjv gkoe7 6lgju iid7b 7bro9 7bro9 1 f88nx 1 f88nw 2 17 877ao bva5h rne2w 11hk7b 1 1 1 1 mie33 cjufw qbt5l nqjub tkpp9 q0ntp lbqwi nmdf6 73cha 6ay99 24jlx pkk1q pkk1q @h,4 1 1 1 ecwpg 1 ecwpg gbjka ecwpg l27vb w6z9v l27vb xlbas g1mic g8tf1 6ay99 pyslt 1 pyslt 3 17 1 1 vh6s4 mbq5p m5ud2 lrgu2 lehqb ru86j ru86j lehqb lrgu2 m5ud2 mbq5p vh6s4 @12,5 jmya2 8br70 inw4f dw4to inw4f j7odc fhynl j7odc 9a3aa fhynl 9a3aa j7odc dw4to j7odc inw4f jmya2 inw4f 8br70 1 1 1 8br70 1 8br70 4 17 1 1 nqyug q8xni r0iio ip4wu j1c6m itm18 iq94q ovb12 p0leg j1e6s kh24m jrum2 htxap o5kh5 1 1 1 b9jmp bwgpu 4e380 etwob 4e380 gp09a bhrij gp09a he699 e5eb2 he699 8309k elebz 8309k hp415 gj8ts hp415 kdeze c830o c830o 1 bwgpu 1 bwgpu 12 0 f 1 1 n 2 2 13 4 3 1z 1 4 3r 3 5 r 0 6 17 0 7 23 1 8 3v 1 9 1f 0 a 2b 1 b 43 3 c 2r 1 d t 0 e 19 0 f 25 0 g 1h 0 h 2d 2 i 1l 0 j u 0 k 1a 0 l 26 0 m 3y 0 n 1i 0 o 2e 2 p 46 2 q 2u 0 r 4m 0 s 5i 1 t 1m 0 u 2i 0 v 4a 0 w 2y 0 x 4q 0 y 36 0 z 1o 0 10 2k 2 11 30 0 5 0 3c 1dvsju7suu 17xg43858 165z6u7pf aogxvidk d74igaza 2mtil8av 2d0euye9 1uqz8hns 22g86zl4 7zkwdeut 6gpjo9n0 p4b9qmbo q64h7b4u 12b1x4mtw y7r6tbb0 1d6ka3dyn 1b7i473kd byg3fj4j erxxr8rb 2y5pupj7 2n6e05n4 22qc41qv 2bcqmsic 8xyxtye2 78jd72pm s4gcwaj7 tascdz14 16vyrwrje 12b1x7zp1 1jwdldwlkq 2kvfjse19 36rs7luqf k4rzez9s i1syfpr8 8vht6k2x 9wcuuby6 kjmqbnal gmiatk5i 1opvootr2 1r99yhhmt tascjupb q64heuro 2h58uva8p 325yhfz7m jbosx9cq hbq3kwxu 8io70kxj 9i1zbim6 jpy37mor fyhk2j41 1ma5gjp2y 1opvoghmq s4gcy2p7 p4b9uew8 1kr7ig4zhx 16vffppz6 12frstdmu ebpxvioy fz80y4ns 8rvfyecy 73lr0gs5 fyhke88v gmib3gpy 78jdctoj 6gpjtywb 1gzcsxx2t 1bi1xc72m hpbmj3ez jqusnlt5 aucq8uow 8rvfwkjy jpy3hz7u kjmqjlum 8xyxz732 7zkwislm 1n73ao1gkp 1o4zzk414 1v2shbtym jqurt8rp fz8068c6 9i1z3iqy 9wcukn49 2bcqldr4 22g85wry 1hx1nq7si 1o4zxzq7s hpblb9wy ebpwt2qp 8io6lfbh 8vhspjse 22qc0u6b 1uqz5sa7 1n73oaaqwx 1bi1yn507 12frtncuc hbq4c2qa i1sz5j7o 2n6e4n59 2d0ez63m 1gzct0lqd 16vffiyn9 jbot9fpj k4rzowg0 2y5pwy52 2mtinglx 1kr7gee84h 325yg8ydm 36rs5x9ul erxxmezb d74id5el 2h58tdwce 2kvfhw0q6 byg394tv aogxqqdi 1jwdlamr98 1b7i4gbpr 165z765f3 1d6ka68wi 17xg49moz 1dvskzm0kt 1 3c 29ng3 9vek 90nm 27nv 2ks8 smc l0j gko gmz ueo 16ct 6xlu 5ext 4ujw 5txn @e,e 1rtjvsejib 2r8m7lvil 37l1x9o3b urpdmxjh mlc6p1tm b8nymikj ba885k6s c3060ob1 gtxp509d 28i3sp3hx 1qvdlmlpw vqif4nv8 1263i69n4 2init7wmx 2xl1rc4db s3va4y41 kmyxl7l1 a9nkqfu4 ab2z0p7i b1dab0rc fdiff4c9 21jd96f1y 1lfk053ot sznwv1vk yv7oxe5l 1pp4uik5oc 1p7l1vyr2 18xzsn4ar hfefjzt0 hhtnz04w 8kyl2z02 byd41eoh j9f5k7hq f1juujo0 79odtei2 8qpvtdad 1zaj4ukax 1gchmzvkq kaql1qtn kdk6pr1o 9zuk2xx8 dx8xxgce mfmrr0bc hiqyvnqo 8grzo0mj a6jzzd6h 1lpwo88i7m 3dwezzz0o 3edd5y8zt 1cn7e5ys2 1vrbrjssh gd0gny8q cs0dgq7h 3tcf3rzv 4l6nasyt 2hi7w3o67 2hunwq24l zptykq6v 1dr37m25k c0hhshtz 9drjnx9n 2sugtsgp 3dacwrxi 1dkovfk6b8 2hj4dw95k 3gpmc4ze1 m6un8up3 hbw2vf2m 3tw8aak2 4luh1ifx 2hvkj1afx 3h6yknrg5 m9xpui19 heatpz8z 3ufeig0f 4mhj6cpe 1mlc6aue08 1l7st6ove 18oo97gdk 94qocg85 azdjt6x5 27p6j8x69 1q8se1jao cpx0goza faqi5ktv 1r2wwbp6z4 27kah0n23 2novnafcw 1q4yvz7nt 22qeec5xa 1dmt06qh9q 2 3c pdjltgyvx riy2pp7i 11bj9lpe1 efm efm 5qi 5qi 2jzc55ch 1faa98rw 6470e73h 5ij1hrql qbset2yx n5ss5klm 13c9pyk8c 17kou9v7w 13ubc7r3y 1i0npgr0z kw4 kw4 8ax 8ax 3p4w5aql 228cj59l 8uppgpdv 7zcrixh3 123ujayel xiuv4oxc 1kxxphzcs 1r2jvc8v4 2fd3j2g7op 7aev 7aev 2cil 2cil aivh89wk 5v8w4ej7 p6zjqsn7 mpqu2t2r 30fysjb9a 2nefufl6u 1nrogs9zq 1u78tf0ew 9vs5 9vs5 36l6 36l6 e9ojh2si 7yese66g y5palu2w uspgsghc 4311bgf00 3lcg4tigr 2919o6jvl 2hr86gc8l 2f5am 4pl0 4pl0 34u1 1qwu 14s2 10rm 1v7x 1n4v wsn 10bp @a,a 2f5am 9zwv 5koa 2p57 2fl3 1l44 1e8t haw j5x @8,8 177n6s3si5 4a9dejf17 3v2ycwwdn 1v4imwf3n 1n1vvh895 dk6dqeoh f0pqyq04 2e0d4hnvg 25jp8rriy 11fd5351p wxbh2qnm 7k6usk83 8dhey3wk 1tapdqroq7 4gowh6lof 3xd5o45ym wgnbcm7b zyf2699l 40vpb85ad 3jgeygn8w t9nr68eu wf1zwohe 1x38hyl8gk 3vq8i9zci 4arldrwft 3ex95z4vn 3s5i4rtn1 1m80m1iaw0 3 3c 29v3o c6p4 8n5g 2twv 2s2r 15mh 1i55 13q0 ujc 1ry2 1t4b 5e3a 7lni 1hl0 1hl0 @e,e 1yfpnqvrur 4cophmufd 49v2lif15 1mp3y9o1h 24cnhoper mel1goiq h833pun1 ipfx685h j1srqzzo 1au1cc8l9 1u1697uvr 7lni 7lni 334qhk1q8 314ndkp14 15mqw0nkg 1i5igkxzv fw2ujip4 c7swurv1 d9n9vv6l diesek6b x7u9vu0n 1au1cc8l9 5e3a 5e3a 1l2hd9osr2 2s8qvq8ut 3me4bh0c2 seyjhaj5 lufimipj b090odow b7irl2io diesek6b j1srqzzo 1t4b 1t4b 2qfq1cw51 3k1jfsgpw rwizmy3g lg9e4ge9 at3zjxsd b090odow d9n9vv6l ipfx685h 1ry2 1ry2 1s8modkmch 1yorxlw0n 1icdg0lb3 lg9e4ge9 lufimipj c7swurv1 h833pun1 ujc ujc 2jy5b0vy7 1yorxlw0n rwizmy3g seyjhaj5 fw2ujip4 mel1goiq 13q0 13q0 1s8modkmch 3k1jfsgpw 3me4bh0c2 1i5igkxzv 24cnhoper 1i55 1i55 2qfq1cw51 2s8qvq8ut 15mqw0nkg 1mp3y9o1h 15mh 15mh 1l2hd9osr2 314ndkp14 49v2lif15 2s2r 2s2r 334qhk1q8 4cophmufd 2twv 2twv 1yfpnqvrur 8n5g 8n5g c6p4 c6p4 29v3o 4 3c 29ng3 8shu 9pst 1mwj 14rr i9l i27 h0o mlj 26l7 1nt5 5csi 5674 5mxu 7mwo @e,e 1xe1quqqv4 1frkwewxh ztwbalo0 dpmcqosn dk20iemv 7qym0jsm aaf288ba jhezrev2 ett6bqb9 19pabgo6v 1850j7tyk vtslorj5 1744gtzkf 1l7ojyqt4 13lmqaiq8 f5karei7 ezevlloz 8kbdn4u1 bdeadttl lj843czf gdzd84jt 1eif0z00u 1cs82lvs4 z6d4hoii 1bng97r9p 1nj2yhhk38 3jgt83w9m 3i12tl61x 1f3fva160 1vuhx74an gisqatzm cko2vkxl cc2cx8hy bwvlgz2h 6t559nrh 982s40fp 2g8726276 2f8dz6sbt zd6sy33v 1aylnjr9x bfp1z4vv 8pbic4q3 8jd4rw2l 88uonq5o 4pof5xhx 6dumqxvi 1d8gtags86 2f36krxva 37n1ntihu nmkjc7jl hzbnax45 9bi7xb7h 9014fh8m 3ds9k00q 4kz1l1ei 2e3u51d5m 36c423s5p nczbrlsk hs0xcf7j 97q1w1fz 8wdm1wx4 3ceu62w4 4j436ge3 1knkd9hsvb 1pq76h9mu 1az72y7z7 kh4oltve jrx2wk4p 5vouss67 7yrezat5 29yqr482c 1qdnhad4n r6sokxw8 q9bivcvk 7t3c61ag akrxec4h 1l3ioftsyx 3osmx78ax 3k94otdvz 1002fzi39 1cros8zjt 2t2aaoc0d 2plulmf20 red8jo1b 1145rotek 1fbiz84gmv 2hge43xnn 3d6fh0rzk 2ee8yfs3c 39185w3yv 1jo5wy03jj b 0 c 3sr77gzykagv 3sr77gzykagx 6kv8du5vy5iu 6kv8du5vy5iv 6wh1ot4stcrj 6wh1ot4stcrk 6jpl27ewsq9k 6jpl27ewsq9l 6jpl27ewsq9k 23lmmxmori65 1pm9wf20u6uo 1e13yfroj1x1 1 c 6kv8du5vy5iu 6kv8du5vy5iv 3sr77gzykagv 3sr77gzykagx 4c5616sq0l6l 4c5616sq0l6m 3ora307mlmzv 3ora307mlmzw 3ora307mlmzv 7ti7or2fvtdu 75eq8msf60wa 6inscvbvta4w 2 c 7lieexzx4kxr 7lieexzx4kxt -1 1 knjqzrj2p98 knjqzrj2p99 -6w251vymg34 -6w251vymg33 -6w251vymg34 fkstbxxlbsn9 et93o046y74v e1mvaptyf9dg 3 c 6kv8du5vy5iu 6kv8du5vy5iv -3sr77gzykagx -3sr77gzykagv -3cjldemh3jz1 -3cjldemh3jz0 -40mtzuebw3tl -40mtzuebw3tk -40mtzuebw3tl n8a95pi8x4vo mkwhlt3w4kvo lw1u5fha8ua3 4 c 3sr77gzykagv 3sr77gzykagx -6kv8du5vy5iv -6kv8du5vy5iu -6cf8fwwd79dn -6cf8fwwd79dm -6qee59tfuusq -6qee59tfuusp -6qee59tfuusq sntcrwar5i6g sb244fq0wor0 rvu8mjt45igo 5 c -1 1 -7lieexzx4kxt -7lieexzx4kxr -7l5wgnous9qc -7l5wgnous9qb -7l5wgnous9qc -7l5wgnous9qb -7lieexzx4kxs udclkcjygmul ueqlr7fek0nh udclkcjygmul 6 c -3sr77gzykagx -3sr77gzykagv -6kv8du5vy5iv -6kv8du5vy5iu -6qee59tfuusq -6qee59tfuusp -6cf8fwwd79dn -6cf8fwwd79dm -6qee59tfuusq rvu8mjt45igo sb244fq0wor0 sntcrwar5i6g 7 c -6kv8du5vy5iv -6kv8du5vy5iu -3sr77gzykagx -3sr77gzykagv -40mtzuebw3tl -40mtzuebw3tk -3cjldemh3jz1 -3cjldemh3jz0 -40mtzuebw3tl lw1u5fha8ua3 mkwhlt3w4kvo n8a95pi8x4vo 8 c -7lieexzx4kxt -7lieexzx4kxr -1 1 -6w251vymg34 -6w251vymg33 knjqzrj2p98 knjqzrj2p99 -6w251vymg34 e1mvaptyf9dg et93o046y74v fkstbxxlbsn9 9 c -6kv8du5vy5iv -6kv8du5vy5iu 3sr77gzykagv 3sr77gzykagx 3ora307mlmzv 3ora307mlmzw 4c5616sq0l6l 4c5616sq0l6m 3ora307mlmzv 6inscvbvta4w 75eq8msf60wa 7ti7or2fvtdu a c -3sr77gzykagx -3sr77gzykagv 6kv8du5vy5iu 6kv8du5vy5iv 6jpl27ewsq9k 6jpl27ewsq9l 6wh1ot4stcrj 6wh1ot4stcrk 6jpl27ewsq9k 1e13yfroj1x1 1pm9wf20u6uo 23lmmxmori65"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem payload_decodes : (B12Input.decode payload).isSome = true := by
  native_decide

def input : B12Input.Input := (B12Input.decode payload).get payload_decodes

def U : ℚ := 131423 / 500000
def cap : ℚ := 8467 / 100000
def slack : ℚ := 12 * cap - 1

def weightTable : Array (Array ℕ) := input.weights
def assignment : Array ℕ := input.maps.map Prod.snd
def zeroMasks : Array ℕ := input.maps.map Prod.fst
def roleResponses : Array (Array ℕ) := input.responses

def zeroSet (j : Fin 38) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => (zeroMasks.getD j.val 0).testBit i.val = true)

def reflected (s : Finset (Fin 8)) : Finset (Fin 8) :=
  s.image (fun i => (⟨(8-i.val)%8,by omega⟩ : Fin 8))

def template (j : Fin 38) : Fin 5 :=
  let k := assignment.getD j.val 0
  if h : k < 5 then ⟨k,h⟩ else 0

def sourceAnchorIndexNat (j : Fin 38) (i : Fin 16) : ℕ :=
  let a := PhysicalGraphs.b12Guard (zeroSet j) (i.val/2)
  if i.val%2=0 then a else (a+1)%12

def sourceAnchorIndex (j : Fin 38) (i : Fin 16) : Fin 12 :=
  let a := sourceAnchorIndexNat j i
  if h : a < 12 then ⟨a,h⟩ else 0

def anchor (i : Fin 12) : Fin 37 := ⟨i.val,by omega⟩

def physicalVertex (j : Fin 38) (v : Fin 41) : Fin 37 :=
  if h : v.val < 16 then anchor (sourceAnchorIndex j ⟨v.val,h⟩)
  else ⟨v.val-4,by omega⟩

def roleRods (k : Fin 43) : Fin 41 × Fin 41 :=
  (#[(⟨0,by decide⟩,⟨24,by decide⟩), (⟨1,by decide⟩,⟨24,by decide⟩), (⟨2,by decide⟩,⟨25,by decide⟩), (⟨3,by decide⟩,⟨25,by decide⟩), (⟨4,by decide⟩,⟨26,by decide⟩), (⟨5,by decide⟩,⟨26,by decide⟩), (⟨6,by decide⟩,⟨27,by decide⟩), (⟨7,by decide⟩,⟨27,by decide⟩), (⟨8,by decide⟩,⟨28,by decide⟩), (⟨9,by decide⟩,⟨28,by decide⟩), (⟨10,by decide⟩,⟨29,by decide⟩), (⟨11,by decide⟩,⟨29,by decide⟩), (⟨12,by decide⟩,⟨30,by decide⟩), (⟨13,by decide⟩,⟨30,by decide⟩), (⟨14,by decide⟩,⟨31,by decide⟩), (⟨15,by decide⟩,⟨31,by decide⟩), (⟨24,by decide⟩,⟨32,by decide⟩), (⟨16,by decide⟩,⟨32,by decide⟩), (⟨17,by decide⟩,⟨32,by decide⟩), (⟨25,by decide⟩,⟨33,by decide⟩), (⟨17,by decide⟩,⟨33,by decide⟩), (⟨18,by decide⟩,⟨33,by decide⟩), (⟨26,by decide⟩,⟨34,by decide⟩), (⟨18,by decide⟩,⟨34,by decide⟩), (⟨19,by decide⟩,⟨34,by decide⟩), (⟨27,by decide⟩,⟨35,by decide⟩), (⟨19,by decide⟩,⟨35,by decide⟩), (⟨20,by decide⟩,⟨35,by decide⟩), (⟨28,by decide⟩,⟨36,by decide⟩), (⟨20,by decide⟩,⟨36,by decide⟩), (⟨21,by decide⟩,⟨36,by decide⟩), (⟨29,by decide⟩,⟨37,by decide⟩), (⟨21,by decide⟩,⟨37,by decide⟩), (⟨22,by decide⟩,⟨37,by decide⟩), (⟨30,by decide⟩,⟨38,by decide⟩), (⟨22,by decide⟩,⟨38,by decide⟩), (⟨23,by decide⟩,⟨38,by decide⟩), (⟨31,by decide⟩,⟨39,by decide⟩), (⟨23,by decide⟩,⟨39,by decide⟩), (⟨16,by decide⟩,⟨39,by decide⟩), (⟨23,by decide⟩,⟨40,by decide⟩), (⟨16,by decide⟩,⟨40,by decide⟩), (⟨17,by decide⟩,⟨40,by decide⟩)]).getD k.val (0,0)

def rods (j : Fin 38) (k : Fin 43) : Fin 37 × Fin 37 :=
  (physicalVertex j (roleRods k).1,physicalVertex j (roleRods k).2)

def rodTable : Array (Array (Fin 37 × Fin 37)) :=
  Array.ofFn (fun j => Array.ofFn (rods j))

def roleNumerator (s : Fin 5) (k : Fin 43) : ℕ :=
  (weightTable.getD s.val #[]).getD k.val 0

def weightTotals : Array ℚ := Array.ofFn (fun s : Fin 5 =>
  ∑ k : Fin 43, (roleNumerator s k : ℚ))

def roleWeights (s : Fin 5) (k : Fin 43) : ℚ :=
  (roleNumerator s k : ℚ)/(weightTotals.getD s.val 0)

def numerator (j : Fin 38) (k : Fin 43) : ℕ := roleNumerator (template j) k
def weights (j : Fin 38) (k : Fin 43) : ℚ := roleWeights (template j) k

def rolePairTable : Array (Fin 16 × Fin 16) :=
  ((List.finRange 16).flatMap fun i =>
    ((List.finRange 16).filter (fun j => i < j)).map (fun j => (i,j))).toArray

def roleBoundaryPairs (k : Fin 120) : Fin 16 × Fin 16 :=
  rolePairTable.getD k.val (0,0)

def rolePairs (k : Fin 120) : Fin 41 × Fin 41 :=
  (⟨(roleBoundaryPairs k).1.val,by omega⟩,⟨(roleBoundaryPairs k).2.val,by omega⟩)

def roleResponse (s : Fin 5) (k : Fin 120) : ℚ :=
  ((roleResponses.getD s.val #[]).getD k.val 0 : ℚ)/10000000000000000

def roleCertificate (s : Fin 5) : Network.Certificate 41 43 where
  edges := roleRods
  weight := roleWeights s
  order := (List.finRange 41).reverse.filter (fun i => 16 ≤ i.val)
  lower := Network.edgeMatrix rolePairs (roleResponse s)

def pairTable : Array (Fin 12 × Fin 12) :=
  ((List.finRange 12).flatMap fun i =>
    ((List.finRange 12).filter (fun j => i < j)).map (fun j => (i,j))).toArray

def pairs (k : Fin 66) : Fin 12 × Fin 12 := pairTable.getD k.val (0,0)

def mappedPairs (j : Fin 38) (k : Fin 120) : Fin 12 × Fin 12 :=
  (sourceAnchorIndex j (roleBoundaryPairs k).1,sourceAnchorIndex j (roleBoundaryPairs k).2)

def mappedMatrix (j : Fin 38) : Network.Mat 12 :=
  Network.edgeMatrix (mappedPairs j) (roleResponse (template j))

/-- This is one value, not a function rebuilding a cache at each lookup. -/
def responseTable : Array (Array ℚ) := Array.ofFn (fun j : Fin 38 =>
  Array.ofFn (fun k : Fin 66 => mappedMatrix j (pairs k).1 (pairs k).2))

def response (j : Fin 38) (k : Fin 66) : ℚ :=
  (responseTable.getD j.val #[]).getD k.val 0

def sinTable : Array Interval.Bounds :=
  input.taylor.map (fun r => ⟨r.getD 0 0,r.getD 1 0⟩)
def cosTable : Array Interval.Bounds :=
  input.taylor.map (fun r => ⟨r.getD 2 0,r.getD 3 0⟩)
def loCosTable : Array Interval.Bounds :=
  input.taylor.map (fun r => ⟨r.getD 4 0,r.getD 5 0⟩)
def hiCosTable : Array Interval.Bounds :=
  input.taylor.map (fun r => ⟨r.getD 6 0,r.getD 7 0⟩)
def curvatureTable : Array ℚ := input.taylor.map (fun r => r.getD 8 0)
def coefficientTable : Array (Array ℚ) := input.taylor.map (fun r => r.extract 9 12)

def flag (k : Fin 66) (i : Fin 12) : ℕ :=
  if (pairs k).1.val ≤ i.val ∧ i.val < (pairs k).2.val then 1 else 0

def distance (k : Fin 66) : ℕ := (pairs k).2.val-(pairs k).1.val

def term (k : Fin 66) : AngleTaylor.Term 12 where
  lowerTurn := (distance k : ℚ)*cap-slack
  upperTurn := (distance k : ℚ)*cap
  reference := (distance k : ℚ)/12
  sine := sinTable.getD (distance k-1) ⟨0,0⟩
  cosine := cosTable.getD (distance k-1) ⟨0,0⟩
  endpointLower := loCosTable.getD (distance k-1) ⟨0,0⟩
  endpointUpper := hiCosTable.getD (distance k-1) ⟨0,0⟩
  curvature := curvatureTable.getD (distance k-1) 0
  phase := fun i => slack*((distance k : ℚ)/12-(flag k i : ℚ))
  lower := fun i j => (coefficientTable.getD (distance k-1) #[]).getD
    (flag k i+flag k j) 0

def angles (j : Fin 38) : AngleEnergy.Data 12 12 66 where
  pairs := pairs
  weights := response j
  terms := term
  base := fun i => (i.val : ℚ)/12
  displacement := fun i h => slack*((i.val : ℚ)/12-if h.val < i.val then 1 else 0)
  target := U^2
  margin := 1/1000000

def actual (j : Fin 38) : Certificate 37 12 43 66 where
  rods := rods j
  weights := weights j
  order := (List.finRange 37).reverse.filter (fun i => 12 ≤ i.val)
  anchor := anchor
  angles := angles j

/-- Only the response-dependent arithmetic is repeated per original key.
The five original role networks and the shared Taylor domain have independent
actual check theorems, consumed by B12Sound.sound_distances. -/
def check (j : Fin 38) : Bool := AngleEnergy.checkCoefficients (angles j)

end DiskCovering.N21.Residual.B12Data
