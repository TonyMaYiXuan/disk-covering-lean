module

public import DiskCovering.N26.Lower.Residual.StarSixCells
meta import DiskCovering.N26.Lower.Residual.StarSixCells

@[expose] public section

namespace DiskCovering.N26.Residual.Star.Six.Data

open Envelope
open scoped Classical
noncomputable section

def row0 : Row := ⟨0/800, 74/800, (-4)/2, 3/2,
  918201/1000000, 328594/1000000, ![14487/1000000, 44547/1000000, 75558/1000000, 15322/1000000], 709628/1000000, 654505/1000000, 217862/1000000⟩
def code0 : CompactData.Payload := ⟨401, "0 @1,7 23u5 2355 0 22fv 21qg 0 0 210q 20ar 0 1zkl 1yu6 0 0 0 1y3h 1xcj 0 1wl9 1vts 0 0 1v1y 1u9r 0 1tha 1soi @z,4 1rvf 1r1w 0 1q7y 1pdo 0 0 1oj2 1nny 0 1mse 1lwc 0 0 0 1kzx 1jjg 0 0 1ilw 1i4w 0 1hnq 1gy6 0 0 0 1ggo 0 1fz5 1fqa 0 0 1fhb 1f8g 0 1ezh 1en2 0 0 0 1ee0 1e4x 0 1dvr 0 1dpw 1dl9 0 0 0 1dgm 1d8n 0 1d40 1czc 0 0 1cun 1cq1 0 1cle 1cgt @2u,8 1cc4 1c7j 0 1c2y 1byb 0 0 1btq 1bp6 0 1bkn 1bg1 0 0 0 1bbh 1b6z 0 1b2g 1axv 0 0 1ate 1aov 0 1akb 1afv @3q,4 1abd 1a6v 0 1a2f 19xy 0 0 19tj 19p2 0 19km 19g8 0 0 0 19bs 197c 0 192z 18yk 0 0 18u5 18pt 18kb @4i,4 18bj 183z 0 17vd 17mq 0 0 17e4 175l 0 16vf 0 16ok 16kb @45,4 16g5 16bw 0 167o 163i 0 0 15z8 15v2 0 15qw 15mq 0 0 0 15ik 15ef 0 15aa 1565 0 14zz 14s5 @31,5 14ki 14cb 0 1459 13x6 0 0 13p4 13h3 0 1393 134f 0 0 0 12wh 12ok 12dc 0 11xo 11lj 0 0 0 1164 10qv 0 10k0 zwo 0 0 0 zhq zae 0 z30 ysb 0 0 yl0 yds 0 0 y9v y69 0 xzb xvp @4g,6 0 xs5 xol 0 xl0 xhg 0 0 xdv xac 0 x6t x3b 0 0 0 wzq ww8 0 wsp wp4 0 0 wlm wi1 0 weg wav 0 0 0 w7a w02 0 vsu vlj 0 0 vhi va5 0 v2p uv9 0 0 0 unr u8m 0 u1l tm1 0 0 sxx 0 si1 s9x 0 0 ryg 0 rto rpj 0 0 ri3 rdy 0 r9q r5m @24,6 r1f qx8 0 qsy qor 0 0 qkh qg8 0 qbv q7m 0 0 0 q3a q29 puj 0 plp pg8 0 0 0 p7a oy9 op3 0 o6n nw3 0 0 nct m8z l34 @4p,4 j3g cjv xd xd 0 0 0 xd xd xd 0 @3,5"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0 : row0.verify code0=true := by native_decide

attribute [irreducible] code0

def row1 : Row := ⟨74/800, 148/800, (-4)/2, 3/2,
  876534/1000000, 313689/1000000, ![11513/1000000, 30526/1000000, 38430/1000000, 39669/1000000], 687758/1000000, 629620/1000000, 207894/1000000⟩
def code1 : CompactData.Payload := ⟨535, "0 @1,8 29jq 294r 28pk 0 27v3 2708 0 0 264z 259c 0 24dd 23gw 0 0 0 22k1 21mn 0 20oy 1zqm 0 0 1yrv 1xsj 0 1wsq 1vsa 0 0 0 1urb 1snb 0 0 1qgo 1pc7 0 1o6u 1mhi @1d,4 1lvj 1lb1 0 1k76 1jmv 0 0 1j2u 1iiu 0 1hql 1h6w @1t,4 1gvp 1gdl 0 1g3u 1fua 0 0 1fkl 1fay 0 1ey2 1eoh 0 0 0 1ef0 0 1e8w 1e46 0 0 1dze 1duq 0 1dmq 1di1 0 0 0 1dda 1d8m 0 1d3x 1cz6 0 0 1cuh 1cpq 0 1cky 1cf2 @32,8 1caf 1c5p 0 1c0z 1bwd 0 0 1br3 1bma 0 1bhk 1bcu 0 0 0 1b80 1b3a 0 1ayl 1atx 0 0 1ap6 1aki 0 1afs 1ab6 @3w,4 1a6k 1a2f 0 19xs 19t3 0 0 19og 19jw 0 19fc 19ap 0 0 0 1965 192n 0 18y5 18tn 0 0 18p2 18kh 0 18fz 18bj @1u,5 1870 182k 17vw 0 17ng 17f5 0 0 176a 16x2 0 0 16py 16lj 0 16h9 16cw @2g,4 168m 1649 0 15zz 15vo 0 0 15rg 15n8 0 15ix 15en 0 0 0 15ag 156a 0 1521 14xv 0 0 14tn 14pj 0 14lc 14h8 @3a,6 14d1 148z 1436 0 13v1 13ne 0 0 13gi 138f 0 130h 12sj 0 0 0 12kp 12g4 0 128d 120n 0 0 11t1 11le 11ak @43,4 10yx 10ri 10k7 0 105q 0 zzu zkg 0 0 0 zdk 0 z6p z3a 0 0 yzw ywi 0 yt0 yma 0 0 0 yiw yff 0 ybz y8l 0 0 y54 y1r 0 xya xux @21,6 0 xrh xo1 0 0 xkp xiz xg5 0 0 xco x96 0 x6s x3a 0 0 0 wzq ww9 0 wsr wp8 0 0 wlr wi9 0 wet wbb @31,4 w7w w4h 0 w0z w0t 0 0 vxf vu2 0 vql vn8 0 0 0 vjs vgg vd1 0 v6c uzn @3p,4 usy umc 0 ufq u95 0 0 u2m u4d 0 txx tri 0 0 0 tl1 teo 0 szy stn 0 0 0 snd sk8 0 sh2 sdz 0 0 s7i s4e 0 s1a ry7 @2s,6 rv4 rs3 0 rp1 rly 0 0 riw rfu 0 rct r9r 0 0 0 r6q r3q 0 r0s qxr 0 0 qus qrs 0 qot qlu @3o,4 qis qft 0 qcs q9q 0 0 q6s q3q 0 q0m pxl 0 0 0 pxt put 0 prp pom 0 0 plj pig pfa @4g,4 p92 p2r 0 owe opz 0 0 orx olg 0 of0 o8f 0 0 o1u nol 0 0 nb4 n49 0 mxe mqh @2h,6 0 0 mjj mci m5f 0 lr3 lch 0 0 kxn kil 0 kmn k6w 0 0 jqv ito huu 0 0 fqy db1 a9o xd 0 0 0 xd xd xd 0 @3,5"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1 : row1.verify code1=true := by native_decide

attribute [irreducible] code1

def row2 : Row := ⟨148/800, 222/800, (-4)/2, 3/2,
  874367/1000000, 315162/1000000, ![18704/1000000, 14676/1000000, 31266/1000000, 43020/1000000], 683221/1000000, 622931/1000000, 207640/1000000⟩
def code2 : CompactData.Payload := ⟨425, "0 @1,7 2e8p 2d7g 0 2c5m 2b37 0 0 2a09 28wl 0 27sa 26na 0 0 0 25hj 24b4 0 233s 21vn 0 20mp 1y1w 0 0 0 1vhy 0 1t06 1rs1 0 0 1qkg 1pdh 0 1nni 0 1n0b 1lv4 @1b,4 1l9v 1kog 0 1k2t 1j94 0 0 1int 1i2k 0 1he9 1gs6 @1r,4 1gc0 1g1l 0 1fr5 1fh0 0 0 1f6v 1ewm 0 1emd 1e91 0 0 0 1dyy 1dow 0 1det 1d4v 0 0 1cv2 1cl6 0 1cb6 1c1e @2m,7 1bro 1bhy 0 1b85 1ayg 0 0 1aow 1afc 0 1a5p 19w8 0 0 0 19mu 19dd 0 193x 18uj 0 0 18oo 18fe 0 1863 17wv 0 0 0 17id 1715 0 16ia 0 165s 15tn 0 0 0 15kv 15c3 0 153b 14uq 0 0 14m4 14di 0 144x 13wg @46,5 13o1 13fq 0 137e 132f 0 0 12u5 12lw 0 12dr 125o 0 0 11t6 11ed 0 10yj 10mg 0 0 0 1070 zry 0 zd1 yye 0 0 yjy y5s 0 xru xe8 @2q,5 x0t wnp 0 0 wj8 wcz 0 w6t w0p 0 0 0 vuq vou 0 vj4 vdj 0 0 v83 v2n 0 ux7 urs @3j,4 umb ugy ubj 0 u0o tpw 0 0 0 teo t8y 0 t36 sp3 0 0 sj9 sdg 0 s7y s2g @47,5 rww rrd 0 rlm rfn 0 0 r9t r3w 0 qy0 qs2 0 0 0 qm8 qgc 0 qaf q4m 0 0 pyu pt2 0 pvm ppx @51,4 pk9 pen p91 0 oxv omt 0 0 obz o16 0 0 nqh nl9 0 ng0 n2f @42,5 0 0 0 mx8 ms2 0 0 mmx mke 0 mht mfb 0 0 0 mct ma9 0 m7s m58 0 0 m2r m08 0 lxp lva @2d,4 lsu lqc 0 lnv lld 0 0 liw lge 0 ldx lbe 0 0 0 l8x l6e 0 l3v l1c 0 0 kyq kw8 0 l1y kzd @1r,5 kwt ku8 0 kro kp4 0 kmh kh8 0 0 kc0 k6m k1a 0 0 jqj jfl 0 j4h ita @2g,4 j1b ipq idv 0 hpq h0k 0 0 gae fj2 0 eqc dvv @2w,4 czh c0k ayg 0 8ex 4dc xd 0 0 xd xd @3,6"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2 : row2.verify code2=true := by native_decide

attribute [irreducible] code2

def row3 : Row := ⟨222/800, 296/800, (-4)/2, 3/2,
  860723/1000000, 319684/1000000, ![32961/1000000, 0/1000000, 20769/1000000, 44465/1000000], 679410/1000000, 616261/1000000, 204870/1000000⟩
def code3 : CompactData.Payload := ⟨295, "0 @1,7 2h6r 2fva 0 2eis 2d5b 0 2bqr 28w1 0 0 2630 23cn 0 20o9 1y1h 0 0 0 1vdt 0 1sqi 1rfp 0 0 1q4z 1obn 0 1n26 1lkj @11,4 1kkg 1jy5 0 1jce 1iqh 0 0 1hwa 1haw 0 1gpc 1g3w 0 0 0 1ffm 1eue 0 1e9h 1dow 0 0 1d41 1cjo 0 1bze 1bf0 @1w,6 1ay5 1aee 0 19us 19b7 0 0 18rw 188n 0 17xs 17et 0 0 16k9 0 15us 1548 0 0 14m6 144a 0 13mg 134r @2q,4 12n9 1264 0 11p4 1188 0 0 10rh 10av 0 102z zmx 0 0 yva y3f 0 xhb wnt @3c,4 vv8 v3k 0 uwf u71 0 0 tiw 0 sxw spq 0 0 sho s9l 0 s1l rso @3x,4 rjl rb6 0 r2y 0 qus qqo 0 0 0 qmk qih 0 qef qa4 0 0 q5g q0r 0 pw4 pri @4m,4 pmt pi5 pdw 0 p5l oxa 0 0 oo5 0 oel o9v 0 0 nlm ngu 0 nc3 n7o @3h,6 0 0 n3g myz mu4 0 mkf mar 0 0 m10 lrd 0 lhn l83 0 0 0 kyn kpc 0 kg5 k73 0 0 jy2 0 k8p k4d 0 0 jzy jvo jrf @33,4 jix jak 0 j2b iu7 0 0 im8 ie9 0 i65 hxy 0 0 0 hpq hhd 0 h8w h07 0 0 gri gio 0 g9o g0i @3c,4 fr8 f89 0 eog e3z 0 0 dik cw4 0 c8i bje 0 0 0 asn 9zl 0 93t 847 0 6yx 3eo xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3 : row3.verify code3=true := by native_decide

attribute [irreducible] code3

def row4 : Row := ⟨296/800, 370/800, (-4)/2, 3/2,
  857370/1000000, 321506/1000000, ![41191/1000000, 0/1000000, 0/1000000, 44292/1000000], 673473/1000000, 610457/1000000, 204723/1000000⟩
def code4 : CompactData.Payload := ⟨285, "0 @1,7 2hn5 2g5m 0 2enn 2d7a 0 2bqr 28ud 0 0 25xv 232k 0 208l 1xfz 0 0 0 1uow 1r7o 0 0 1pbn 1nhi 0 1m68 1ko9 0 0 0 1je9 1i1h 0 0 1h4a 1gi7 0 1fw9 1fag 0 0 0 1eop 1e36 0 1dhp 1cwe 0 0 1cb8 1bq7 1atn @1o,5 19rj 18mp 0 17qq 16mz 0 0 15jz 14hu 0 137x 1270 0 0 0 116l 10f3 0 zg9 yi7 0 x7y vs0 0 0 0 u2e 0 szs s86 0 0 rhc 0 qrn qf9 0 0 q33 puv 0 pp0 pj6 @30,4 pdf p7o 0 p1z owa 0 0 oqk okx 0 oe0 o6y 0 0 0 nzw nss 0 nmp nh0 0 0 nb7 n5i 0 mzo msb @3v,7 ml2 mdr 0 m6h m07 0 0 luf loq 0 lh8 l9s 0 0 0 l2b kuv 0 ko5 kid 0 0 kap k32 0 jvg jnt @4p,4 jh8 j9i 0 j1n itx 0 0 im4 iec 0 i6l hyy 0 0 0 hrf hk2 0 hcs h5n 0 0 gyl grq 0 gkw ge9 @40,5 g7q g1a 0 fv0 fot 0 0 fim fcb 0 f5y ezj 0 0 0 esw em9 0 efh e8m 0 0 e1n dul 0 dnd dg2 @3k,4 d8m d0y 0 ct8 clb 0 0 cd7 c4x 0 bwh bnu 0 0 0 bez b5v 0 awi amv 0 0 acz a2p 9s5 @3i,5 95s 8he 0 7qk 6w7 0 0 5wo 4np 2nm xd xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok4 : row4.verify code4=true := by native_decide

attribute [irreducible] code4

def row5 : Row := ⟨370/800, 444/800, (-4)/2, 3/2,
  878176/1000000, 326813/1000000, ![59805/1000000, 0/1000000, 0/1000000, 6624/1000000], 669171/1000000, 606309/1000000, 210453/1000000⟩
def code5 : CompactData.Payload := ⟨311, "0 @1,6 2hmh 2eji 2bhm 0 25hi 0 1zmt 1wr7 0 0 0 1twh 1qci 0 0 1odw 1n19 0 1l5r 1ju6 0 0 0 1ij0 1h8e 0 1fy9 1eol 0 0 1dfi 1c71 0 1az1 19rl @16,5 18kr 17xx 160f 0 13mf 0 12bi 10ph 0 0 0 znu ymt xar 0 vno trm 0 0 0 si2 qs9 0 0 p5j odg 0 0 nm5 n8v 0 mvv mo4 @28,5 mj3 mgj 0 me2 mbi 0 0 m92 m78 0 m5g m3o 0 0 0 m1t m02 0 ly9 lwk 0 lus lra 0 0 0 lns lkc 0 lgu lbj 0 0 l6c l12 0 kvt 0 kqn ko3 @3h,7 0 klg kj2 0 khc kfn 0 kdv kah 0 0 k72 k3g 0 jy1 jsl 0 0 0 jn7 jht 0 jce j72 0 0 j3n j0b 0 iw3 iqj @3c,4 ikx ifd 0 i9s i48 0 0 i0a hwd 0 hqn hku 0 0 0 hf5 h9f 0 h3s gzs 0 0 gtt gnx 0 gi2 gc4 @36,5 g6z g0w 0 fut fou 0 0 fit fcv 0 f73 f1f 0 0 0 evt eqf 0 el6 eg1 0 0 eb0 e63 0 e1b dwn @2t,4 ds6 dno 0 dj0 ded 0 0 d9m d4p 0 czu cur 0 0 0 cpn cki 0 cf6 c9q 0 0 c47 byl 0 bsu bmz @3n,6 bh0 bat 0 b4k ay2 0 0 arg akp 0 adq a6m 0 0 0 9z8 9rm 0 9js 9bp 0 0 93a 8um 0 8ln 8c9 @4h,4 82g 7s8 0 7hf 761 0 6ty 637 0 0 57b 427 211 xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok5 : row5.verify code5=true := by native_decide

attribute [irreducible] code5

def row6 : Row := ⟨444/800, 518/800, (-4)/2, 3/2,
  892469/1000000, 331078/1000000, ![67643/1000000, 0/1000000, 0/1000000, 0/1000000], 670145/1000000, 612533/1000000, 214737/1000000⟩
def code6 : CompactData.Payload := ⟨479, "0 @1,4 2hug 0 252c 0 1z04 1w11 0 0 0 1t3j 1pfz 0 0 1ndo 1lzb 0 1kle 1j80 0 0 0 1hv5 1giq 0 1f6t 1dvg 0 0 1cko 1bae 198y @10,4 16zn 153u 0 12r1 zxd 0 0 y97 w4c tam 0 0 0 q6v odk 0 0 mn5 lt3 0 kzs 0 k77 jt8 @1s,5 jfe j8m 0 j3g j1u 0 0 j09 iyl 0 ixp iwv 0 0 0 iw1 ivc 0 iuk its 0 0 it2 isb 0 irj iqu @2o,4 iq2 ipe 0 ioo iny 0 0 in9 imk 0 ilw il9 0 0 0 ijt ii1 0 igd iem 0 0 icv ib5 0 i9f i7q @3j,5 0 0 0 i61 i49 0 i2m i0v 0 0 hz8 hxi 0 hvt hu5 0 0 0 hsd hqq 0 hp4 hoh 0 0 hnx hn7 0 hml hm0 @2q,4 hlg hkt 0 hk6 hjn 0 0 hi9 hgg 0 hek hcs 0 0 0 hax h96 0 h7c h5j 0 0 h3q h1y 0 h03 gyc @1u,5 gwi gup 0 gsx gr5 0 0 gpk goy 0 goe gnu 0 0 0 gnb gmt 0 gl7 gj9 0 0 ghe gfh 0 gdk gbm @2q,4 g9q g7w 0 g5y g42 0 0 g26 g0a 0 fyd fwj 0 0 0 fv1 fuj 0 fu2 ft2 0 0 fr4 fp4 0 fn4 fl5 @3k,6 fj3 fh5 0 ff5 fd6 0 0 fb7 f96 0 f75 f58 0 0 0 f46 f3n 0 f1l ezi 0 0 exf evd 0 et8 er8 @4e,4 ep5 en3 0 eky eix 0 0 egu efw edo 0 0 e9f e52 0 e0p dwg @44,4 ds5 dnt 0 djm 0 dfi ddi 0 0 0 dbl d9o 0 d7r d5w 0 0 d45 d2c 0 d0n cyv @3z,4 cx9 cvm 0 cu2 csh 0 0 cqz cpi 0 co2 cmm 0 0 0 cl4 cjn 0 ci4 cgl 0 0 cf0 cdg 0 cbx cab @33,6 0 c8o c71 0 c5c c3o 0 0 c1y c09 0 byi bwo 0 0 0 buw bt5 0 br8 bpg 0 0 bnj bln 0 bjp bhs @3z,4 bfq bdq 0 bbq b9m 0 0 b7j b5f 0 b3c b14 0 0 ayx aug 0 aps al2 @3r,4 ag4 ab4 0 a5w a0i 0 0 9v0 9pa 0 9je 9db 0 0 0 96y 90g 0 8tn 8mi 0 0 8f4 87i 0 7zf 7r1 @2g,5 7i8 78w 0 6z0 6ok 0 0 6df 61f 5od 0 0 4u0 3pn 15m xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok6 : row6.verify code6=true := by native_decide

attribute [irreducible] code6

def row7 : Row := ⟨518/800, 592/800, (-3)/2, 2/2,
  854639/1000000, 407728/1000000, ![30072/1000000, 0/1000000, 0/1000000, 3077/1000000], 695667/1000000, 585888/1000000, 205399/1000000⟩
def code7 : CompactData.Payload := ⟨459, "0 @1,4 27zk 0 1xqu 0 1src 1qe4 0 0 0 1njq 1l1m 0 0 1jkx 1hxo 0 1gu9 1fr4 0 0 0 1eod 1dm0 0 1cjz 1bia 0 0 1agz 19g4 182a @10,4 167j 14hs 0 134w 11ad 0 0 zhx xrl 0 w39 0 ugx too @1i,5 sx4 sjg 0 0 s61 s3o 0 s1u s00 0 0 0 ry6 rwd 0 ruk rsr 0 0 rqw rp3 0 rn8 rlh @2b,4 rjm rhs 0 rg1 re7 0 0 rce ral 0 r8s r6z 0 0 0 r57 r3m 0 r28 r0u 0 0 qzj qy6 0 qwu qvi @36,5 qu6 qsv 0 qrk qq7 0 0 qox qnn 0 qmb ql3 0 0 0 qjs qih 0 qh7 qfx 0 0 qeo qdf qc6 0 0 0 q9r q6r 0 q2x pz0 0 0 pv5 0 prc ppc 0 0 png plk 0 pjm phn @4l,5 0 0 0 pft pdv 0 pby pa1 0 0 p84 p65 0 p49 p2d 0 0 0 p0e oyg 0 owl ouo 0 0 osr oqu 0 op5 onz @39,4 omq oll 0 oke oj6 0 oi0 ofn 0 0 oc6 o83 0 o3z nzw @2x,4 nvv nrs 0 nno njk 0 0 nfj nbf 0 n7b n37 0 0 0 mzn mxd 0 mtv mpi 0 0 ml7 mgy 0 mcj m8a @2d,5 m3w lzk 0 lv9 lqy 0 0 lmk lis 0 le7 l9o 0 0 0 l53 l0m 0 kwb ks0 0 0 knv kjt 0 0 kfu kdv 0 kbz ka1 @3c,5 k86 k6d 0 k4k k2r 0 0 k0z jza 0 jxi jvt 0 0 0 ju4 jsg 0 jqp joy 0 0 jn4 jle 0 jjl jht @46,4 jg1 je6 0 jce jah 0 0 j8n j6r 0 j4v j2z 0 0 0 j14 iz6 0 ix9 ivc 0 itc ipe @2n,5 0 ilb ih7 0 id2 i8v 0 0 i4l i06 0 hvu hra 0 0 0 hmp hi4 0 hdf h8m 0 0 h3p gys 0 gtp gol @3k,4 gjd ge0 0 g8n g33 0 0 fxh frq 0 flv ffw 0 0 0 f9u f3n 0 ex8 eqs 0 0 ek4 edc 0 e6h dzb @3f,5 ds3 dkl 0 dcy d53 0 0 cx0 coq 0 cg6 c7h 0 0 0 byd bp1 0 bfa b5b 0 0 auz ak4 0 a8x 9x5 @4a,4 9kv 97y 8ua 0 80i 722 0 0 5wf 4c5 xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok7 : row7.verify code7=true := by native_decide

attribute [irreducible] code7

def row : Fin 8 → Row := ![row0, row1, row2, row3, row4, row5, row6, row7]
def code : Fin 8 → CompactData.Payload := ![code0, code1, code2, code3, code4, code5, code6, code7]
theorem accepted (j : Fin 8) : (row j).verify (code j)=true := by
  fin_cases j
  · change row0.verify code0=true
    exact ok0
  · change row1.verify code1=true
    exact ok1
  · change row2.verify code2=true
    exact ok2
  · change row3.verify code3=true
    exact ok3
  · change row4.verify code4=true
    exact ok4
  · change row5.verify code5=true
    exact ok5
  · change row6.verify code6=true
    exact ok6
  · change row7.verify code7=true
    exact ok7

theorem slice {X : ℝ} (h0 : 0≤X) (h8 : X≤(E:ℝ)) :
    ∃ j : Fin 8,X∈Set.Icc ((row j).lo:ℝ) ((row j).hi:ℝ) := by
  by_cases h1 : X≤74/800
  · refine ⟨0,?_⟩
    norm_num [row,row0,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h2 : X≤148/800
  · refine ⟨1,?_⟩
    norm_num [row,row1,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h3 : X≤222/800
  · refine ⟨2,?_⟩
    norm_num [row,row2,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h4 : X≤296/800
  · refine ⟨3,?_⟩
    norm_num [row,row3,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h5 : X≤370/800
  · refine ⟨4,?_⟩
    norm_num [row,row4,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h6 : X≤444/800
  · refine ⟨5,?_⟩
    norm_num [row,row5,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h7 : X≤518/800
  · refine ⟨6,?_⟩
    norm_num [row,row6,E,Set.mem_Icc] at *
    constructor <;> linarith
  refine ⟨7,?_⟩
  norm_num [row,row7,E,Set.mem_Icc] at *
  constructor <;> linarith

end
end DiskCovering.N26.Residual.Star.Six.Data
