module

public import DiskCovering.N26.Lower.Residual.StarEarCells
meta import DiskCovering.N26.Lower.Residual.StarEarCells

@[expose] public section

namespace DiskCovering.N26.Residual.Star.EarArc.Data

open Envelope Six
open scoped Classical
noncomputable section

def row0 : Price := ⟨⟨0/1600, 74/1600, (-5)/2, 3/2,
  (902708)/1000000, (239041)/1000000, ![(0)/1000000, (23092)/1000000, (66922)/1000000, (25538)/1000000], (654053)/1000000, (385898)/1000000, (214712)/1000000⟩, (380837)/1000000, (841216)/1000000⟩
def code0 : CompactData.Payload := ⟨231, "0 @1,8 223h 21rt 0 21g5 214h 0 0 20sp 20gx 0 2055 1zt6 0 0 0 1zhb 1z5c 0 1yt9 1yh7 0 0 1y54 1xsy 0 1xgo 1x4e @10,4 1ws1 1wfo 0 1w37 1vqq 0 0 1ve5 1v1l 0 1uox 1uc5 0 0 0 1tzd 1tmi 0 1t9k 1swl 0 0 1sjj 1s6g 1rta @1t,4 1r2o 1qbv 0 1pkr 0 1ot9 1ofe 0 0 0 1o1j 1nni 0 1n9d 1mv8 0 0 1lxj 1lj7 0 1l4r 1kq8 @2j,4 1kbl 0 1jwu 1jpg 0 0 1ji1 1jaj 0 1j30 1ivi 0 0 0 1inz 1igh 0 1i8v 1i19 0 0 1htn 1hly 0 1he8 1h6j @3c,4 1gyq 1gqx 1gj4 0 1g3f 1fnm 0 0 1f7m 1erj 0 1eb9 1eeb @3s,6 1dxt 1dh5 1cgu 0 1bit 1ak1 0 0 0 1a40 192j 0 18ke 181z 0 0 17jd 170l 0 16hi 15y8 @4g,4 15eq 14v5 1400 0 12xj 11yx 0 0 10xl zws 0 yt8 xtk @18,5 x65 wot vza 0 v1a ube 0 0 tc4 sv6 0 r1q 0 q72 pmy @33,4 p2f ohf 0 nvw n9y 0 mna lvo 0 jy6 hdi @2o,4 djb xd xd xd 0 @3,5"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0 : row0.verify code0=true := by native_decide

attribute [irreducible] code0

def row1 : Price := ⟨⟨74/1600, 148/1600, (-5)/2, 3/2,
  (876614)/1000000, (223531)/1000000, ![(0)/1000000, (8362)/1000000, (37214)/1000000, (40289)/1000000], (633703)/1000000, (374975)/1000000, (208236)/1000000⟩, (364789)/1000000, (811194)/1000000⟩
def code1 : CompactData.Payload := ⟨283, "0 @1,8 26gs 263y 0 25r3 25e5 0 0 2513 24o1 0 24ay 23xs 0 0 0 23ki 2377 0 22ts 22gd 0 0 222v 21pb 0 21bo 20y1 @10,4 20k6 206e 0 1zsg 1zeg 0 0 1z0d 1ym9 0 1y82 1xtq 0 0 0 1xfe 1x0v 0 1wmc 1w7r 0 1vt0 1uzc @1r,4 1u5c 1taw 0 0 1sg0 1s0g 0 1rks 1r53 0 0 0 1qp7 1ppr 0 1p9n 1otf 0 0 0 1od3 1o4t 0 1nwm 1noc 0 0 1nfz 1n7o 0 1mza 1mqw @2r,5 1mii 1ma0 0 1m1i 1lkk 0 0 1lc2 1l3g 0 1kuq 1km4 0 0 0 1kde 1k4l 0 1jvu 1jn0 0 0 1je3 1j58 0 1iwa 1in9 @3l,4 1imj 1idh 0 1i4f 1hv9 0 0 1hm0 1hct 0 1h3j 1gu6 0 0 0 1gks 1gbe 1g1x 0 1fiu 1ezj @49,6 1ezj 1eft 1dci 0 1bzm 0 1b2h 1ahh 0 0 0 19wm 19bt 0 18ra 186t 0 0 17e6 16u0 0 16a0 15q3 @45,4 156e 14ml 0 142w 13ja 0 0 12zw 12gn 0 11xj 11ep 0 0 0 10vy 10df 0 zv2 zcv 0 0 yuw yd3 0 xvf xe1 @39,5 wwq wfm 0 w75 vqc 0 0 v9n usw u3v 0 0 tfb sj0 0 0 rn9 r7m 0 qs1 q45 @3y,4 poc p89 0 orw ob8 0 0 o2p nlg 0 n3y mm1 0 0 m3r llf 0 khs jbz @31,5 hk1 fbs bwn xd xd 0 xd 0 @5,4 xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1 : row1.verify code1=true := by native_decide

attribute [irreducible] code1

def row2 : Price := ⟨⟨148/1600, 222/1600, (-5)/2, 3/2,
  (875892)/1000000, (221427)/1000000, ![(0)/1000000, (6781)/1000000, (30266)/1000000, (43593)/1000000], (630477)/1000000, (383764)/1000000, (207999)/1000000⟩, (336098)/1000000, (799197)/1000000⟩
def code2 : CompactData.Payload := ⟨303, "0 @1,8 2am4 2a7w 0 29tn 29f7 0 0 290t 28m8 0 287m 27sz 0 0 0 27e8 26zd 0 26kh 265h 0 0 25qd 25b8 0 24vy 24gl @10,4 2416 23ln 0 2360 22q9 0 0 22ag 21uk 0 21ei 20yd 0 0 20i7 1zld 0 1yo5 1xqg @1n,4 1wsc 1vtm 0 0 1uue 1ucl 0 1tun 1tcl 0 0 0 1say 1rsj 0 1r9z 0 1qrb 1qhy 0 0 0 1q8h 1pyx 0 1ppg 1pfv 0 0 1p69 1oo8 0 1oei 1o4s @2p,5 1nuz 1nl4 0 1nba 1n1b 0 0 1mrd 1mha 0 1m77 1lx1 0 0 0 1lmw 1lcm 0 1l2d 1ks1 0 0 1khm 1k75 0 1jwl 1jm4 @3j,4 1jjs 1j93 0 1iyd 1ink 0 1i4e 1hie 0 0 1h4l 1gi4 0 1fvv 1ft6 @41,5 1enn 1dg1 0 1c0n 0 1b2j 1ah7 0 0 0 19w1 19ap 0 18h9 17wb 0 0 17bj 16qz 0 166h 15m6 @4q,4 14yo 14en 0 13ut 13b8 0 0 12rq 128g 0 11pc 119q 0 0 0 10qz 108d 0 zpy z7p 0 0 ypn y7r 0 xq2 x8j @31,5 wr8 wa4 0 vt7 vce 0 0 v46 unu 0 u7l tro 0 0 0 tbu sw6 sgv 0 0 rmi r7a 0 qjp q4c @3v,4 pp3 p9z 0 ov0 og5 0 0 o1g nmu 0 n8g n2g 0 0 0 moa ma5 0 lvo lh0 0 0 l24 kmy 0 jz6 jjd @3b,5 0 0 j3a imt 0 i60 hx2 0 0 hff gx8 gek 0 0 fut eot dez 0 aed xd xd 0 0 xd xd @3,6"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2 : row2.verify code2=true := by native_decide

attribute [irreducible] code2

def row3 : Price := ⟨⟨222/1600, 296/1600, (-5)/2, 3/2,
  (847191)/1000000, (223561)/1000000, ![(0)/1000000, (7723)/1000000, (25685)/1000000, (43769)/1000000], (626510)/1000000, (396624)/1000000, (201138)/1000000⟩, (293823)/1000000, (778104)/1000000⟩
def code3 : CompactData.Payload := ⟨337, "0 @1,8 2ehe 2e1m 0 2dlm 2d5o 0 0 2cpj 2c9c 0 2bt1 2bcl 0 0 0 2aw3 2afh 0 29yq 29hy 0 0 2911 28jz 0 282s 27lh @10,4 2744 26mj 0 264w 25n5 0 255b 2453 0 0 234e 2232 0 2118 1zyq @1j,4 1yvm 0 1xru 1x7o 0 0 1wn9 1w2s 0 1uym 1udq @1y,4 1uc2 1thz 0 1t78 1swj 0 0 1slr 1sav 0 1rzy 1rgp 0 0 0 1r5n 1qul 0 1qjf 1q88 0 0 1px1 0 1pu1 1pg1 0 0 1pac 1p4l 0 1oyw 1ot4 @2y,6 1onf 1ohm 0 1obu 1o61 0 0 1o07 1nub 0 1noh 1nik 0 0 1n9e 1mxj 0 1mln 1mcz 0 0 0 1m14 1lpd 0 1ldi 1l1s 0 0 1kq3 1ked 0 1kb1 1jzh @3z,4 1jnw 1jcd 1isj 0 1i5m 1hr7 0 0 1h4n 1gi2 0 1fv5 1frz @1l,5 1edc 0 1dcr 1cqe 0 0 1c4d 1bid 0 1ao6 1a2k 0 0 0 19gz 18vn 0 1874 17lz 0 0 1701 16fd 0 15u4 159q @3w,4 14pj 145e 0 13m3 132f 0 0 12jw 120k 0 11hb 111l 0 0 0 10ip 1001 0 zhh yz5 0 0 yh3 xz2 0 xh9 wzq @3b,5 wi8 w9c 0 vsc vbe 0 umg tpn 0 0 t1z s6s 0 0 rvt qxi 0 qis q4c @3y,4 pq1 pbz 0 oy5 okh 0 0 o70 ntl 0 ng4 n27 0 0 mo9 lwf 0 l52 0 ke6 k0y @33,5 0 0 0 jnw jhe 0 jaz j4k 0 0 iy6 irt 0 ilc iew 0 0 0 i8c i1t 0 hv5 hoe 0 0 hho hat 0 h3v gwv 0 0 0 gpu gbh 0 fwu fhv 0 f2f ept 0 0 dro bn8 90b xd 0 0 xd xd @3,6"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3 : row3.verify code3=true := by native_decide

attribute [irreducible] code3

def row4 : Price := ⟨⟨296/1600, 370/1600, (-5)/2, 3/2,
  (846410)/1000000, (224112)/1000000, ![(0)/1000000, (4756)/1000000, (25661)/1000000, (43728)/1000000], (625242)/1000000, (399000)/1000000, (201005)/1000000⟩, (284930)/1000000, (773818)/1000000⟩
def code4 : CompactData.Payload := ⟨329, "0 @1,8 2i05 2hig 0 2h0o 2gio 0 0 2g0m 2fif 0 2f06 2eho 0 0 0 2dz4 2dgf 0 2cxk 2cek 0 0 2bvf 2bc4 2asq 0 0 0 29pf 28li 0 27gx 26bm 0 0 255n 23yw 0 22rd 21j1 @1d,5 209t 1zmw 0 1yzr 1xsu 0 0 1x55 1wh9 0 0 1vt3 1vgw 0 1v4n 1usa @1y,4 1ufw 1u3e 0 1tqu 1t5y 0 0 1st6 1sgn 0 1s4a 1rrs 0 0 0 1rf6 1r2v 0 1qqk 1qe8 0 0 1q1s 0 1pxx 1prw 0 1pa4 1oxv @2u,6 1oxa 1ora 1o9l 0 1nxj 1nos 0 0 1ncq 1n0v 0 1moz 1mcz 0 0 0 1m0v 1loq 0 1lck 1l0a 0 0 1kwl 1kkm 0 1k8j 1jwc 0 0 0 1j8w 1iob 0 1i0o 1hld 0 0 1gxy 1gan 1ff5 @42,5 1e1z 0 1d4c 1chv 0 0 1bvo 1b9h 0 1afb 19tb 0 0 0 197r 18m4 0 17xm 17c9 0 0 16rf 166f 0 15lt 1517 @3o,4 14gw 13wp 0 13co 12st 0 0 1293 11sw 0 119h 10qc 0 0 0 107e zok 0 ze8 yvp 0 0 ydf xvf 0 xde wvm @4i,4 w5r v77 0 uhr tko 0 0 sof scd 0 qy7 q4c 0 0 0 pb7 oj0 0 nrk 0 nki n7l 0 0 0 muw mif m67 0 0 lib l6m 0 kba jz2 @44,6 0 jmn 0 jak j4f 0 0 iy4 iru 0 ilg if5 0 0 0 i8w i2o 0 hwk hqb 0 0 hk9 he4 0 h85 h23 @3q,4 gw3 gq5 gk7 0 g8g fwu 0 0 flb f9y 0 eyb emi @46,4 eag ehm 0 e51 ds3 0 dew cnb 0 bu0 a06 0 0 0 7qf 474 xd xd 0 @3,5"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok4 : row4.verify code4=true := by native_decide

attribute [irreducible] code4

def row5 : Price := ⟨⟨370/1600, 444/1600, (-5)/2, 3/2,
  (851980)/1000000, (225366)/1000000, ![(0)/1000000, (2129)/1000000, (25830)/1000000, (44016)/1000000], (625247)/1000000, (404074)/1000000, (202422)/1000000⟩, (272163)/1000000, (769695)/1000000⟩
def code5 : CompactData.Payload := ⟨289, "0 @1,8 2l37 2kja 0 2jz7 2jey 0 0 2iuj 2ia1 0 2hpa 2h4g 0 0 2gjg 2fct 0 2e5g 2cxd 0 0 0 2bog 2aes 0 2946 27sn 0 0 26g8 252t 0 23o9 21p7 @17,5 20rq 2012 0 1zaw 1yke 0 0 1xb5 1wl3 0 1vva 1uxc @1o,4 1ug3 1u3i 0 1tqu 1te4 0 0 1t1d 1soi 0 1sbl 1ryo 0 0 0 1rdp 1r12 0 1qod 1qbh 0 0 1pyn 1pm3 0 1p9j 1owx @2i,5 1ok8 1o7j 0 1nv7 1nit 0 0 1n6c 1mtt 0 1mhb 1m55 0 0 0 1lsw 1lou 0 1lcf 1l07 0 1kbd 1jo5 0 0 0 1j3b 1ifc 0 1hzj 1hc3 0 0 1gob 1g0y 1f1z @3l,5 1dv2 0 1ctr 1c71 0 0 1bko 1ayg 0 1ac5 19hz 0 0 0 18vw 18ai 0 17ou 173k 0 0 16id 15xa 0 15ch 14rl @4e,4 1471 13mr 0 132n 12in 0 0 11yt 11f2 0 10vi 10kd 0 0 0 1019 zic ynv 0 xq4 wpm @41,4 vye uzf 0 u1b tnc 0 s7a 0 qzt q5h 0 0 0 pc1 oje 0 nrl n0n 0 0 mal lld 0 kx3 0 k9q jyc @3k,5 0 0 jnb it3 0 iii i86 0 0 hy5 ho1 0 hdr h2z 0 0 0 gsk gi8 0 g7d fw8 0 0 fl4 fa0 0 eys enn @3d,4 ecp e1v 0 eao e02 0 dpl d55 0 0 cku bzt 0 bdr aqe @3v,4 a1n 9b0 8i1 0 6kl 3ip xd 0 xd @3,4"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok5 : row5.verify code5=true := by native_decide

attribute [irreducible] code5

def row6 : Price := ⟨⟨444/1600, 518/1600, (-5)/2, 3/2,
  (850854)/1000000, (228293)/1000000, ![(0)/1000000, (6812)/1000000, (25796)/1000000, (43958)/1000000], (627377)/1000000, (409192)/1000000, (202328)/1000000⟩, (266327)/1000000, (771190)/1000000⟩
def code6 : CompactData.Payload := ⟨261, "0 @1,8 2nmf 2mzs 0 2md1 2lq3 0 2l2y 2jrz 0 0 2ig3 2h3c 0 2fpo 2eax 0 0 0 2cv6 2bea 29wa 0 0 26t1 259o 0 23rb 21pt @11,5 20r0 200l 0 1z9v 1yis 0 0 1x8i 1wi2 0 1vra 1usi 0 0 0 1u29 1tbt 0 1sih 1rsl 0 0 1r16 0 1qoj 1qbq 0 0 1pyw 1plx 0 1p91 1owi @23,4 1o65 1nhr 0 1mtk 1m4t 0 0 1lj1 1ku8 0 1k5r 1jpd 0 0 0 1j14 1icy 0 1hoj 1h0x 0 1g1e 1eth @2t,5 1dio 1c46 0 0 1b7n 1akx 0 19yt 19cn 0 0 0 18ql 184o 0 17iv 16x8 0 0 16br 15qj 0 155l 14kp @3k,4 1400 13fh 12hc 0 11f3 10eo 0 0 zbp yhx 0 xgi wfl @40,4 vfg uzp 0 u17 t39 0 rmv pv2 0 0 0 opv nws n4j 0 lmg 0 k7w jjw @3q,5 0 iwv 0 iar i04 0 0 hpn hfh 0 h5m gw0 0 0 0 gmq 0 gdq g9a 0 0 g51 g0q 0 fwk fs9 0 0 0 f4n f0c ew6 0 enb ee8 @3s,4 e5l dwv 0 dnh ddw 0 0 dob deq 0 d4w cv1 0 0 cl6 c1p 0 biq b09 @3o,4 ai9 a0p 0 9ig 8z6 0 0 8em 7sk 0 74j 6do 0 0 5iq 2xh xd 0 xd @3,4"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok6 : row6.verify code6=true := by native_decide

attribute [irreducible] code6

def row7 : Price := ⟨⟨518/1600, 592/1600, (-5)/2, 3/2,
  (855938)/1000000, (230558)/1000000, ![(0)/1000000, (11609)/1000000, (25950)/1000000, (44221)/1000000], (630051)/1000000, (416371)/1000000, (203754)/1000000⟩, (257908)/1000000, (772593)/1000000⟩
def code7 : CompactData.Payload := ⟨205, "0 @1,7 2pgj 2o0r 0 2mjv 2l1x 0 0 2jir 2hye 2gcu 0 0 2d40 29x3 0 0 26s5 258j 0 23oh 2253 @t,4 202t 1ybc 0 0 1xlf 1wu1 0 1vk0 1ute 0 0 0 1u2k 1tc1 0 1slx 1rn4 0 0 1qwr 1q74 0 1ph3 1oqw @1l,4 1o1n 1nc3 0 1mma 1m5n 0 0 1lgm 1kra 0 1k2g 1jdw 0 0 0 1ip3 1i0h 1h43 0 1fzp 1eob @2a,5 1d4f 1bu3 0 1agw 197m 0 0 17z1 16qz 0 15ji 14g0 0 0 0 139q 1246 0 117q 103r 0 0 z0g xxu 0 wvt wdu 0 0 0 uli sv8 0 rin p6m 0 0 o0f mdz 0 kux jf5 @3k,6 i2y hg4 0 gu8 g9a 0 0 fpd f6i 0 eor 0 e8c e0n @41,4 dti dmq 0 dfn d8r 0 0 d1w cux 0 cnj cfy 0 0 c8y bts 0 beu aya @3z,4 ahx a0v 0 9jw 93f 0 0 8nh 880 0 7sz 7df 0 0 0 6wy 6f2 0 5vm 59w 0 4kt 2f7 0 xd xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok7 : row7.verify code7=true := by native_decide

attribute [irreducible] code7

def row8 : Price := ⟨⟨592/1600, 666/1600, (-5)/2, 3/2,
  (865795)/1000000, (239764)/1000000, ![(4583)/1000000, (41764)/1000000, (4483)/1000000, (44730)/1000000], (639153)/1000000, (431129)/1000000, (206357)/1000000⟩, (243160)/1000000, (780561)/1000000⟩
def code8 : CompactData.Payload := ⟨219, "0 @1,7 2qew 2or1 0 2n1t 2ldy 0 2jp6 2gdm 0 0 2d3i 29vo 0 25xe 0 23jz 21ze @p,4 1zwv 1ycy 0 1wj3 0 1vvc 1ul9 0 0 0 1tub 1t32 0 1scl 1rma 0 0 1qvn 1q4r 0 1pf2 1op6 @1f,4 1nyu 1n8v 0 1mjk 1ltx 0 0 1l43 1kex 1jec 0 0 1i3i 1gyb 0 1flf 1e90 @20,5 1cx8 1bds 0 1a3d 18tm 0 0 17kg 16bu 0 15c9 144z 0 0 0 12yc 11sa 0 10mz 101p 0 y2n 0 w8h v6u @2t,4 u5u t5j 0 s60 r74 0 0 q8z pv7 0 oyr o33 0 0 mon lkn 0 k0f iji @3f,6 h5x gid 0 fvt fa2 0 0 epb e5e 0 dmi d4o @3a,4 cnv cfz 0 c8d c16 0 0 bui boy 0 bjm bed 0 0 0 b94 b3u 0 axp asa 0 0 amy ahk 0 abd a5c @3f,4 9zv 9nj 0 9bt 8yl 0 0 8l1 87b 0 7t0 7eh 0 0 0 70f 6mv 0 69t 5x6 0 0 5kb 56i 0 4rd 4ad @3p,5 3ql 31y 1zv xd xd xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok8 : row8.verify code8=true := by native_decide

attribute [irreducible] code8

def row9 : Price := ⟨⟨666/1600, 740/1600, (-5)/2, 3/2,
  (878507)/1000000, (245260)/1000000, ![(11257)/1000000, (43658)/1000000, (8048)/1000000, (45387)/1000000], (646644)/1000000, (444113)/1000000, (209669)/1000000⟩, (231461)/1000000, (787524)/1000000⟩
def code9 : CompactData.Payload := ⟨209, "0 @1,6 2qnb 2n82 0 2jtq 2gge 0 0 2d43 29ty 0 262d 0 23f1 21uh @l,4 209t 1y6r 0 1wms 1uvv 0 0 1t98 0 1smq 1rvi 0 0 1r4c 1qe9 0 1pnu 1ox4 0 0 0 1nah 1lyn 0 1kiu 1jbz 0 0 1hxa 1gj7 0 1f5k 1dsl @1m,5 1cgd 1b4p 0 19tm 18j4 0 0 179c 1606 0 14rm 13jq 0 0 0 12ch 11pc zrr 0 xqb 0 w2w uh2 @2e,4 tfe sxw r2j 0 pgd nln 0 0 ltx kok 0 j3d hl9 @2v,5 g6g euy 0 dn0 0 cif bzm 0 0 0 bhl b0m 0 0 akm ad3 0 a5u 9yu 0 0 0 9s9 9nr 0 9k2 9gb 0 0 9br 97r 0 93w 903 @3w,5 8w8 8s7 0 8n1 8j7 0 0 8fa 8be 0 86d 81n 0 0 0 7xp 7tf 0 7ny 7jo 0 0 7fa 79o 0 75b 700 0 0 0 6ur 6k3 0 694 5x6 0 0 5l0 59c 0 4y3 4nc @3n,5 4d0 42p 0 3rh 3et 0 0 301 2ha 1na xd xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok9 : row9.verify code9=true := by native_decide

attribute [irreducible] code9

def row10 : Price := ⟨⟨740/1600, 814/1600, (-5)/2, 3/2,
  (893419)/1000000, (250143)/1000000, ![(19037)/1000000, (44095)/1000000, (11437)/1000000, (46157)/1000000], (653938)/1000000, (456804)/1000000, (213521)/1000000⟩, (220676)/1000000, (794583)/1000000⟩
def code10 : CompactData.Payload := ⟨211, "0 @1,6 2qwm 2nfm 2jzd 0 0 2d5d 29sl 0 26j6 0 23b5 21ow @j,4 204h 1yiv 0 1wfx 1uvl 0 0 1tc0 1rkn 0 1q29 1ok7 0 0 0 1nb2 1lu5 0 1kdp 1ixs 0 0 1i1x 1gn4 0 1f8v 1dv9 @1e,5 1ci8 1b5r 0 19tz 18is 0 0 1788 15yd 0 14p2 13gh 0 0 11dg zbd 0 x0h ujz 0 0 0 sew ql1 0 olt n98 0 0 lg7 jqe 0 i43 gky @2h,5 f51 ds9 0 cj2 bd4 0 0 0 aao 9sn 0 9bm 8vf 0 0 0 8g7 88w 0 81x 7v4 0 0 7oo 7k3 0 7h6 7er @3d,5 7ca 79w 0 77k 753 0 0 71l 6y7 0 6vr 6te 0 0 0 6qy 6o3 0 6k1 6hb 0 0 6ev 6cg 0 68d 650 @47,4 62i 5zf 0 5v4 5sg 0 0 5pb 5kw 0 5ic 5e5 0 0 0 5aq 56r 0 531 4yr 0 0 4uz 4q9 4m2 @3p,5 4cv 432 0 3to 3ko 0 0 3c2 33y 0 2w4 2ne 0 0 0 2d1 1zq 1da xd xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok10 : row10.verify code10=true := by native_decide

attribute [irreducible] code10

def row11 : Price := ⟨⟨814/1600, 888/1600, (-5)/2, 3/2,
  (905045)/1000000, (255242)/1000000, ![(29463)/1000000, (43385)/1000000, (16086)/1000000, (46758)/1000000], (661833)/1000000, (470993)/1000000, (216611)/1000000⟩, (208717)/1000000, (801765)/1000000⟩
def code11 : CompactData.Payload := ⟨209, "0 @1,5 2r8l 2k60 0 0 2d9s 29ur 0 26gx 22bw @f,4 1zz7 1ydl 0 1wsf 1uo8 0 0 1t3w 1rk2 0 1q0r 1ohw 0 0 0 1mzi 1m15 0 1kjw 1j36 0 0 1hmy 1g7c 0 1esa 1ddv @1a,4 1b2y 18id 0 15v0 136z 0 0 10se yli 0 wsj tzn 0 0 0 rt6 ppt 0 o8x mbn 0 0 khn iqv 0 h3c fj2 @25,5 e22 cog 0 be4 a71 0 0 93c 0 836 7ma 0 0 767 6qx 0 0 6ck 65q 0 5z1 5sj @2w,5 5mc 5ga 0 5er 5dl 0 0 5cj 5a0 0 57e 564 0 0 0 553 53y 0 52u 51u 0 0 4z9 4wg 0 4vc 4u9 @3r,4 4t7 4rc 0 4oh 4mo 0 0 4lo 4kh 0 4hf 4f8 0 0 0 4e7 4c7 0 492 47z 0 0 45t 42u 0 41t 3yh @2i,5 0 3wt 3tv 0 3ry 3ol 0 0 3me 3jj 0 3ga 3dh 0 0 3ae 33n 0 2w7 2ox 0 0 0 2i0 2bk 0 25h 1zs 0 0 1tg 1l4 15t xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok11 : row11.verify code11=true := by native_decide

attribute [irreducible] code11

def row12 : Price := ⟨⟨888/1600, 962/1600, (-4)/2, 3/2,
  (857164)/1000000, (288027)/1000000, ![(2121)/1000000, (0)/1000000, (0)/1000000, (20233)/1000000], (628992)/1000000, (416283)/1000000, (205325)/1000000⟩, (208601)/1000000, (751078)/1000000⟩
def code12 : CompactData.Payload := ⟨445, "0 @1,5 2hoc 2baz 0 0 252j 221h 0 1yhj 0 1w1u 1ukw @h,4 1t4a 1ro5 0 1q8e 1o9o 0 0 1mus 1lgf 0 1k2h 1ip2 0 0 0 1hc6 1fzr 0 1f7a 1dvx 0 0 1cl6 1bax 0 1a17 18s4 @1c,4 16og 14ck 0 1285 10hd 0 0 y9p w4r u2k 0 0 0 q6o odc 0 0 mn2 lt3 0 kzu 0 k79 jtc @24,5 jfj j8r 0 j3k j26 0 0 j0t izg 0 iy1 iwt 0 0 0 ivs iuu 0 itu isv 0 0 irt iqu 0 ipw iov @30,4 iny imy 0 ily ikz 0 0 ik0 ij2 0 ii2 ih4 0 0 0 ig4 if5 0 ie6 id8 0 0 ica ibc 0 iaf i9f @3v,6 0 0 i8g i7k 0 i6l i5n 0 0 i4e i2v 0 i19 hzq 0 0 0 hy5 hwk 0 hv0 htg 0 0 hru hqa 0 hop hn3 @2q,4 hlj hjy 0 hie hgr 0 0 hf8 hdm 0 hc1 hag 0 0 0 h8s h78 0 h5m h3z 0 0 h2h h0s 0 gz7 gxn @1u,5 gw0 gud 0 gsu grv 0 0 gqu gpx 0 gox gnx 0 0 0 gmv glx 0 gkw gju 0 0 gi2 ggb 0 geh gcr @2q,4 gaz g96 0 g7c g5l 0 0 g3r g1z 0 g06 fyb 0 0 0 fwk fuq 0 fsx fr2 0 0 fpa fnf 0 fll fjs @3k,6 fhw fg1 0 fea fd6 0 0 fc6 fb3 0 f9a f79 0 0 0 f59 f3c 0 f1a ezc 0 0 exb evb 0 etc erb @4e,4 epa ena 0 el7 ej6 0 eh5 ed2 0 0 e9k e58 0 e0x dwj @42,4 ds5 0 dnu dln 0 0 djm dhi 0 dfj ddk 0 0 0 dbk d9m 0 d7s d5w 0 0 d43 d28 0 d0a cye @41,4 cwi cul 0 csl cqm 0 0 coo cmo 0 ckm cii 0 0 cgi cc9 0 c7y c3j @2x,6 bz3 bui 0 bpt bky 0 0 bg2 bb0 0 b5w b0m 0 0 0 av6 app 0 ajy ae3 0 0 a85 a1y 0 9vj 9oz @3t,4 9i6 9b5 0 93w 8wd 0 0 8ok 8gh 0 881 7z9 0 0 0 7pz 7gc 0 761 6v9 0 6jr 5u2 @4j,4 4z9 3uu 1p2 xd xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok12 : row12.verify code12=true := by native_decide

attribute [irreducible] code12

def row13 : Price := ⟨⟨962/1600, 1036/1600, (-4)/2, 3/2,
  (869960)/1000000, (292110)/1000000, ![(15240)/1000000, (0)/1000000, (0)/1000000, (0)/1000000], (628337)/1000000, (422180)/1000000, (208714)/1000000⟩, (195927)/1000000, (746069)/1000000⟩
def code13 : CompactData.Payload := ⟨499, "0 @1,5 2hug 2ba2 0 0 24wt 21t0 0 1yqh 1uxl @f,4 1spv 1r8s 0 1ps3 1obv 0 0 1mw1 1lgp 0 1k1t 1ing 0 0 0 1h9m 1fw9 0 1ejd 1d72 0 1b08 18hs @16,4 166n 13pl 0 11ui zij 0 0 x99 v2m syq 0 0 0 ozp n4l 0 0 lci khm 0 jng 0 iu2 ifn @1y,4 i1g 0 hng hgj 0 0 hd5 hc5 0 hb8 ha8 0 0 0 h98 h89 0 h7a h6c 0 0 h5d h4c 0 h3f h2h @2s,4 h1h h0h 0 gzi gyj 0 0 gxk gwm 0 gvn gun 0 0 0 gtp gsp 0 grp gqp 0 0 gpq gor 0 gny gni @3n,6 0 0 gmz gmh 0 glz glh 0 0 gl0 gkj 0 gk0 gjk 0 0 0 gj1 gij 0 gi2 ghl 0 0 gh4 ggn 0 gg5 gfp @3g,4 gf7 gep 0 ge8 gdr 0 0 gcv gbp 0 gah g9a 0 0 0 g82 g6w 0 g5p g4j 0 0 g3d g25 0 g0x fzq @1u,5 fyj fxc 0 fw6 fux 0 0 fts fsk 0 frc fq5 0 0 0 fov fnp 0 fmg fl7 0 0 fjz fir 0 fhk fga @2q,4 ff1 fds 0 fcj fbb 0 0 fa9 f9q 0 f97 f8p 0 0 0 f88 f7o 0 f74 f6b 0 0 f4x f3j 0 f23 f0n @3k,6 ezb exu 0 ewf euz 0 0 etm es6 0 eqo epa 0 0 0 ent emc 0 ekx ejh 0 0 ehz egi 0 ef2 edm @4e,4 ec3 eal 0 e94 e7x 0 0 e7e e6p 0 e51 e3g 0 0 0 e1t e06 0 dyk dww 0 0 dv9 dtm 0 ds0 dqb @3j,5 don dmx 0 dlb djm 0 0 dhy dg7 0 dei dct 0 0 0 dbd d9j 0 d7r d5w 0 0 d45 d2c 0 d0n cyv @4e,4 cx9 cvm 0 cu2 csh 0 0 cqz cpi 0 co2 cmm 0 0 0 cl4 cjn 0 ci4 cgl 0 0 cf0 cdg 0 cbx cab @3j,6 0 c8o c71 0 c5c c3o 0 0 c1y c09 0 byi bwo 0 0 0 buw bt5 0 br8 bpg 0 0 bnj bln 0 bjp bhs @3k,4 bfq bdq 0 bbq b9m 0 0 b7j b5f 0 b3c b14 0 0 ayx aug 0 aps al2 @3c,4 ag4 ab4 0 a5w a0i 0 0 9v0 9pa 0 9je 9db 0 0 0 96y 90g 0 8tn 8mi 0 0 8f4 87i 0 7zf 7r1 @2g,5 7i8 78w 0 6z0 6ok 0 0 6df 61f 5od 0 0 4u0 3pn 15m xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok13 : row13.verify code13=true := by native_decide

attribute [irreducible] code13

def row14 : Price := ⟨⟨1036/1600, 1110/1600, (-3)/2, 2/2,
  (809537)/1000000, (368495)/1000000, ![(0)/1000000, (0)/1000000, (0)/1000000, (4456)/1000000], (656395)/1000000, (403890)/1000000, (192815)/1000000⟩, (200538)/1000000, (769618)/1000000⟩
def code14 : CompactData.Payload := ⟨513, "0 @1,5 27l1 220k 0 0 1xlk 1um3 0 0 1sqw 1rko 0 1pvd 1ohe @j,5 1nkb 1mzq 0 1mfb 1lut 0 0 1lah 1khv 0 1jxp 1jdj 0 0 0 1itj 1i9k 0 1hpn 1h5u 0 0 1gm5 1g2i 0 1fiz 1ezh @1f,4 1eg5 1dwt 0 1ddp 1d2w 0 0 1cjw 1c0z 0 1bi5 1ar1 0 0 0 1a8f 19pu 0 197h 18p4 0 0 186v 17ot 0 17f8 16xe @2a,5 162a 154s 0 149d 13b3 0 0 12lj 11o5 10iu 0 0 yym xrg 0 w3a 0 uh2 top @2y,5 sx1 sjg 0 0 s60 s31 0 s1l s03 0 0 0 ryo rx6 0 rvp ru8 0 0 rss rrb 0 rpv rog @3p,4 rmx rli 0 rk3 rim 0 0 rh5 rfr 0 reb rcu 0 0 rbf r8k 0 r5q r2v @3v,4 r01 qwz 0 qtf qpx 0 0 qmf qiw 0 qfd qbs @4a,4 q89 q6h 0 q4q q2w 0 0 q15 pzc 0 pxl pvs 0 0 0 pu0 ps7 0 pqf pon 0 0 pmv pl1 0 pj9 phf @3f,5 0 0 0 pfm pdv 0 pc2 pa9 0 0 p8g p6l 0 p4s p31 0 0 0 p16 ozb 0 oxk ovq 0 0 otx os3 0 oq7 ooe @2x,4 omj okq 0 oiv oh1 0 0 of6 odc 0 obi 0 o9o o8x @2s,4 o85 o7e 0 o6n nmg 0 0 nlp nky 0 nk7 njh 0 0 0 niq nhz 0 nh9 ngj 0 0 nfp nez 0 ne9 ndg @2c,6 ncq nc0 0 nb8 nai 0 0 n9p n8x 0 n88 n78 0 0 0 n69 n58 0 n47 n36 0 0 n28 n17 0 n07 mz6 @37,4 nhl ngl 0 nfk nek 0 ndk nbh 0 n9h n5c 0 0 0 n18 mx6 0 mt2 mow 0 0 mkp mgj 0 mcb m82 @40,5 m3u lzl 0 lvb lqy 0 0 lmo lih 0 le8 l9o 0 0 0 l52 l0n 0 kwa ks0 0 0 knv kjt 0 kft kbo @40,4 k7l k3h 0 jzb jv0 0 0 jqs jme 0 ji0 jdk 0 0 0 j93 j4h 0 izu iv7 0 0 iqf ilm 0 igp ibs @3i,6 i6t i1o 0 hwi hrc 0 0 hlz hgl 0 hb4 h5k 0 0 0 gzx gu7 0 gob gif 0 0 gcd g69 0 fzz ftn @4d,4 fn6 fgk 0 f9t f2y 0 0 evz eos 0 ehi ea1 0 0 0 e2e dul 0 dmn dee 0 0 d60 cxf 0 cok cfh @3j,5 c62 bwg 0 bmi bc5 0 0 b1i aqg 0 aex a2y 0 0 9qg 8zi 0 85c 76r 0 0 0 611 4ho xd xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok14 : row14.verify code14=true := by native_decide

attribute [irreducible] code14

def row15 : Price := ⟨⟨1110/1600, 1184/1600, (-3)/2, 2/2,
  (811401)/1000000, (364618)/1000000, ![(0)/1000000, (0)/1000000, (0)/1000000, (0)/1000000], (652064)/1000000, (404788)/1000000, (193600)/1000000⟩, (197933)/1000000, (764244)/1000000⟩
def code15 : CompactData.Payload := ⟨553, "0 @1,5 27zk 22a9 0 0 1xqu 1up7 0 0 1src 1rj6 0 1ps9 1olm @j,4 1n6y 1lwi 0 0 1l3j 1kiu 0 1jy5 1jdm 0 0 0 1it3 1i8n 0 1hob 1h42 0 0 1gjw 1fzu 0 1fft 1evy @1b,4 1ec3 1dsc 1cx4 0 1bxg 1arg 0 0 19p8 18ng 0 17pc 16od @1s,5 15nr 14vy 0 13w7 12wx 0 11pr 101s 0 0 yqu wya 0 v7r 0 tjr sqg @2e,4 rxq 0 r5l qrn 0 0 0 qfv qer 0 qdl qce 0 0 qb8 qa2 0 q8x q7s @31,4 q6n q5j 0 q4e q38 0 0 q24 q0y 0 pzv pyq 0 0 0 pxk pwj 0 pve pua 0 0 pt6 ps2 0 pqz ppt @3v,5 poq pno 0 pmj plh 0 0 pkd pj8 0 pi8 ph4 0 0 0 pg1 pey 0 pdv pcq 0 0 pbo pam 0 p9i p8h @49,4 p7d p6a 0 p4z p3i 0 0 p21 p0l 0 oz5 oxm 0 0 0 ow6 ouq 0 ot8 orq 0 0 oqb oot 0 onc olv @3v,5 0 0 0 oke oix 0 ohd ofx 0 0 oeh ocy 0 obg oa1 0 0 0 o8j o71 0 o5j o42 0 0 o2i o11 0 nzh ny1 @2q,4 nwi nuz 0 nth nry 0 0 nqg noy 0 nnh nlw 0 0 0 nkc niv 0 nhc nfs 0 0 ne9 ncr 0 nb5 n9n @1u,5 n82 n6k 0 n4z n3f 0 0 n1v n0b 0 mys mx5 0 0 0 mvm mu1 0 mso mrk 0 0 mqf mpb 0 mo4 mmx @2q,4 mlu mko 0 mjj mia 0 0 mgi met 0 md1 mba 0 0 0 m9j m7s 0 m62 m4c 0 0 m2j m0u 0 lz1 lxa @3k,6 lvi lto 0 lrx lq4 0 0 loe lml 0 lkp lix 0 0 0 lh5 lfa 0 ldg lbm 0 l9t l67 0 0 0 l2g kyr 0 kv0 kr8 0 0 knh kjp 0 0 kfu kdv 0 kbz ka1 @33,5 k86 k6d 0 k4k k2r 0 0 k0z jza 0 jxi jvt 0 0 0 ju4 jsg 0 jqp joy 0 0 jn4 jle 0 jjl jht @3z,4 jg1 je6 0 jce jah 0 0 j8n j6r 0 j4v j2z 0 0 0 j14 iz6 0 ix9 ivc 0 itc ipe @2z,6 ilb ih7 0 id2 i8v 0 0 i4l i06 0 hvu hra 0 0 0 hmp hi4 0 hdf h8m 0 0 h3p gys 0 gtp gol @3v,4 gjd ge0 0 g8n g33 0 0 fxh frq 0 flv ffw 0 0 0 f9u f3n 0 ex8 eqs 0 0 ek4 edc 0 e6h dzb @3f,5 ds3 dkl 0 dcy d53 0 0 cx0 coq 0 cg6 c7h 0 0 0 byd bp1 0 bfa b5b 0 0 auz ak4 0 a8x 9x5 @4a,4 9kv 97y 8ua 0 80i 722 0 0 5wf 4c5 xd 0 xd xd"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok15 : row15.verify code15=true := by native_decide

attribute [irreducible] code15

def row : Fin 16 → Price := ![row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]
def code : Fin 16 → CompactData.Payload := ![code0, code1, code2, code3, code4, code5, code6, code7, code8, code9, code10, code11, code12, code13, code14, code15]
theorem accept (j : Fin 16) : (row j).verify (code j)=true := by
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
  · change row8.verify code8=true
    exact ok8
  · change row9.verify code9=true
    exact ok9
  · change row10.verify code10=true
    exact ok10
  · change row11.verify code11=true
    exact ok11
  · change row12.verify code12=true
    exact ok12
  · change row13.verify code13=true
    exact ok13
  · change row14.verify code14=true
    exact ok14
  · change row15.verify code15=true
    exact ok15

theorem slice {X : ℝ} (lo : 0≤X) (hi : X≤(E:ℝ)) : ∃ j : Fin 16,
    X∈Set.Icc ((row j).lo:ℝ) ((row j).hi:ℝ) := by
  by_cases h0 : X≤74/1600
  · refine ⟨0,?_⟩
    norm_num [row,row0,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h1 : X≤148/1600
  · refine ⟨1,?_⟩
    norm_num [row,row1,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h2 : X≤222/1600
  · refine ⟨2,?_⟩
    norm_num [row,row2,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h3 : X≤296/1600
  · refine ⟨3,?_⟩
    norm_num [row,row3,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h4 : X≤370/1600
  · refine ⟨4,?_⟩
    norm_num [row,row4,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h5 : X≤444/1600
  · refine ⟨5,?_⟩
    norm_num [row,row5,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h6 : X≤518/1600
  · refine ⟨6,?_⟩
    norm_num [row,row6,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h7 : X≤592/1600
  · refine ⟨7,?_⟩
    norm_num [row,row7,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h8 : X≤666/1600
  · refine ⟨8,?_⟩
    norm_num [row,row8,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h9 : X≤740/1600
  · refine ⟨9,?_⟩
    norm_num [row,row9,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h10 : X≤814/1600
  · refine ⟨10,?_⟩
    norm_num [row,row10,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h11 : X≤888/1600
  · refine ⟨11,?_⟩
    norm_num [row,row11,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h12 : X≤962/1600
  · refine ⟨12,?_⟩
    norm_num [row,row12,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h13 : X≤1036/1600
  · refine ⟨13,?_⟩
    norm_num [row,row13,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h14 : X≤1110/1600
  · refine ⟨14,?_⟩
    norm_num [row,row14,Set.mem_Icc] at *
    constructor <;> linarith
  refine ⟨15,?_⟩
  norm_num [row,row15,E,Set.mem_Icc] at *
  constructor <;> linarith

end
end DiskCovering.N26.Residual.Star.EarArc.Data
