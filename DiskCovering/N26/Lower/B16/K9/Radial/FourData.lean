module

public import DiskCovering.N26.Lower.B16.K9.Radial.FourCells
meta import DiskCovering.N26.Lower.B16.K9.Radial.FourCells

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineRadial.FourData

open B16Ring.AttachmentCosts
open _root_.DiskCovering.N26.Residual.Star.Envelope (Q)

noncomputable section

def row0 : Four := ⟨⟨B16Ring.AttachmentCosts.edge*0/8, B16Ring.AttachmentCosts.edge*1/8, ⟨10343063, 7235740, 0, (-1)/1, (1)/2, [(48, 348622), (96, 3345262), (104, 2418687), (112, 469187), (120, 552090)]⟩, 8957012, 5472922, 2459968⟩, (-2340541), (-4571647)⟩
def code0 : CompactData.Payload := ⟨151, "0 @1,8 jb86 0 j8jm j6c3 0 0 j4ga j2s3 izvh 0 0 ixfs ivb9 irm4 0 ikqy ifoe 0 hz4a 0 0 hcic gzo9 0 gpom 0 glgt ghev @11,5 gdno ga4b 0 g6s8 g3nf 0 0 g0n5 fxqc 0 fv15 fse8 0 0 0 fpvb fngo firi 0 feh2 fai0 0 0 f322 ewos 0 0 eoge e77s 0 0 e1xe dx66 0 dsx1 doze @26,6 dl9y dhu9 0 del6 dbiz 0 0 d8jr d5q8 0 d313 d0g7 0 0 cvgw cqww ciez 0 0 cb5p c4pq bofl 0 b2e9 amq0 @2y,4 aghw abv0 0 0 1 0 1 1 0 @4,4 @7,7 @b,8 @k,7 1 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked0 : row0.ok code0=true := by native_decide
attribute [irreducible] code0

def row1 : Four := ⟨⟨B16Ring.AttachmentCosts.edge*1/8, B16Ring.AttachmentCosts.edge*2/8, ⟨7997363, 6198143, 0, (-1)/1, (1)/2, [(48, 248216), (96, 2786912), (104, 1586062), (112, 435274), (120, 426882)]⟩, 7440907, 4305158, 1902498⟩, (-1785476), (-3462172)⟩
def code1 : CompactData.Payload := ⟨151, "0 @1,8 jciu 0 j9t0 j7ka 0 0 j5n8 j3y4 j0ym 0 0 iyg6 iw8b irzl 0 ikr9 ifee 0 hydb 0 0 hc33 gzdy 0 gpho 0 gl8p gh8c @11,5 gdh2 g9w2 0 g6l8 g3eu 0 0 g0eg fxi7 0 fur5 fs3p 0 0 0 fpip fn37 fies 0 fe3m fa2z 0 0 f2jb ew1v 0 0 ep1q eb6a 0 0 e6sb e2to 0 dz81 dvwk @26,6 dss9 dpsx 0 dn12 dkfc 0 0 dhwb dfgp darh 0 0 d6j8 d2m2 cv6n 0 0 covd cj6h c3xv 0 bjkf b53s @2w,4 azar auz0 0 0 aur5 0 auve aul1 0 0 aufl aube 0 auks 1 0 0 1 @4,6 @7,4 @9,8 1 1 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : row1.ok code1=true := by native_decide
attribute [irreducible] code1

def row2 : Four := ⟨⟨B16Ring.AttachmentCosts.edge*2/8, B16Ring.AttachmentCosts.edge*3/8, ⟨5360095, 4648712, 0, (-1)/1, (1)/2, [(96, 1829742), (104, 1077662), (112, 187069), (120, 253861)]⟩, 5283753, 2936017, 1275984⟩, (-1158860), (-2207119)⟩
def code2 : CompactData.Payload := ⟨129, "0 @1,8 jh05 jbb9 0 j73p j3n1 0 0 j0fp ixd0 is2y 0 0 inlc ijoc id1c 0 hv32 0 0 hacy gyit 0 gp5l 0 gl11 gh6a @z,5 gdk7 ga52 0 g6vz g3t2 0 0 g0uj fy0o 0 fvb9 fsp3 0 0 fns2 fj62 0 fev2 fatc 0 0 f3e9 ews0 0 0 epu9 ecwc 0 e4vd dy75 @1y,6 dv75 dsew 0 dppz dn5a 0 0 dkof dibj ddsj 0 0 d9ma d5r9 0 d22h cyll 0 0 cs7j cmgz 0 cgps c9j4 0 0 bzhv brl7 bdo1 0 0 awfb 0 0 aury atwn 0 1 1 @34,4 1 1 @3,6 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : row2.ok code2=true := by native_decide
attribute [irreducible] code2

def row3 : Four := ⟨⟨B16Ring.AttachmentCosts.edge*3/8, B16Ring.AttachmentCosts.edge*4/8, ⟨4930758, 4255174, 0, (-1)/1, (1)/2, [(96, 1676738), (104, 986988), (112, 142334), (120, 254078)]⟩, 4860579, 2722942, 1173830⟩, (-1062352), (-2019310)⟩
def code3 : CompactData.Payload := ⟨145, "0 @1,8 jkqy jeob 0 ja7i j6i3 0 0 j34c izvv 0 iwya iua2 0 0 ipin ilcm ie9v 0 hvll 0 0 hap9 gypb 0 gp6c 0 gkz3 gh23 @11,5 gddp g9w7 0 g6l3 g3fh 0 0 g0f4 fxj1 0 furi fs2w 0 0 fn1m fic4 0 fdx7 f9q3 0 0 f276 eve3 0 0 eode ebcw 0 e39i 0 dzsc dwkf @22,6 dtja dqnr 0 dnxu dlc6 0 0 diue dge3 0 de2u dbx0 0 0 0 d9rn d7ok d3po 0 czzb cwei 0 0 0 ct51 cpzc ck5n 0 cef3 c7ms 0 0 0 c2dd bxrv bpyu 0 bjua bbzo 0 0 0 b04t auct 0 0 asp8 aru9 0 arq3 arv0 @3k,4 1 1 @3,6 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : row3.ok code3=true := by native_decide
attribute [irreducible] code3

def row4 : Four := ⟨⟨B16Ring.AttachmentCosts.edge*4/8, B16Ring.AttachmentCosts.edge*5/8, ⟨4834525, 4016451, 0, (-1)/1, (1)/2, [(96, 1626935), (104, 986936), (112, 119893), (120, 258057)]⟩, 4648640, 2673321, 1150796⟩, (-1042306), (-1981970)⟩
def code4 : CompactData.Payload := ⟨167, "0 @1,8 jpbx jixm 0 je84 jabn 0 0 j6wu j3i3 0 j0fb ixlx 0 0 isld io7d igqs 0 hx98 0 0 hbpk gzb9 0 0 gu5s gpgm 0 gl4t gh2b @13,5 gd98 g9na 0 g67z g2yf 0 0 fzu9 fwui 0 ftz6 fr75 0 0 flzb fh3i 0 fciv f868 0 0 f0cn etaz 0 0 elxw e87w 0 dzpf 0 dw1v dso3 @24,6 dphh dmgv 0 djm5 dgvv 0 0 de9p dbp1 0 d99s d700 0 0 0 d4qw d2k8 0 d0g1 cyeg 0 0 cwel cuhn 0 csk4 cqqn @2y,4 coz1 cnbi ck0d 0 cgv5 cdwn 0 0 cb2c c7yv 0 c481 c169 0 0 0 bvt7 br3u 0 bmv7 bj3d 0 bcsr b4l3 @3p,4 ax44 as65 am45 0 0 akdy ajhm 0 0 ajz8 ak5y ajqk @44,4 ajz6 ajue 0 ajvi ak4y 0 1 1 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : row4.ok code4=true := by native_decide
attribute [irreducible] code4

def row5 : Four := ⟨⟨B16Ring.AttachmentCosts.edge*5/8, B16Ring.AttachmentCosts.edge*6/8, ⟨4343047, 3505038, 0, (-1)/1, (1)/2, [(96, 1388895), (104, 964756), (112, 37632), (120, 231822)]⟩, 4105622, 2411910, 1033234⟩, (-926718), (-1751643)⟩
def code5 : CompactData.Payload := ⟨187, "0 @1,8 jwoh jpkg 0 jkau jfyi 0 0 jbva j83x 0 j4pk j1la 0 0 iw10 ir5h iiu0 0 0 ibw5 hy4f 0 0 hcol h089 0 0 gv1n gqam 0 glw8 ghrz @15,5 gdwj ga8b 0 g6r1 g3f6 0 0 g08s fx6y 0 fu9p frfk 0 0 fm3j fh39 0 fcee f7zp 0 0 ezwv esnr 0 0 eknc e5mx 0 dwcz 0 dse4 doq3 @26,6 dl9z di1d 0 dexn dbzk 0 0 d965 d6go 0 d3uo d1c6 0 0 0 cyx2 cwkk 0 cuas cs3s 0 0 cpyo cntp 0 cltg cjvb @30,4 chyx cg6q 0 cedl ccnd 0 0 caxd c99q 0 c7o4 c62w 0 0 0 c4ju c31r 0 c1li c011 0 bwv0 bu13 @3q,4 bre1 bow8 0 bmjb bkb2 0 bg49 bcds 0 0 b94i b659 0 b3hr axv9 @48,4 aqbx aldf 0 ahvf afe4 0 0 adoq acs1 0 actg ad8g @3o,4 adgc ad7g 0 ad7a addq 0 ad96 aelt 1 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked5 : row5.ok code5=true := by native_decide
attribute [irreducible] code5

def row6 : Four := ⟨⟨B16Ring.AttachmentCosts.edge*6/8, B16Ring.AttachmentCosts.edge*7/8, ⟨3861234, 2493394, 0, (-5)/4, (3)/4, [(96, 1215641), (104, 862374), (120, 206104)]⟩, 3175600, 2165311, 919030⟩, (-813949), (-1527483)⟩
def code6 : CompactData.Payload := ⟨165, "0 @1,8 kve4 klox 0 kehg k86i 0 0 k2ga jxcy 0 jsr5 joj8 0 0 0 jkmu jgzj jaby iyyo 0 0 ipgl i7p2 0 0 hgxl h18v 0 0 guon goo4 0 gj3e gdv2 @17,5 g8xs g49e 0 fztj fvkr 0 0 frin fnm9 0 fjvr fg9l 0 0 f9fi f31l erdw 0 0 eh01 e7pe 0 dek8 0 d2u2 ct5q @22,5 ckms ccyy 0 c5xs bzgk 0 bno9 bdak 0 0 0 b8ih b40u 0 azqf avke 0 0 artd ao5f 0 aknn ahc5 @2s,4 ae6p ab70 0 a8c8 a5my 0 0 a329 a0mq 0 9yb4 9w34 0 0 0 9u0e 9s0y 9oen 0 9l6o 9e89 @3g,5 98y8 94yg 0 91mi 8ywn 0 0 8wku 8uny 0 8t2u 8rti 0 0 8pox 8oot 0 8ovo 8pd0 @42,4 8pkw 8pc0 0 8par 8pi9 0 8p3s 8qu4 8scw 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked6 : row6.ok code6=true := by native_decide
attribute [irreducible] code6

def row7 : Four := ⟨⟨B16Ring.AttachmentCosts.edge*7/8, B16Ring.AttachmentCosts.edge*8/8, ⟨3425968, 2212332, 0, (-5)/4, (3)/4, [(96, 1104006), (104, 709267), (120, 182871)]⟩, 2840931, 1949057, 815086⟩, (-712267), (-1325556)⟩
def code7 : CompactData.Payload := ⟨151, "0 @1,7 kvbu 0 kmyk kfr0 0 0 0 kck9 k9j3 0 k6ob k3zk 0 jyyx jud7 0 0 0 jq3m jm4f jeuk 0 j8cc j2fi 0 0 is0o i96s 0 0 hhim 0 h8sa h170 0 0 guc5 go28 0 gi7x gcrb @1d,5 g7lg g2oy 0 fy1e ftl4 0 0 fpbl fl8s 0 fhbc fdi3 0 0 f6b1 ezkp enam 0 0 ecd7 e2jq 0 dagn cpm4 @26,4 c9qg bwd5 0 bkpl bae8 0 0 b166 asw8 0 ale0 aeie 0 0 0 a8ix a2za 0 9xzj 9tih 0 0 9ph4 9lw6 0 9ikx 9bsz @31,5 96ka 92l2 0 8zci 8wnr 0 0 8ug3 8sl8 0 8r28 8pu1 0 0 0 8ow5 8oa5 8n36 0 8nbp 8nre @3p,4 8nww 8nmo 0 8nla 8nrr 0 8ngv 8p3j 0 8r09 8ypm 1"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked7 : row7.ok code7=true := by native_decide
attribute [irreducible] code7

def row : Fin 8 → Four := ![row0, row1, row2, row3, row4, row5, row6, row7]

theorem accepted (j : Fin 8) : FourBounds (row j) := by
  fin_cases j
  · change FourBounds row0
    exact Four.accepted checked0
  · change FourBounds row1
    exact Four.accepted checked1
  · change FourBounds row2
    exact Four.accepted checked2
  · change FourBounds row3
    exact Four.accepted checked3
  · change FourBounds row4
    exact Four.accepted checked4
  · change FourBounds row5
    exact Four.accepted checked5
  · change FourBounds row6
    exact Four.accepted checked6
  · change FourBounds row7
    exact Four.accepted checked7

theorem slice {x : ℝ} (lo : 0≤x) (hi : x≤(B16Ring.AttachmentCosts.edge:ℝ)) :
    ∃ j : Fin 8,x∈Set.Icc ((row j).row.lo:ℝ) ((row j).row.hi:ℝ) := by
  by_cases h1 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*1/8
  · refine ⟨0,?_⟩
    norm_num [row,row0,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h2 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*2/8
  · refine ⟨1,?_⟩
    norm_num [row,row1,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h3 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*3/8
  · refine ⟨2,?_⟩
    norm_num [row,row2,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h4 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*4/8
  · refine ⟨3,?_⟩
    norm_num [row,row3,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h5 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*5/8
  · refine ⟨4,?_⟩
    norm_num [row,row4,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h6 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*6/8
  · refine ⟨5,?_⟩
    norm_num [row,row5,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h7 : x≤(B16Ring.AttachmentCosts.edge:ℝ)*7/8
  · refine ⟨6,?_⟩
    norm_num [row,row6,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
    constructor <;> linarith
  refine ⟨7,?_⟩
  norm_num [row,row7,B16Ring.AttachmentCosts.edge,Q,Set.mem_Icc] at *
  constructor <;> linarith

end
end DiskCovering.N26.Residual.B16NineRadial.FourData
