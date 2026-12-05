module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (10 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K6.MarkedEndpoint.Block000
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨459, "a zion0xmvtku 1 7j70qftx2eh9 1 1v11l3b1sfnk 1 v024qew7dwbd h kg4pspmifkdu j au2v62pmx7hb s @4,2 2tmg9vb819ki 4 959xko6ch74m 7p 6b6usn9dw9a4 5c \
7j7w3cmuutf1 n -hjmajdwcrkdx i2 ba12vrlw0cm 7j7w3cmuutf0 1 1 1hm2daqsso5j 4dzg95gz90j0 1 3 0 0 1 4hcwihzecleu -249mpmmtnrzt 1 0 2qf12unrmzyrz \
17mm69alv2ehmo305q8 16lb9w81si57 1 7i6a4tuan90n 1 1qrtcwfg85ym 2 x3qfvc16s1qe 13 krsq4vodbv1b n e3e1tgugb8ga 19 @4,2 2s1dgmwzanyg 4 bplyw9wbdoz6 7e \
4xfni9qasxic 35 7i4h0gtbnd3e p -hjmaj7akhslh ez dpqw4qs0u67 7i4h0gtbnd3d 1 1 1fdsdf5i278k 487qhphsrlcv 1 3 0 1 54jvqck3664h -3yq71o2mk3y5 1 1 \
3wo9s3jboqsp -cb1f5csb3yl 1 0 674hu5imn42k6r 5dwijtb562oecr1cpgjk 1bzmxqov9low 1 7h9nfsggodvg 1 1mqyt7wlpdee 2 zdcprzbx67ea 19 l31c0xwbspsw n \
h811fg4xhmd6 1i @4,2 2qk1qey9n85u 4 e28uqfwb3l9p 68 43rqvf261brf 1v 7h3a7v98sv88 o -hjmajiqkhi8m bs fo7wlbcv91d 7h3a7v98sv87 1 1 1dcdusnj07u9 \
42unop0ojuta 1 3 1 5vt3r22dyaed -5rnat7ofafda 1 1 4l98rvo19lvq -2fy54us54hqe 1 1 3nx46jek2y1j f6mbjt34f8s 1 0 t8i5yhjat5msf7 6qdn6rmxglchxxsovtog \
1gapovzzpvcs 1 7ggq91ndvtvl 1 1iy6k4hbvc0i 2 11teg8avazji0 1e ldu8m7ujdkrt n kcoq9h49d6t2 1s @4,2 2p69cbdj2h5u 4 gaoj229ft6k6 5f 3jie9orzu30l 17 \
7g47m0j11m41 o -hjmaii4vkhz5 9s hbhsogxo29i 7g47m0j11m40 1 1 1bgy8786pi8w 3xuq13kjzcbh 1 3 1 4xabpxb7uj0l -3es6e55znds7 1 1 44x42g13o1b7 -1239s8zn9uw8 1 \
1 3fsbndktpd11 14lbfupyqb66 1 0 els4odqzf7xzq3 @2m,1 1jtmt8ll45p0 1 7fr4yc0sn1sx 1 1fd3rm9ggkoe 2 14gfna09wcivl 1l lo7d2svbl5b7 n njxr3fv4t350 23 @4,2 \
2nvsc7xx2mep 4 iggkd2hnrqnd 4s 34l2bwnpco2z u 7f778uafgylv o -hjmahkvcp8ap 8n iqlknqi6t06 7f778uafgylu 1 1 19qqpxhnmeh3 3t6msxr5o2tv 1 3 1 473e1lrq4cvd \
-18uc52aokcq5 1 1 3q8scfwtezek 7w015suwlvx 1 1 382pj0wfk0kd 1scydf4uh7b4 1 0 21w9m8zh16o0xr c4a5qky2mo0waou1la8 1mr7gx3w6h9s 1 7f4ispx9lmc5 1 \
1bzcc3s8g9ub 2 17b3lnj9prf78 1u ly4ua57xtd3r n qvjyrznoy74r 2f @4,2 2moenq0pk7ja 4 kkbj1zzsp1xb 4a 2t1r00s1hg49 m 7ec8qsfk1euy n -hjmaj2aak696 7u \
jza6namwjg8 7ec8qsfk1eux 1 1 18552p8qfcsn 3ot98meplafw 1 3 1 3jz0xnis1965 rjlughd3b05 1 1 3ci5ffeu4k0i 1erbxuxxq5a9 1 1 30mwdduyzf7x 2et8cdma18pi 1 0 \
unudvsyxkwf 1w635a0tnsi51o4ozy8 1p80ytov1nyg 1 7ekjz7g0vjvy 1 18sh5rt3vz1a 2 1ae5w68gywtfe 23 m7n04n0sxs39 n uczr088mtsp3 2r @4,2 2ljw7qbv7p2r 3 \
mmlpd4woq2bn 3u 2ju10blamyqd h 7djcs4tuwpml k -hjmahmqhyxtj 75 l2nauir6i40 7djcs4tuwpmk 1 1 16nml7wiemzg 3kpllutlxx5e 1 3 1 2xqdteg3rzsm 2nesxcj6fq45 1 1 \
2z6ymwgkhyp5 2j3iv05lt8c3 1 1 2tcjupw81cj3 306y7dd44jsy 1 0 t0m18b9xeiqks3 @58,1 1t3qwzv3di7i 1 7dne2rzutlwm 1 12xnwos6e6zq 3 1hdcxc4ijov1h 45 \
mpfiwa5k9kpy r 11yuai759zif7 4t @4,2 2jil7ejzn0q9 4 qmt92ymakv6e 3n 260sbn3qia8g c 7c3xv09qlmg8 p -hjmaj1rnpyex 7v mw5m2y6x5xe 7c3xv09qlmg7 1 1 \
13z5ya4sh1jy 3d8201i7p9kx 1 3 1 2aj4se1utdj3 4fjqeptybo7o 1 1 2lvanp76wnyp 3lciytfeuai0 1 1 2m3u9f2909ez 3kouvhr0b5lr 1 0 4t1k25rfo20u9 \
3d6tldtgqao8yywcfwu8 1vyoom50m1o3 1 7cxkormnajxk 1 xp2lw3c5yb0 3 1po2cm6akg44b 5i n5qf3skiqkos r 1apl2gysa2vi0 6f @4,2 2hq610lc5owu 4 ugw69ouqieun 30 \
1w77ey4j13jy 8 7axa2p3s407e o -hjmaff54ucsb 7l oavhufv5o5g 7axa2p3s407d 1 1 11mj3ehrea6e 36k5a7txnyyy 1 3 1 0 0 0 1 1sxqm1u9z6a6 5kw3jky6pztv 1 1 \
27c5r6eek3wz 4nl6iu0fwq8m 1 0 1lgctxtvtmzpb9 9p0xe2cuwj7x1co19ts 1zfxnolrhd2m 1 7c0kbyy83z94 1 pi4qwqhv2s5 4 29h8lh9ttux3d ct nvyto3xyzhm0 v \
1ux00i7kz8ixd dw bxzeu1yzhqt0 g 4tz9ej0ptkdv 7 97s279nzvhz2 m 69h4zrnzg9f4 @6,3 -hjmal9u4igrd 5m 1o0t8pai7qy4 4tz9ej0ptke2 1 0 @18,6 igcxr8o3cig \
7fe0qsvzzlka 1 1 1raplgajcc7o 5ocnifzmehnw 1 0 nok7wgmbgicex0p qxikr2jpuddzrr6rjaps"⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k6 .markedEndpoint ((StaircaseData.B12K6.markedEndpoint.cells.drop 0)) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K6.MarkedEndpoint.Block000
