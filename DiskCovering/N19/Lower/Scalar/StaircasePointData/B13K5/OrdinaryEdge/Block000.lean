module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (24 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B13K5.OrdinaryEdge.Block000
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨862, "o j6rp9lxbyrz 1 7ku51qnr31rb 1 21e3bxhcvsio 1 sbb07m6r4yvi e jz41317c4ss1 j 580dcbqu6qw0 i cdlmo37f07u9 j 4nvr052g9ayz 8 8mxn0kz25qhs 1n \
6olb86g26gmh 1b 6s874ouxokgu 11 -8lz958evz8ij 3l 14nl6yfmdbzt 6s874ouxokgs 1 0 1 0 0 2jef7sod4a8b4tp 28sjq97n5j45zb9kalw5c tb3adpwahr0 1 7jxphm9n0vg6 1 \
1xyujncbg8w0 2 tp6g1ncwc6zp w k87gg5e6ofgr m 8h138ga33q0s u cmp217e9juiz m 4kiuwagh7oxb 9 cv7z34phfyr2 12 4hhukinvrbjt e 6evcuc2l72ex 11 -8lz94azzu5uk 2w \
1d9ofqhqyybd 6evcuc2l72ew @x,3 1 5k4o4hy1j0ul -51z1662k5iks 1 0 205xvd6x2h0591 c4a5qky2mo0waou1la8 xufgmh31th1 1 7jeq173y7s15 1 1vw0swuq7ypv 1 \
ulwvag2963t8 h kdssn13geoua j a5ton66f2wu4 r csae833ja3wi j 4iiw4qbn3mrk 8 eok3qcqa2n0a q 3xj6ggmc46sm 8 6bt6bwefmy4s u -8lz94xdn5kv9 2a 1f21vvy9xzer \
6bt6bwefmy4r @10,4 3twfvhgfm6tr -3lk31e7jhbw 1 0 28rockyb0h6lvb qxikr2jpuddzrr6rjaps 1015qjmy2kka 1 7j4kzgdlexrk 1 1ur5vf4yh4p5 2 v4nbujw9t80h z \
kgvjyc1wsyik m b1qtlknwp4ob 11 cvd5je1zodks m 4hg1l3vz4e94 8 fjj2ays9odhx q 3pp5f7punquz 7 6awbba12hg3q x -8lz95a2egm34 2l 1fkva32rk375 6awbba12hg3p \
@10,4 3571w5wuxhks 2144rwkb5r2b 1 0 44yigyw6m8otb7 1olesowqd5c4hhg67yf4 1265lxh65dn7 1 7iu1gz0ch277 1 1tjzbn3y92iq 1 vp5iibbtyz0d j kk58ltrq595o j \
byytx97vbbmk u cymu6vrt0o7w j 4gbbsku0fq4j 7 gdk8xlbp6j3h l 3ivypbxadri5 5 6abhk6kwg5la s -8lz94xp8fn1h 24 1fwph4mbzzqp 6abhk6kwg5l8 @10,4 2szirnkkhaoa \
318igp51x6yg 1 0 kseuxdpqddn5 2iw471d3jq06q869bxmo 13810w4sorx9 1 7iomm0prvnmh 1 1sxiniokggg7 2 w04araurjxbo 11 klupqb2wegvb m cg4rp9mkcwgc 14 \
d0cbbd2z9vxj m 4fqa8hn0qs4k 9 gs9ei8a1hvsa n 3fsuigiawas2 6 6a51dv686di5 x -8lz94y7r6a0i 2l 1g0cz3n0gud1 6a51dv686di3 @10,4 2gg1we92lzsh 403le7g0vww9 1 0 \
48yfjbwt7660qb 14e9v4ltkrk2znms5ay2o 149hmvrqe9ww 1 7ij4jmtopxjs 1 1sah3m29o61p 2 wbl8o740sxkk 11 knlyl6i3ssfb m cxp9jmiv5vld 16 d23k68i6o7hj m \
4f4slsth7gci 8 h6rhldeohchu l 3cwe0ofb1u7q 5 6a0yvrd0qxwh v -8lz95pct0iml 2i 1g2nu2n2teor 6a0yvrd0qxwg @10,4 29x48kdhiiwq 4h3rn9vjacjg 1 0 ov94fjjb8e6hk5 \
41fdwuzcvk0arka0j3eo 14s2e8p4yrsk 1 7igccze7otrf 1 1ryqipcug71l 2 whirv9gg3lap 12 koi904ylllr1 m d6n9s0x9fg94 16 d2zul6yoh0t9 m 4etvv5uifx05 9 \
hdxzw3ym31wo k 3bigj1eblqpx 5 69zrpf8pi71k w -8lz941c1dt5d 2k 1g3c8kos97sk 69zrpf8pi71i @10,4 234ip3abt14o 4xugp85t2ttz 1 0 12wi3fdnio7gnt \
6252vah1bc0g5cf0sn4 15ajglkzu0p3 1 7idjfnz4s9fq 1 1rmuqxh8wof4 1 wnl5q41hkb09 j kpezgpahj5n3 j dfpa8ra4s8uy x d3wl1rakekpb j 4eiv88eymlgh 7 hl2vf5w0tkek \
h 3a5ys47jp8d2 4 69z3jq87hr30 r -8lz94xqmefbo 23 1g3pvzywh5yx 69z3jq87hr2y @10,4 1zlfxogsa5o8 564f7kd4fja4 1 0 38xmutn4sv8n 19g23iojrv03d434nytc \
15jqlns87uik 1 7ic4p9vnlpy6 1 1rgux84sfuqh 2 wqo7bz41f1rx 13 kpvipmc3iw5n m dk9tw9qyvrfz 17 d4d4aoc6eb7v m 4edbgr3gdy61 8 hompm3qsrelg j 39i8k9vvq51a 5 \
69yyd40y0dkv u -8lz94k666fae 2j 1g3stfpfx20g 69yyd40y0dkt @10,4 1vydcxqlzqmg 5ec7d33h4m1b 1 0 5wek8a45t51wg4b @90,1 15swtcq3kgsm 1 7iapsid4ye2t 1 \
1ratszz3dm4s 2 wtsi3kxqq23z 12 kqc5zatoeh44 m dovfb7lezc89 18 d4trkctr9w6c m 4e7qqswpuxx6 9 hs65nouj5pc4 j 38uuekfr46ex 5 69yxnoj2l610 w -8lz95c6dfgr6 2m \
1g3t7sy0alto 69yxnoj2l60y @10,4 1u33iclm3bh2 5ifaq7z68lxj 1 0 3r21pwp3xu2czg7 @50,1 16223el8acfg 1 7i9api9a601i 1 1r4regr6nmnl 2 wwy2gq84o74m 13 \
kqsx9g7hbkzi m dti2ygzewti7 18 d5aiui7k701q m 4e252q4oeti2 8 hvp7qgcjrpkt i 387s140kw2ud 5 69z1c39j2zxi v -8lz94j8k9gem 2k 1g3r4zsupe4a 69z1c39j2zxg \
@10,4 1s6igwvswg9q 5mhvathmw4gd 1 0 11a81gfbda3hcpx dgradj9ux6ozvvldrncw 16b6fyyc9h75 1 7i7vgc03rosv 1 1qynpk03eczc 2 x04x0up4do5f 13 kr9skk7mpxzc m \
dy5tj1dc82qt 18 d5re5m7pld1k m 4dwiglliim8w 8 hz7w05fjevg3 i 37l16g03v7bv 4 69z9bbuerbc9 u -8lz95eydcbrd 2h 1g3mmp9arj07 69z9bbuerbc7 @10,4 1q8hfajeu3ns \
5qjxc2ofw6gz 1 0 4izur3bxx5v9jb7 @20,1 16k9uqib9wwz 1 7i6g14obdb73 1 1qsiqigbq6ob 2 x3d27vxbugom 13 krqrw9my0bb1 m e2unhn0qslka 19 d68dhbn0vqd9 m \
4dquwshwhm4v 9 i2q6n2mqm9k2 i 36ylla0mvbb9 4 69zli52hl04i w -8lz94xeowg6v 2j 1g3fqqzlstca 69zli52hl04g @10,4 1o8uuroxuebq 5ulh30m5rmm6 1 0 eq0v5six5ukxd \
6qdn6rmxglchxxsovtog 16tcbricoqgs 1 7i50fz8i0g9h 1 1qmchbq5cuqs 2 x6mimvl1sasu 14 ks7v8wj80hsy m e7kli9vjk3ue 19 d6pgtyjavwv6 m 4dl6fflyqst8 8 \
i683stt5a6fu i 36ch0pgakt51 4 6a01tkjxg500 v -8lz95bou4tw7 2h 1g36isad6a4c 6a01tkjxg4zz @10,4 1m7gdixc5en5 5ymisij6ix92 1 0 htpat42hmjvgjh \
5dwijtb562oecr1cpgjk 172dutlagf12 1 7i3kp0blvqqq 1 1qg4y6lpfjin 2 x9xarg4ukjbr 13 ksp2m9651yns n ecbo3s2yqwmq 19 d76o7b67xdq0 n 4dfh0ubciyt1 9 \
i9pnnb5pkykd i 35qn80uw8dfs 4 6a0m6j20nngg w -8lz94wqi38vb 2l 1g2v0ixzwbzx 6a0m6j20nngf @10,4 1k42j6hlwjcv 62n2p9yes4dx 1 0 1c9xfppj634cp \
79rp1jrn6eexs0i0ydc 17beftsb1evw 1 7i24sbq9oxjf 1 1q9w5675gdau 1 xd9f5i7g5ehs k kt6e0dzydvvq j eh3vw45y8psc z d7nzlg019axy j 4d9qp8m60k05 7 id6uc2es7x3b \
f 3553ytmiuhi2 4 6a1ai2scadfb r -8lz945w8u8i8 24 1g2h9lfmcyqs 6a1ai2scadfa @10,4 1hygiv2ahoi0 66n51utucbnq 1 0 3q2x7lys2dm41 q6daydkbfuaksulp1c \
17ke2sf6rbod 1 7i0oq0q36wto 1 1q3m2ba0v3bw 1 xgmwela9dsw6 l ktntfk1ebins j elx9jdfsajfx 10 d85f0m1h6xq0 j 4d3zgsd53vod 7 igno0e97m81y e 34jv0yzu8yf2 3 \
6a22pe0bu5z3 r -8lz94y86vfjd 22 1g21bjq4e0t2 6a22pe0bu5z1 @10,4 1fqbtropahtj 6amq2nn0flwz 1 0 9okdjiy6o8bqzt @80,1 17tcrejmr1p8 1 7hz8i8e8f2zc 1 \
1pxapugxb14s 1 xk1r0e1focfx l ku5cveizzxjy j eqrtjy7zc8l4 10 d8myggj2vcm6 j 4cy7bumgqeje 8 ik44twlno4cr e 33yw6iar3rxr 3 6a2yphkpcp66 s -8lz94w5n8b6v 24 \
1g1j80n95bvo 6a2yphkpcp64 @10,4 1dfboj20sboc 6eltzxjbobfo 1 0 4lxqxco7lv3mqj g5pjnfxfi81729424dmo 182ahlqj29ky 1 7hxs52gx4vgk 1 1pqy3ugqfg5j 2 \
xnhzk50htb6n 14 kun0c17dp55a n evnkl4xtcq5c 1b d94lx37gkk7i n 4csean07rmc3 9 ink8xr7ry5gi h 33e77rbi0isp 4 6a3yflp1imdc x -8lz94zvyibx3 2m 1g0z0iocwv1p \
6a3yflp1imda @10,4 1b10cq12vqvh 6ikh1sg9ydqg 1 0 16j25fnq4bju2fn @20,1 18b798dpqtw7 1 7hwbmn7a300r 1 1pkk8g78jl85 2 xqzmm8oy8ous 14 kv4rtdln8o05 m \
f0kj8ugv9i0k 1b d9mdeflq432d m 4cmkdf6glyib 8 ir00h44k4aqb g 32trx97d2ahz 4 6a51sybi79ju u -8lz954ohw8pi 2i 1g0cqk9x8z9g 6a51sybi79jt @10,4 18iu22eda9np \
6ming77kb7ze 1 0 yg9p08i3w2l795 k74xkawsds1htte2nh1c 18sxw3sq6y32 1 7hte6i0dpkfj 1 1p7oq22hf1nf 2 xy36k7z09foy 15 kw4mttuludkv n fai5w5zecyay 1d \
dam8evuopsn3 n 4catw2txus34 9 ixuiej5yyi3d g 31ppk6kmscsm 3 6a7j6gj4yw2h x -8lz94pl4x26t 2k 1fyy56wiy8gt 6a7j6gj4yw2f @10,4 15w3bg9o85bs 6qgdezn2ylcm 1 0 \
7pger5i2rhvas7 @70,1 19akmtxqm9xl 1 7hqg6qriev22 1 1ouo7qm51uan 2 y5cjlqwu381z 16 kx4xwap5w9w3 n fkkul5zfdte7 1d dbmjhcp8royb n 4byzxxwgojfh 9 \
j4nnp8msqv1z f 30mnjr7ch1us 3 6aae8rttrwwc x -8lz953jdilf1 2k 1fxbrcvofxq7 6aae8rttrwwb @10,4 104st1ymzirr 6yagwcinwvqv 1 0 tflvopicbg01nz @20,1 \
1a9i9zrtyfz6 1 7hkiodib7s1o 1 1o48chnkuf1b 1 ykd8fd9d5pmp m kz6w30wym4vd j g55ymwbue73o 12 ddoho2x1hjxl j 4bb1wjo2ptkp 7 ji60k6eabeq6 b 2yjetsp8e6qu 3 \
6ah75uplsa3x q -8lz94yawlc7d 24 1ftgu6k3avqd 6ah75uplsa3w @10,4 tdwez70ryo7 762t5tvqod94 1 0 buko4w0goxvlvh @40,1"⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b13k5 .ordinaryEdge ((StaircaseData.B13K5.ordinaryEdge.cells.drop 0)) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B13K5.OrdinaryEdge.Block000
