module

public import DiskCovering.N24.Lower.B16.Profile
meta import DiskCovering.N24.Lower.B16.Profile

@[expose] public section

namespace DiskCovering.N24.B16.Profiles.Family00
open Profile CompactData
def data : Payload := ⟨229, "5 0 7 0 1 2 0 2 3 0 3 7 0 6 7 3 4 7 4 5 7 5 6 7 2u 4 znaqvp 4 102tpqs 4 v5vgyb 4 10d73bo 3 zvcw44 3 14l0mtw 3 116q8ic 2 169hor9 3 14jxjtf 3 14l274j 2 19u83h0 2 19ve5ck 3 154hms3 2 157j3x0 2 15yc42c 2 15fpztg 2 19vgxvo 2 15eh2f9 2 15gt9c5 2 zvdf2b 2 19bhvgk 2 19u841w 2 15gphfo 2 14lstc4 2 169hv2c 2 15himpx 2 169lzlx 2 19bm2kk 2 15wl5z8 2 193f3b7 2 167o03o 2 16ao8zo 2 15f50g4 2 157nbes 2 168zkw4 2 15hhais 2 16as70k 2 16ab91h 2 16bhax1 2 1ec1b44 2 19xdrpg 2 1jlqsg6 2 16acqdg 2 16bhguc 2 14tarus 2 15wl9qd 2 19nbhj8 2 167o3ut 2 16ao9l1 2 15x8vwk 2 1693tdw 2 16bg2o4 2 16acqro 2 1en9uo4 2 1jltll2 2 1f76551 2 16blojo 2 19bm6as 2 15f54dg 2 157j4h0 2 168zlno 2 15hhbac 2 15frias 2 16bljdx 2 15x95d0 2 193i06c 2 19dhhlf 2 1693sk4 2 16blowk 2 1arfcqs 2 1edaaes 2 1ec1c8k 2 1aey2pg 2 1en72no 2 1jlqtdi 2 1en9ph1 2 1f7633p 2 1j33dx1 2 1ag6wx0 2 1f78ylh 2 19vh283 2 155rzwi 2 15hisua 2 15zmkjn 2 155s2gy 2 15z4dj6 2 15hk9z6 2 15frlhf 2 15hit1f 0 19mt7xv 0 1aewktw 0 1agnsdw 0 19wsq5v 0 160y8hf 0 19wssxf 0 160yb8z 2 19llro2 1 19wrexv 1 19xdvtv 1 161je5f 2 160dbgh 2 1f791sj"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family00

namespace DiskCovering.N24.B16.Profiles.Family01
open Profile CompactData
def data : Payload := ⟨69, "5 1 7 0 1 2 0 2 3 0 3 7 0 6 7 3 4 7 4 5 7 5 6 7 m 5 znaqw5 5 102tpr8 5 zwb1r8 5 1175s4k 4 zx6wlw 2 15fnams 4 14l6hsk 3 15gtl78 2 1aq6bv9 2 19u9imc 2 19mrqf8 2 1afdcas 2 19w7n9g 2 1en724k 2 1aq25c5 2 1j1ufsm 2 1f5x85h 2 16bk805 2 16bivt0 1 1enuuzp 2 1ex6o2t 1 1agrwx0"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family01

namespace DiskCovering.N24.B16.Profiles.Family02
open Profile CompactData
def data : Payload := ⟨201, "8 0 7 0 1 2 0 2 7 0 5 6 0 5 7 2 3 7 3 4 7 4 5 7 2g 4 18ixu37 4 vwzz4j 3 14aykyc 3 11r5bit 3 14aiv84 2 15dqjyt 3 15fj638 3 1924e50 3 154zq8k 3 14b2s2c 2 15ds7f9 3 154ynx0 3 14b6q38 3 154hml0 3 1924kgk 3 11h8904 3 15g6xsk 2 15f3iqc 3 15g861g 2 15f15ec 1 15qxax1 1 11j6k5g 2 14kiq2s 2 14l2e10 2 15ds805 2 1923fr8 2 15g4ex0 2 191memd 2 168vgxw 2 15f511g 2 1dtau84 2 1693t6s 2 16as4g5 2 15gyp38 2 15ezr0k 2 14l6l50 2 15f5dac 2 167qzk5 2 16ao8zo 2 15f50g4 2 16auttw 2 14mcpz8 2 15f5d38 2 16asgat 2 169qcg5 2 11secuc 2 16ao9l1 2 16bjybp 2 14n1wuc 2 191mkx0 2 16apr2s 2 11s1phw 2 167pbvp 3 16ixowk 2 16blftg 2 1694578 2 168yixg 3 16krsck 2 169q9n8 2 16blro5 2 192viub 2 1aqngv8 3 16ixv6s 2 1arf7dw 2 15f5d0k 2 15rmuqs 2 169qm90 2 1arcqp1 2 16bls10 2 15g9u9u 2 15fnn2a 2 15frog2 2 169metf 2 169qd1f 2 14mfjox 0 15z32pf 0 1agnsdv 0 1agrqlv 0 160yhdf 2 15gebtd 2 1en72oz 2 1en9pib 2 169m5hu 2 15h0spd 2 16awriq 1 160zsya 2 16azb6a 2 160zzfl"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family02

namespace DiskCovering.N24.B16.Profiles.Family03
open Profile CompactData
def data : Payload := ⟨95, "8 1 7 0 1 2 0 2 7 0 5 6 0 5 7 2 3 7 3 4 7 4 5 7 z 4 18ixu37 4 x0ycno 4 14c64k3 3 154hk7p 2 19w0jv8 3 1551k0k 3 11rvq1g 4 15h0979 2 1dslqbp 2 167r05h 2 15f575w 2 15p0hvo 2 1en9mdh 2 16apqpw 2 15gwebo 2 168zxqc 2 169qcuc 2 16av3b8 2 15f19c4 2 15f2kqs 2 15f5dv8 2 1j30hom 2 168zv5w 1 1ag44fo 1 1ag5fuc 2 1f762yt 1 1a6r33o 2 19w7ts4 2 169qmas 2 1ahd5dx 1 1agrwqc 2 19w7u5g 2 1j33dye 2 1jmzofa 2 16bkmz8"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family03

namespace DiskCovering.N24.B16.Profiles.Family04
open Profile CompactData
def data : Payload := ⟨309, "9 0 7 0 1 2 0 2 7 0 6 7 2 3 7 3 4 5 3 5 7 5 6 7 3y 4 1435ndz 3 102v447 4 zlqdnr 4 11gho6g 4 ztapif 3 15g2h7c 3 105yv86 3 14u9p5j 4 v49lee 3 14v07mf 4 x1is9j 3 153r0rb 2 15f0sk7 2 190xapz 2 15362dk 2 1ealdag 2 14twzgn 2 14cbhc7 2 19lzjwn 2 15y9eo8 2 155rtl4 2 19mpz7r 2 11si4js 2 15q4vpk 2 19ad4ee 2 192spdz 2 15wicug 2 1ang6tk 2 1elpi88 2 192v91j 2 168vde0 2 14weljb 2 169q3d4 2 169lvns 2 14v62yv 2 15ydojs 2 1a6moi0 2 1apbfd4 2 19mufev 2 1a5ko08 2 168zkp4 2 19ad85k 2 1ang7ew 2 192v9mv 2 167uydk 2 1693q14 2 16a42h4 2 15qyah4 2 192viiv 1 15ygktz 2 1f71uo8 2 1arf3pk 2 15rmquv 2 16bj4hj 1 15wl6d3 2 1o2nng8 2 16axh7s 2 14v787q 1 15eimp3 2 15frb6f 2 157nknq 2 169q993 2 192vj1z 2 1ebev5j 2 1f41vzs 2 1o2p1yw 2 15yhttj 2 1aoxhko 3 14x2ko6 2 1a7g0tz 2 169q6uv 2 1aqochk 2 19muluu 2 1aoxk4n 3 15f6eqe 2 1arf3tz 2 1arfg2v 2 1j33don 3 14l0mms 3 14l2aac 3 153r15g 3 1549aj8 2 10o2ys4 2 14wak5w 2 15ydlsl 3 15g41hw 2 15g9klx 2 15f0yvp 2 15gw7th 2 192spz8 2 19mnp1h 2 14l6c1w 2 14x16dg 2 14l6hz8 2 19ucb5x 2 11rvq11 2 15frb7o 2 169q3d1 2 16auttx 2 157nkp1 2 169q9ad 2 16axh8l 2 192vj38 2 154kg9g 2 15fstas 3 14x2qmc 2 169574k 2 11snt5g 3 15h1r2c 2 16az1hw 2 15ft5cl 2 16bloid 2 19muplw 2 1aey2hw 3 1556x3n 2 1arf411 3 155tn9w 2 16bls10 3 15yudub 2 1551h1v 3 15664cz 2 15gw87n 2 15yzzpv 2 15ydsoz 2 19wnaf7 2 1aepk78 2 19vl3er 2 1aqkb5w 2 160vc77 2 160svb7 2 168zl37 2 15zqxs3 2 161jjwj 2 19dhlkz 1 15yglmb 1 160y5bn 2 1ar8g3o 0 160yhdg 2 1f721r7 2 155tniq 2 1arfk82 1 160yhyo"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family04

namespace DiskCovering.N24.B16.Profiles.Family05
open Profile CompactData
def data : Payload := ⟨141, "9 1 7 0 1 2 0 2 7 0 6 7 2 3 7 3 4 5 3 5 7 5 6 7 1m 5 1435qqv 4 10wtwa0 5 zjwcyv 3 15y7wyw 2 155rtm0 3 154zst1 2 19103uv 4 15wgyhk 4 14w51uf 2 1j10xvs 2 19mrmvb 2 1a5ghag 2 19uukco 2 15f50nc 2 168zl3c 2 1ed8vwo 2 1j1rmh4 2 1a5kozs 2 1j30ebs 2 1apfo20 2 1em0qrs 2 1j1ufeg 2 1j31z08 2 1en8gw6 2 1f5attk 2 1f71y0o 2 1en9lrs 2 1apjv5k 2 1jmzkvs 2 1j1t188 2 1j2z69k 2 1j30ho8 2 1j31zdy 2 1f5x4zc 2 1f5au6w 2 1f5au7a 2 1em0rco 2 1j337mg 2 1apjvqe 2 1f75zza 2 1en9vfq 2 1f60412 2 1f5xap4 2 1f77nmu 2 1arfa6u 2 1aph8cl 2 1ebdgn9 2 1j30hom 2 1f5x4zq 2 1f5au12 2 1ec15z9 2 1apjvd1 2 1a5kxvp 1 1agrtdh 2 1elegkl 2 1f6019h 2 1f74uw5 2 1ex9aw5"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family05

namespace DiskCovering.N24.B16.Profiles.Family06
open Profile CompactData
def data : Payload := ⟨531, "a 0 7 0 1 2 0 2 7 0 6 7 2 3 7 3 4 7 4 5 7 5 6 7 71 4 znatuv 4 m7e6qe 3 maa1li 3 skwbyw 3 hrevti 3 ncxz87 3 m9995i 3 n1b4bb 3 mb0djq 4 8y547p 4 ezeaaf 4 8x1lsl 4 9frudy 4 8y7qtx 3 iycsrb 4 hrj2xh 3 mb0mfq 4 8y5d3p 4 jf81hz 3 mb4knq 3 nv9vvb 3 mw5lli 3 fb9ac7 4 derxcl 3 jg13fb 3 fbbx5j 3 mj4viu 3 mj902e 3 n1z8nq 2 i56m4l 3 o5rwrb 2 new39i 3 o6y1sn 2 w20srb 3 smbxcn 3 ndv82e 2 s64tcn 2 xe1od4 1 s49thi 1 so6747 1 spevt3 2 r8v6vb 2 rrlfgn 2 qpqwli 2 rr5z7r 2 sl0jns 2 vhuvlz 2 sxcbyg 2 qyha4m 2 r23wxy 2 svkuq0 2 wvpojs 2 sz7hjc 2 mbsadi 2 sls3uw 2 sw75hk 2 s5xpxj 4 oqvbmg 2 s4aq2v 2 szz820 2 mi058m 2 mb245i 2 sm6o3r 2 s4nz47 2 qrmb9i 2 x0y8w8 2 r242o6 2 sw66bs 2 s5wqrr 2 xf18qw 2 slscqv 2 r2841y 2 w20mmf 2 swbclj 2 szwhon 2 xeph1k 2 r9q26e 2 w8wa6f 2 sm9gnb 2 sxf72f 2 sw8yvb 2 rbl4sm 2 xcue13 2 rc7lvq 2 szwnlz 2 s667pi 2 sy9klj 2 xfx3ev 2 wlxfgm 2 wm05fq 2 xepzev 2 xfupvr 2 xd7bt4 2 xbg494 2 sw69hk 2 s5ybuv 2 sw9213 2 t04zuv 2 wm08l2 2 11ujkon 2 11vpppz 2 x1m4iv 2 vi1vmd 2 xbkbc7 2 xfqm3r 2 xc86zr 2 rblhed 2 rc7yhh 2 11vsity 2 x1m4vr 2 11vk4l3 2 11vs0tz 2 t04zza 2 wm08px 2 11ujkti 2 11vppuu 4 xgmgat 4 vrghz9 4 10q08p1 2 16945qf 2 11tswsm 2 15rmosm 4 126a1om 2 16bm1hi 3 dcubv7 3 dvkkgj 3 hugcyb 4 j58jv8 3 nv9w9g 3 n2mp3o 4 derxqr 4 a9qmj7 4 jsy1sk 3 in7r84 3 hth1uc 3 imtcwk 3 igewlw 3 k0k7tg 3 j0ba8k 2 ndrj43 2 mlsarn 2 smdl6s 2 szag04 2 io2agz 2 j0e2rn 2 k1t5dw 2 mb24qr 2 raqlxg 2 sm6op1 2 qyhjlw 2 x0y9hh 2 sw66px 2 s5wuis 2 xf19c5 2 sbsryc 2 r284n8 2 svp5l1 2 w20n7o 2 szwi2t 2 so9wuc 2 t03fr9 2 mw7fyb 2 sz985g 2 sbt0uc 2 svqt1g 2 oh74hw 2 smdock 2 szyhz8 2 smezr8 2 swd6kk 2 xfyxl0 2 sw6a2t 2 qrmbnn 2 sweft1 2 smf2x0 2 sx15dw 2 ngda43 2 ok5y7n 2 x1m4wk 2 xbkbpw 2 xfqmhg 2 xc87dg 2 xfyfdg 2 ngdjk2 2 t055qb 4 qrnsw1 2 rc7z8j 4 122p8ub 4 1267nyb 2 16ad3pg 2 16bm1vo 3 nvsfbn 2 wb76oj 3 nwykcz 2 rbl8yb 2 nwiuf6 3 o9fp8z 2 wlztzn 2 jhy0si 3 o9ic2b 2 x2v2qb 1 spccqq 3 k1t5zn 1 o9o0w2 2 x440hu 2 sq1mrm 2 n1zcle 2 sc9w8y 2 rvc9s2 2 snfmo2 2 vrf0jm 2 rc3rsy 2 sw930i 2 wlt8xu 2 sxf4w2 2 rc7ptu 2 xfrog3 2 rw6n42 2 spzszm 2 szzede 2 sce3cy 2 spb1c2 2 sx15s2 2 spxf9e 2 szajk2 2 sq5eo2 2 s66qo3 2 11vsj9f 2 sxf81u 2 rc7zia 2 n3w5m8 2 spywzm 2 szyide 2 ngdapc 2 scfia9 2 sq5f0h 2 t050eq 2 rw75fk 2 oac2m8 4 w22k8w 4 wu5x4w 2 11ujllu 2 11vpqn6 4 sqtgqo 2 xfyrz6 2 x441a9 2 x5wnep 2 x5z6v5 2 xepu2p 2 11ujlv5 2 11vpqwh 2 xfys8h 2 x5zgao"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family06

namespace DiskCovering.N24.B16.Profiles.Family07
open Profile CompactData
def data : Payload := ⟨547, "a 1 7 0 1 2 0 2 7 0 6 7 2 3 7 3 4 7 4 5 7 5 6 7 79 5 znau1z 5 vwzzc7 5 hrx57q 3 svibag 5 dcwlut 2 10yp8dk 2 10h3n3c 4 e6r91y 2 wjchwo 4 htfwk5 2 10hrrmf 1 wk0j9z 4 dwtevo 1 wk363b 4 incxhx 1 wv8wif 4 e8mo45 2 xdxndk 4 qyyhsm 2 10z4y2w 3 v7ftza 4 qz2fti 2 10fz5on 2 155s9l4 2 10y04g8 4 qzksk6 2 vrampz 2 vrasnb 2 157kvpi 2 10yl6yw 2 11sie88 2 11sjyq0 2 11sjz48 2 157i2ko 4 rtfd07 2 11bm6bs 2 wl59xj 2 15rh9c6 2 11toj9k 4 n1yzyu 2 10yp8co 2 raaw7a 2 vrbxxj 2 10hubgn 2 157niiu 2 11sl47c 2 11smidk 2 x26xza 2 10hq45j 2 11tpuo8 2 11vl6dk 4 ndtqxj 2 15qdkso 2 wkpe2v 2 s5fjpj 2 11bsxag 2 15rmiyu 2 wu2idk 2 11ttvuw 2 xe1p52 2 16bhi14 4 r8y2l2 2 rtl1mt 2 11bmc20 2 11tq3k8 2 10ht66f 2 157no93 2 118ozgo 2 16945fs 2 16bgfig 4 r9r4ie 2 rubgxx 2 wlztdz 2 11bt30n 2 11ujbm0 2 rw2lc7 2 s626px 2 xfudu0 4 t7frme 2 11v5mko 2 10zyf0n 2 11bqjd3 2 10zzqfb 2 110ksxz 2 11btchz 2 11ui6iw 2 11vo58o 3 vq1y13 2 10hrvd3 2 15q8b60 2 11bmc94 2 169l408 2 169l0ug 2 15f6sg8 2 15f5dvs 2 10hrrt3 2 vqs9zb 2 1693te0 2 11snwy0 2 11so0hy 2 11uj62u 2 wlwxon 2 11vs3nc 2 11vpq4o 2 16aeemg 2 16ad01k 2 16blv2g 2 16bly7s 2 16bly86 2 14wf59j 2 157noti 2 16945zs 2 1587crr 2 15s3qew 2 15rhchk 2 15rh9av 2 11vljeg 2 16bgg2g 2 10hukx3 2 1589zl3 2 157ox2f 2 16j3l2w 2 1695e9k 2 15s8zu0 2 15rnxbc 2 11vs407 2 11vs486 2 16kccq0 2 16ae5wo 2 16bit7s 4 vpl2dh 4 rjr5fo 2 10rrcyv 2 11bqjbr 4 112did2 2 11t6fl4 2 11tri3s 2 11tsw9j 4 123skzb 4 w2ol6t 2 11vs3mf 2 11vs9jr 2 11tadlj 4 124k8c7 4 126a1br 4 talj5g 2 11lsxuf 3 15ftcfa 2 157nol2 2 15rmv5j 2 15hn9yt 2 16ad3qv 2 16ad3xy 2 1a801mf 2 1a7dnp3 2 16bj8s7 2 16bj8za 2 1b03eig 2 1aq3wag 2 1arfk87 2 15s9647 2 15ro3lj 2 16bls8n 2 16blvsm 2 1b0614o 2 1aq7ubc 2 16lh6bc 3 16m3n6v 2 1arfn07 2 16bng2v 2 16c8ilj 2 16llmw7 2 w9ekk5 4 dwukcz 1 wk39n9 1 wl9bit 4 f1ciac 1 x3zk45 2 wa58r8 1 wlaw0k 1 x3zq1h 1 x4otqt 4 rixo5w 2 vqsjno 2 w8wb5w 2 wa594z 2 11ilsat 2 11iol1h 2 1694611 2 111qyyr 2 11ucl8l 2 11vld39 2 11vlj0l 2 16bgg3p 2 rubedg 2 w20tj8 2 wm00ar 2 s5ze6c 4 t6tead 2 sy458k 2 11vpb45 2 16blpj9 2 wa5bwk 2 wa58jo 2 ru7ipw 2 smxcp0 2 w212f8 2 11tanb9 2 11ujl38 2 s611ms 2 11vmxdx 2 11vpq4k 2 sy4878 2 wm1e9w 2 wlzzpg 2 xfylj8 2 xggy2s 2 xfugzo 2 wlxg0z 2 xeptgk 4 10q08xf 2 10hul3o 2 111trv6 2 111o5lg 4 10sdxkj 2 11t6g6d 2 11trip1 4 123slkk 4 wco3sz 2 11uj904 4 124kc38 4 xqdqo4 2 111v5ub 2 111tufn 4 x45i4y 2 112g8cz 2 11vsj84 2 xe0swk 2 wvx1eb 2 xelvf8 4 rwurea 2 xepwlw 2 11weqtw 2 11vtob8 2 125rv4k 2 16bm59g 2 16bngo4 2 16c8j6s 2 16llnhg 2 11jtf2b 2 11juqgz 2 11ujipv 2 11vo60z 2 11vpr43 2 11vsdqb 2 11vsjgj 2 160dlz7 2 15hoosj 2 15rmvlv 2 161mgrn 2 11v62xf"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family07

namespace DiskCovering.N24.B16.Profiles.Family08
open Profile CompactData
def data : Payload := ⟨69, "a 2 7 0 1 2 0 2 7 0 6 7 2 3 7 3 4 7 4 5 7 5 6 7 m 5 znau1z 5 11gruzs 5 mu7qnb 5 inba1y 5 oqvhqw 3 w9fyjb 4 ngu2dx 4 169l408 2 157nloo 2 16942vc 4 wtyh08 2 1arcl1k 2 11vpq4o 4 15frxpz 4 15hkk7r 2 160zzbc 2 1arcu3s 2 1agti0o 5 16m9f5x 4 wba2rl 2 161l2f9 4 16l0bb8"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family08

namespace DiskCovering.N24.B16.Profiles.Family09
open Profile CompactData
def data : Payload := ⟨573, "b 0 7 0 1 7 0 6 7 1 2 7 2 3 7 3 4 7 4 5 7 5 6 7 7m 4 hw0tjr 4 n1cz2x 2 i4g4ug 2 59sux4 2 i41too 2 5bsbk8 4 j9v6hl 2 dwcr60 2 i5887c 2 dxheh4 2 dym4y0 2 59zp8o 2 1o0o7c 2 e0ip3c 2 172yko 2 1p6q2w 2 e032iw 2 160y2w 2 175le0 2 dxhh1k 2 5ls8zs 2 i5yweg 2 1o0u4o 2 1p6z60 2 dy97k8 2 5lywzs 2 1orclk 2 5exzm0 2 6hhpc8 2 6gfloo 2 6s7t6w 2 egbwqw 2 dzeaa0 2 5ltn60 2 e04vwo 2 fax2tk 2 euhjew 2 fnwhag 2 eu3894 2 59zpfs 2 63u6q0 2 5mwk94 2 6fme88 2 e032q0 2 fc003s 2 59x8y0 1 99nxpz 2 jphr48 2 e0iyrs 2 k3kqyw 2 e0pt3c 2 fkqtfs 2 e04h3c 2 fay2ko 2 e0pjm0 2 fktd3c 2 6poiuw 2 k4gfpk 2 e0j1bs 2 6pm54o 2 fog5mg 2 2aloq0 2 e04z20 2 fax5yw 2 euhsvs 2 fnu3y0 2 fayhdk 2 e0rczc 2 fkwo6w 2 2ajb6w 2 fogbco 2 2alunc 2 6sufzc 2 k4if08 2 dxhhlk 2 5ls9js 2 dy9bh4 2 egzk2g 2 6pqafs 2 euhheg 2 e04h94 2 fay2qg 2 euk47s 2 e0j1p4 2 fkprh4 2 e0rh3s 2 2bnsy0 2 6suamg 2 dy9k5k 2 5lz9l4 2 6ps0ug 2 2bpglk 2 5f3oso 2 6pxaa0 2 6syhq0 2 eum0js 2 6sw3zs 2 6t1jy0 2 egbxuw 2 dzebe0 2 5lto3c 2 e0506g 2 fax73c 2 euhqug 2 fnu1wo 2 fayc6g 2 e0pt7s 2 6qcri0 2 eu39d4 2 fcthyg 2 fon414 2 fnu4vc 2 faylgo 2 e0rh2g 2 fkwsa0 2 fogiso 2 fooi08 2 eum0x4 2 fon9d4 2 eu3r54 1 ay7ytz 2 1gdc6 2 d8kue 2 4h7eyu 2 ehdv9j 2 6pm554 2 6qf72g 2 e04z2f 2 fax5zc 2 fnu3yg 2 fayhe0 2 e0rczr 2 fkwo7c 2 e04haf 2 fay2rs 2 e0pjt3 2 fog39k 2 e0j1xj 1 9aaet2 2 fkxxfs 2 e0qy6f 2 fkxnyg 2 foglmg 2 fky3co 2 faykjc 2 e0rg53 2 fkwrco 2 fogl14 2 fky2rc 2 1i4hx 2 k8d39 2 4i0wud 2 fooimv 2 foglzr 2 fky6vr 2 e2ek5 2 foohmv 2 199xr9 2 fnu52f 2 faylnr 2 e0rh9h 2 fkwsh3 2 fogizr 2 fooilj 2 wsnit 2 foglyf 2 fky6uf 2 2d2gie 2 5oh5ol 2 5p3mrp 2 2d2m86 2 6j1yx2 2 fmtl3r 2 okc1sn 2 4hzibn 2 501s3n 2 4j45mr 2 1e1cp0 2 x54sk 2 1f7hqc 2 5ey3k4 2 6pqah1 2 5clqbo 2 4j48sj 2 5twfpg 2 5bzog4 2 e0n91g 2 b5lj7p 2 b66lqd 2 5f3p1g 2 6sujyd 2 b6znnp 2 5cm550 2 fkwrd1 2 fegznp 2 b6zqmd 2 fepf2d 2 e7086s 2 fkxo51 2 feox9x 2 feh0tx 2 fky73p 2 42t76 2 2d4zmc 2 199xzn 2 6j1yl0 2 6t1jys 2 4juxiq 2 1etmbn 2 6ps1ms 2 5owmyr 2 5f3sxv 2 6sunus 2 5p3803 2 e0rh37 2 2d53ck 2 6pxn3o 2 6suzp0 2 fepf04 2 6t1ter 2 ek46xv 2 b6zupg 2 1gru9u 2 5f41z6 2 1t8z5u 2 6t1o1v 2 6j2ewz 2 e87rsy 2 fdugle 2 alrptv 2 6qcrk3 2 fenipu 2 eqbjb6 2 a4q54z 2 fdujr6 2 e0rhc2 2 fkwsjm 2 fegxoi 2 fnu1z6 2 feox36 2 fmt37m 2 fon3wi 2 a4sxoj 2 feh08y 2 fky3cy 2 6svyir 2 fepf2a 2 fms6ma 2 fnybnm 2 fooxaa 2 n9xeo 2 1fzrdt 2 5203mo 2 feox9u 2 fon436 2 feh0tu 2 fnu54i 2 fky73m 2 fogj1u 2 fooigi 2 o1zyo 2 5f41n4 2 1t8ytt 2 fop0eq 2 5ehlbk 2 5wjy9c 2 5wlcts 2 b6zupv 2 1t8z6o 2 68gcgw 2 fooxma 2 b84unn 2 oacght 2 okc1v5"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family09

namespace DiskCovering.N24.B16.Profiles.Family10
open Profile CompactData
def data : Payload := ⟨765, "b 1 7 0 1 7 0 6 7 1 2 7 2 3 7 3 4 7 4 5 7 5 6 7 aa 4 hw0tjr 4 n1cz2x 4 n47c7t 3 dxjuzc 4 fkmis9 2 dy82vc 2 dzctqw 3 5b4fpk 2 e03c7s 3 5bv0y0 2 ei73q0 2 5lw4g8 3 175rbc 2 a3i8pk 2 5nn8ug 3 1p9j7s 3 5b6360 2 a2drbc 2 e0n5vs 2 6fqumg 2 ae8ia0 2 6gh9xk 2 b82zk8 2 fcsi2w 2 dzebns 2 a1n3bc 2 5ls6eg 2 e03c7c 2 5lw4mg 2 a2c3uw 2 5nnc6g 2 a3i8w8 2 6fqp2g 2 dzebfs 2 a1n6a0 2 ifyidk 2 egyf0o 2 favma0 2 9tiwzs 2 eta7bc 2 avj24o 2 fntyfc 2 5mle9k 2 a2ezxk 2 ea2xe0 2 eu1xu0 2 awaphk 2 5yx6k8 2 b669hl 2 fon3oo 2 a2dugo 2 a2w3ug 2 ae61qw 2 aw8ewo 2 a2f5o8 2 eu3o8o 2 avq260 2 awcj20 2 aepjeg 2 5yxftk 2 b838mw 3 6pqcm0 2 fm1f9l 2 ae9wu0 2 ax05fc 2 aeuzco 2 b8tny0 3 2alv0o 2 b6agl5 2 foox20 2 a2dv08 2 5np06w 2 aw8cbc 2 9u9ffc 2 a302mw 2 ae5pw8 2 6ghdtk 2 ei7gbc 2 5mkcaw 2 a2duu0 2 a2w47s 2 ae61xk 2 aw8fa0 2 fayli0 2 e0rgwo 2 fbjo0o 2 9ut9i0 2 aeqvdk 2 fnvgbc 2 fny9fc 2 b67xi0 2 a31h08 2 ae9wzs 2 acelaw 2 ax05l4 2 5yyog8 2 b8trug 2 2akk7c 2 b8pk5k 2 6ggb48 2 awcmdk 2 5n84lk 2 eurk20 2 aea6a0 2 ax0evc 2 5z1k5k 2 fooxm0 2 b6yloo 2 b8pq2w 2 b8v5u0 2 euq97s 2 fng36w 2 k4ijhk 2 aw6obc 2 a2ezyf 2 aeqs93 2 6qco7a 2 k4gm1k 2 fon3wm 2 a2duh3 2 a2w3uv 2 5np2th 2 aw8ex2 2 a2f5vr 2 ea4hvr 2 fbjki0 2 fcsia0 2 aequtj 2 a4suit 2 b838ug 2 b67ts8 2 5n7v5z 2 a4abgn 2 ax05fq 2 aeuzd3 2 b6aglk 2 f4pqiw 2 k4ifew 2 k3nkaw 2 fnu1yg 2 a2f04n 2 ea2xl3 2 eu1y13 2 awasug 2 aeqsfb 2 fntsi0 2 fnxtvs 2 jqqsg8 2 fax6rs 2 e9dwuf 2 a3h6yv 2 faszgo 2 k3nn9k 2 dy9kzr 2 jqs3uw 2 e0oo7b 2 e0rb0n 2 e0rgxj 2 fkwsiw 2 fkwsjq 2 f4hcaw 2 fogj2e 2 ea4byf 2 euoex3 2 b5o03s 2 fmqd8o 2 foiw7c 2 f4pbpk 2 fnfkaw 2 k4i0lk 2 a2f913 2 ea4l13 2 eu3ref 2 fbjnnc 2 aeppx3 2 aesitz 2 a4sxo5 2 6qehxz 2 b680ae 2 fctwu0 2 eaqyyf 2 euq5br 2 flj5vc 2 fms3nc 2 b8objs 2 fokmm0 2 aewdx3 2 foohvc 2 6r68gn 2 fng29k 2 fom7aw 2 fop0fa 2 5byafa 2 wn1ol 2 aw8fh3 2 a2f9l2 2 ea4lli 2 a4aoty 2 fbjo7r 2 fcsmd3 2 aepnbr 2 aeqvkn 2 a4sv2d 2 fnvgif 2 b67xp3 2 5n7z2e 2 avrb6f 2 ax09c5 2 aes6zb 2 a4vhvp 2 b692s7 2 b6yg5h 2 6iwh1h 2 fxw6zc 2 b833h3 2 fooimv 2 5ozfie 2 fnycl3 2 b680nb 2 fbl2l3 2 fcu0qf 2 9uxkcm 2 euq986 2 fms7jr 2 fohxef 2 fokqif 2 199s8l 2 b8v39j 2 foorp3 2 6r691h 2 eurn7r 2 5oh5x2 2 5wlc1i 2 ax0i13 2 a4x552 2 fop0ef 2 b6youf 2 6iy7g5 2 fykeh3 2 b84tvr 2 b70093 2 fom8fb 2 foov8n 3 517x4z 3 5d1cw3 2 ejzzic 2 5dpev8 3 1fa4jo 2 am8r5w 2 65rd6s 2 5d5hfo 2 a490uc 2 ay3i4l 2 9secuc 2 5bya2s 2 a3ilj8 2 am8u4k 2 5clzlw 2 e05090 2 f1k2v9 2 amd1tv 2 5oxrwk 2 fdvv5x 2 fdyoar 2 b67xc5 2 a4af7o 2 alrpms 2 ax05mt 2 a4vekk 2 fenlol 2 6qgyo5 2 aypz0l 2 b833b9 2 66gpz8 2 ay58cl 2 5d8jgk 2 ek5kzo 2 a4al50 2 alrvk4 2 ax08lh 2 5p1z0k 2 b69bph 2 aesfwk 2 ayq1l1 2 6r0sqt 2 5ygepw 2 fp9qpx 2 ayu64l 2 6saw05 3 lhbaa 2 a4sv3o 2 b67xpx 2 5d8dpv 2 a4afec 2 66kigk 2 66kor8 2 a4vhx0 2 fens6r 2 b5o0ad 2 b6yg5w 2 5yxab8 2 aypz78 2 b833hx 2 5ozfwz 2 fdvyb9 2 fdyrg3 2 6qeij8 2 alrzas 2 f2uflf 2 ekqo36 2 fel5df 2 fnvgj9 2 a4wwac 2 fep08l 2 fep6k3 2 b5qwdx 2 b6zr05 2 fon71x 2 fonddf 2 b8pkdx 2 5ehkkj 2 16s8k3 2 a4x55w 2 ayvx44 2 fepfmr 2 b5pqwl 2 b69eut 2 b6yous 2 5yz0pw 2 b6uhdh 2 b84tw4 2 6r6btw 2 fooxgl 2 b8vfj7 2 2d2jbo 2 fpb59x 2 6j22ck 2 b8v61w 2 a4as03 3 5vuo1f 2 fcu43o 2 66jjnn 2 ay59ac 2 a4c3er 2 5ehf0j 2 amegck 2 a4x5xf 2 fepg6c 2 fepg76 2 6qfu4k 2 ayrn7o 2 b83cxw 2 ffbnt0 2 ayua10 2 6sazwk 2 b6ypfo 2 ayrq6c 2 b84uh0 2 6r6ib8 2 b8r8ec 2 6j22wj 2 b8v6f8 2 ayxbuc 2 azied0 2 ayvx9w 2 fep9xe 2 fepfuq 2 juiyde 2 fng3g2 2 fom8he"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family10

namespace DiskCovering.N24.B16.Profiles.Family11
open Profile CompactData
def data : Payload := ⟨93, "b 2 7 0 1 7 0 6 7 1 2 7 2 3 7 3 4 7 4 5 7 5 6 7 y 5 hw0tjr 5 jfi93t 5 n47c7t 5 ehhk0p 3 ei7d7c 5 ev6kk9 5 fvvb15 4 ek585k 4 fw3gqx 3 a3iico 4 fvzdd5 2 o0cuq1 4 65vgwp 2 k37xjd 2 ok98q1 3 fnwlnc 4 el7fro 3 ame3k5 4 etbl3r 2 oj33bs 2 nqd9xi 2 oidtoo 2 okbvqw 2 nqdcp4 2 oidwnc 3 ay3u53 2 nqel54 3 acerme 2 o0z5vs 2 k36sg8 2 o0coso 2 okc1ag 2 okc1ug 2 okc1vp"⟩
def source : Family := (parse data readFamily).getD ⟨0,0,[],#[]⟩
theorem valid : (parse data readFamily).isSome=true := by native_decide
attribute [irreducible] data source
end DiskCovering.N24.B16.Profiles.Family11
