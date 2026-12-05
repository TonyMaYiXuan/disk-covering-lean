module

public import DiskCovering.N24.Lower.B14.M23Grid
meta import DiskCovering.N24.Lower.B14.M23Grid

@[expose] public section

namespace DiskCovering.N24.B14.M23
open CompactData M23Edge
def endCode : Payload := ⟨4101, String.intercalate " " [
    "sh lflr lflt -1 1 lfln lflo 2d7 2d8 lfl9 lfla 4qf 4qg lfkl lfkm 73n 73o lfjo lfjp 9gv 9gw lfii lfij bu3 bu4 lfh2 lfh3 e7a e7b lffd lffe gki gkj lfde lfdf ixp ixq lfb6 lfb7 law lax lf8p lf8q no2 no3 lf5y lf5z q19 q1a lf2y lf2z sef seg lezo lezp urk url lew5 lew6 x4q x4r lesd lese zhv zhw leob leoc 11uz 11v0 lek0 lek1 1483 1484 leff lefg 16l7 16l8 leal leam 18ya 18yb le5i le5j 1bbc 1bbd le05 le06 1doe 1dof lduj lduk 1g1f 1g1g ldon ldoo 1ieg 1ieh ldii ldij 1krg 1krh ldc4 ldc5 1n4f 1n4g ld5g ld5h 1phe 1phf lcyj lcyk 1ruc 1rud lcrc lcrd 1u79 1u7a lcjw lcjx 1wk5 1wk6 lcc7 lcc8 1yx0 1yx1 lc48 lc49 219v 219w lbw0 lbw1 23mp 23mq lbnj lbnk 25zh 25zi lbes lbet 28c9 28ca lb5s lb5t 2ap0 2ap1 lawi lawj 2d1q 2d1r lan0 lan1 2fee 2fef lad7 lad8 2hr2 2hr3 la36 la37 2k3p 2k3q l9sv l9sw 2mga 2mgb l9ib l9ic 2osu 2osv l97h l97i 2r5e 2r5f l8we l8wf 2thw 2thx l8l2 l8l3 2vuc 2vud l89h l89i 2y6s 2y6t l7xm l7xn 30j6 30j7 l7li l7lj 32vj 32vk l794 l795 357u 357v l6wh l6wi 37k4 37k5 l6jl l6jm 39wd 39we l66g l66h 3c8k 3c8l l5t1 l5t2 3ekq 3ekr l5fd l5fe 3gwu 3gwv l51g l51h 3j8x 3j8y l4n9 l4na 3lky 3lkz l48t l48u 3nwx 3nwy l3u4 l3u5 3q8v 3q8w l3f6 l3f7 3sks 3skt l2zy l2zz 3uwm 3uwn l2kh l2ki 3x8f 3x8g l24r l24s 3zk7 3zk8 l1or l1os 41vw 41vx l18j l18k 447k 447l l0s1 l0s2 46j6 46j7 l0ba l0bb 48uq 48ur kzu9 kzua 4b68 4b69 kzd0 kzd1 4dho 4dhp kyvh kyvi 4ft3 4ft4 kydp kydq 4i4f 4i4g kxvo kxvp 4kfq 4kfr kxdd kxde 4mqy 4mqz kwuu kwuv 4p25 4p26 kwc1 kwc2 4rd9 4rda kvsz kvt0 4tob 4toc kv9o kv9p 4vzc 4vzd kuq3 kuq4 4yaa 4yab ku6a ku6b 50l5 50l6 ktm7 ktm8 52vz 52w0 kt1w kt1x 556r 556s kshb kshc 57hg 57hh krwh krwi 59s3 59s4 krbe krbf 5c2n 5c2o kqq1 kqq2 5ed5 5ed6 kq4g kq4h 5gnl 5gnm kpim kpin 5ixz 5iy0 kowi kowj 5l8a 5l8b koa5 koa6 5nii 5nij knnk knnl 5pso 5psp kn0p kn0q 5s2s 5s2t kmdl kmdm 5uct 5ucu klq8 klq9 5wmr 5wms kl2m kl2n 5ywn 5ywo kker kkes 616g 616h kjqn kjqo 63g7 63g8 kj2a kj2b 65pv 65pw kido kidp 67zg 67zh khot khou 6a8z 6a90 kgzp kgzq 6cie 6cif kgac kgad 6err 6ers kfkq kfkr 6h11 6h12 keuv keuw 6ja9 6jaa ke4r ke4s 6ljd 6lje kdee kdef 6nsf 6nsg kcns kcnt 6q1d 6q1e kbwx kbwy 6sa9 6saa kb5t kb5u 6uj2 6uj3 kaeg kaeh 6wrr 6wrs k9mv k9mw 6z0e 6z0f k8v0 k8v1 718x 718y k82x k82y 73he 73hf k7al k7am 75pr 75ps k6i0 k6i1 77y1 77y2 k5p6 k5p7 7a68 7a69 k4w3 k4w4 7cec 7ced k42r k42s 7emd 7eme k397 k398 7gua 7gub k2fd k2fe 7j24 7j25 k1lb k1lc 7l9v 7l9w k0r0 k0r1 7nhi 7nhj jzwg jzwh 7pp3 7pp4 jz1o jz1p 7rwj 7rwk jy6m jy6n 7u3w 7u3x jxbc jxbd 7wb6 7wb7 jwfu jwfv 7yid 7yie jvk2 jvk3 80pg 80ph juo2 juo3 82wf 82wg jtrt jtru 853b 853c jsvb jsvc 87a3 87a4 jryl jrym 89gs 89gt jr1m jr1n 8bnd 8bne jq4e jq4f 8dtu 8dtv jp6x jp6y 8g08 8g09 jo98 jo99 8i6h 8i6i jnbb jnbc 8kco 8kcp jmd4 jmd5 8miq 8mir jlep jleq 8oop 8ooq jkg2 jkg3 8quk 8qul jjh6 jjh7 8t0b 8t0c jii1 jii2 8v5y 8v5z jhin jhio 8xbh 8xbi jgj2 jgj3 8zgw 8zgx jfj7 jfj8 91m8 91m9 jej4 jej5 93rf 93rg jdit jdiu 95wj 95wk jci9 jcia 981i 981j jbhg jbhh 9a6d 9a6e jagf jagg 9cb5 9cb6 j9f6 j9f7 9efs 9eft j8do j8dp 9gkb 9gkc j7by j7bz 9ioq 9ior j69z j6a0 9kt0 9kt1 j57s j57t 9mx7 9mx8 j45c j45d 9p19 9p1a j32o j32p 9r57 9r58 j1zs j1zt 9t91 9t92 j0wn j0wo 9vcq 9vcr izta iztb 9xgb 9xgc iypp iypq 9zjs 9zjt ixlv ixlw a1n4 a1n5 iwht iwhu a3qc a3qd ivdi ivdj a5tg a5th iu90 iu91 a7wf a7wg it49 it4a a9z9 a9za irza irzb ac1z ac20 iqu2 iqu3 ae4l ae4m ipom ipon ag72 ag73 ioiz ioj0 ai9e ai9f ind2 ind3 akbm akbn im6y im6z amdp amdq il0m il0n aofn aofo iju1 iju2 aqhh aqhi iin8 iin9 asj6 asj7 ihg7 ihg8 aukq aukr ig8y ig8z awm6 awm7 if1h if1i ayng aynh idts idtt b0om b0on iclv iclw b2pn b2po ibdp ibdq b4qj b4qk ia5c ia5d b6rb b6rc i8wr i8ws b8rx b8ry i7nx i7ny basf basg i6ew i6ex bcsr bcss i55m i55n besz bet0 i3w5 i3w6 bgt1 bgt2 i2mg i2mh bisz bit0 i1ci i1cj bksr bkss i02d i02e bmse bmsf hys0 hys1 borw borx hxhf hxhg bqra bqrb hw6m hw6n bsqh bsqi huvm huvn bupk bupl htkd htke bwoi bwoj hs8x hs8y byna bynb hqx9 hqxa c0lx c0ly hpld hple c2kf c2kg ho99 ho9a c4ir c4is hmwx hmwy c6gy c6gz hlke hlkf c8f0 c8f1 hk7n hk7o cacx cacy hiuo hiup ccao ccap hhhi hhhj ce89 ce8a hg44 hg45 cg5p cg5q heqi heqj ci30 ci31 hdcp hdcq ck05 ck06 hbyo hbyp clx5 clx6 hakf hakg cntz cnu0 h95z h960 cpqo cpqp h7rb h7rc crn7 crn8 h6cg h6ch ctjk ctjl h4xd h4xe cvfs cvft h3i2 h3i3 cxbu cxbv h22k h22l cz7r cz7s h0mv h0mw d13h d13i gz6y gz6z d2z2 d2z3 gxqu gxqv d4ui d4uj gwai gwaj d6pr d6ps gutz guu0 d8kv d8kw gtd8 gtd9 daft dafu grwa grwb dcal dcam gqf5 gqf6 de57 de58 goxs goxt dfzn dfzo gng8 gng9 dhty dhtz glyh glyi djo2 djo3 gkgi gkgj dli1 dli2 giyc giyd dnbt dnbu ghfz ghg0 dp5g dp5h gfxe gfxf dqyx dqyy geen geeo dss7 dss8 gcvo gcvp dulc duld gbci gbcj dwea dweb g9t5 g9t6 dy72 dy73 g89k g89l dzzo dzzp g6pt g6pu e1s4 e1s5 g55u g55v e3ke e3kf g3lp g3lq e5ci e5cj g21c g21d e74f e74g g0gs g0gt e8w6 e8w7 fyw1 fyw2 eanr eans fxb3 fxb4 ecf6 ecf7 fvpz fvq0 ee6e ee6f fu4n fu4o efxh efxi fsj4 fsj5 ehoc ehod fqxe fqxf ejf2 ejf3 fpbi fpbj el5k el5l fnpe fnpf emvx emvy fm34 fm35 eom3 eom4 fkgn fkgo eqc3 eqc4 fitz fiu0 es1w es1x fh74 fh75 etrj etrk ffk2 ffk3 evgz evh0 fdwu fdwv ex69 ex6a fc9e fc9f eyvc eyvd fals falt f0k8 f0k9 f8y0 f8y1 f28y f28z f7a0 f7a1 f3xi f3xj f5lu f5lv f5lu f5lv f3xi f3xj f7a0 f7a1 f28y f28z f8y0 f8y1 f0k8 f0k9 fals falt eyvc eyvd fc9e fc9f ex69 ex6a fdwu fdwv evgz evh0 ffk2 ffk3 etrj etrk fh74 fh75 es1w es1x fitz fiu0 eqc3 eqc4 fkgn fkgo eom3 eom4 fm34 fm35 emvx emvy fnpe fnpf el5k el5l fpbi fpbj ejf2 ejf3 fqxe fqxf ehoc ehod fsj4 fsj5 efxh efxi fu4n fu4o ee6e ee6f fvpz fvq0 ecf6 ecf7 fxb3 fxb4 eanr eans fyw1 fyw2 e8w6 e8w7 g0gs g0gt e74f e74g g21c g21d e5ci e5cj g3lp g3lq e3ke e3kf g55u g55v e1s4 e1s5 g6pt g6pu dzzo dzzp g89k g89l dy72 dy73 g9t5 g9t6 dwea dweb gbci gbcj dulc duld gcvo gcvp dss7 dss8 geen geeo dqyx dqyy gfxe gfxf dp5g dp5h ghfz ghg0 dnbt dnbu giyc giyd dli1 dli2 gkgi gkgj djo2 djo3 glyh glyi dhty dhtz gng8 gng9 dfzn dfzo goxs goxt de57 de58 gqf5 gqf6 dcal dcam grwa grwb daft dafu gtd8 gtd9 d8kv d8kw gutz guu0 d6pr d6ps gwai gwaj d4ui d4uj gxqu gxqv d2z2 d2z3 gz6y gz6z d13h d13i h0mv h0mw cz7r cz7s h22k h22l cxbu cxbv h3i2 h3i3 cvfs cvft h4xd h4xe ctjk ctjl h6cg h6ch crn7 crn8 h7rb h7rc cpqo cpqp h95z h960 cntz cnu0 hakf hakg clx5 clx6 hbyo hbyp ck05 ck06 hdcp hdcq ci30 ci31 heqi heqj cg5p cg5q hg44 hg45 ce89 ce8a hhhi hhhj ccao ccap hiuo hiup cacx cacy hk7n hk7o c8f0 c8f1 hlke hlkf c6gy c6gz hmwx hmwy c4ir c4is ho99 ho9a c2kf c2kg hpld hple c0lx c0ly hqx9 hqxa byna bynb hs8x hs8y bwoi bwoj htkd htke bupk bupl huvm huvn bsqh bsqi hw6m hw6n bqra bqrb hxhf hxhg borw borx hys0 hys1 bmse bmsf i02d i02e bksr bkss i1ci i1cj bisz bit0 i2mg i2mh bgt1 bgt2 i3w5 i3w6 besz bet0 i55m i55n bcsr bcss i6ew i6ex basf basg i7nx i7ny b8rx b8ry i8wr i8ws b6rb b6rc ia5c ia5d b4qj b4qk ibdp ibdq b2pn b2po iclv iclw b0om b0on idts idtt ayng aynh if1h if1i awm6 awm7 ig8y ig8z aukq aukr ihg7 ihg8 asj6 asj7 iin8 iin9 aqhh aqhi iju1 iju2 aofn aofo il0m il0n amdp amdq im6y im6z akbm akbn ind2 ind3 ai9e ai9f ioiz ioj0 ag72 ag73 ipom ipon ae4l ae4m iqu2 iqu3 ac1z ac20 irza irzb a9z9 a9za it49 it4a a7wf a7wg iu90 iu91 a5tg a5th ivdi ivdj a3qc a3qd iwht iwhu a1n4 a1n5 ixlv ixlw 9zjs 9zjt iypp iypq 9xgb 9xgc izta iztb 9vcq 9vcr j0wn j0wo 9t91 9t92 j1zs j1zt 9r57 9r58 j32o j32p 9p19 9p1a j45c j45d 9mx7 9mx8 j57s j57t 9kt0 9kt1 j69z j6a0 9ioq 9ior j7by j7bz 9gkb 9gkc j8do j8dp 9efs 9eft j9f6 j9f7 9cb5 9cb6 jagf jagg 9a6d 9a6e jbhg jbhh 981i 981j jci9 jcia 95wj 95wk jdit jdiu 93rf 93rg jej4 jej5 91m8 91m9 jfj7 jfj8 8zgw 8zgx jgj2 jgj3 8xbh 8xbi jhin jhio 8v5y 8v5z jii1 jii2 8t0b 8t0c jjh6 jjh7 8quk 8qul jkg2 jkg3 8oop 8ooq jlep jleq 8miq 8mir jmd4 jmd5 8kco 8kcp jnbb jnbc 8i6h 8i6i jo98 jo99 8g08 8g09 jp6x jp6y 8dtu 8dtv jq4e jq4f 8bnd 8bne jr1m jr1n 89gs 89gt jryl jrym 87a3 87a4 jsvb jsvc 853b 853c jtrt jtru 82wf 82wg juo2 juo3 80pg 80ph jvk2 jvk3 7yid 7yie jwfu jwfv 7wb6 7wb7 jxbc jxbd 7u3w 7u3x jy6m jy6n 7rwj 7rwk jz1o jz1p 7pp3 7pp4 jzwg jzwh 7nhi 7nhj k0r0 k0r1 7l9v 7l9w k1lb k1lc 7j24 7j25 k2fd k2fe 7gua 7gub k397 k398 7emd 7eme k42r k42s 7cec 7ced k4w3 k4w4 7a68 7a69 k5p6 k5p7 77y1 77y2 k6i0 k6i1 75pr 75ps k7al k7am 73he 73hf k82x k82y 718x 718y k8v0 k8v1 6z0e 6z0f k9mv k9mw 6wrr 6wrs kaeg kaeh 6uj2 6uj3 kb5t kb5u 6sa9 6saa kbwx kbwy 6q1d 6q1e kcns kcnt 6nsf 6nsg kdee kdef 6ljd 6lje ke4r ke4s 6ja9 6jaa keuv keuw 6h11 6h12 kfkq kfkr 6err 6ers kgac kgad 6cie 6cif kgzp kgzq 6a8z 6a90 khot khou 67zg 67zh kido kidp 65pv 65pw kj2a kj2b 63g7 63g8 kjqn kjqo 616g 616h kker kkes 5ywn 5ywo kl2m kl2n 5wmr 5wms klq8 klq9 5uct 5ucu kmdl kmdm 5s2s 5s2t kn0p kn0q 5pso 5psp knnk knnl 5nii 5nij koa5 koa6 5l8a 5l8b kowi kowj 5ixz 5iy0 kpim kpin 5gnl 5gnm kq4g kq4h 5ed5 5ed6 kqq1 kqq2 5c2n 5c2o krbe krbf 59s3 59s4 krwh krwi 57hg 57hh kshb kshc 556r 556s kt1w kt1x 52vz 52w0 ktm7 ktm8 50l5 50l6 ku6a ku6b 4yaa 4yab kuq3 kuq4 4vzc 4vzd kv9o kv9p 4tob 4toc kvsz kvt0 4rd9 4rda kwc1 kwc2 4p25 4p26 kwuu kwuv 4mqy 4mqz kxdd kxde 4kfq 4kfr kxvo kxvp 4i4f 4i4g kydp kydq 4ft3 4ft4 kyvh kyvi 4dho 4dhp kzd0 kzd1 4b68 4b69 kzu9 kzua 48uq 48ur l0ba l0bb 46j6 46j7 l0s1 l0s2 447k 447l l18j l18k 41vw 41vx l1or l1os 3zk7 3zk8 l24r l24s 3x8f 3x8g l2kh l2ki 3uwm 3uwn l2zy l2zz 3sks 3skt l3f6 l3f7 3q8v 3q8w l3u4 l3u5 3nwx 3nwy l48t l48u 3lky 3lkz l4n9 l4na 3j8x 3j8y l51g l51h 3gwu 3gwv l5fd l5fe 3ekq 3ekr l5t1 l5t2 3c8k 3c8l l66g l66h 39wd 39we l6jl l6jm 37k4 37k5 l6wh l6wi 357u 357v l794 l795 32vj 32vk l7li l7lj 30j6 30j7 l7xm l7xn 2y6s 2y6t l89h l89i 2vuc 2vud l8l2 l8l3 2thw 2thx l8we l8wf 2r5e 2r5f l97h l97i 2osu 2osv l9ib l9ic 2mga 2mgb l9sv l9sw 2k3p 2k3q la36 la37 2hr2 2hr3 lad7 lad8 2fee 2fef lan0 lan1 2d1q 2d1r lawi lawj 2ap0 2ap1 lb5s lb5t 28c9 28ca lbes lbet 25zh 25zi lbnj lbnk 23mp 23mq lbw0 lbw1 219v 219w lc48 lc49 1yx0 1yx1 lcc7 lcc8 1wk5 1wk6 lcjw lcjx 1u79 1u7a lcrc lcrd 1ruc 1rud lcyj lcyk 1phe 1phf ld5g ld5h 1n4f 1n4g ldc4 ldc5 1krg 1krh ldii ldij 1ieg 1ieh ldon ldoo 1g1f 1g1g lduj lduk 1doe 1dof le05 le06 1bbc 1bbd le5i le5j 18ya 18yb leal leam 16l7 16l8 leff lefg 1483 1484 lek0 lek1 11uz 11v0 leob leoc zhv zhw lesd lese x4q x4r lew5 lew6 urk url lezo lezp sef seg lf2y lf2z q19 q1a lf5y lf5z no2 no3 lf8p lf8q law lax lfb6 lfb7 ixp ixq lfde lfdf gki gkj lffd lffe e7a e7b lfh2 lfh3 bu3 bu4 lfii lfij 9gv 9gw lfjo lfjp 73n 73o lfkl lfkm 4qf 4qg lfl9 lfla 2d7 2d8 lfln lflo -1 1 lflr lflt -2d8 -2d7 lfln lflo -4qg -4qf lfl9 lfla -73o -73n lfkl lfkm -9gw -9gv lfjo lfjp -bu4 -bu3 lfii lfij -e7b -e7a lfh2 lfh3 -gkj -gki lffd lffe -ixq -ixp lfde lfdf -lax -law lfb6 lfb7 -no3 -no2 lf8p lf8q -q1a -q19 lf5y lf5z -seg -sef lf2y lf2z -url -urk lezo lezp -x4r -x4q lew5 lew6 -zhw -zhv lesd lese -11v0 -11uz leob leoc -1484 -1483 lek0 lek1 -16l8 -16l7 leff lefg -18yb -18ya leal leam -1bbd -1bbc le5i le5j -1dof -1doe le05 le06 -1g1g -1g1f lduj lduk -1ieh -1ieg ldon ldoo -1krh -1krg ldii ldij -1n4g -1n4f ldc4 ldc5 -1phf -1phe ld5g ld5h -1rud -1ruc lcyj lcyk -1u7a -1u79 lcrc lcrd -1wk6 -1wk5 lcjw lcjx -1yx1 -1yx0 lcc7 lcc8 -219w -219v lc48 lc49 -23mq -23mp lbw0 lbw1 -25zi -25zh lbnj lbnk -28ca -28c9 lbes lbet -2ap1 -2ap0 lb5s lb5t -2d1r -2d1q lawi lawj -2fef -2fee lan0 lan1 -2hr3 -2hr2 lad7 lad8 -2k3q -2k3p la36 la37 -2mgb -2mga l9sv l9sw -2osv -2osu l9ib l9ic -2r5f -2r5e l97h l97i -2thx -2thw l8we l8wf -2vud -2vuc l8l2 l8l3 -2y6t -2y6s l89h l89i -30j7 -30j6 l7xm l7xn -32vk -32vj l7li l7lj -357v -357u l794 l795 -37k5 -37k4 l6wh l6wi -39we -39wd l6jl l6jm -3c8l -3c8k l66g l66h -3ekr -3ekq l5t1 l5t2 -3gwv -3gwu l5fd l5fe -3j8y -3j8x l51g l51h -3lkz -3lky l4n9 l4na -3nwy -3nwx l48t l48u -3q8w -3q8v l3u4 l3u5 -3skt -3sks l3f6 l3f7 -3uwn -3uwm l2zy l2zz -3x8g -3x8f l2kh l2ki -3zk8 -3zk7 l24r l24s -41vx -41vw l1or l1os -447l -447k l18j l18k -46j7 -46j6 l0s1 l0s2 -48ur -48uq l0ba l0bb -4b69 -4b68 kzu9 kzua -4dhp -4dho kzd0 kzd1 -4ft4 -4ft3 kyvh kyvi -4i4g -4i4f kydp kydq -4kfr -4kfq kxvo kxvp -4mqz -4mqy kxdd kxde -4p26 -4p25 kwuu kwuv -4rda -4rd9 kwc1 kwc2 -4toc -4tob kvsz kvt0 -4vzd -4vzc kv9o kv9p -4yab -4yaa kuq3 kuq4 -50l6 -50l5 ku6a ku6b -52w0 -52vz ktm7 ktm8 -556s -556r kt1w kt1x -57hh -57hg kshb kshc -59s4 -59s3 krwh krwi -5c2o -5c2n krbe krbf -5ed6 -5ed5 kqq1 kqq2 -5gnm",
    "-5gnl kq4g kq4h -5iy0 -5ixz kpim kpin -5l8b -5l8a kowi kowj -5nij -5nii koa5 koa6 -5psp -5pso knnk knnl -5s2t -5s2s kn0p kn0q -5ucu -5uct kmdl kmdm -5wms -5wmr klq8 klq9 -5ywo -5ywn kl2m kl2n -616h -616g kker kkes -63g8 -63g7 kjqn kjqo -65pw -65pv kj2a kj2b -67zh -67zg kido kidp -6a90 -6a8z khot khou -6cif -6cie kgzp kgzq -6ers -6err kgac kgad -6h12 -6h11 kfkq kfkr -6jaa -6ja9 keuv keuw -6lje -6ljd ke4r ke4s -6nsg -6nsf kdee kdef -6q1e -6q1d kcns kcnt -6saa -6sa9 kbwx kbwy -6uj3 -6uj2 kb5t kb5u -6wrs -6wrr kaeg kaeh -6z0f -6z0e k9mv k9mw -718y -718x k8v0 k8v1 -73hf -73he k82x k82y -75ps -75pr k7al k7am -77y2 -77y1 k6i0 k6i1 -7a69 -7a68 k5p6 k5p7 -7ced -7cec k4w3 k4w4 -7eme -7emd k42r k42s -7gub -7gua k397 k398 -7j25 -7j24 k2fd k2fe -7l9w -7l9v k1lb k1lc -7nhj -7nhi k0r0 k0r1 -7pp4 -7pp3 jzwg jzwh -7rwk -7rwj jz1o jz1p -7u3x -7u3w jy6m jy6n -7wb7 -7wb6 jxbc jxbd -7yie -7yid jwfu jwfv -80ph -80pg jvk2 jvk3 -82wg -82wf juo2 juo3 -853c -853b jtrt jtru -87a4 -87a3 jsvb jsvc -89gt -89gs jryl jrym -8bne -8bnd jr1m jr1n -8dtv -8dtu jq4e jq4f -8g09 -8g08 jp6x jp6y -8i6i -8i6h jo98 jo99 -8kcp -8kco jnbb jnbc -8mir -8miq jmd4 jmd5 -8ooq -8oop jlep jleq -8qul -8quk jkg2 jkg3 -8t0c -8t0b jjh6 jjh7 -8v5z -8v5y jii1 jii2 -8xbi -8xbh jhin jhio -8zgx -8zgw jgj2 jgj3 -91m9 -91m8 jfj7 jfj8 -93rg -93rf jej4 jej5 -95wk -95wj jdit jdiu -981j -981i jci9 jcia -9a6e -9a6d jbhg jbhh -9cb6 -9cb5 jagf jagg -9eft -9efs j9f6 j9f7 -9gkc -9gkb j8do j8dp -9ior -9ioq j7by j7bz -9kt1 -9kt0 j69z j6a0 -9mx8 -9mx7 j57s j57t -9p1a -9p19 j45c j45d -9r58 -9r57 j32o j32p -9t92 -9t91 j1zs j1zt -9vcr -9vcq j0wn j0wo -9xgc -9xgb izta iztb -9zjt -9zjs iypp iypq -a1n5 -a1n4 ixlv ixlw -a3qd -a3qc iwht iwhu -a5th -a5tg ivdi ivdj -a7wg -a7wf iu90 iu91 -a9za -a9z9 it49 it4a -ac20 -ac1z irza irzb -ae4m -ae4l iqu2 iqu3 -ag73 -ag72 ipom ipon -ai9f -ai9e ioiz ioj0 -akbn -akbm ind2 ind3 -amdq -amdp im6y im6z -aofo -aofn il0m il0n -aqhi -aqhh iju1 iju2 -asj7 -asj6 iin8 iin9 -aukr -aukq ihg7 ihg8 -awm7 -awm6 ig8y ig8z -aynh -ayng if1h if1i -b0on -b0om idts idtt -b2po -b2pn iclv iclw -b4qk -b4qj ibdp ibdq -b6rc -b6rb ia5c ia5d -b8ry -b8rx i8wr i8ws -basg -basf i7nx i7ny -bcss -bcsr i6ew i6ex -bet0 -besz i55m i55n -bgt2 -bgt1 i3w5 i3w6 -bit0 -bisz i2mg i2mh -bkss -bksr i1ci i1cj -bmsf -bmse i02d i02e -borx -borw hys0 hys1 -bqrb -bqra hxhf hxhg -bsqi -bsqh hw6m hw6n -bupl -bupk huvm huvn -bwoj -bwoi htkd htke -bynb -byna hs8x hs8y -c0ly -c0lx hqx9 hqxa -c2kg -c2kf hpld hple -c4is -c4ir ho99 ho9a -c6gz -c6gy hmwx hmwy -c8f1 -c8f0 hlke hlkf -cacy -cacx hk7n hk7o -ccap -ccao hiuo hiup -ce8a -ce89 hhhi hhhj -cg5q -cg5p hg44 hg45 -ci31 -ci30 heqi heqj -ck06 -ck05 hdcp hdcq -clx6 -clx5 hbyo hbyp -cnu0 -cntz hakf hakg -cpqp -cpqo h95z h960 -crn8 -crn7 h7rb h7rc -ctjl -ctjk h6cg h6ch -cvft -cvfs h4xd h4xe -cxbv -cxbu h3i2 h3i3 -cz7s -cz7r h22k h22l -d13i -d13h h0mv h0mw -d2z3 -d2z2 gz6y gz6z -d4uj -d4ui gxqu gxqv -d6ps -d6pr gwai gwaj -d8kw -d8kv gutz guu0 -dafu -daft gtd8 gtd9 -dcam -dcal grwa grwb -de58 -de57 gqf5 gqf6 -dfzo -dfzn goxs goxt -dhtz -dhty gng8 gng9 -djo3 -djo2 glyh glyi -dli2 -dli1 gkgi gkgj -dnbu -dnbt giyc giyd -dp5h -dp5g ghfz ghg0 -dqyy -dqyx gfxe gfxf -dss8 -dss7 geen geeo -duld -dulc gcvo gcvp -dweb -dwea gbci gbcj -dy73 -dy72 g9t5 g9t6 -dzzp -dzzo g89k g89l -e1s5 -e1s4 g6pt g6pu -e3kf -e3ke g55u g55v -e5cj -e5ci g3lp g3lq -e74g -e74f g21c g21d -e8w7 -e8w6 g0gs g0gt -eans -eanr fyw1 fyw2 -ecf7 -ecf6 fxb3 fxb4 -ee6f -ee6e fvpz fvq0 -efxi -efxh fu4n fu4o -ehod -ehoc fsj4 fsj5 -ejf3 -ejf2 fqxe fqxf -el5l -el5k fpbi fpbj -emvy -emvx fnpe fnpf -eom4 -eom3 fm34 fm35 -eqc4 -eqc3 fkgn fkgo -es1x -es1w fitz fiu0 -etrk -etrj fh74 fh75 -evh0 -evgz ffk2 ffk3 -ex6a -ex69 fdwu fdwv -eyvd -eyvc fc9e fc9f -f0k9 -f0k8 fals falt -f28z -f28y f8y0 f8y1 -f3xj -f3xi f7a0 f7a1 -f5lv -f5lu f5lu f5lv -f7a1 -f7a0 f3xi f3xj -f8y1 -f8y0 f28y f28z -falt -fals f0k8 f0k9 -fc9f -fc9e eyvc eyvd -fdwv -fdwu ex69 ex6a -ffk3 -ffk2 evgz evh0 -fh75 -fh74 etrj etrk -fiu0 -fitz es1w es1x -fkgo -fkgn eqc3 eqc4 -fm35 -fm34 eom3 eom4 -fnpf -fnpe emvx emvy -fpbj -fpbi el5k el5l -fqxf -fqxe ejf2 ejf3 -fsj5 -fsj4 ehoc ehod -fu4o -fu4n efxh efxi -fvq0 -fvpz ee6e ee6f -fxb4 -fxb3 ecf6 ecf7 -fyw2 -fyw1 eanr eans -g0gt -g0gs e8w6 e8w7 -g21d -g21c e74f e74g -g3lq -g3lp e5ci e5cj -g55v -g55u e3ke e3kf -g6pu -g6pt e1s4 e1s5 -g89l -g89k dzzo dzzp -g9t6 -g9t5 dy72 dy73 -gbcj -gbci dwea dweb -gcvp -gcvo dulc duld -geeo -geen dss7 dss8 -gfxf -gfxe dqyx dqyy -ghg0 -ghfz dp5g dp5h -giyd -giyc dnbt dnbu -gkgj -gkgi dli1 dli2 -glyi -glyh djo2 djo3 -gng9 -gng8 dhty dhtz -goxt -goxs dfzn dfzo -gqf6 -gqf5 de57 de58 -grwb -grwa dcal dcam -gtd9 -gtd8 daft dafu -guu0 -gutz d8kv d8kw -gwaj -gwai d6pr d6ps -gxqv -gxqu d4ui d4uj -gz6z -gz6y d2z2 d2z3 -h0mw -h0mv d13h d13i -h22l -h22k cz7r cz7s -h3i3 -h3i2 cxbu cxbv -h4xe -h4xd cvfs cvft -h6ch -h6cg ctjk ctjl -h7rc -h7rb crn7 crn8 -h960 -h95z cpqo cpqp -hakg -hakf cntz cnu0 -hbyp -hbyo clx5 clx6 -hdcq -hdcp ck05 ck06 -heqj -heqi ci30 ci31 -hg45 -hg44 cg5p cg5q -hhhj -hhhi ce89 ce8a -hiup -hiuo ccao ccap -hk7o -hk7n cacx cacy -hlkf -hlke c8f0 c8f1 -hmwy -hmwx c6gy c6gz -ho9a -ho99 c4ir c4is -hple -hpld c2kf c2kg -hqxa -hqx9 c0lx c0ly -hs8y -hs8x byna bynb -htke -htkd bwoi bwoj -huvn -huvm bupk bupl -hw6n -hw6m bsqh bsqi -hxhg -hxhf bqra bqrb -hys1 -hys0 borw borx -i02e -i02d bmse bmsf -i1cj -i1ci bksr bkss -i2mh -i2mg bisz bit0 -i3w6 -i3w5 bgt1 bgt2 -i55n -i55m besz bet0 -i6ex -i6ew bcsr bcss -i7ny -i7nx basf basg -i8ws -i8wr b8rx b8ry -ia5d -ia5c b6rb b6rc -ibdq -ibdp b4qj b4qk -iclw -iclv b2pn b2po -idtt -idts b0om b0on -if1i -if1h ayng aynh -ig8z -ig8y awm6 awm7 -ihg8 -ihg7 aukq aukr -iin9 -iin8 asj6 asj7 -iju2 -iju1 aqhh aqhi -il0n -il0m aofn aofo -im6z -im6y amdp amdq -ind3 -ind2 akbm akbn -ioj0 -ioiz ai9e ai9f -ipon -ipom ag72 ag73 -iqu3 -iqu2 ae4l ae4m -irzb -irza ac1z ac20 -it4a -it49 a9z9 a9za -iu91 -iu90 a7wf a7wg -ivdj -ivdi a5tg a5th -iwhu -iwht a3qc a3qd -ixlw -ixlv a1n4 a1n5 -iypq -iypp 9zjs 9zjt -iztb -izta 9xgb 9xgc -j0wo -j0wn 9vcq 9vcr -j1zt -j1zs 9t91 9t92 -j32p -j32o 9r57 9r58 -j45d -j45c 9p19 9p1a -j57t -j57s 9mx7 9mx8 -j6a0 -j69z 9kt0 9kt1 -j7bz -j7by 9ioq 9ior -j8dp -j8do 9gkb 9gkc -j9f7 -j9f6 9efs 9eft -jagg -jagf 9cb5 9cb6 -jbhh -jbhg 9a6d 9a6e -jcia -jci9 981i 981j -jdiu -jdit 95wj 95wk -jej5 -jej4 93rf 93rg -jfj8 -jfj7 91m8 91m9 -jgj3 -jgj2 8zgw 8zgx -jhio -jhin 8xbh 8xbi -jii2 -jii1 8v5y 8v5z -jjh7 -jjh6 8t0b 8t0c -jkg3 -jkg2 8quk 8qul -jleq -jlep 8oop 8ooq -jmd5 -jmd4 8miq 8mir -jnbc -jnbb 8kco 8kcp -jo99 -jo98 8i6h 8i6i -jp6y -jp6x 8g08 8g09 -jq4f -jq4e 8dtu 8dtv -jr1n -jr1m 8bnd 8bne -jrym -jryl 89gs 89gt -jsvc -jsvb 87a3 87a4 -jtru -jtrt 853b 853c -juo3 -juo2 82wf 82wg -jvk3 -jvk2 80pg 80ph -jwfv -jwfu 7yid 7yie -jxbd -jxbc 7wb6 7wb7 -jy6n -jy6m 7u3w 7u3x -jz1p -jz1o 7rwj 7rwk -jzwh -jzwg 7pp3 7pp4 -k0r1 -k0r0 7nhi 7nhj -k1lc -k1lb 7l9v 7l9w -k2fe -k2fd 7j24 7j25 -k398 -k397 7gua 7gub -k42s -k42r 7emd 7eme -k4w4 -k4w3 7cec 7ced -k5p7 -k5p6 7a68 7a69 -k6i1 -k6i0 77y1 77y2 -k7am -k7al 75pr 75ps -k82y -k82x 73he 73hf -k8v1 -k8v0 718x 718y -k9mw -k9mv 6z0e 6z0f -kaeh -kaeg 6wrr 6wrs -kb5u -kb5t 6uj2 6uj3 -kbwy -kbwx 6sa9 6saa -kcnt -kcns 6q1d 6q1e -kdef -kdee 6nsf 6nsg -ke4s -ke4r 6ljd 6lje -keuw -keuv 6ja9 6jaa -kfkr -kfkq 6h11 6h12 -kgad -kgac 6err 6ers -kgzq -kgzp 6cie 6cif -khou -khot 6a8z 6a90 -kidp -kido 67zg 67zh -kj2b -kj2a 65pv 65pw -kjqo -kjqn 63g7 63g8 -kkes -kker 616g 616h -kl2n -kl2m 5ywn 5ywo -klq9 -klq8 5wmr 5wms -kmdm -kmdl 5uct 5ucu -kn0q -kn0p 5s2s 5s2t -knnl -knnk 5pso 5psp -koa6 -koa5 5nii 5nij -kowj -kowi 5l8a 5l8b -kpin -kpim 5ixz 5iy0 -kq4h -kq4g 5gnl 5gnm -kqq2 -kqq1 5ed5 5ed6 -krbf -krbe 5c2n 5c2o -krwi -krwh 59s3 59s4 -kshc -kshb 57hg 57hh -kt1x -kt1w 556r 556s -ktm8 -ktm7 52vz 52w0 -ku6b -ku6a 50l5 50l6 -kuq4 -kuq3 4yaa 4yab -kv9p -kv9o 4vzc 4vzd -kvt0 -kvsz 4tob 4toc -kwc2 -kwc1 4rd9 4rda -kwuv -kwuu 4p25 4p26 -kxde -kxdd 4mqy 4mqz -kxvp -kxvo 4kfq 4kfr -kydq -kydp 4i4f 4i4g -kyvi -kyvh 4ft3 4ft4 -kzd1 -kzd0 4dho 4dhp -kzua -kzu9 4b68 4b69 -l0bb -l0ba 48uq 48ur -l0s2 -l0s1 46j6 46j7 -l18k -l18j 447k 447l -l1os -l1or 41vw 41vx -l24s -l24r 3zk7 3zk8 -l2ki -l2kh 3x8f 3x8g -l2zz -l2zy 3uwm 3uwn -l3f7 -l3f6 3sks 3skt -l3u5 -l3u4 3q8v 3q8w -l48u -l48t 3nwx 3nwy -l4na -l4n9 3lky 3lkz -l51h -l51g 3j8x 3j8y -l5fe -l5fd 3gwu 3gwv -l5t2 -l5t1 3ekq 3ekr -l66h -l66g 3c8k 3c8l -l6jm -l6jl 39wd 39we -l6wi -l6wh 37k4 37k5 -l795 -l794 357u 357v -l7lj -l7li 32vj 32vk -l7xn -l7xm 30j6 30j7 -l89i -l89h 2y6s 2y6t -l8l3 -l8l2 2vuc 2vud -l8wf -l8we 2thw 2thx -l97i -l97h 2r5e 2r5f -l9ic -l9ib 2osu 2osv -l9sw -l9sv 2mga 2mgb -la37 -la36 2k3p 2k3q -lad8 -lad7 2hr2 2hr3 -lan1 -lan0 2fee 2fef -lawj -lawi 2d1q 2d1r -lb5t -lb5s 2ap0 2ap1 -lbet -lbes 28c9 28ca -lbnk -lbnj 25zh 25zi -lbw1 -lbw0 23mp 23mq -lc49 -lc48 219v 219w -lcc8 -lcc7 1yx0 1yx1 -lcjx -lcjw 1wk5 1wk6 -lcrd -lcrc 1u79 1u7a -lcyk -lcyj 1ruc 1rud -ld5h -ld5g 1phe 1phf -ldc5 -ldc4 1n4f 1n4g -ldij -ldii 1krg 1krh -ldoo -ldon 1ieg 1ieh -lduk -lduj 1g1f 1g1g -le06 -le05 1doe 1dof -le5j -le5i 1bbc 1bbd -leam -leal 18ya 18yb -lefg -leff 16l7 16l8 -lek1 -lek0 1483 1484 -leoc -leob 11uz 11v0 -lese -lesd zhv zhw -lew6 -lew5 x4q x4r -lezp -lezo urk url -lf2z -lf2y sef seg -lf5z -lf5y q19 q1a -lf8q -lf8p no2 no3 -lfb7 -lfb6 law lax -lfdf -lfde ixp ixq -lffe -lffd gki gkj -lfh3 -lfh2 e7a e7b -lfij -lfii bu3 bu4 -lfjp -lfjo 9gv 9gw -lfkm -lfkl 73n 73o -lfla -lfl9 4qf 4qg -lflo -lfln 2d7 2d8 -lflt -lflr -1 1"
  ]⟩
def capCode : Payload := ⟨513, "e8 14efw 14efw 14d0r 14d0r 14bln 14a6j 14a6j 148rf 147cb 147cb 145x8 144i5 144i6 14334 14334 141o4 14093 14094 13yu5 13xf5 13xf7 13w0a 13ulc 13ule 13t6j 13t6k 13rrr 13qcx 13qcz 13oy9 13nji 13njl 13m4y 13kq9 13kqd 13jbt 13jbu 13hxe 13giw 13giz 13f4m 13dq7 13dqc 13cc4 13axq 13axy 139ju 139jv 1385u 136rt 136rw 135e1 13402 13408 132mj 1318m 1318x 12zvd 12yhi 12yhx 12x4h 12x4k 12vra 12udx 12ue4 12t12 12rnr 12ro3 12qb7 12oxy 12oyf 12nlr 12nls 12m98 12kwm 12kws 12jkg 12i7y 12i88 12gw5 12fjp 12fk6 12e8b 12cvy 12cwl 12bkz 12a8o 12a9i 128y1 128y6 127mz 126bl 126bw 1250z 123po 123q6 122fj 1214c 12151 11zuo 11yjj 11ykg 11xae 11vzc 11w0i 11uqn 11uqr 11th6 11s7g 11s7q 11qyh 11pow 11ppd 11ogf 11n6z 11n7n 11lz2 11kpq 11kqn 11jid 11i97 11iab 11h2e 11ftd 11fup 11en5 11dea 11dft 11c8n 11azx 11b1o 119uv 119uw 118ob 117hr 117hx 116bq 1155g 1155q 113zy 112ty 112uc 111oy 110ja 110js 10zet 10y9h 10ya2 10x5i 10w0k 10w16 10ux2 10tsi 10tt5 10sph 10rle 10rm1 10qis 10pf6 10pfs 10od0 10n9x 10nah 10m85 10l5n 10l62 10k48 10j2c 10j2m 10i18 10h01 10h03 10fz7 10eyk 10dv9 10dy5 10cy0 10bvg 10by3 10ayg 109wp 109z1 108zw 107z2 10810 1072c 1062i 1063z 1055v 10474 10480 103ae 102cu 102d2 101g0 100j8 zzjh zzmp zyqg zxs1 zxug zwyr zw1u zw3c zv86 zucv zudb ztip zsoe zrqz zrud zr0m zq52 zq76 zpdz zokg zol4 znsi zn07 zm4q zm87 zlgh zknc zkp2 zjxx zj73 zic6 zigk zhqc zgy3 zh0f zgas zflf zflh zewg ze7q zdgz zdjc zcv8 zc7g zbff zbjz zawt za8d za9y z9nf z917 z8bu z8fa z7tp z78f z6ic z6nh z62u z5h6 z5ii z4yj z4ev z3t0 z3vi z3ch z2ts z280 z2bf z1td z1bn z0q9 z0u9 z0d7 yzwh yzbs yzg2 yz00 yyk9 yy0p yy4v yxps yxb2 ywt1 ywwn ywil yw4v yvou yvrg yvef yv1p yuo7 yupb yud9 yu1k ytq7 ytaj ytf7 yt4i ysu6 ysi8 ysk6 ysai ys17 yrs8 yrfg yrjm yrbc yr3e yqvt yqiz yqok yqhn yqb3 yq4e yq4w ypz0 ypti ypob ypjh yp9j ypf0 ypav yp73 yp3n yowv yp0j yoxs yove yotc yor2 yorm yoq9 yop9 yool yoo9 yon9 yooa yoon yope yoqg yorv yotm yorg yovq yoy6 yp0z yp44 yp7l yqv2 yte5 yvx5 yygc z0zd z47h z7hu zarh zds5 zgaw zitm zlcf znv2 zqt5 ztyk zx3c 1007a 1033f 105lx 10846 10ami 10d4x 10fn8 10igh 10lfj 10odv 10rbh 10u8e 10x4k 10zra 11291 114qy 1178o 119qh 11c81 11epq 11h7b 11jow 11ma8 11oza 11rnm 11ub8 11wy4 11zkc 1225t 124ql 127an 129ty 12ccl 12euh 12hbn 12js5 12m7v 12omx 12r19 12teu 12vrr 12y3y 130fe 132q6 13507 1379i 139i4 13bwh 13eck 13gsk 13j8k 13lof 13o47 13qjy 13srn 13ut5 13wty 13yu1 140tg 142t1 1458d 147nn 14a2v 14cay 14e5e 14fz7 14hs7 14jvq 14mag 14op5 14qj1 14s7x 14tw2 14w2v 14yha 150dv 151yl 153im 155us 1582l 159jw 15b0i 15d8e 15fa8 15go4 15i8c 15klt 15m0y 15nbg 15plt 15r30 15sau 15ulz 15vud 15x9m 15z7z 160b8 162a7 163gy 164yl 166gu 167nc 169ax 16aci 16bz8 16d1y 16ehw 16frn 16guu 16icb 16j27 16kg0 16lne 16me3 16nls 16oqz 16pbe 16qcf 16rbp 16s8n 16t2s 16tl9 16u8r 16uxk 16vk3 16w4e 16wmf 16x28 16xh7 16xw2 16y48 16ya9 16ye6 16yg2 16yg2 16yes 16y8z 16y2l 16xp8 16x7i 16wlg 16vv3 16v0j 16u1v 16sld 16qxu 16p3h 16n2i 16ka7 16h88 16cio 166jw"⟩
def endpoints : Array Endpoint := (parse endCode (readArray readEnd)).getD #[]
def costs : Array Int := (parse capCode (readArray readInt)).getD #[]
theorem sizes : endpoints.size=1025 ∧ costs.size=512 := by native_decide
attribute [irreducible] endCode capCode endpoints costs
end DiskCovering.N24.B14.M23

namespace DiskCovering.N24.B14.M23.Check000
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (0+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (0+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check000

namespace DiskCovering.N24.B14.M23.Check001
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (16+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (16+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check001

namespace DiskCovering.N24.B14.M23.Check002
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (32+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (32+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check002

namespace DiskCovering.N24.B14.M23.Check003
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (48+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (48+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check003

namespace DiskCovering.N24.B14.M23.Check004
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (64+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (64+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check004

namespace DiskCovering.N24.B14.M23.Check005
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (80+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (80+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check005

namespace DiskCovering.N24.B14.M23.Check006
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (96+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (96+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check006

namespace DiskCovering.N24.B14.M23.Check007
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (112+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (112+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check007

namespace DiskCovering.N24.B14.M23.Check008
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (128+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (128+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check008

namespace DiskCovering.N24.B14.M23.Check009
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (144+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (144+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check009

namespace DiskCovering.N24.B14.M23.Check010
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (160+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (160+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check010

namespace DiskCovering.N24.B14.M23.Check011
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (176+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (176+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check011

namespace DiskCovering.N24.B14.M23.Check012
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (192+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (192+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check012

namespace DiskCovering.N24.B14.M23.Check013
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (208+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (208+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check013

namespace DiskCovering.N24.B14.M23.Check014
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (224+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (224+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check014

namespace DiskCovering.N24.B14.M23.Check015
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (240+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (240+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check015

namespace DiskCovering.N24.B14.M23.Check016
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (256+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (256+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check016

namespace DiskCovering.N24.B14.M23.Check017
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (272+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (272+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check017

namespace DiskCovering.N24.B14.M23.Check018
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (288+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (288+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check018

namespace DiskCovering.N24.B14.M23.Check019
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (304+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (304+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check019

namespace DiskCovering.N24.B14.M23.Check020
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (320+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (320+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check020

namespace DiskCovering.N24.B14.M23.Check021
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (336+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (336+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check021

namespace DiskCovering.N24.B14.M23.Check022
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (352+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (352+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check022

namespace DiskCovering.N24.B14.M23.Check023
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (368+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (368+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check023

namespace DiskCovering.N24.B14.M23.Check024
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (384+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (384+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check024

namespace DiskCovering.N24.B14.M23.Check025
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (400+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (400+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check025

namespace DiskCovering.N24.B14.M23.Check026
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (416+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (416+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check026

namespace DiskCovering.N24.B14.M23.Check027
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (432+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (432+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check027

namespace DiskCovering.N24.B14.M23.Check028
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (448+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (448+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check028

namespace DiskCovering.N24.B14.M23.Check029
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (464+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (464+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check029

namespace DiskCovering.N24.B14.M23.Check030
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (480+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (480+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check030

namespace DiskCovering.N24.B14.M23.Check031
open M23Edge
theorem cells (i : Fin 16) : bandOK endpoints costs (496+i.val)=true := by
  have h : ∀ i : Fin 16,bandOK endpoints costs (496+i.val)=true := by native_decide
  exact h i
end DiskCovering.N24.B14.M23.Check031

namespace DiskCovering.N24.B14.M23
open M23Edge
theorem end_ok : (List.range 1025).all (endCheck endpoints)=true := by native_decide
theorem rows_ok (i : Nat) (hi : i<512) : bandOK endpoints costs i=true := by
  by_cases h0 : i<16
  · have h := Check000.cells ⟨i-0,by omega⟩
    simpa only [show 0+(i-0)=i by omega] using h
  by_cases h1 : i<32
  · have h := Check001.cells ⟨i-16,by omega⟩
    simpa only [show 16+(i-16)=i by omega] using h
  by_cases h2 : i<48
  · have h := Check002.cells ⟨i-32,by omega⟩
    simpa only [show 32+(i-32)=i by omega] using h
  by_cases h3 : i<64
  · have h := Check003.cells ⟨i-48,by omega⟩
    simpa only [show 48+(i-48)=i by omega] using h
  by_cases h4 : i<80
  · have h := Check004.cells ⟨i-64,by omega⟩
    simpa only [show 64+(i-64)=i by omega] using h
  by_cases h5 : i<96
  · have h := Check005.cells ⟨i-80,by omega⟩
    simpa only [show 80+(i-80)=i by omega] using h
  by_cases h6 : i<112
  · have h := Check006.cells ⟨i-96,by omega⟩
    simpa only [show 96+(i-96)=i by omega] using h
  by_cases h7 : i<128
  · have h := Check007.cells ⟨i-112,by omega⟩
    simpa only [show 112+(i-112)=i by omega] using h
  by_cases h8 : i<144
  · have h := Check008.cells ⟨i-128,by omega⟩
    simpa only [show 128+(i-128)=i by omega] using h
  by_cases h9 : i<160
  · have h := Check009.cells ⟨i-144,by omega⟩
    simpa only [show 144+(i-144)=i by omega] using h
  by_cases h10 : i<176
  · have h := Check010.cells ⟨i-160,by omega⟩
    simpa only [show 160+(i-160)=i by omega] using h
  by_cases h11 : i<192
  · have h := Check011.cells ⟨i-176,by omega⟩
    simpa only [show 176+(i-176)=i by omega] using h
  by_cases h12 : i<208
  · have h := Check012.cells ⟨i-192,by omega⟩
    simpa only [show 192+(i-192)=i by omega] using h
  by_cases h13 : i<224
  · have h := Check013.cells ⟨i-208,by omega⟩
    simpa only [show 208+(i-208)=i by omega] using h
  by_cases h14 : i<240
  · have h := Check014.cells ⟨i-224,by omega⟩
    simpa only [show 224+(i-224)=i by omega] using h
  by_cases h15 : i<256
  · have h := Check015.cells ⟨i-240,by omega⟩
    simpa only [show 240+(i-240)=i by omega] using h
  by_cases h16 : i<272
  · have h := Check016.cells ⟨i-256,by omega⟩
    simpa only [show 256+(i-256)=i by omega] using h
  by_cases h17 : i<288
  · have h := Check017.cells ⟨i-272,by omega⟩
    simpa only [show 272+(i-272)=i by omega] using h
  by_cases h18 : i<304
  · have h := Check018.cells ⟨i-288,by omega⟩
    simpa only [show 288+(i-288)=i by omega] using h
  by_cases h19 : i<320
  · have h := Check019.cells ⟨i-304,by omega⟩
    simpa only [show 304+(i-304)=i by omega] using h
  by_cases h20 : i<336
  · have h := Check020.cells ⟨i-320,by omega⟩
    simpa only [show 320+(i-320)=i by omega] using h
  by_cases h21 : i<352
  · have h := Check021.cells ⟨i-336,by omega⟩
    simpa only [show 336+(i-336)=i by omega] using h
  by_cases h22 : i<368
  · have h := Check022.cells ⟨i-352,by omega⟩
    simpa only [show 352+(i-352)=i by omega] using h
  by_cases h23 : i<384
  · have h := Check023.cells ⟨i-368,by omega⟩
    simpa only [show 368+(i-368)=i by omega] using h
  by_cases h24 : i<400
  · have h := Check024.cells ⟨i-384,by omega⟩
    simpa only [show 384+(i-384)=i by omega] using h
  by_cases h25 : i<416
  · have h := Check025.cells ⟨i-400,by omega⟩
    simpa only [show 400+(i-400)=i by omega] using h
  by_cases h26 : i<432
  · have h := Check026.cells ⟨i-416,by omega⟩
    simpa only [show 416+(i-416)=i by omega] using h
  by_cases h27 : i<448
  · have h := Check027.cells ⟨i-432,by omega⟩
    simpa only [show 432+(i-432)=i by omega] using h
  by_cases h28 : i<464
  · have h := Check028.cells ⟨i-448,by omega⟩
    simpa only [show 448+(i-448)=i by omega] using h
  by_cases h29 : i<480
  · have h := Check029.cells ⟨i-464,by omega⟩
    simpa only [show 464+(i-464)=i by omega] using h
  by_cases h30 : i<496
  · have h := Check030.cells ⟨i-480,by omega⟩
    simpa only [show 480+(i-480)=i by omega] using h
  by_cases h31 : i<512
  · have h := Check031.cells ⟨i-496,by omega⟩
    simpa only [show 496+(i-496)=i by omega] using h
  omega
end DiskCovering.N24.B14.M23
