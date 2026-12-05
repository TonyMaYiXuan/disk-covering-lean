module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block001
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4401, String.intercalate " " [
  "2s 1km5iyy7cd2l 1 7fl5b7eaoh4z 1 1ehmcnzrd3qn 2 155nu4ep4cfz0 1o lqra5kv3bvis n odqa9nxxn8cz 25 e58vqmv67al0 n 42wedok308cm 7 gx72rayut4d8 13 \
3esqnua4ydln 9 6m8bf2byd7tg v -hjmakmr4beh8 5j 18pjkimand1j 6m8bf2byd7tf 1 0 3 1 14bf88cfjftu 6spc5n8cw79t 1 1 222zxv1ojsc4 50bk24cyk0pq 1 1 2bs9wv700vq0 \
4cby9mhlhw86 1 0 1nn5x7ag6u0ou49 3d6tldtgqao8yywcfwu8 1kmbovnpy764 1 7fl4093f5dnn 1 1ehfft5tugpu 2 155th040mstfs 1o lqrudjx2rykm n odwwphytwdqx 26 \
e59fylx5ndmu n 42w8joyq2u5w 7 gxa9ppoiyt3h 13 3es3hrkmh2tf 8 6m8agtfbmtwg v -hjmaj4smq2zo 5e 18pk6pgq6jyo 6m8agtfbmtwe @18,4 148hffp59bto 6stghvuvh9wk 1 \
1 221y9mj356jw 50e11aa5e584 1 1 2brr2liwevki 4cdatzj7k7sn 1 0 51i6326mflfn51 6qdn6rmxglchxxsovtog 1kmhus1si0pu 1 7fl2papmjqo6 1 1eh8iwzk6osy 2 \
155z3ygbmcf79 1o lqselnitk59m n oe3j7xrjjf16 26 e5a06piwfkbu n 42w2poit32s2 7 gxdgns2mq56g 12 3ergc035rbje 9 6m89inva0d0q v -hjmaj4v41wsf 5j 18pksu4qyqd7 \
6m89inva0d0p @18,4 145jfro8ba92 6sxktosvymiu 1 1 220wl3fbe2k3 50gi07f7unyu 1 1 2br88agefaka 4cene8v2umm6 1 0 kr3kqc00yjpfab qxikr2jpuddzrr6rjaps \
1kmo0mq92ou3 1 7fl1ecjj37zr 1 1eh1m1184syx 2 1564qy5r8wads 1o lqsytr3ptgo8 n oea5rhfuiw52 26 e5aket3sovqg n 42vwvojtdh7n 8 gxgnlpo1iw7g 13 3eqt6iaz4p1y 9 \
6m88kk1lpzuk w -hjmaj4v21wxx 5o 18plexo2z2ht 6m88kk1lpzui @18,4 142l96qli1v1 6t1p522kr97r 1 1 21zuw9psmt5k 50iyyvs9ixy6 1 1 2bqpdxzfyb16 4cfzyeh8vuyj 1 0 \
45c6o0id8gvsbd 5dwijtb562oecr1cpgjk 1kmu6ebcln9l 1 7fl03evnz62v 1 1egup6uoba5o 2 156adxyrmdpbo 1o lqtj1q4ddtve n oegsangtxapq 26 e5b4ms4g98xm n \
42vr1qcv9vfl 7 gxjujpxeje7o 13 3eq618ptd1f8 9 6m87mgck3tn5 v -hjmahn40m0ki 5j 18pm11451slc 6m87mgck3tn4 @18,4 13zmvnclt8dx 6t5tfzo4a2kk 1 1 21yt75dy6jwj \
50lfxbde0a82 1 1 2bq6jk3yw21p 4chcigdr6m9w 1 0 470y2tjgmp8xhbr @2g,1 1kn0c6ytrgr7 1 7fkysgucdwid 1 1egns9rw469p 2 156g11og0u6nb 1o lqu39y8bj0j2 m \
oenexwxmhdd9 24 e5bov08eefla m 42vl7q07ibwd 7 gxn1h6emh49g 12 3epiwbu7negu 9 6m86ohlquiv9 u -hjmaj53tiyze 5g 18pmn1cfyxs5 6m86ohlquiv8 @18,4 13wob3y25aad \
6t9xqhloxvob 1 1 21xrhqf7b90r 50nwvi6ovxvn 1 1 2bpnp4tx4nf6 4cip2ekn9l67 1 0 kiym3x7axjjkx o8kbh5w59c1sldo36kg 1kn6hwix05vg 1 7fkxhjb9kgpq 1 1eggvegyk3h2 \
3 156lo5ho6s0yo 2i lquni1rtu5ax q oeu1kspyncw0 2r e5c933rwpkd5 q 42vfdrfnaw3r 9 gxq8epk5l9lq 18 3eovrn584dn2 a 6m85qizfywn0 11 -hjmaj5aisxz2 6l \
18pn91hjtmrj 6m85qizfywmz @18,4 13tpjiy71bza 6te20jvh5e4b 1 1 21wps0sz9n9i 50qdtg89r41k 1 1 2bp4uo58k5pe 4ck1m91ynffv 1 0 63hd1g5lzpve5l @64,1 \
1kncnlrad8nt 1 7fkw6lpc4pt3 1 1eg9yhu0s04v 2 156rbbxqzdprb 1o lqv7q9u5cak9 n of0oaa3pa3mj 26 e5ctbbu87pmh n 42v9js0tbpcc 8 gxtfbwg65u96 13 3eo8n9mxc4ea 9 \
6m84snp6svnm x -hjmakn6bryt4 5o 18pnuzglsog7 6m84snp6svnl @18,4 13qqkurocse7 6ti6a6hnb801 1 1 21vo20ip99te 50sur5i86xw4 1 1 2bom061v2m6r 4cle5ztqus1d 1 0 \
1o4jxzej0ac0bw5 @8k,1 1knit543ky0v 1 7fkuvp6vb18y 1 1eg31q3hqxab 2 156wyfxh37z7j 1o lqvry46ozcv2 n of7awdul7734 26 e5ddj66rurxa n 42v3px10ykv9 7 \
gxwm9l1dymmm 13 3enlj1a5w189 9 6m83upb6hajl v -hjmahn3rjvl3 5k 18pogzfsixvv 6m83upb6hajk @18,4 13nrf1sl0sqe 6tmajdgdtvx7 1 1 21umbpjsgg6k 50vbom0nsin4 1 \
1 2bo35mjqk0w5 4cmqpmw1e93b 1 0 46wcw5if0lwut89 @4w,1 1knoyqxtcj4v 1 7fktks0955uf 1 1efw4tvztkj7 2 1572lp4bf8tnw 1o lqwc6c8jz2vh n ofdxo3kzpoya 26 \
e5dxre8muhxp n 42uxvyjo6s8p 8 gxzt6ia85buo 13 3emyf74xdgwq 9 6m82wxhtl02x x -hjmaj5a7yz9y 5o 18pp2v5dsxwv 6m82wxhtl02w @18,4 13ks22eeph93 6tqes4rv3szs 1 \
1 21tkl3vo0a2h 50xsltro4vk4 1 1 2bnkb1mswckt 4co3968vsfwp 1 0 17s32iy4f0h6nv 1ch4mybsaio3l6rc6d4w 1knv49o4xuqk 1 7fks9vbwf9pf 1 1efp7zgh7hp5 2 \
15788yem9qb15 1o lqwwefpkp7sy n ofkkffjm4rot 26 e5ehzhpnkmv6 n 42us21uihrky 7 gy303i7v8ouy 13 3embbl5lo1s3 9 6m81z5ss3xjo w -hjmaj5jzvm9o 5k 18ppoqrwmyo5 \
6m81z5ss3xjm @18,4 13hshuy1iyxk 6tuj0gg9jau4 1 1 21siu7hr0na2 5109isrcszy2 1 1 2bn1gfazziqc 4cpfslwbjwyo 1 0 3bteuea5w589m5 @3o,1 1ko19qonyf1b 1 \
7fkqyyvb7oye 1 1efib599ch6b 2 157dw91uxczl7 1o lqxgmj4o1m5z n ofr77v5wn20r 26 e5f27l4qx187 n 42um85mktwfk 8 gy670depysyn 13 3elo88tu2wak 9 6m811ftj7g1t x \
-hjmaj5fee5b7 5o 18pqala4hlby 6m811ftj7g1s @18,4 13esqdrrq9us 6tyn8chrill2 1 1 21rh30dgk7lh 512qfiztdt5s 1 1 2bmilrk9pfkn 4cqsbxue77wn 1 0 pjndz0r0jfz9l7 \
@3o,1 1ko7f4lyq0pe 1 7fkpo2wykfrc 1 1efbectx3tbn 3 157jjjsmovoc1 2h lqy0uhz79jm3 q ofxtzx3xrn1d 2r e5fmfjza4yob q 42ugeb6qsewd 8 gy9dxb9ppw3c 18 \
3el154nud131 a 6m803pyp7skx z -hjmahnidsoox 6h 18pqwfp7o0fs 6m803pyp7skv @18,4 13bsrl79dw5c 6u2rfswjftvw 1 1 21qfbii7oeo6 5157c0h5g6lq 1 1 2blzr2ejxy1t \
4cs4v6358vk9 1 0 3qlocso1i6u2zn @8k,1 1kodki7u53rq 1 7fkod6vpnx7r 1 1ef4hj2bkpsf 2 157p6x6ktdk1q 1o lqyl2ldagv1n n og4gul0rznq5 26 e5g6nnddca3v n \
42uakfwfbxaa 8 gycktwuavwaj 12 3eke2bnni106 9 6m7z63fzfxf0 x -hjmahnj9e1kl 5o 18pri7y7n9cr 6m7z63fzfxey @18,4 138slfjk29aw 6u6vmtorp0wj 1 1 21pdjpvfdfwp \
517o897gkxq8 1 1 2blgwbtskvu4 4ctheamm7dxf 1 0 45g6qq1s0c75zvp @2g,1 1kojpu4f5vmj 1 7fkn2b24s60t 1 1eexkpiiih2y 2 157uubxx5mdz9 1o lqz5aoqxmxyw n \
ogb3qd4la98g 26 e5gqvqr0id14 n 42u4ql2wcueo 7 gyfrqdlpvtd5 13 3ejqzsazzwtk 9 6m7y8inif4vm w -hjmahnnmm88d 5k 18ps3z2ma8s2 6m7y8inif4vk @18,4 135s7v32hxpe \
6uazteumo4bg 1 1 21obrmgimacp 51a5496ucu1a 1 1 2bky1jtxi1bu 4cutxbgul86j 1 0 4521jemqg3ijenf @18,1 1kopv7gngppd 1 7fklresapfqy 1 1eeqnsniojfs 2 \
1580huyicuf18 1o lqzpj2fpg5k6 n oghqqndn3hf1 26 e5hb44fsbkme n 42tywnr2ncbz 8 gyiym8mjnp8n 13 3ej3xm00yfah 9 6m7xb387zi0l w -hjmal1u3s15d 5o 18pspmpls3xg \
6m7xb387zi0k @18,4 132rmu3k9m7b 6uf3zkeaqybv 1 1 21n9z88wcokr 51cm00fecl2t 1 1 2bkf6qewl5ne 4cw6g8lvwuny 1 0 1okdmgks6mne4mv 2oy99wnkl1c76diocq9s \
1kow0cta6g2x 1 7fkkgk22x24v 1 1eejr32ug8fe 2 158659kdjvua9 1o lr09qvf781ve n ogodl9fnkhwd 26 e5hvbxfa3gxm n 42tt2wup41zb 7 gym5iwrv8a0x 13 3eigvij2nci1 8 \
6m7wdi8lqj1b w -hjmahnndu2xt 5f 18ptbdy3u1bs 6m7wdi8lqj1a @18,4 12zquau5fvic 6uj85abyb9ns 1 1 21m86j7zh4ka 51f2vix84ugj 1 1 2bjwbvknpyn0 4cxiz21roows 1 0 \
11915e37w1w84ff @c8,1 1kp25me02ryg 1 7fkj5oabzu1d 1 1eecu72167jl 2 158bsuzx7oeux 1n lr0tz7wd6e3h n ogv0ne61t9lw 25 e5ifk9wg1t5p n 42tn90srp6r2 8 \
gypcek4q8v0t 13 3ehttv45meep 8 6m7vg5ukqee2 x -hjmaknzzbi8q 5i 18ptwzlrz4jy 6m7vg5ukqee1 @18,4 12wpu7ja8pa3 6uncaknrqpjz 1 1 21l6djd6uvlf 51hjqsofa7u2 1 \
1 2bjdgzb4s4ux 4cyvhrsjf5m4 1 0 c7ke8hbb5f9m89 @64,1 1kp8arh25zjp 1 7fkhutbj5ver 1 1ee5xedzcop5 2 158hgf8ijk4ja 1o lr1e7b6hgid0 n oh1nnmnpmbrs 26 \
e5izsd6kbxf8 n 42thf7uwe0f8 8 gysjahqllyat 13 3eh6sebbu754 9 6m7uiry6z9st x -hjmaknyidrpu 5p 18puim8e95xb 6m7uiry6z9sr @18,4 12tomieqosn7 6urgffdxets9 1 \
1 21k4k8nxby4s 51k0ltp3d8x3 1 1 2bium1m9nbl4 4d080du8mmnn 1 0 1p0gk82kbka9ltp @9s,1 1kpefuuvfedw 1 7fkgjykemdxd 1 1edz0lxrstvf 2 158n40uj2fufk 1o \
lr1yfeg06qvd n oh8aozdjy382 26 e5jk0gg325xl n 42tblfduvbtb 8 gyvq6ajmsvdp 13 3egjr7552wqp 9 6m7tlfrvn4x8 x -hjmaknzajdze 5o 18pv47qji5jq 6m7tlfrvn4x7 \
@18,4 12qn75nm8m0e 6uvkjuilp2n7 1 1 21j2qn3lp3pf 51mhglzbyfh4 1 1 2bibr2i074te 4d1kiw6wth37 1 0 3e2y8wuk42wjjb3 @3o,1 1kpkkv5i4ld9 1 7fkf94bjimyo 1 \
1eds3v9mqlt0 2 158srmjy7hrc2 1o lr2ind4d67ad n ohexpyauezan 26 e5k48f4g1mcl n 42t5rop1x0k2 7 gyyx261gf9w2 12 3efwq83e442h 9 6m7so3pnwg5b w -hjmaj62v99v2 \
5k 18pvpt5rn4fx 6m7so3pnwg5a @18,4 12nlk3gbf5xg 6uzonu1yysyj 1 1 21i0wqnmpusl 51oyb5j8m7bs 1 1 2bhsw1yab595 4d2x1auli15c 1 0 fjq3s4d1p3c3r3 \
dgradj9ux6ozvvldrncw 1kpqpv4ucp3w 1 7fkdy9zrtkbj 1 1edl7395jnu9 2 158yfawsr5b3f 1o lr32vgcj6c3m n ohlktjgrgmoe 26 e5kogicm1r5u n 42szxx5pbrtx 7 \
gz23xp925h69 13 3ef9pk5y9sud 9 6m7rquzd79vb v -hjmaj66tsm7f 5k 18pwbcf1nuc8 6m7rquzd79va @18,4 12kjp9yjgksy 6v3sre07la34 1 1 21gz2jbf4gpj 51rf5gcwwycs 1 \
1 2bha0zz1uwbh 4d49jltc6m8q 1 0 n29bzgbe4o6mj je1us4ppt2fu2pc2jnk 1kpwus0o6fdi 1 7fkcng6cdm5b 1 1edead16d208 2 15942zcphjflp 1o lr3n3ey9mt3v n \
ohs7wqfs9wk3 26 e5l8ogyci863 n 42su47ey6bpm 8 gz5atb7gajnv 13 3eemp4c8zu8q 9 6m7qtmcp22jc x -hjmahnz4r5q8 5o 18pwwvlpo00a 6m7qtmcp22jb @18,4 12hhmnb9wd94 \
6v7wuidhxnwv 1 1 21fx812dlxhd 51tvziggf0hr 1 1 2bgr5wk8pw50 4d5m1t36diyn 1 0 10yga78z9s2ps1r @3o,1 1kq2zpzp1yv7 1 7fkbclzb71md 1 1ed7djw0rfno 2 \
1599qrqni21jf 1o lr47bmq6fivx n ohyv42cn43l2 26 e5lswoq9axy5 n 42soafhq7c6a 7 gz8hodbdj6mk 13 3edzp1509iiw 9 6m7pwioezi2o v -hjmaj6c48h7o 5j 18pxibkk0wyn \
6m7pwioezi2n @18,4 12efc5ms7gv7 6vc0x760d0uz 1 1 21evd7vwtzqt 51wctbtyonql 1 1 2bg8arpsrljw 4d6yjwo5l12l 1 0 1nwsv3l2z6mkeb @h4,1 1kq94i2y116v 1 \
7fka1svvsthh 1 1ed0gvochp3z 2 159fehn49oeme 1o lr4rjgoyx5lz n oi5i7zgkv6ku 27 e5md4ip1sko7 n 42sigs0cmdnc 7 gzbojx7fufip 13 3edcp30t2k24 9 6m7ozbvdc1dx v \
-hjmag5xfh73q 5l 18py3tk6saiz 6m7ozbvdc1dw @18,4 12bctr0ldz5o 6vg4zgdx8bvy 1 1 21dti3rff4lw 51ytmwhja45c 1 1 2bfpflfnvg3n 4d8b1wkbbdis 1 0 \
24iqwswby1lajcx @2g,1 1kqle44oh4qi 1 7fk7g5uwmbgb 1 1ecmnc27obar 2 159qq7zurvrcp 1o lr5vzrj0dtm1 n oiisqq4j68i6 26 e5nhktj398o9 n 42s6tbu1pss1 8 \
gzi29l0pi6cp 12 3ec2q73wxcj6 8 6m7n5bhqjjl2 x -hjmahocg9sbi 5j 18pzaky10x6h 6m7n5bhqjjl1 @18,4 128a3djhkmgq 6vk91a1ewghm 1 1 21crmoobyjju 521ag8f9rjub 1 \
1 2bf6kdprwu18 4d9njsrp2sfn 1 0 10neb1la244s7or @18,1 1kqxnjdn7q94 1 7fk4ujoopalh 1 1ec8ttbsm30r 2 15a223ugsu9r4 1o lr70g29lhk6j n oiw3dxx11t0l 26 \
e5om149ocz8r n 42rv5xjbktt0 8 gzofypp3zlky 12 3eassdjq06cy 9 6m7lbhz6b2wc x -hjmaj6qxknfv 5o 18q0h7usfnkk 6m7lbhz6b2wa @18,4 1223yi7un8pj 6vsh3mnu273l 1 \
1 21anuxjx2opd 5268265mmrup 1 1 2be4ttyi9mjr 4dccja4apm2h 1 0 ie901zje1j9xnv @7c,1 1kr9wqfqbm32 1 7fk28ynvog7y 1 1ebv0d1rbn6w 2 15ade3wkqn8h7 1o \
lr84w8au1l4h n oj9e44f8mqb2 26 e5pqhaawx06p n 42rjimfxcxwx 8 gzutnirzcydn 13 3e9ivksow557 9 6m7jhtp7077p x -hjmaj6s7n68w 5p 18q1nrcd9mab 6m7jhtp7077o \
@18,4 11vwx3ur7gcw 6w0p492onbh9 1 1 218k1ydw6ltq 52b5n51tqlz7 1 1 2bd334fisf3h 4df1icqaiulg 1 0 kv9p34p0i04h3 f5cp686lac14dd1jzls 1krm5qphgfs5 2 \
7fjznehsms5o 1 1ebh6xnaywsl 3 15aoq9gulrbb1 2i lr99ce8yz43l q ojmoysetmzzv 37 e5quxg91uj5t q 42r7vd7ywvei 8 h017bspffgl7 17 3e88zubwc2uw a 6m7hoca2gg3g z \
-hjmaj6znb15t 6t 18q2u6d0x3um 6m7hoca2gg3f @18,4 11poyqadw7ck 6w8x35bdfd4x 1 1 216g7r1gpzrt 52g3754nihgg 1 1 2bc1c94cf2tv 4dhqh0m0jhjh 1 0 9pqltcsq7qmcvx \
@3o,1 1kryell0au5v 1 7fjx1uvtrm8y 1 1eb3dhk1n0yi 3 15b02ltp004zv 2h lradsop2ndrs q ojzzzgbi3dk6 2r e5rzdqp5isu0 q 42qw84jx6qsw 9 h07kzbzygd9h 18 \
3e6z57ltcow3 a 6m7fv3bk6mcf 11 -hjmakph96j2a 6m 18q40fvcqovp 6m7fv3bk6mcd @18,4 11jg2wztsywo 6wh50bfb4ccv 1 1 214ccbdtjxsr 52l0q6ewcylz 1 1 2bazl80i2vzq \
4dkff9rss5cm 1 0 6yu8g4ryjner6y9 @3o,1 1ksan6vx01ji 1 7fjugcpww6wc 1 1eapk5huykt4 2 15bbf13qm6cvt 1o lrbi8ptskbmf n okdb1ko028vk 26 e5t3trtvfqon n \
42qkl0ext487 7 h0dymr82brer 13 3e5pbk2yiipc 9 6m7e1xyukcvt v -hjmaj7b9cl8j 5k 18q56n0lmq1b 6m7e1xyukcvs @18,4 11d6972nic1e 6wpcvrfweq9g 1 1 2128fna4ytox \
52py88xcnqva 1 1 2b9xu13iojv8 4dn4d47z93e6 1 0 15m2rdtyugm0qoh @jk,1 1ksmvo71ba2d 1 7fjruutgmv6j 1 1eabqr67qsta 2 15bmroh4n71i3 1p lrcmp02bzqiz n \
okqmb7sixmsf 27 e5u8a22ev5l7 n 42q8xvi3vx3c 8 h0kc98atvxrc 12 3e4fj1q3j967 9 6m7c92ok3xc6 x -hjmakpszcdn3 5p 18q6cnm3iu3k 6m7c92ok3xc5 @18,4 116vh38hgc2v \
6wxkphejxgv7 1 1 2104hqlko7w3 52uvpcosrosp 1 1 2b8w2ocx46pi 4dptajyvy7zq 1 0 e0m7abepi0xb545 @18,1 1ksz3ujnclby 1 7fjp9enpw9jj 1 1e9xxigf004z 2 \
15by4dh6ptul3 1o lrdr4wd7e0ai n ol3xkstlvtkh 27 e5vcpyda9fcq n 42pxawg561wd 7 h0qpvsu7pgp2 12 3e35rgzyltxy 9 6m7ag9dgd7z1 v -hjmahp9ukaj1 5l 18q7imwhmc3r \
6m7ag9dgd7z0 @18,4 110jq3sjpgos 6x5shhco9z4t 1 1 20y0il79srkg 52zt5hq10s50 1 1 2b7ub5s89bos 4dsi7l0uv2f2 1 0 763o8e7kahehs9 @b0,1 1ktbbyazemxt 1 \
7fjmnygreg8f 1 1e9k45wc7sxo 3 15c9hbvktjv8w 2i lrevl6e9lglz r olh93fpt9qov 2t e5wh68ecgvo7 r 42plnvag5gvu 9 h0x3h7pgjprl 19 3e1w12v28r05 a 6m78nrqnuj9y \
12 -hjmaj7wnorfm 6q 18q8oelnl9zk 6m78nrqnuj9x @18,4 10u6zqn7145i 6xe07rbo051i 1 1 20vwi6ycw2p2 534qko1tq5u5 1 1 2b6sjhcyywu1 4dv747e7ysx3 1 0 \
2c19uevlixx8sn @18,1 1ktnjtw9tz1l 1 7fjk2jf8lakz 1 1e96avsyi3ru 2 15ckuehu61env 1o lrg01boxdgmf n olukp1titm6f 27 e5xlmdp08von n 42pa0xc9azje 7 \
h13h2b0xzq66 12 3e0mbpa039d7 8 6m76vfaw6d6k v -hjmaj82nka6l 5g 18q9u2wpdbfa 6m76vfaw6d6j @18,4 10nt9h9f88c1 6xm7wbcxmbmo 1 1 20tsgjpxwm2z 539nyvoz642s 1 \
1 2b5qrn2o3ayx 4dxw0f3b88q4 1 0 o1ze4e7iyzu9mv @64,1 1ktzripuvbw6 1 7fjhh58hncsp 1 1e8shmljyahs 2 15cw7mmpci429 1o lrh4hgv91lvm n om7wf5xu3xo3 26 \
e5yq2ivbx0xu n 42oye19ruqm0 8 h19umv9w2hh8 13 3dzcndpff1wy 9 6m7539o71fu1 w -hjmaj86li5o4 5o 18qazms1secv 6m7539o71ftz @18,4 10heisocqrnf 6xufj5hvld2b 1 \
1 20rodnd47ldt 53elc4o9m2b8 1 1 2b4ozmwug9nm 4e0kw84glu2e 1 0 c9g0wkx2v2qlh5 @8k,1 1kubyzdqqqm6 1 7fjevs75ww7i 1 1e8eofuusvwl 3 15d7kyzkjg8ii 2i \
lri8xhb3dfeq q oml889gaxr9f 2r e5zuijb68ugy q 42omr8ernmfv 9 h1g873yzczfk 17 3dy302m86ic3 9 6m73b9878zng 11 -hjmahpvysyhv 6g 18qc539hzr3t 6m73b9878znf \
@18,4 10ayr5gpgkk6 6y2n49rwckow 1 1 20pk9hqykv37 53jiof0halaj 1 1 2b3n7gv0uz4l 4e39rmi01o6p 1 0 3xbi2cu3gusq30v @64,1 1kuo6aof9nkf 1 7fjcafpxqusj 1 \
1e80v8fbor74 2 15diyi60weeri 1p lrjddm8xsmuo n omyk7e24lbgw 27 e60yyo90o1ww n 42ob4g3lexk4 7 h1mlqm2s8u4x 13 3dwtduyrbmlk 8 6m71jh75q67o v -hjmahq155er9 \
5f 18qdae9rwqyj 6m71jh75q67n @18,4 104hxzq8o4pm 6yauno8e9r3i 1 1 20ng42qj6sh7 53ofzqqeff40 1 1 2b2lf4wq408i 4e5ymm89hhcq 1 0 1yeyvdn1qjj26jv @3o,1 \
1kv0dgm9kagt 1 7fj9p3sr3w9r 1 1e7n20an3iyi 2 15duc86i0ejvm 1p lrkhtvpqgu1b n onbwck8z30eh 27 e623exptc93j n 42nzhobzhglc 7 h1sz9dk86cxw 13 3dvjsqpubpxu 9 \
6m6zrxl50bcl v -hjmaj8x67rhq 5k 18qefjsua25u 6m6zrxl50bck @18,4 zy02r365lgg 6yj25cwrp65x 1 1 20lbxe6vm5k4 53tda3ut7f7v 1 1 2b1jmn1gzce3 4e8nh7bkumvf 1 0 \
du6mgdg6q9vmt9 @3o,1 1kvckeejs8mh 1 7fj73t11ig0y 1 1e798umzw9ky 2 15e5q2f0esesd 1p lrlma0f16rpw n onp8kpvx9rnt 27 e637v2f426s4 n 42nnuzs3re78 7 \
h1zcrtjpqhuc 13 3dua8mu1uaom 9 6m6y0j4wyhtr v -hjmaj95pc11r 5k 18qfklymi70t 6m6y0j4wyhtq @18,4 zrh4unkcbox 6yr9lbuexl4n 1 1 20j7pfz0u0yv 53yajiehsmgx 1 1 \
2b0htz8s8dhs 4ebcbdsa253t 1 0 bh4p86vcj9vn29 @180,1 1kw0xobpevrl 1 7fj1xacmukkg 1 1e6hmnkwrztr 2 15esi66ci8ws2 1o lrnv64so9yzb n oofxd1xw2agu 26 \
e65gr6sr5e1j n 42n0ltnj3m4l 8 h2c3rbxwmvpt 12 3drr7j0natex 8 6m6ui8xxc3ks x -hjmahqy5nku0 5j 18qhue37ir37 6m6ui8xxc3kr @18,4 zkx3p0ph4yk 6yzgzl2q88my 1 1 \
20h3g7xz7nux 5437rye8c758 1 1 2azg15i6lvvp 4ee155mp0nhc 1 0 yh0pnroq4epuir @2g,1 1kwpa8o0l1bc 1 7fiwqusl6gvv 1 1e5q0ihzjkve 2 15ffaxdz2103o 1p \
lrq42dausgph n op6mp0jpvnll 27 e67pnfaxnvrp n 42mdctpqa132 8 h2ouoinisjki 12 3dp8anpozlsa 9 6m6r0rfvcma5 x -hjmahrh02q4o 5p 18qk3nj47b1d 6m6r0rfvcma4 \
@18,4 z7pp5sge9os 6zfvmykxtn9t 1 1 20cutxw9vgbq 54d25yszqx8q 1 1 2axcf05bmhnr 4ejerhhzrhs2 1 0 6t84e40qzj2vb9 @9s,1 1kxdm3g58lnv 1 7firkicykozh 1 \
1e4yefeljlle 2 15g24c2l2ui5a 1o lrscypwg2b15 n opxckmhxu45q 27 e69yjrwixq3d n 42lq3zyyll5b 8 h31ljds1hqk7 13 3dmpi0lzmizo 9 6m6nk2kovtzm x -hjmajai2z5yf \
5p 18qmcebr4efg 6m6nk2kovtzk @18,4 yudq2z2pe3s 6zwa3hqjp1mp 1 1 208m2ixias44 54mwg59c41l1 1 1 2av8s6v1nesk 4eosc704570y 1 0 dry7vz4dg91c0t @3o,1 \
1ky1x5wtjw65 1 7fime9n2xym1 1 1e46shgo4uyt 2 15goybmxeofwn 1p lruluxbl6llg n oqo2wultyexh 27 e6c7fzbo20no n 42l2vf31w0vv 7 h3eccce6qv5g 13 3dk6tifudl1v 8 \
6m6k432cad61 v -hjmajb4qr6od 5f 18qokolmksev 6m6k432cad60 @18,4 ygx14iyx640 70cod6uodxhv 1 1 204d5xx5acag 54wqmhxhqh66 1 1 2at54pji17dv 4eu5va7p22ex 1 0 \
229mw0u8hm99kuz @8k,1 1kyq7hgzn156 1 7fih84cbnsye 1 1e3f6n3nfcbt 2 15hbsxelchus6 1o lrwur45v2xep n oretr8mgl7im 27 e6egc65xycgx n 42kfn1qbh9hj 7 \
h3r33721vqyy 12 3dho96e103i5 9 6m6gouh49q69 v -hjmajbojvl91 5k 18qqshcciwjh 6m6gouh49q68 @18,4 y3bgo27cx8m 70t2g28frop0 1 1 200445qdmh54 556kp0zojmxz 1 1 \
2ar1gk2tuom2 4ezjcr7d8phv 1 0 13ho7xzzkjmnhv7 @8k,1 1kzeh0rbl9y5 1 7fic22rejr8p 1 1e2nkxwxg99p 2 15hyo42wh8lir 1p lrz3n5qznvc5 n os5l29y4xe1z 27 \
e6gp87r2jaed n 42jsex8yxnwk 8 h43ts5ct1z5s 12 3df5syogkqux 9 6m6dab4xsa92 w -hjmahtf8p8lg 5o 18qsztmvv1jq 6m6dab4xsa90 @18,4 xpkus1uc2bs 719gc46x1mwh 1 1 \
1zvux583zboa 55genqm43gsv 1 1 2aoxrqd5wuqz 4f4wsm1ra0m4 1 0 g99zdvbnzg9u7r @x0,1 1l02pulgz1j8 2 7fi6w4avpfqq 1 1e1vzaq47dls 3 15iljybi13yla 2j \
ls1cjbe3hku4 q oswcx2ipgt96 38 e6iy4de6czwc q 42j56yyojfp7 9 h4gkes8x29ja 17 3dcngxzpjoos a 6m69wk8z5ixe 10 -hjmahtylvcnw 6x 18qv6neq8v92 6m69wk8z5ixd \
@18,4 xbp16ye1j5q 71pu1d16r3gp 1 1 1zrlkv8ysx9h 55q8imyzkgm9 1 1 2amu28amqv6h 4faa6uthl7bx 1 0 3kdosvfxon6d0xr @3o,1 1l0qxxm5ob0g 1 7fi1q99gemql 1 \
1e14dr4hyevk 2 15j8getu88tmz 1o ls3lfgf81zhp n otn5a3vf4te8 27 e6l70ifaxejx n 42ihz87ky8gm 8 h4tazbb95lr8 12 3da592jqvtig 8 6m66jk57wnwr x -hjmahungfeyh \
5k 18qxczqswt6y 6m66jk57wnwq @18,4 wxnta8ywhqg 7267jt2arf6n 1 1 1znc3ana79fs 56029q8hrp8p 1 1 2akqc1rclyek 4ffnjhl6fsum 1 0 3i9gcapbva87fi1 @18,1 \
1l23bworaagu 1 7fhret5aml4e 1",
  "1dzl6x4mwzsd 2 15kib8213zqhk 1p ls837t7yr4fq n ov4rkjrv23c7 27 e6posv81mjhy n 42h7kbzdt81l 7 h5irxup1dj7z 12 3d555rov3klv 8 6m5zvtpch4qr v \
-hjmajevgknkk 5f 18r1o76v5bm8 6m5zvtpch4qp @18,4 wjh01ct7093 72mkvglaa250 1 1 1zj2ge93u9r8 569vx0kt4vio 1 1 2aiml6nfhe16 4fl0uiffxogc 1 0 6nb7z42wbz8prx \
1olesowqd5c4hhg67yf4 1l3fmve2leht 1 7fhh3r0f75a2 1 1dy20j5fj2vo 3 15ls8ha4jk1d7 2j lsckzyo63kdw r owmfupa2i4db 2u e6u6l0o8yzg4 r 42fx6b9ed46k 9 \
h688o6zghbpz 19 3d05iwtdcg4c a 6m5tb06wby7n 12 -hjmajggit118 6q 18r5xic0kech 6m5tb06wby7m @18,4 vqlrb6vprym 73jayfcxct5d 1 1 1zaiqhdzlcvv 56tiw76j90d7 1 1 \
2aef1ea2s6e1 4fvrbqm4ihxw 1 0 5ecph9yn96m29 17mm69alv2ehmo305q8 1l4rutxa6t04 1 7fh6t2uz7pls 1 1dwiul8vkmke 2 15n286ncax3gf 1p lsh2rwl5nzj9 n oy464qnqq469 \
28 e6yocyl8jelh n 42emt62nkizk 7 h6xp6cmnwcs1 12 3cv6cflwppw1 8 6m5mt37vvv2g v -hjmahywss46s 5g 18ra4xfswhfi 6m5mt37vvv2e @18,4 ux1hqalhncq 74g0abs0emiz 1 \
1 1z1yev62501k 57d5g85dzntj 1 1 2aa7eubavuiy 4g6hmjyd1rlu 1 0 fxld3v3ztdknr 3sc6ak1nbl0a3c9dzwg 1l63zwpdmonn 1 7fgwirsnf7st 1 1duzoymvojcu 2 15ocagceus9h1 \
1q lslkk0ywzr2a n ozlyjk2atcah 28 e73652yzv64i n 42dcgsdxaqlk 7 h7n5fpbl218z 11 3cq7me75vvt1 8 6m5ge7ap6c9j v -hjmajjummh5m 5g 18readllpiee 6m5ge7ap6c9i \
@18,4 u2q58brq0tc 75cov8a5bf01 1 1 1ytdh9yx1puv 57wrl4ufj6g7 1 1 2a5zphvphwie 4gh7qz0wrpjb 1 0 22kjj48erls523t @8k,1 1l7g1zqi39f5 1 7fgm8upt1paf 1 \
1dtgjs611g8j 2 15pmf6it3jewq 1p lsq2bxknsp88 n p13synrvhozu 27 e77nwzkqo4ag n 42c25a9bgqcr 7 h8clgw4mb6gz 11 3cl9clv9gbkk 8 6m5a2765c20e v -hjmajlwtr6bz \
5f 18ridy8d3bew 6m5a2765c20c @18,4 t7ld7wg05kw 769cp7anhasm 1 1 1ykrxg17jry5 58gdaymk6cjd 1 1 2a1rxc3rqwbf 4grxp0egf1jo 1 0 xdjbecclbydlrr @c8,1 \
1la3xa5tywmc 1 7fg1q5xcwi2a 1 1dqeaomp1yvq 3 15s6w3mwwxod1 2k lsz1vc8vik1r q p43nxlw4s6sj 2u e7gnge8ydz3z q 429hku2br4lj 9 h9rguelgf9w1 17 3cbe5makpxxj a \
6m4xmw1q762w 11 -hjmai6v1yuug 6n 18rqffu0gh9k 6m4xmw1q762u 2 0 3 1 sbkgcnup6rf 775zsb8ju65i 1 1 1yc5r3gilfur 58zylquid9qp 1 1 29xk2c3u4lac 4h2ngonm9ckf 1 \
0 puwdftauj82zx 7r7xwuooq0z4tvqff28 1lcrgv2367zq 1 7ffh8zlji0gp 1 1dnc363i2ddu 2 15urn3dy4dxnc 1q lt81ehr5mn9y n p73r7w9ww3rl 28 e7pmzjr8i2c6 n \
426x3pjleyzx 7 hb6bacciv107 11 3c1kr388vvuy 8 6m4lj7rz90y8 v -hjmaibz8j5qx 5g 18ry9d3kied7 6m4lj7rz90y6 @2g,4 qgh4vyua1bf 78z7q7j6wprx 1 1 1xuvhq2ich1s \
5a33yc002lry 1 1 29p43pwprx3u 4ho2h02x9qu3 1 0 22xicfiz1fghkt9 @8k,1 1lfeoqnjc564 1 7fewtc1h96y5 1 1dk9xah58nql 2 15xco5s3oek3j 1p lth0x8bwq6o2 n \
pa42tjjbkaqo 28 e7ymiabzllqa n 424cpy5xm7y8 8 hcl4szwz9rm2 12 3brt4hbuxtmh 9 6m49r1sc3ar9 w -hjmaii0ywha1 5p 18s5vt34cak7 6m49r1sc3ar8 @18,4 ogjrct70zgq \
7ascpgcioy9z 1 1 1xdimvnxq6tg 5b67n71k3g28 1 1 29gntg6hqo3f 4i9gs1uesutp 1 0 ee1g18rc5jxlsp @ic,1 1lko5j0p9zaj 1 7fds2lkn575p 1 1de5qisac0um 2 \
162jkmk0oiiiw 1q ltyzx7qss1s8 n pg5f3ofjzkl5 29 e8gli9qvngug n 41z88kn60h6f 8 hfep2zjurjpy 11 3b8f512ks2dm 8 6m3n4vdcogg1 w -hjmahd784uk8 5l 18skii77q9z4 \
6m3n4vdcogfz @18,4 mahhd4e6s0v 7cleqkqeweok 1 1 1ww347namuln 5c99omn9sney 1 1 29877br5ti3i 4iuudygkvysz 1 0 yak07exdgbxye3 @4w,1 1lpwc2jfnal2 1 \
7fcnhy23dfcj 1 1d81qd2vetd5 2 167rlvc8scaqw 1r lugyvajbl1k3 n pm7p7mfi05cu 2a e8ykgcjeggmb n 41u44o0c9ii3 8 hi85omn8clbq 11 3ap83gwupl72 8 6m31rskdiybc w \
-hjmahgx51nqz 5l 18sybwztbtmc 6m31rskdiyba @18,4 h6j9otc777b 7g7a0jsta1lu 1 1 1vwztned6quo 5ef8uduvqi6n 1 1 28r8ypu3jh3h 4k1jiu5lzc6d 1 0 7zlmcdz34ylcj9 \
@jk,1 1m08vsyystlu 1 7faeuw6we5y2 1 1cvua5j6msf1 2 16ib3wzjrm4ww 1r lvgwkrml3vak n pyf4c0xqq8w3 2b e9yi5tmnzacs n 41jx1dbxjwol 7 hnurxa18bfgx 11 \
39neeymnwfno 8 6m1yqenzp0bt v -hjmakn40lu4z 5i 18tnkl8bpt8y 6m1yqenzp0br @18,4 9qp831jta3s 7jstoanhvwt8 1 1 1uxl1qvpx1tp 5gl1hxl7kbtx 1 1 28a9c9kkffjf \
4l85wmoppxdp 1 0 cghg4dauh1q9 ojgz0q7sq3nf01ou8 1mkiz01pm2kl 1 7f5zlxawpx5o 1 1c7hogiaj7tm 2 173s2mmt1o2wc 1u lxgr15308aos n qn5ntvi13mjh 2e ebycm7333pr0 \
n 40zndwfwwddz 7 hz2t1085qitl z 37lxv2m5rbb0 8 6m06x62l5v4x v -hjmaizl36lkg 5k 18ust4ozus3u 6m06x62l5v4w @18,4 0 0 0 1 1sxqm1u9z6a6 5kw3jky6pztv 1 1 \
27c5r6eek3wz 4nl6iu0fwq8m 1 0 xq5jzzs8zyt5r @h4,1 1mugnz9w31tc 1 7f3szyrgsu0x 1 1bvcjpvq205u 2 17epooueocxrg 1u lygnp75vvz5z n qzoycdc4rl3c 2e \
ecy9a95yre87 n 40pktuu4lw5b 7 i4o82aj22d0p z 36m9gxkxfxou 8 6lzhw5vgsbd1 u -hjmakkwoh5wv 5k 18v8z4gsua0g 6lzhw5vgsbcz @18,8 1otem65kmx4n 5tg4bo09owof 1 1 \
25ffvwakrt1l 4sabw6t10x8r 1 0 6nzrnzwtioy41e9 @b0,1 1n49jw9pk7kf 1 7f1n2d9ept0w 1 1bj87si5v907 3 17ps5cnnzvqur 2s lzgjx7lavbke r rccd9i102goa 36 \
edy5i9ldqqmm r 40fjsk0cwvc0 8 ia98vrg4k5cv 14 35n9d5lhqqex 8 6lyxa4hif6v6 z -hjmais17nxdj 6j 18vmabogqsp7 6lyxa4hif6v5 @18,8 1mojw0c703oz 5xp40tw065q2 1 1 \
24gsstgofeup 4umh2175jjrz 1 0 175o0odo73hhh @eo,1 1n947u8z26bx 1 7f0kcohnyqpx 1 1bd6cnj0109b 2 17vd84khdbghu 1v lzyhv189yv4l n ripnglfkz8kk 2g \
eeg3g38cua6t n 40ajudg95gru 7 id1lyub6h6tj y 35607gzuwzmv 6 6lyolh5g33lv u -hjmakd62qq80 5a 18vrw76c9kzz 6lyolh5g33lu @18,8 1khm1bxoyham 61xfvtlxq431 1 1 \
23hydu6uicxo 4wyc4szftmk5 1 0 t5qyk6b4edlhb 1w635a0tnsi51o4ozy8 1ndxpfynvj7d 1 7ezht2w41np6 1 1b74owfu69vh 2 180zjkshfzi3c 1w m0gfo6feesqn n rp3zwej2h5ao \
2h eey198fha7sv n 405k9xnkq9ub 8 iftvixojdazi y 34owv630zwdz 7 6lygyy43ffh7 w -hjmak89ssljn 5l 18vwtg2abm5v 6lygyy43ffh6 @18,8 1jd9xv0blqm3 641d0lvwkhdw 1 \
1 230gaeaoqp33 4y45y74p57rr 1 0 2l17sublro7l0br @9s,1 1niq11xrdkmh 1 7eyffk1dui97 1 1b138j91h93t 2 186n43wajsixq 1x m0ydcllyfgfy n rvjf12vfzuz5 2j \
effyxnm1avi6 n 400l37hxo8y5 7 iim1k25d8hdr y 347z9cijabgn 6 6lyae2j0irxp u -hjmak1ek1c5i 5c 18w12df6fwiz 6lyae2j0irxn @18,8 1i8b8j5eammw 6654cx8ilzkk 1 1 \
22iw6wh8tgds 4z9xbe45ifte 1 0 4bw4i678whnslo7 @4w,1 1nnh6xo4k9nx 1 7exd84517x1u 1 1av1znliiniw 2 18cby17c4xzcf 1x m1gavyf6rhkt n s1zx70o6lb06 2j \
efxwh0f9mwn1 n 3zvma8ufslw6 7 ile42myylqha y 33r7b3etmqtg 7 6ly4uaggzo69 v -hjmai1moopxa 5i 18w4ncamd5vp 6ly4uaggzo68 @18,8 1h2odvb0sir9 688pyqmcrn6f 1 1 \
221a1881x5e8 50fm97yl5q5q 1 0 bfd7ke3vhhk1u7 @7c,1 1npucebu8qel 1 7ewu6nn9tuw4 1 1as1fxwgqadg 2 18f6u8473wp5i 1x m1p9lype6ykp n s58l58nbntqz 2j \
eg6v70ph2dmx n 3zt50uk2tlaj 7 ims404ft2rhb x 33ivfhoi4wxz 6 6ly2g8tn65ir u -hjmajm18jr4h 5c 18w66vwmssfl 6ly2g8tn65iq @18,8 1fwbom0z1c11 6ac5w03w7cuw 1 1 \
21jlr75umo1v 51l8sib7chzo 1 0 4dvk5qjwx1q639 @1nw,1 1ns77jui8lva 1 7ewb6pre4kcg 1 1ap0y3ric6xt 2 18i21x0ra80zw 1x m1y8aoan3nzt o s8hj0r6wwdkh 2k \
egftvqapz321 o 3zqnuvv7klqo 7 io631zfsi7sy z 33akxqgypz4j 7 6ly0basi7pcj v -hjmal5s6nduh 5l 18w7kk00cp53 6ly0basi7pci @18,8 1fav22cyx086 6bdtqj1o78h7 1 1 \
21aqsut7ev68 52615yc63ie5 1 0 2cbptfbeedutqt9 @2g,1 1nujscmok746 1 7evs8b4fkq4b 1 1am0i95tkqk1 3 18kxl1zx09zkg 2x m276xr5sb98b r sbqqrbp1qcnk 3b \
egosit5v6oaj r 3zo6sfwau9sq 8 ipk18ob3qk8p 13 332btetqvh85 7 6lxyfaqspblb y -hjmaj6vjmxle 6f 18w8sg7svpu6 6lxyfaqspbla @18,8 1ep78t8f4lec 6cfg6mw0fhqi 1 1 \
211vakzhttjg 52qsy2fu0u3o 1 0 9zu9ey0ioslyhl @64,1 1nww2zzjll8h 1 7ev9bedh9zoq 1 1aj046mv5vl9 2 18ntfw27gh8vr 1y m2g5jtaoop5t n sf08n30y1yt5 2l \
egxr4vark481 n 3zlptcdoriv3 7 iqxyjbqigqv7 x 32u42brp8e49 6 6lxwsdhdlwzl u -hjmaktoqa244 5d 18w9uhguys6a 6lxwsdhdlwzj @18,8 1e3bz4wuq1gy 6dh18k5ezijc 1 1 \
20sz83bvh23r 53bk4y7ve7rr 1 0 3xwbhd1b3cdpief @18,1 1nz83evcxytr 1 7euqg0h4w3ue 1 1afzs2031aql 2 18qpmbjtdmz9t 1z m2p44d6xvx2a n sia0jtc9bk8n 2l \
eh6ppf70rc4i n 3zj8xpy8vaek 7 isbuylmtzumx x 32lxo1bgyl5p 6 6lxvebquihn3 u -hjmakuhu2o9j 5d 18waqsgacf5i 6lxvebquihn1 @18,8 1dh8yrbaym68 6eikwjah28cl 1 1 \
20k2l3cprcyp 53waqp95bysf 1 0 fzh4o5ao05ki8ip @jk,1 1o0dzrjp4c2u 1 7euh0wbbsvxi 1 1aehmr99y1pe 2 18s5tv3uswosy 1y m2tldyoiy64t n sjx08pgga3ah 2l \
ehb6z0oltl71 n 3zi0j8ps4c00 7 it0sumi31o2c w 32huz272ra3r 6 6lxuskv0zcqk u -hjmaj1svwyo0 5d 18wb4ts6gwjd 6lxuskv0zcqj @18,8 1cuxwsaq709d 6fk36spvhg4r 1 1 \
20b5dafhwnsj 54h0rf3q15pz 1 0 253ifm1vxofrl 12s3pk9ffm4vo5eo53b4 1o1jtnxa2hxc 1 7eu7m53zarx8 1 1aczhtrhwvjt 3 18tm4ft4r12wv 2y m2y2nj407af1 r slk2l844qa4w \
3d ehfo8l432ph9 r 3zgs5j8jc43p 9 itpqibfo4ca7 12 32dsm8mnf6yk 8 6lxu94xui4eb 10 -hjmaku6gd8mn 6r 18wbhdk6ktrw 6lxu94xui4e9 @18,8 1cjp9m7x4eet 6g2ttcwj0t5h \
1 1 206ojhr7mgi9 54rdjx6sr1a2 1 0 7ymr0loyjqhz0nf @9s,1 1o2pky7iwfpo 1 7ety7s78upfd 1 1abhdh97ld7b 2 18v2hufbhn77y 1y m32jwfezcs7u n sn77d6xgjyno 2l \
ehk5hhf287a2 n 3zfjsru5lp88 8 iuenyk98r39t x 329qldyc2vz8 7 6lxtrsrff486 w -hjmaj24o4b5b 5o 18wbskg2jsjb 6lxtrsrff484 @18,8 1c8ehnrlxvn7 6glk3ksf8zr0 1 1 \
2027kdsou2i8 551q77auzpyt 1 0 osr3ow9s7yqpr @3o,1 1o3v9qgrvzao 1 7etotspfdaie 1 1a9z9kpglg8l 2 18wiy81yclvo2 1z m37152jm3qfn n soueqctyd2gq 2m \
ehomq4joz5hv n 3zebgudntsnz 8 iv3l6s7pcls0 x 325owk3297vf 7 6lxtcom8o9b4 w -hjmaiec7j6pr 5o 18wc2bo5xl4d 6lxtcom8o9b3 @18,8 1bx1jcu3yah7 6h4a1heva13n 1 1 \
1zxqfx6osi5o 55c2p9vozufo 1 0 3mv5rq9lklf655 @vs,1 1o50w0kytatg 1 7etfg6onf3vz 1 1a8h64hunt4w 2 18xzhkkqnjulf 1z m3bidfciqsl0 n sqhookkl0wu5 2l \
eht3yhclm7n8 n 3zd35r5l7b99 8 ivsi70tt9icc x 321njpb7dbkp 7 6lxszrx92vj4 w -hjmaiizndhgm 5n 18wcanm2b7f6 6lxszrx92vj3 @18,8 1blmd3jua38z 6hmzn3t21oyy 1 1 \
1zt962jmxvc6 55mf25d18gqk 1 0 bph8yycfyslbw9 @7c,1 1o66fs2neus1 1 7et62ya2am95 1 1a6z35hh76mu 2 18zg3vea33ful 20 m3fzlf859h8c n ss5175miupiw 2m \
ehxl6h884wak n 3zbuviurz9ag 7 iwhezdlematw x 31xmirlymxck 7 6lxsp1nuo556 u -hjmaio25vnps 5k 18wchkxf3ith 6lxsp1nuo555 @18,8 1ba4x86g53uo 6i5owh02c2p1 1 1 \
1zorqshmse6c 55wr9u6kfb7k 1 0 jfdyjmnvi4989 @1nw,1 1o7bx2ky0fy4 1 7eswq35jij6i 1 1a5h0lrp43mm 2 190wt6ma9wgsv 1z m3kgt7u9knyz n stsgcgz7znur 2m \
ei22e9ucg317 n 3zamm3wen5r6 7 ix6bjmo8jcul x 31tltqsqa7q1 6 6lxsgjavn7ry u -hjmaklyor6yj 5e 18wcn2o53l22 6lxsgjavn7rw @18,8 1ayl611r1i9r 6iodtm0us63k 1 1 \
1zka61mfrdbx 5673ccrxj1bc 1 0 dwrd095g13cqtdp @4w,1 1o7wmpr1rng6 1 7ess1t6zvbwa 1 1a4pzl9gnrt7 2 191n6vfg3mr52 1z m3mpeqmsiw94 o sum6srbl52cn 2o \
ei4azsmvebbc o 3za0hsdqjfmu 7 ixirr4knls1t y 31rllmebkzqi 7 6lxsd0rv4boo v -hjmaiwugiy11 5n 18wcpcc77sxu 6lxsd0rv4bom @18,8 1amz1qgig2oc 6j72ejw9wga5 1 1 \
1zfsfsjh21rv 56hf9pkprgfx 1 0 o1j5lig9yrrif @po,1 1o8hbrsn9cse 1 7esndmbbgkoy 1 1a3yyn7fbfts 2 192dlcrr65grm 20 m3oy0bp21ul6 n svfxyc6s7idi 2m \
ei6jldp4x9ne n 3z9edn2gp67i 7 ixv7wfx6x3h1 w 31plghl5vmte 6 6lxsa3d0c829 u -hjmaiy285d5h 5e 18wcr8dlvx3j 6lxsa3d0c827 @18,8 1ah533vqkm9j 6jgekggydgv2 1 1 \
1zdjil86g6ws 56ml6gfqyhxy 1 0 irv6t1ru5bp6h @18,1 1o9207ecu7ye 1 7esipitck7wg 1 1a37xtcflq80 3 19340kz06r7vb 2z m3r6lttjoy1w r sw9prbnwcw5x 3e \
ei8s6vtmkd44 r 3z8s9pdy3afl 9 iy7nzru6d7lm 12 31nleb1gz7tt 7 6lxs7pgzqyk7 11 -hjmaj3gzghhx 6m 18wcsrtd2ypy 6lxs7pgzqyk6 @18,8 1abaiil0gk5p 6jpqnbn23gbw 1 \
1 1zbajzttig0n 56rr1x0glsnz 1 0 9jh3adjl1t657n @3o,1 1o9mo1x2b92e 1 7ese1ie712yl 1 1a2gx1xkx7i4 2 193uglrwijol8 1z m3tf7e7so2vi o sx3i9obz04af 2n \
eib0sg7vjhxq o 3z865xwnhktk 7 iyk40x7fqdas x 31llf3pxt11b 6 6lxs5wmvvd3o v -hjmakzfxtts8 5i 18wctxnx7jlf 6lxs5wmvvd3n @18,8 1a5fbpzkoz8v 6jz2n5j5q79g 1 1 \
1z91k05z54na 56www3csd9gx 1 0 fknbtsk6ivajor @ic,1 1oa7b6ts0dyn 1 7es9dm2tsrpr 1 1a1pwix5mf83 2 194kx9dq5cu92 20 m3vnsj4h8zb6 o sxxbav15gygt 2o \
eid9dl4k4ede o 3z7k2hhs6q8a 8 iywk0k8hb9gd x 31jlirk7qtf3 6 6lxs4jidxp31 w -hjmaj3kz8742 5m 18wcutdeme1n 6lxs4jidxp30 @18,8 19zjihdezclu 6k8ejy9tobxh 1 1 \
1z6sim27g2r8 5722ozinsxgx 1 0 59urj829zy6k39 @c8,1 1oarxsjni13n 1 7es4psf6587l 1 1a0yvzxoyv1h 2 195bes0w67can 1z m3xwdxis4b25 n syr545l3pkiy 2m \
eifhyziuzq4d n 3z6xz5aomip2 7 iz8zxqv1q3to w 31hlpfuowb8a 6 6lxs3tjdx7m3 u -hjmal77x0jb3 5e 18wcva4wlfhj 6lxs3tjdx7m2 @18,8 19tn2jv5m321 6khqdpzm3axv 1 1 \
1z4jftc1qgnf 5778glk0cyb0 1 0 j9hylhy15d0tirt @3o,1 1obcjoa108u9 1 7es022ynznw9 1 1a07vpwo20z0 2 1961wwzawjut8 20 m404yuria8qd n szkzfq7ycdl2 2n \
eihqjwrl5nsl n 3z6bw4m6ebqf 7 izlfthd1yb20 w 31flyylm4or1 6 6lxs3iq8e1mw u -hjmaj0ptytqy 5e 18wcvh433fxp 6lxs3iq8e1mu @18,8 19npzofwrzyb 6kr24gt2vfvc 1 1 \
1z2ablt0imve 57ce6xirdmf1 1 0 1tj9fch3i0tr3 c4a5qky2mo0waou1la8 1obx4zd6z5ox 1 7ervegi0292d 1 19zgvhv7kwfe 3 196sfv450r70h 2z m42djvn0jj3u r t0euhb8duak3 \
3f eijz4xn3ey62 r 3z5pt9r1bf2w 9 izxvmzf929el 11 31dmbg5xton3 7 6lxs3t9g6o0s 10 -hjmaj0ia0knd 6m 18wcvabbhxi8 6lxs3t9g6o0q @18,8 19hs9lx5qi8l 6l0ds6urnxwn \
1 1 1z015zalhy25 57hjvzgu3daw 1 0 kfnib93sv9bdr @m0,1 1ochpo2ikge2 1 7erqqxfhdfk2 1 19ypve4f6u66 2 197izk700ujkl 1z m44m4t9994t0 n t18q6e17s78r 2m \
eim7pv9c4jv8 n 3z53qml4xh5w 7 j0abeievfdq9 w 31bmquv9fcpp 7 6lxs4n1x3k18 u -hjmaj1q5ig13 5k 18wcur338mgm 6lxs4n1x3k17 @18,8 19btw2ylucg9 6l9pcw97uwh1 1 1 \
1yxryxm9kkr2 57mpjrg5mrss 1 0 eq8x87g5v2am9 @dg,1 1od29qcf5wck 1 7erm3hrm395x 1 19xyverex485 2 1989k05xohhan 20 m46upnctz2h4 n t22miwdmtbgm 2n \
eiogapcwuhjc n 3z4ho76xxqrn 8 j0mr42o7or61 w 319n96h9plbn 6 6lxs5zztmsnu w -hjmaj1l8gi7q 5j 18wctvhv227t 6lxs5zztmsns @18,8 195uuu21em1w 6lj0ul4ylbvg 1 1 \
1yviqglgtd5q 57rv69in0kc7 1 0 71ywa8hst776b @2g0,1 1odcjj3bskpa 1 7erjrt7jwyqg 1 19xldgpfvvw4 2 198mui9ejld9k 20 m47z014zisj6 n t2hkxyykl09e 2n \
eipkl352e7le n 3z46n2e6t205 7 j0syy47ce3iw w 318njfkzatd2 6 6lxs6vnjveo4 u -hjmaj1mtfdg4 5e 18wctb27xg9k 6lxs6vnjveo2 @18,8 18zv5lj6dw3f 6lsc99mir5wt 1 1 \
1yt9gk1mhmvp 57x0rhq75n85 1 0 6ob0h6oc4y2fr @18,1 1odmt4toym84 1 7erhg5tolqkn 1 19x7vlly5zjt 3 199055993dj68 30 m493a8hc70d5 r t2wjguk8pelc 3f \
eiqovahf2ffd r 3z3vm123y8fm 8 j0z6rvkwjtbc 12 317nudna58oa 7 6lxs7ufpo3fo y -hjmahbbk3y8i 6i 18wcsom0a54o 6lxs7ufpo3fn @18,8 18wv1wccq08n 6lwzxh9e7d43 1 1 \
1ys4t2e014hw 57zljmnh9nfv 1 0 4ojoyn77vhfen1 uapecgd6ko28qq33z7k 1odx2nszt1tp 1 7erf4ina9uzy 1 19wudnva30ow 3 199dg2obo407k 2z m4a7kq3smfrc r t3bi9qw1a79d \
3e eirt5s3vhutk r 3z3kkylwrzfr 8 j15ekq59176j 12 316o649fhujl 7 6lxs91b9kuct z -hjmaj1c4aj7s 6h 18wcrwxpqjp8 6lxs91b9kucs @18,8 18tus3jix8v8 6m1nkxuezaj3 \
1 1 1yr057s510l4 5826bg4qv2wc 1 0 iexqj7lg78hjl @15k,1 1oe7bzulf8nv 1 7ercswmgzwj8 1 19wgvszm8h7e 2 199qr53had6v4 20 m4bbv1ksixz4 n t3qh6ke4lusx 2n \
eisxg3kved1c n 3z39jzjiyla1 7 j1bmda5whb6o w 315oijuub0dy 6 6lxsabe2ndlm u -hjmaj48hitcg 5e 18wcr37133sn 6lxsabe2ndll @18,8 18quc5vduvy7 6m6b7ne5dec9 1 1 \
1ypvh077nlf0 584r2y68iywo 1 0 112awp7ppeh6a9 @ks,1 1oehl67xeo1y 1 7erahbgz94u7 1 19w3dzbd0tm9 3 19a42e5kx92yn 2z m4cg5bu7n6ld r t45g95absiym 3f \
eiu1qduailnl r 3z2yj2i8ubvm 8 j1hu5cxqrikt 11 314ovph6c109 7 6lxsbq4xt9jg y -hjmaj379zihn 6h 18wcq6fvcxow 6lxsbq4xt9jf @18,8 18ntq227ots1 6maytlx5nkfq 1 1 \
1yoqsfme19nf 587bu4s6u46v 1 0 74jmgjz86ayj89 @b0,1 1oeru5iuzw0o 1 7er85ri6fjib 1 19vpw8onlfl2 2 19ahds1gul1dv 20 m4dkffekowgw n t4kffgaa57l2 2n \
eiv60henkbj4 n 3z2ni9037s9v 7 j1o1x5vrq3le w 313p9jx5zeq4 6 6lxsd7x2t7lu u -hjmah914hx4r 5e 18wcp7q6i26u 6lxsd7x2t7lt @18,8 18ksxqtvouxr 6mfmetg034fv 1 1 \
1ynm3i0u8k54 589wkzyud2wb 1 0 4axwjbnyzkrimmj @18,1 1of2328zltqq 1 7er5u7phrn1h 1 19vcef6v06ja 3 19aupgl6mrzzk 2z m4eoptwobgt2 r t4zew1m1f17h 3f \
eiwaavwr6vva r 3z2che7cbwvl 8 j1u9o15e8gg9 12 312po6yn6fhf 7 6lxsexyxofnj y -hjmaj2jbnseq 6h 18wco3obpvet 6lxsexyxofnh @18,8 18hrz6vu1ub6 6mk9z9z8wtq8 1 1 \
1ymhe7dqa3qj 58chbjqfo6lw 1 0 1ztbtq8phz429 @ic,1 1ofcbqfcgitu 1 7er3ipfml953 1 19uywqp76i5e 2 19b81818782vr 20 m4fszvuyanth n t5eee6xc4ffr 2n \
eixekxv162vp n 3z21gojco3c9 7 j20heuhvajrc w 311q3hiyfci0 6 6lxsgpb93pk4 u -hjmah9lweccf 5e 18wcmyshckdk 6lxsgpb93pk3 @18,8 18equcx3or20 6moxizjgcvfy 1 1 \
1ylcojo84n2e 58f21s37bicg 1 0 49f20hcd3jjzh5x @2g,1 1ofmkbyxknva 1 7er177ccopxn 1 19ulezf75msd 2 19blda2sh8tpq 20 m4gxa8irqxai n t5te6jxhogvs 2n \
eiyivaiumccq n 3z1qfxn0gyzj 7 j26p4qhfm7xp w 310qjkl9nxdu 6 6lxsioui4ua9 u -hjmaj1tovdx1 5e 18wclom9r57u 6lxsioui4ua7 @18,8 18bpj7ma1mgf 6mtl1y56mwiq 1 1 \
1yk7yivhp0cg 58hmrp1duwl0 1 0 50s5nbg8wy43r @9s,1 1ofwsp08boa1 1 7eqyvqrlqqd7 1 19u7xd3qka0u 2 19bypf2eozaet 20 m4i1k8rgbhhg n t68e0ivlsq4c 2n \
eizn5arj6wjo n 3z1ffbu3c9bl 7 j2cwukcuo3fj w 30zr0b61u5o9 6 6lxskppgc03e u -hjmah946whie 5e 18wckdl9robo 6lxskppgc03d @18,8 188o1pniwdki 6my8k5szxzpc 1 1 \
1yj384you565 58k7hal7tz90 1 0 3uze2qfzhvpdqv @jk,1 1og70xy75d5b 1 7eqwkapdysk8 1 19tufpxfeul0 3 19cc1sr73lfdo 30 m4j5udy6kk7t r t6ne2kn2vqqf 3f \
ej0rffy9fza1 r 3z14eqdkf4aa 9 j2j4jonqamui 11 30yrhsyoedwh 6 6lxsmx1gzjf2 10 -hjmah99j2z57 6g 18wciydu2lkx 6lxsmx1gzjf1 @18,8 185mdtok5il5 6n2w1mjggnkg 1 \
1 1yhyhdwzd2b5 58ms6kqxs3qt 1 0 24zxtyntoobk085 @jk,1 1ogh92spe7ke 1 7equ8v5qwazx 1 19tgy1whttol 3 19cpef5635ijh 30 m4ka4o2ard28 q t72ecp7e0lg4 3f \
ej1vpq2dms4g q 3z0te59mfo5s 8 j2pc83fam3w4 10 30xs01y3s9cb 7 6lxspau5vqtx y -hjmaj22bcsbc 6f 18wchf07tu84 6lxspau5vqtw @18,8 182kjicnmpth 6n7jicd4cuj9 1 1 \
1ygtq9pj0vi1 58pcvjis8exp 1 0 1uyyjg9m0dwi1 @9s,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k6 .ordinaryEdge ((StaircaseData.B12K6.ordinaryEdge.cells.drop 100).take 100) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block001
