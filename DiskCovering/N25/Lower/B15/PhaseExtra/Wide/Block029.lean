module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Model
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Model

@[expose] public section

namespace DiskCovering.N25.B15.PhaseExtra.Wide.Block029

abbrev Row := PhaseExtra.Priced
abbrev accept : Row → Bool := PhaseExtra.ok
abbrev blockSize : Nat := 32

private def shapesPayload : CompactData.Payload := ⟨3352,
    "w 0 2 3 1 2 1 1 2 3 j f 0 g 2 @3,3 h 2 1 h 5 i 2 2 5 6 i 3 3 i 6 j @q,3 8 k 2 4 8 9 k 3 5 k 9 l 2 5 9 a l 3 6 l a m 2 6 m c n 2 7 n 0 f 2 8 f g o \
      5 0 1 9 f n @7,3 8 9 g h i 5 1 2 3 g i o 5 1 3 9 i j o 5 3 4 9 l m o 5 6 7 9 m @z,3 7 8 9 0 @3c,6 3 0 3 g @3c,14 l c @37,f h 5 0 1 2 f h o 5 0 2 \
      9 h i o 5 2 @30,9 j k o 5 4 5 @2t,7 2 1 1 @65,w k a l 2 5 a b @60,4 b m 2 6 b c m 3 7 @65,i l @7,3 6 9 g h o 5 1 @35,n k @z,3 5 6 @3c,b h @3c,1p \
      m n 5 0 7 @7,3 o @7,3 @9h,8 @6a,o @2y,1q @c8,d @2r,e @c1,d @2y,4 i @2y,1v @8n,l l m n 5 6 7 8 l @z,3 6 @35,6 2 1 @ii,4 f @35,f i 7 j 2 3 7 8 j 3 \
      4 @ii,z @bs,7 f o o 5 0 9 9 m @7,3 7 9 @2k,8 3 0 @2k,16 @hq,f @e7,e @2m,k @hj,k @2m,f @hj,1v l 5 4 5 6 j @z,3 4 @hj,6 @3c,2w @kv,g @3c,1w @ez,6 \
      @2y,s @f6,j @f7,4 @ib,h @3c,5 j 9 k 2 4 9 a @ch,4 @6o,10 @9t,14 @35,5 @oe,g @35,23 @rc,7 3 0 3 1 1 2 2 @10f,8 3 @2y,4 3 @2y,4 @o9,4 6 7 @9f,4 7 \
      k 2 4 7 8 @33,4 8 @ip,4 @l4,g j 5 2 3 4 h j o 5 2 @93,i @13f,5 @2t,a @li,7 @2t,1d @bp,n @2m,b 2 1 2 @8d,8 @2m,o @191,r @15u,5 @2t,s @wt,9 @30,1t \
      @12k,d @60,12 @bf,v @wj,r @bf,13 2 2 @h6,9 @2t,t @h1,m @8t,1b @30,1o @8t,1c 2 1 @8t,11 @30,k @8t,14 @1qs,5 @2t,l @1qn,10 @5t,d @2t,v @8m,l \
      @1ay,11 @5m,x @bm,c @30,5 e @30,1j @y0,e @5f,h @2f,1m @51,7 m 5 5 6 7 k m o 5 5 @2f,5 1 @1,3 3 @an,d 3 4 h 3 2 h 4 i 2 2 4 5 @1m7,4 5 j 2 3 5 6 \
      @dq,4 6 k 2 4 6 7 @2u,4 7 @v5,i @54,o @1lk,4 2 1 4 @xk,b @2p,u @xp,a a b @gf,4 b @2p,8 @d1,h @2i,5 @26m,9 @2i,18 @23f,j i 5 0 2 3 f i o 5 0 3 \
      @270,8 @dd,o @3c,7 l @3c,1q @29y,e @19c,7 @h3,17 @3q,7 @k3,b @3q,1f @219,d @2r,e i o o 5 3 @1sy,4 @2y,5 3 0 4 c @2y,1a @sx,4 @cd,a @1z,6 3 \
      @203,a @1z,z @s3,v @1qr,8"⟩

private def pricesPayload : CompactData.Payload := ⟨6122,
    "2jvsrwq4 1d8bhw3q 1govn07m 94zfkgl 8w3g9wb 1rpalkgd 2btlezzi 1a6d3a45 1oikasl0 18cw9hvf 1g2bkwis 12js1nsr 1isrknly 609qwr6 5zmz9vg 1cqc4dj6 \
      1ucwn3b6 8zb6sfr 92fj85n 1ha5d7mc 1ouqyrzg 19tqosxj 16hbjyfi 1kcspas5 1wyrfkg6 12kn2tn6 1n7w44r0 5xvgsnk 65bze7m 2pqmwuqj -eqya4wc -8u81la5 \
      8qjxabk f83z0l 7giqixu -eg378wk -2g0ljeu wu66t1 -7m9lb2n -21dbf3c -5oct87m -60ymqmg cdoaenp n7khnr aqej29e 5uofme 2lee5673 2mdl84yu 2wp7j6 \
      1awhkj9v 2xsnx4 1f0pkmco 229o1jhp 1j35jukk l093wgi mojt5ez fkxtsrm 1lach0bs 1ude1s3g v1hejrr okth4kk dbftksb bhteucz lkzw25c ykmdm6h 15l4j4ge \
      7mtzm1r epjub4s 96l8ty7 1irligoz 1raz9kgn 111m00bb mcmuc5v f49i45e d2usf5k 1dsqgyud 1bv1lvij 7gws2gb mo68h8o 3efc7vn 3jdll66 j9ac86 ln5i4t \
      ae5s9t 84iwa4 4dvfe9 3wh3b3 7uixn4j g8r8qzc fzqyx7g 36hjnxn 6hb59ft 34q2370 irhrn4r cmm77d6 h32bgw4 4vyrd4n 4g8226r 6m2hgwe 73d368b 1vsjor3a \
      1vmm4wou 3dh2msk w64ijed 3d6fze8 16mfojbx 1zbsj8uf 1nmyknnz hihzsjh oi6pjhy en61rkd 2c8sv5hd 2atmotuz 4zmu2u 15q93okj 2gz8zu 2ii83h 4n87fc \
      5wh571 7olp68 1i50gt 2hjr9o 1yh8hy 6duiqf d0jbpc fcdktp 2e3n7s 5qx5s9 2tiaq6 hshepkt 4rlwy0u hd4ugbc 24h46yi 22n505o 7ql0vq6 2dn3rjda 2crhm35c \
      1pvxffar v90yj4v mkz09d7 mte8c2a g4ayf14 xr33mvh zd8zksc 6ds63j9 e060tqc 6os51og si77953 dqdf9jx v9x5p8e 5bp3keo 5ubpouj c4l2hfv 1e7w5b43 \
      1kcghurv 1rlaa0kq gmo4f0c l22v44b irndpqq 2uxqfw 2hbepc pnd9o4w 1zdabf 1d5f9r 31ylwr v02v9s 9xukprr 4281wh 3q9ky4 2zpwyy 2lvz25 10fb08yu 11ni3u \
      11xomd 15r6c8d 2pblsg 20lvyh 2brs3j 2itfzx 10rce03 2llh4l6 1dsri1y 3vpdnx 2rzqky bhli95 1wgbou 1zc8cr 1efmfb 1ig4e7 3c3y7pq 2u1l5e0 8g0ivc0 \
      d2tx0p a69cgpc d9ihysv 99a4aj 5nj8kgo ag5gcsw 8csr5ig 5qhgng0 e7lgt9 637f1q 7573uo r4dwsgo hgo537 17yvjgqi m966kwz 89sf6pg 3mny3mb 3jxdvpb \
      1lu5wubg ng92uxv idx5y26 st6cpxh fioc6ru 4kvlpuc 4swpqdx 158pihnz 4l321cl 4mk8e6m m94ytec 13m0qsb9 3mde7i7 3k9fvyg 9tfpxh6 x17u64j idxgpwh \
      o0ffkfd 13qerq02 4ki0w2d 4tf5ipn pbbfh4d 4kibvdq 4n3jjcq tu8oif0 -55352pr -471ky55 49od0i 11r3edf kcxylh -9el8xyu -hk5p5b -p5yhjj -5pvef8t \
      1qc9fsk 11st65s -1entxo5 1q36iu0 10sea36 1smpdxx xkrf2f 2dxylu2 1t3qmio fmon5q ub0t1u bu8tq8 1rerk6z 15no2bcf 1692w7ol utzpi2 kjmfza2 v9u8td \
      1qu63uhz 1pocm7vj 32wvp8t udh4y3c 1hm23jh 1imera8 3q9ozp 5wvzje 4tmlyx 1ivxlb 1yz57g 18rja3 38bt0e4 m2mmf40 m1out90 1i85w3g a9zcxm9 1i5uxpo \
      h88hbdy lr9wf7h btuyppy 7dkayse 52c7bh8 40duw7t ghhcje 982saf hhmpcz 3iq3zn 3qfzjr 6o9xco nte829a 152s5uum 17diool2 91am61q ggfspzn 9jhtdce \
      17dns3o9 17c75lmg 2vvvu2 lnqs3h1 1fvc98 1fx38p 2vw27f 15621crr 157inwu7 1fvai3 kko7z6e 1fx4t3 1577q26a 1jlpwniq 1au4w7ui fy5guik i4papg2 dfmsodi \
      qijl5n 2u9huz rtwrjl 1beyku 1drnuv cwjmh8 1aulg8lc 164uhotk sj08i6g gsqipm4 a88kbgc bdg3dg3 hg4bg6 ltvjnj j2t4zp 6iyw1s 74x9eg 5pckir p6vxjp \
      tyyq0l 10imh0h 88gzt2 bxrkzm a1843l fjmik29 lx7z1h4 rzyou0w 57efkdd 9dj9mpz 6ncab5x 318vrv 2y58r7 131f7yt 2pduzp 22zwy2 vm02ew fggqif 2xt9u5 \
      3psdy8 5hmc1n9 1w1tdk 22ve88 apnuim3 2uv6rh 352xob lizdxb 478bob 4k7uv1 31dilr 34b0v1 akezmb 7nxy0c 8ebnbm 29ogej 2p5a2u 2zme9g 3abcxf hntjw7 \
      2ko6x2 2idyty 407j3n7 5tvhgiz jmobjg 2otki1 1u2g6vk b0po8xn 4bxcnh dikfs6 3xc8qqb 20ikhmt 75ytoh 4j0vme ckvkh9 95dla6 4gsa0lf 5chivna 3rk5r63m \
      1yp94j4o 22nhgdyy 59znzuu 53mf06i 3gp1yz88 204w3pg3 1deol02h 224fp8d6 1kp7rz4x 2119j27y 2kcwtsoe 163cr62f 5b1n5ks 5gzy3a4 1ydty3yq 2ywh4cnx \
      576aqkr 567cefu 1q12x77p 2l1dq471 1db9duw8 1xnnyiz1 1ky6da98 37gois7f 1h4oyrb6 2csv8lrg 59pm7dk 5ktejt6 2x2on8gx -ieqsl3z -ew6mw3y bkaepov \
      sc9tnw cqkg8bl -mj8ulku -22lkc1v -5o0xbgw -8491cyz -662y2ys -bc6das9 -g0dg0zd hsywe4d vcg31k 7jgyhgu 24un8cft 3bm4jtpk 2f68ax80 weqfdea 10rfqag2 \
      nman70l 1q3rt1sc 3iwffeod 36zwhawg pxa99gj 1c04q77s nhqomh6 3omvmnp1 3onb13c0 ljeucfa 1pc910hf 9ylunks 9ykp0op 30vw3p 4dfj2x 4jz2m1 13u6cu \
      1nzrkk 15hs44 wp4ob8l 2bx3uild 23oogaoz e9oup1o x111ggo cvacrj4 1icnofzo 24gma230 1fh8tzw4 mspl9rc llc26rz fck1rh4 20a9gqly 2fyichla 1fxbatiw \
      tytdnp6 liyiamw hov7t4q 1rgfdgfm 23xzuqz9 2owt8s6t ke5il41 v57kdr3 q0ubis7 p820hi oxssu3 9o9ph1 aiglip 415hig 42t6g5 4zkvqe 3zqj6n 2e5vlq 1r1blk \
      u8twd 11schp admirl 1xik61t4 1xurjz2b 55z1v4 yrqg7tj 56vpci 1wu8f30z 2kprznud 1jjactku teersgr npuzl4l hlz3asj 6fmepj 9eldew afvm9y 2aw73o \
      3qirtt 2k0szv 3d22jy3h 3ls6cjy3 2521tse5 1bwxqyjy uhz6x0d sg5tkiv 1l8lzkj0 1o5nneyc 2088gz2b i5pohah mwwl3wx lsw51bm owj4m0f msnunl3 ubwpiyd \
      79wzi9f 8uzszdk 9ohgnbq 47x6q3w 4tpm5tv 6bgu3ht 1bpp5af 1zfur5v 1qh91dr 1jfyxh1w 1i94ypbs 22vlmvfg gaoyadu m0caw9i mhpuash dwmu93 ccx3ur h771qj \
      3yclka 4w27ty 5i3x0u 2nfrfw 2d9vn9 yi9lz70 27esma 1lb69u 5ivxem 6o7lfo 6t29id 2tlk8f 1wy7xr 3ajkyg 8suwra yy2bbll 13rp6y 13u5we h30d3r 3a555e \
      2knyvs 2epujx 2gkhwn ajge7gr 6d9bqx 3i3lrg 330jxh 2qcdwr 6b08bm1 2c76ak 1un1y1 1gjzq4 1lhwer f9jid0o 120wtj1 abtkhwr 6aneb6 hjvwq60 hb46aco \
      5f2vxk 164rnm6 cxc1a5n iqnsznc csjpbp2 6fophc 428a7z b9hyvt mphy5bm 424yc4j 1s6rzx8x wq8tsbp udyxyir 4axyd1f 45x7789 1xfyrc5j 2ggabts8 v2skzbz \
      18m7jbfq szougad 1ks6shpv zpzxeju zpy6m73 5forgq3 5oam8nt wlx8tqe 1mt9bau6 49jh8me 47fhf1r ph8ephq 1xv2n3wl uyo85hf 1365n556 sz6zoih yes9bp0 \
      1mz4zp3e 14jm4leq 5enztoz 5qom57e 38puloif -ciedmb2 -6ok1oj6 380rwag xbzvaj 45ghrzj -kepq6zq -d6s6x3 -3r7j7g7 -3nfskij -1syi4su -7tp7tkh \
      -6vv0ziw aa00kz6 x51h83 4w4dyrg 13do6gv5 3k6rr4cy 38uurl08 hqxlt5l 1gnzvavu g6ges5l 194ontlg 1x98aq30 1rbazz7l hl75yus oobtsha g2vacup 1si8z16d \
      2094dl48 mexyse2 ta4emcn a6ag566 930p54k 1kc5s7c 3on62o4 4asqzmv lqjj8a 1nq6jmm pd8xn1 2lgzte42 31gdlqff 1n2ls7qz 131sbw7b oofdxe1 l2p3l5m \
      1apbrf2a 1dbndv0y uets079 i7vre2h bv38jk3 b8ei1zb 18mvjv6h 17x21zfv 2kovn0f liex8ll 18o61wv 19efhkv 64r46g 6r86bt 2wrdhu 2menly 18sv1q 14nu3f \
      2l58v26 6kiegs3 6z8dkv2 11xaa1s 2uag5mi 14a9m8i 108wxix3 hrsuxax 107hsr4b 7512h02 74qzw79 ejnnryp aiq1yz4 z12zs56 ydapr5h 4m01935 f2bthd3 \
      4ivbid9 y751tm4 133kb8jv d50odvn fgwad4c 5xysi7j 575boz1 c1dd6s ck6qpp 2vvo48 5i21m6 1bh2y9 19hyr0 1b9lkcl4 1830vx1m 168qszqg fli578a dxtomsq \
      ey1xd5m 2si5uipv 2t4slyl 2rs4r8tl 1e1p4y9 1doqi5h 1ddm7i5v dbpm0l8 ag3p8lo ghyx6g2 3gg2vil 4a35jqg 5gja4up s3khvxm q8qxhyo w0vn7mg 8jdde14 \
      9qb4roo af33vw7 1i5njv 1i7usv bdc6zyo 2w2h6f 1f53bd 2ko6af 3t3vof 3r8uf2 ilybiu 74spl1 3zvjnj 50sf9w nfri6iw 1jn61d 1jcpbj 3vps57 2uzqeb 2bm3ut \
      23j176 2542w0 5q2rhl 4xqtyti 9l6h66 9awi2q 64ua2c 256vus5 2h0e2u 2j8fhg 1ehzs2 1ddanr 12rhlff 5hhqhjb d1w0ov 5066rv 6i6cxfq asoo1ac 7i93bt \
      6pax4u4 3nrsvyb 6voxjym 74tsnfi 3qb79q 3peisj 7zxakc x20v4jw 5jy9x3x 1vsigwne xq9xv5n sd36llb 4eyagqp 49e3dv2 1rtz3dq0 26yfa6fq ue7yzch 189c2nwn \
      sfvywzf 1ha0wdhs 154omlx2 wslhr5g 592d5nk 5fq5801 xk6gig9 1j3ltqfl 4djfzk7 4b5gh4x q9esdqm 1tif1sfz u9eruhj 135618d0 secjsz4 xk2y9cl 1dlpl4bl \
      1j4zt8id 57v0nzz 5ia86z7 2qass3bd -ckxm81e -67ptijk 3q964yt wi8zi6 4r0hxsx -iq6ddnz -y5cqf3 -3oe0o3s -3u3nb3s -1t41rfr -5hk30nl -8gytopn 8lmfqur \
      w73t0i 4ajit94 5oisj14 2r0fr68p 2q0z2y91 2rw45rl 1bvm1mds 2qwc533 zjj5exn 1pvp14ff 1li7v4l3 e7259zr myv9zlr d6xkmcs 1mjeibpv 1uofl1ok ocj6uvt \
      q3ifmcf aurs2nc 9j2h10f 20kisbf 49ow36a 527cvga rb00v6 1wk21wl wdd8ju 280jpu7n 2q6jti84 1kj7a1wy xgv0h2w nn9vpow j9rfi8d 1a4oab17 1dts8qcv \
      tdlhz5x ic7gmla bog9bq8 at91ze8 16mxz66l 15dn3hgr 3odehh0 k4a0qza 1qglo9h 1sczh31 8nljw0 9shslt 3kmjkz 3uk1t8 1l71fi 1ek5k6 3qdf0qt 8z6mifo \
      8zlkr3i 1jld119 3pvq309 1jnxm5x dmlz6tb 71wwjye ci9z4fs 2w9g29a 2novfjs 54w5k8s 350ilig 1jbew148 1jc4dw0h 1ixsat9 qweqyjx 1iyhme1 1vh9llvq \
      1vh8qwgo porx10 xk8lx7b crybut cryho4 61vza3y chpe507 fey0q3i 285df2i 5o4towg 2qwls8d 2ezd28u0 30x34mw 2e91vm9a 1hr0pei 1hare80 16kbb3da jszpnc3 \
      emjk1yv ogl05hu 4x2pvno 62p4c0e 884zm1w rebqrc2 pxf2mkc woklupr 89c73oa 9uov1a2 aesmavp jtx55xr xcxkdl0 11t7zu6x 79pfqeb duzpsqw 88mxc9r 1zz9vx \
      1xhlkz c0owmn4 2gsaoo 1c2d17 2k2thw 3sy5tj 3r5jph kgxn7x gkya2z 3xrazr 3vk26c jvl7jol 1ddouo 1ci6ce 8k1ukc 37hecq 25hda8 1z1l9d 1zgzip 5g3la9 \
      3nzqg84 qsnp80 9zirex 6amt9w 232mvkv 2airbr 284wyw 1g4mau 1e5v5x 2escw80 4recnhb ed9wlb 4lwldk 79h5eph aclh03g 742qp7 58rr961 3x2sfbd 66wrl0r \
      65lgfxw 4e11rp 3qg87l 6zma6g snnixvz 6rgck44 1721z6yn j1p61vc 88no391 3snire0 3r93gzp t3aofot h750qt9 bar6yrt i9oz2wt dawqrj0 fa9x21a hksrhd9 \
      9ojzn8b 3pqsuqt 3stytt7 j1k3is4 rztm3iu 3sde8pm 3rn28uz c2bwwi7 m18l4zm bar1zy1 h0jdsub dazl85l mzvwjq5 cghc9k1 ojclbjt 3pf432v 3t9v4iu e5qopvg \
      -530155n -2i7f0jr roirmu 12i5evm 1eaxp1k -604sxtq -l90ygx -9waxr3 -11bbxke -s40t33 -23yhzrp -3zzd20t 17vqxxr 11gqn06 5ggrzj 1ort6w2 9ecgh68 \
      94wie09 s8s1nb 48uuenb rgegex 94fru7s sgl2iur x6mh1u0 3o35n4m dcfvjwz 4a0bevw x6in3wa wov95zv i8ih3uc cwa1l6s 7364iiw 76zw2na 80641g dq4buz \
      fkvcv3 2y0ewt 5qbyvp 3cbz2h 9b6kv0x l779kkd hj2498x 43wyxza 7qhhgpu 3eazmof ifikquz kga2sy8 dmbadvf 76gv0aq 5azy13q 4s4f4cm ecf58ix hmuwcq8 \
      egtwldp 5g2ldcq 5hqvckn 4gusiby 9snqdae alzux2a dd13l6u 32tac6v 475fbl9 3vjj3o2 gvt9xj hgsh7d 1nsfz0 86t38y t001l s165q 71hx3g 4hvjwy 5c0hmr \
      1vk66u 1f69jq 284z7p 19geg8 qwdo5sk qwtix8y mphch dfzfwkn mpuqb 1b2cppn7 1b2iksyf oy1yn nj1l5px cgygb cgwwd 1p9bqg1 1gita1z 2gtj78s fvpj41 \
      n0xgbj qut74l hj6hk6o bq6qubv mow6v0n 3yhb2df 54einm5 7noqrcu 33r61af 2sn7q94 3o3tr80 wnc7dt 12ldog2 16uqxw1 fphaug 9i69s9 e5rgms 3sie1x 3f260o \
      5ndc7t igwkob 55leq6 kr89hh 258icl 2esryb 8myplk otyfzp4 yge0f36 ntkl0pf aam73ga 9vj5l6p 748fpu1 3s5xpa 403gxw 15iw0d8 3igy44 1zrdsx 79qqp3 \
      5ifytt 5mo1n0 4ns23z 3piyid 2lj70w 3pq2ib 1nhl0be 2i1358 2a8ccb 1s7cauk 6f6tg5 3slldh 2inump 2bw9gj 1gbb0x5 gzo3y3 7e9nb9 2gbhp6 2hdttz c68eww \
      5gf3l1 5xankq 1xc8w6 251ikt 3vl9m3e hqesi4 a6t95c 4376ng 3cmxgqt 2w418dw 3jft4r 84mjn3 2udh03s 4nv30wg 1f8jf65 4kjgnj 4ozi5z 54pzve 2xnrd10 \
      3k6mq0i m9lp6l8 doonh0h 6nfffdo 34xd6el 340h08p e1rdnxx 62f54k9 jr2v5o2 583ra75 5m5qqlp 8pywzav 68z623h 7wpnz7k 34upj3x 354llv8 dopkd3h ormwun0 \
      34qsaon 347rzjv 7bx0zdn 62amuei 88ucidt 5ltjx1p 57yakqk kk1najd 692zi9k do17tqv 34mtxi2 35al3rq 67pnr82 -272wv2g -2kx87v9 5bzpd8 zqix5i 34mk6c \
      -14iuvtv -a2r41d 2nrnrb9 wdta3r 2qh87qa -e5ym6s -19p5hrp 66ad5s 108lb6t a7o342 pdf0ff 3lk47ff 3iyhn9a bntb2t 1mcmvp1 bfdxbu 3ijyag4 qrnbekw \
      s8kuziv 1lvwle2 cwzi849 1p2dd7r j8p71ny hyc98yx a8apbvh 7a8dqab 3vfaqbk 45fb8n0 j3ulugz iytryap 7xw2vp 9govbkv 3xlna9 3yn59v 638bpa 76nfy6 \
      1umpt5 2w4ykc vnf7s qtrne 7fepa2 53f3aa 67a3em 20rcga 1or3k8 2gkl8i la8wvp lahhc2 cxfhk ajz7ph 6esyi 6eqdm 677dzj 52feiu 77i3dx 1p7vnj 1z69ry \
      2f307g 6vz2iy 5twhnk 1u9el9 2rb1go qjacx vck0a 7ooxh0 k7uxoxj kcmlil6 3t67sf a37fl6k 3u2kfw ilxy8h6 hxzgprh m9mey3s 5odh9qu 6sjm7qj 71m4cxi \
      m9qhqpj mf0gx2d vv1g2m aydeak4 fo85m2 fkjbz2 eishmmu cnijumt f4567r8 4cf2fve 4it21mw 56uot9a 18pzsu0 @1,1 0 mczwf0 0 0 ep2uu2j @1,1 0 7cjff19 0 \
      0 1z0z5s 2a15g8 iaxtkx 1zqypb 1lzp7h 3xvpot 3k7h0g 7cosyce 3ab52b 3p7npp 1n82qf 1zqwl2 in8hk9 2kzdiu 29ip3m dj0waw 3xwi8i 4bc9tb 1l0exn 1n77l2 \
      1dtqse1 3vwdbb 10mpcv2 1o9hyw 1kybyc 4byj5u 3q6qtu q2e11b 1ipoja 1hiqn8 353cbtj 7bpeug 9zrnlg 1uyw81 qg3ekg tp3g3z 1y94ng 98j9xz 6vbd28 3fulyhm \
      fz7haz 2am663 5irvyx 2g1fbe dpcjz4 qzqdta 8akaimc 5nk1wkd 4o4yc0l 2xwcxi6 2xr4409 67bvc7a 3x6i48r 9xxhbpb 7hl675j 3skzjsb 2w21clp 2ydujok \
      7xkbxsc 390mhpx 38uwinp 5nk7203 8vsasrp 2xvcka0 2xs8yz7 4y606ag 3x624cx 51kpje5 768wd5h 8piei65 2w1h6fs 2yfm5e3 6neo7ep 38yr4zq 38w9ko3 6317ozy \
      -di1w76 -hiqzx5 1k6m4v tlnlk4 -1sh42r -639wn8 7rvz9l -c7awsv -d6usua j15j7p x5ax0n -5v5n0e -6fb1tu wa52oz asprxi sv8n68 4hy23qn 4e8o2dz de5ttj \
      21f064k d34opu 4e63riy a0f30w2 bwr6sg2 1o6c1dd 4j4cmq6 1zl2qq6 967iy8f 89j7vt7 6633tk0 37lxzi0 25r61ty 2eakmpb 8tzid51 8tty56k ljos27 49qsqx9 \
      af1gc3 af80lg 9ou3up jbhp3p h64e1i 41xq6c 76ld3b 3lpa14 1ecj1kw 1e02foi seci4z jjxgx1 b11pym b3so7g 1u488f 1jhbh5 k2w2q pw3am 7v2ym 9dcow sl316q \
      7fhj23d 7vwskzs d6lzvx 3mxsy1d dzr3i9 7vw54dq 7z6duk0 32ccjk1 3bn7r25 1ai4dh4 19yz2kl 2s2xb9j 7d5j5v8 79tdr2i 16biy75 32pll74 15scl5b 79tqa22 \
      7fqsol1 18ghgsz 3e4g7fv kqik2j ka0hpv 4dougaw 458lw5e 4d1h7qx 1epztci 1eih84d 1hdgd1w zrtfrp 1owfr9n 1x79u30 d4tj59 peo0og ex9m56 1m28en1 @1,1 0 \
      t147bi 0 0 4kngc4h @1,1 0 2abq628 0 0 g0fvn piyvb 44p2cp o3k44 eqc8t 104px4 y0m2h 10iibe 1yt0ve 5ff3vt diehq cy3a2 wcbkro p7yin m2jfx 1ffm29 \
      ypdug 1btx00 f06bb cfo8w on9p0 1brfpk t9stgh ir3mh dkqsr chbf6 fk1fu 9u66zf cckdy c5dhg ktnna2 lpbqz3 i5q05 8lth8 uypsd czkc69 jmiig 52d1rk \
      55e37c unth5 a14ah 9g2vf 10lxbu n7tsi 2ncyvu 67ngav 2xduu2yl 1rgkhhv3 20hixd10 5yk78jo 5t11c4o 2882c53d 1e6gk8db 22pugx6w 1irdkk2h 17w85yo0 \
      13xfwjwb 2lkqzb22 16oon24z 7a1l06a 7ki7mvc 1r1zmf9w 2jf5fzj3 5ubbbl9 5wppd5k 1ul716lc 1ebed7yp 20dafuna 179tqvs7 17zwwyry 2jixvf41 13c65zey \
      23pg718a 77ca7ne 7rfra4u 2ad3ziij -ecfle99 -cgkz8t9 bwi5tr3 o4ed8f cgvi9y1 -8egskmv -9k5nkyv -fnewj6 -5060twg ud4cga -63srq91 -gcpb4f0 g67mkdl \
      ogp9ir 8o1jfyy 1fhwczua 2a0nt1gc 1peqdo87 lo2akb0 pu7i4j6 g81xfu2 1cmzfwdr 2zqgansh 2opy4y6a kpccz0l 1565x4g4 il57u2r 2g9hiqrg 2nibwc9o 1akli4wm \
      10lhyy6w jb6ddif hufs6x8 1xly8ojp 252o5rpj 149acdyf sp6dv4b glixnc1 eznnjzt odnaqcn sgj23ts ycn6ud9 7ygw0z0 b7nbn3w 9ls15j7 ews7hr4 lhe7icb \
      dpqp21x 6e4vanx 5vojorf 42x4n8p d9aqb41 ktxvdkn hxx1y6j 5b3b8aj 76lmzl8 4kl3hz3 24m1snsf 2baywdjs 33v9b8og nhd7u8m yae2uyx vj86p14 6sg5lmx \
      6ckmkfi 3ggld43 2lil5fu 1bm3g7c 1ex5etn 5w1tzt 4s5msn 3wvq1e 1xiuba 1a6to4 1kw5mq 3hsd5wm 1mqonq6x 1nufc38x 1oiwkru ssn2pa9 1pnup8z 1mo60efm \
      247hua34 19w6lfgg oqf59l0 jci8ign ew870x9 56x5d8p 7519bj0 7zitd5o 1tok99t 2t16mce 21h13n9 2e6aghry 2frjat75 13umo3ii zdjox1d gcxwhr4 g29rbhr \
      zuu4ps5 vlhw0zo 1400qy6s ajkmn3h brfvabv dcitd4d 1896bh6f 17mj8bqy 1acqa1ox eds1t9h f2c166m fa5hwdn b4k0ro b74pwc d77171 3i9hy2 45si2k 44u23a \
      9xrhfuv 23mwk6a aaoxbj8 xnhx1t yva1n4 4kxjcff 1qzsxfz9 1q49sxvu 1e3km1ya mc0ftpm hrfd4fu i0fxole 2qvyzn 2cv4yp 11xzovu8 1sxix0 1x0mhn 392m8r \
      2s8yy3 f9flc2a 30dgxc 1n5gjj 2noym5 gmyobg z1yq6wz 15xq33 165mzr lk0hps 2lb7yp 4p8wka 1y88c8 2bweqv 3rh0li9 3t34sb 3lfd85 34gklt 2lvnmi 8k6a92 \
      2v92gz 2cglc5 1nv064 1m6e9u dr3ge3h 2g8bzhc 77lgybn 62gezn fnszuyn dcgq3hg 8lchpd 9lergox 7us7050 en6tvg5 byqjqmo a6x8d6 5r7jtg btlcx6 bhhw33i \
      2ekivyu 2osgybai 1jrt95f3 1oaz575l 5698zn5 51d2vuk 1y348oto z3g4wdm 20ui89bb 19yxuwln 11m8i11i 17dgekgu 1ykkiltk veo4aoa 66w7lgm 6bxcppn \
      1jiiqceu 2c3wnjq2 52tq58w 5414j7y 1iybai55 z375b1g 1b2nukhr 1j9jte8m 11p2mwnt 29e8lyva 10ctoq82 1qyqz5i1 655arri 6h4uqtl 1y4v2fiy -dv8na4n \
      -bsslq8v 8p2tcir rnle5d 8qnooux -58o0zwr -4zqro1z -4tm49xq -4crjiaj -478cit -6h793g4 -c91gngt bl6j89x r86ont 5x4ywfu 1evylmci 232h8zns 1i1dc4me \
      l81g9rq mjc7c6k f9zpfk0 15lmzibc 2r5rb2l3 2jumiljw hqfeadx 135kvnk6 gfd917n 2a0txmd3 2egslqgd 16ppqmnf xkvtqqj hhjd15g gl6pt9l 1v9lstl2 1yg1g9b5 \
      j9g9epx u6qqm09 8n776gu 895o895 cx4xaa g49m27 hbgpdp 4hq869 60s1o6 4trnia hifndpj 19cenudc 12ibhpwi 7u0ma86 h85i1sx 6ni3faz ysbihv5 17t7t7r1 \
      s94l34z e9h8dwu bl1ltie 974w6p0 1iktm7fm 1o8c7nca 26iz9pt5 h04443g ogphb5v m61nqv1 se1joh rwgtaw cult2u bgfsz2 56ojfb 59y4ti 40fhg0 33ybty \
      28p59l 1byvpu qsvfc ykrt3 df526h 1fdqii1v 1fkwntyq 6o8e5h pnbbiyn 6p5x47 1eny3dah 1wlhxx5g 15rar2k9 ll10p0o hsfdvve d50h9bq fch964 n5xbzn pjxt4e \
      5jrjec 98mph1 64dais 2cstrayd 2gg4i4bg 1ha6xn7m x3ygch8 ksy2f42 jy29ze4 vy5p4x7 qvgnudv zwn7krq 92afqw1 a6pmvnn c3ymnbb 160wewa2 16smp9xn \
      19wejrc6 drakt1h f0yq56k er8714a 4ru8dhn 5fvxn66 6zpnyks 1icadyv 27lle59 1xtt7fd feb26ox i0ow80w pd32f0u 4pxa3bh 7rwpvdy 6n6k7cb g41blws cian9i6 \
      iy0l0zp 48j5jjv 4zcl1bd 6f0vq42 2hxiyx 26kfnm suluqyu 1tu9nc 1vkwqf 4beu97 3lhhp0 747i3pq 2h4vha 1u5zov 3a6xw1 8lziyr oiha516 16sooq 17543r \
      rulavl 2uspt1 4a77ej 21e43r 2d2cc0 962twyf 33ahm2 3nlegw 2spc8g 2j3ool qrcb1n 2xenna 2p2agb 1nwh9o 1lrmj5 bp5azph 1a8k8ht 4z7zryv 4mhqps buhqo8h \
      9sjmawb 60ssen bc6zg9s 6l1hjkv e2gkp71 ayznb4z 8i1iaf 6hbv3m chblo5 806p15a 1dg4jcq 2u9wt3iu 1tgw5pf2 1o4j0u26 62sudcr 5wx8m8o 1thlljuz 120vl2q3 \
      23eqg6tg 18wm8mlt zzf73sl 14ep1see 1tgdkj2m 196ukl7j 6gtizvn 6cnf5pn 1szn1v2c 2iqz3af5 5yqj6qv 60q9tyl 1n98whc2 1222k3wx 1i0j2twl 1dqauzdy \
      1010zl3p 275f8xqx z3m708f 218cvalg 6ditfem 6iaf0gs 1k3k35gu -ce12k9t -bepykx5 9xxs72h o4of1q b1po2is -60ljyw3 -5shtqj7 -2ephuek -3x7vbg9 36zhwgl \
      -54nj0ww -czxtnun 9nc35ba m37cvr 7yg6v1x 71fy9fh ns2xh1k nizhehe 32w8eju aalpkg9 31pteac mrsep7r 2pcya17u 2u332rog 9z686u2 18q5qzyc aglvdeh \
      20bses5a 2b4t9l0o 1azm9gli tp7my9f jan2uur gscic1d 20bsjjj7 23r2cry0 jsd9rhq wmzj8ev 8xgohgy 8ixk0j0 5b3bt16 6fvt15s 73lt6p7 1taseox 2fcf83n \
      1zza4u0 ghjjrgk 13iwcpyx x9ub0ao 7aqzfnw eq9dlk8 656vkas w6x5ra4 122u5bhk pju4xep csjlpvs a5j92gv 8l0z61w 1i04vuby 1gjmucwx 1v865p91 gbutpaz \
      kbsoxn1 kw3vfqd hxbb51 j6v4px 3msb9o 8fwqse 1plddp 1lj69x 48q9nz 39yd5p 37xlwm 1alhhx zdc9s 19sqsc 2z05vz 241kd78u 248au5yo 1heo7x 121pzn5a \
      1hjeij 2zosrxh6 2zjic81r 158wwfj 1hithez8 ki0rjz kj12g7 7fgv7qk 62c1zpp 9wb3alc 1xchelg 2kdotl2 3563grf 2014ecsw 1ecnkk6v 27shfuu4 hxtgo3n \
      jve6a3l sff1mq0 95nx3nx 8t9yilg cctetg4 2nsy0sk 3l9o3vf 3qbd98r jfrdyrc iw1q4hm scgg9v9 5i99tn4 8148qp9 89hy8i8 9t4p3cr 7pr7jpc am3xlj6 2otq5s4 \
      2wrrvgr 3p7bkhq e08pz7 3pxawi fajbj2 1kt67g 1q0xtg 6hj97q 274gp368 2nfmk2ka 2cjx1pou t54jk13 v544etv pties8k 21b4ck 1vif1p x4pmeni 1l440b 1mbrff \
      3kkst5 31ssww fo35nd7 2d7yqb 23yr0m 1qksal 1x6vmy r94gt4e 292226 2nkr3r 7h4itz 27vmf9 3fczm1 1utb3a 21883x 677oh7y 33mbp2 85m4bo 27cgs9 1y3u0y \
      434epj 340n7e w6ap5l 2klwfk 2b9um1 gd7k7en 1v1s6nd 2jpko2q 4mm5wh e7246p9 97zn5uv 6xejfo 3ved5ro 6nfm2cr fd71lca assx9w1 cuwr7k qq3dbj 9ct4i7 \
      9vdhw61 14rtzjc 20gzugss 16ubxmjs 11z61oby 47fx7qr 43ivxz2 1u5zqphd w7s2bay 1kk7znkd re8fv5o 1hom2c8a o2uhkih 1wwybfek kwkna6o 53tmo15 58x82vb \
      16srhapk 2eepklp2 45yw3cu 44xmr8y 15v4if4f w7c5qwi 1ccqohq1 rd5tk6m ydqo8mw 1cxfbas0 qgm6jxo 1v3vpk65 52yslz1 5aku62d 1bz83pji -bdec7jz -9q8jkcd \
      2yk8wm7 wjnipk 4reak2q -9tftdkp -6fnzja8 -2kuag0x -33nrvls -5l03ksc -2vp9wl3 -doconui 76y26c4 wg5nbv 4hvvvyr 118tn3p 1ey8070x 1euoe67c igb4g5 \
      p708hgc if0wly 10dl24oh 2rz0pmzo 2nqw7jdd fo33rej 158pc6vn f08r5d7 2i0kjjui 2eryo3t5 1et125ro ybj7ls3 jdcrsho k3dupri 1pohef6u 1zgsrn3p 1l3y8l2r \
      n634xfz lga78e4 iij04vo 19w3098a 19wr4d06 rd6zi my0ov9n dol0a dodtk 4xn98t 5ly7b0 3mrrpe 1yakns 1fqucf 19inlo 1g7p9n 764dbk 6rshiw oblgv 35k8ee \
      myzhu 12y2294l 1ksbkkhj 1qb08z5i dzsfvnr mdymen7 fcr3ppr 68z4qmi 5cblvuq 3jxxuwq 27csspt 194ndt8 1gshnlg 506lh2 3rvr7o 2w7ynj 1m964n xp1gi \
      18oiug 3jrw6h6 1p7pvddm 1qq8vvmq 1pcldk3 u49we3m 1qv8qef 1qjy4ypx 1sqx3her iyp4ov4 rovhrb5 8e7m0eq 83z0g1g je05hxa escly16 r8854xr 4o3can3 \
      6k228kg 8lig0f8 tymkj4w om5f64o zsscaxt 85s0ciu 9r0n8t5 bv9dzlv n792gul ksg1237 mfnijhc 79f0t22 70s25kx 7u3ib85 g2wwp4 ghg4pd gz5jmd 5cmm3z \
      5ncszb 5idihe 7n8ckj 3ruybu 62e7w3 1nehdr 1b4vgs 2nhm6h 1chvwn2a 1tmncfry 1uuoiq28 hl4bxyd o8qxdlf hwx412p 1uc1ys 1qvxsp eu9ipjy 1mdbcc 1ja8bi \
      37wig7 2xodjl 8kz0dk 41v48p 3rcesm 2enkrg 4i65jd ct1aer8 203518 21kca3 6gunhv 2txnw7 42921e 1nnn1i 1z5wpd 17dt1jv 67e1pi f1kmy4 2gu8i3 308xg3 \
      51cfe0 3h0tyr 4jzyhd 1qbqmb 1k9suc 874f57r 40dhxxx g8qqji 3jh2ia d6gl19f 8onhxlr 4o6gel 9vts53c 1lhlhyg gcjavak 72vdkkz 4y6nkn 3r4foo 989a7b \
      77oh0as 2pvycd7 9bxneob 5jrm3wr 57ogzd9 2xaqdzh 2ww64vx 7bh6vtf 45c9wqz 7pgnn5k 4h2y0a7 7ow99ys 8r48wla 7cs0uhe 3s26uvt 2urrw5y 30sfmqw 5js1gev \
      a1l5o39 2x7a5c8 2x06s9j 5j3vczd 45arcji 5r3joql 4h1g0q0 5xsp4qz 60b9zml 7d1si6u 99ga9xo 2uq9h46 30yqo5c 7asjzuh -ukf14n -m2zzpp -25cn7y v398wo \
      -3ir872 -irwcmm -1ik8s 375va9 3rv9pg -64e78u 10sg8y -8e0i7v p2ajwl zwjrl3 4e7830 e6mll 77dovoh 7796rk7 736jc 3lk6cap 7323v 5ex9k79 c1lxj6r \
      bo53wqc 28liopx 4tpz1am 263egv9 bnz2ypn a4kvqyj 82mfssi 3yep8zj 2qjosr0 35iq59d 8cbkdu6 8hykre0 64pojzd 333x09y 29nmw33 285gdz5 6l347ml 6m18sd3 \
      3q60fj 39usjbr 1uozoe 1uffg3 2fucduw 53dm6rx 55m1aky z9eh3n 22i8x61 zov5xs hm25yc g9a4tc 4klm6z 7g5e0s 1xlzv3 23eunj 55q81h 57p943 ijzj2 2gxorp \
      8vv4f 8si2w 4m37qc 41ff34 5svfm5 1aey7j 1mddnx 1unx7h 4kqe7x 3xetos y3oza 1wgr9o e68wf gie9o 67gbzn 7y1avbo 82f7njl 31p1f5 3ykk9t6 33dljr \
      82d8w1a 8i195ut 35w1807 3h3ux29 1d2j2v4 1ak3g6c 363w0xl 2icj5xd 4mmbznt rs661s 14kg54e 1f8ipuj 3cx8e0u 2j6eqo0 3uowhg9 vfhp7g 101r5qc 1bt4e85 \
      174hzl0 148pjp9 13kuis4 e45kcl cydelk dvs90h ymn4eo 17r6nk9 18ttph2 capfll fx3lsi clke0s 3iiu9ci 5mlerzp 7c0kiwq 177s4oi 2i6fz0s 1kbg8o0 ressh \
      13e1ck 7nx1vm 127lfb ost5s 1fuqoz 1i66gb 205asu 1c1edp 6ace7i 1zq1fj 4yc6ld ajvd7q 115fgk rjglz 6bqxdy 27gph5 1ir7zw jsmox p1gxf 4x5o4k 2ebsa1 \
      cmy18w wuxi9 2klbkg j4myph 1xt0s0 23x2yz jg4b6 kzt4h 7uqvsv 4zfp5e 1n2y5y jvw5u 2xfo43 4or3f6 tao46 p1o7yo 6gas4c 16991io 1q7l89 kuh6o ypgeb \
      1250yy 5bwkdf cluhs4 c8mm6ih 3w50bk4 3ulikgn 8p6cl5i 38lja7v 33v5cdy 7cwsw0c 9vuoj6c 62bf7vj 4xuugll 6da5j6a 4ehlroh 64t07tl 33jho28 33pt556 \
      3vvdutd 3utofc1 a4818yl 38csdnb 33yuhxs 4w07k27 6f387ne agse7lp 4xwyldm 7ovbefo 4ekgp2g 8x9nm53 33diquc 33xp9hv 7s5805e -hjl9u9 z7616h -au70si \
      -6aener 11vu1mb l3k5tw -mvr1m1 -t82dpe 9npsk8 -7odqx5 1e4aj6 -j4k4tf -3vsaqm zpunmq -c1c5ba 1x8pbq 9ke7gic 9lahw30 yh9ox 4rxwin0 yki2k 9l4k7tt \
      al9bj52 83h78bz 3l9ua68 316eykx 2qtxdmy 1xgx10h 74hxo1d 6dccqcg w368py 2xxlwn8 sovkpb 6d1712a 6h7btry 1qd2lrh 2ttabh0 rq0k8r r861xc 210tlcs \
      57wa3oj 58f7lgn uj9m7c 26sgq98 umcd7a 1teelhb 1vkpmo3 izd3pb t2zz4a 8fw269 863wsx 6ocv2s 5ky7hr 5cmw7m 246tmm 1p294t 211c7x ij0zi7 8iwho7u \
      8k0mifc 8z662z 458drdj 90cfig 5w0r7gh 963d23k 9191ozx 28osqho 3fs41x9 27i6rqn cyww07x c119y4r dt44nj9 40q3ohb 4a33rc3 4m52rur dt9gx5a dsd6u87 \
      1x6gcr 6vxe9ll yhp9t yjy0u a63khl 20eyf0 akojar wd1sm xngey 4q4kag 8zx981f 72nctnv 73odrcd 2qvij7m 261kkv8 2r9w35w 5oc3bf 7ijo3m 89t2ft 1zjmqm \
      2w9tw1 26r5rd 9g20rx 8vxh8m b6do22 2ueo17 3d6c6w 3ksrjj 4q9okdr 6yv8ni1 74pm4qv 1r0k6j1 2n09opo 1shekdz 1mxxhth 1kvqpg 1sohqi o43cfw 4k4u3b \
      2ibp8k 3q087h 75mti3 2xcaf2 2x9kxz 1qkr2l 1v9f1q hbc3f3 1mlaob 1gxcgs 2448ct 2b1sa6 2n637x 7zyx7u 2lt45g 30m0xw 3xqgns 87mt8b 1wcphf 1kkr86 \
      3hntd1 20relt 2au8yf 20tefw 1cxbz0 14zmqq1 2r07il ca92b4 8vx9bq 2hpwxc 2jy5mv 200ovo b85ffv 85o9nk 32mytz 7msvl4 pzil8r 1mhxus 1gzzcj cbxpxc \
      191kl94 bg34qj4 44b8ebz 43qkyng 6c4xw9n 2zsku4t 2xi6ex9 9px8ik0 7zo4gt7 5n7kuy7 4mml3px 60wcr9t 43xqed7 5wi2v6a 2zdmf8w 2ya66t4 444ffy6 43x405y \
      b09gxzu 2zn20lp 2xldzmv 4i3octi 7836p4k 9hw812o 4mog7gq 7cotxrd 43zqfzw 83p10sp 2z8a0ay 2yenew8 5kqlld1 54a923 xlgv61 3zljl j6t3g yzpyr0 e3pwca \
      -y9eg5l -98ztep a75ije -7spsfp 1bzexa -ktsfjv -7psip2 xri19r dq711 1g09ol 538hi1n 53zt90u pujeb 2jg3y58 pye66 53zt95d 53becip 1cz1qi 2jhlczc \
      ocne4 ofw57 1cv7kt cvfyrt7 cw4ea80 ododr 6fjvxyt oeyne 9ofrab3 9o0ygmg ce74fd 4r2ksm6 632gz3 63bsd6 ke6wnc 1epw3na 1an492g 8s87no k380wo 82t3hz \
      xsdkhk 11w27p2 dtdzkc ez338o 64fr1d 5gkk74 7arj5q 5g04y7 52rqyf 28a349 1ju92n 22uyqo cick03 7qszh3i 7shii4f 63l3fd 3srgfdk 64wrme 5bwvav4 \
      8xzv22t 8jnzx45 237rc3h 3ckym2w 1zv9a0f ct2d152 bfl2cdl cys6sua 3xoe5th 3zfn22b 4goeqv4 cywg2sq cy527fv 1fwe2v 6gwezrb pvzs1 pxij6 80lxpdu \
      23u6tdb 86s1ogr x79xji xwtsvm 3l1y7cf 3cpktj 561k7w 5yg32j 1735sc 24jp26 1dnz7l 8ayrzk 7ansaz 99czo1 2fqnnj 2pu1pn 33cvb0 4meunl9 7qi6fxr \
      80tu71x 1r5x6s0 31mnvi3 1ti7p1j 2etgcsh 13z1fm 1iwcgw cq9v9q 2ymm86 1r5e0a 4cfjep 5fyxjm 1y7f91 1uvwi9 11rxyp 1a1bk1 b9cdtl 1kkccw 160mh8 1isvib \
      1yrqrb 2ah50f 54x4t4 1k4g43 1vc619 59uxrs 7kbh6x 1350aa vctcl 1xocz9 1s5fcp 2nzxq4 20ofyk sso1c y51say 26x62i drcvj3 4l97jb 1ai033 1g8nid 12pn8g \
      3lmepu 5ykvqg 2hw5my 9tn8hw esxbps wkcf2 txyzq 64lacn 1tjzz45 342jakel 5o9wlbh 5kqthyk l7p8tbl 41bz2qo 409hclj 27k0l6gs 19yq7du7 so64w1o \
      1bwo16n1 yzqowgg n5uxall srefvuw 40wbele 3yi396n 5n2wyik 5lvvlgv 2vhhnc5i 4097ab0 418txvz lbumai5 1fzv09xv snmt6fp 107404pm 1unqhh4b n65pohu \
      1usv7cqf 3zuwvlj 3zoolw7 rvn7v6c aybidv9 w7gfkj fef5omj 2dt0fmv zrvyx4 1rh37te -g262f9a 2a5vcqu -1daj1w0 -8yfumbx -29d450o -6p3ljfn slp7p1 \
      z08lsj 3q94ts1 s4u4g 3o7ovl1 3omh3uj e058g 1u0itqo e1plx 3om3a8p 3o7sefz q5axe 1u0y1oe d0nru d22gx hf19a1 2zya3cnl 302crqbc 8oni7x 1hvtadl4 \
      8ozb12 2csyxtnx 2dpwfcbr c38ck89 13t2lh1m 5oargk2 5m4a1cp 5r5nnb ep1j0n fj30iv 2clzk2 6ccmon 2hey9m u0dehs9 19l8tgsa wr5ej2t cmkdbr2 ds4jz7r \
      92kyi44 uf4p560 xqsmpfr a1od2py dtyo4o1 4kgg0p5 4498tbk 9koedd 72tphk a4zsmd 2j2d3m 2oflou 3mfpe4 dggxs4u 1ypesmqa 1xhhgowt 66xxg3p vz4l3zp \
      633fcra 12plxwax 29hys651 28nphnq8 fpfkkfo wq4mi30 fjln5z8 3ccldqlj 3c98tz8s hcrvhd 1o14nsai 8nn3zz 8nvsec i31l02 1gd8bb i3yrpf p5jyu p6u4l \
      8p5zg7 1x1gbcqo rrrhort 22hm9swb b6xugmp c2qq5cn u0scduz 1btbgbn 2ty4jpm 35b8k8p ij1xs6 17wt1hy klese7 j9lbvi3 bdu511f o0n850r 40fohxj 5020mjt \
      8gpwver fhd6mm cmnln4 itmzma 45z5s9 52c893 67j58k 1ditocb4 22eg0miz 26x4k9hf i5x6szs sy3h3k5 j9n0pwn 1ihju1rb 1ux9xp 26khc3 5ij23yu 29qujq \
      1o55uv fm8et5 o9pn3d 2j23v5 3cr09k 1oaner 1qm0uw 7m9texg 249kai 1ocwax 3q2zid 4dh9b1 3ty8pv 36tksl 26zg21 3ch4gh 2f00k6a 9p8vxd5 1zc4n1 1lwl98 \
      3l820c 3pfpz4 3jvyca 2xklfr 1drcny asrtoeb 5e4a32 hhwkx6e 8qbbxm 5fph92 5v542pt 67smk7 4wbryv 7zo2t13 88txzu 6w3kput 6yz5py4 2rk9ye 2jkg8d \
      b7d0h9n 468rm6q 1rf1wjta 4zr9ylx 4wp8kk4 zcgp9vs 4hqmnw8 4cq0w6d 1fz4493f tbqn37b kilbby8 yed73m8 oqkri6u f7k2ftt jvvijb4 43d34pp 44v395k \
      4za26te 4x5ydl1 1lsrofi4 4havk37 4d14m8c fs22ql6 xrtdf2t kik761g q3y91an 1mjejk8b f7nbm3c zu088ed 42zu878 45bp8gd 15dsirtw hxy9ty ydobtq 3lo2nr5 \
      -1o5qhc 10aipdp 1ikokqc -87b5t2j -681v49 -1i0eau -835z3sd -224rbpf -34uptd1 12uy6ei zsuw25 lwi0ae 17eodbe4 1g03mjuh 137c61fh grodevz f57ohfm \
      cn3l3aj 137kc957 136u240q 1tcix2 jl59ryv wn7an wnt6s 1tbms6 1t1uz4m0 1t2l987q wn6en winqddn wnjlf 1hpfp10s 1i2xhy9f 88w259f p14ss8l 3udh623 \
      3tey6ct 5wramm cqmbck d6f1uh 2d5qdt 59w42p 2g3c7j h4o873o pwwpe9e jw0c9q1 71xg40w 86tzrar 5ew2z25 jpx3wq1 lka2fg4 5saddr8 9188lbk 2nf5pru \
      2f9i76j 84qjts 5a8a4k 8b6o4a 1z7472 20rkk3 33z5kq 786eun8 1sz8noac 1ss9vr2l 3fer345 uq9h71c 3f1it0y z4n0bvy 186bn1rt 151z33fr cw5u2kp f2gnvyp \
      bzdd5mv 15352vai 1csocq8y d3f7nzu jgw34o0 67dt95a 583amy6 duu1oh f4tf3d 2o7gw4 6mfdwl 19zfhm 163pmp 1gtk55ia 1i96gjyw 14d419rg jfqg0z5 eupqwjh \
      egl032i z37ipf2 f5r11ce 11s6txsl 61j7uyc 6i8g4gp f25ylxh 1dzjy7v 2z7cbdr 38g5747 jl0eod 19mctul l9t17w 9efc8es 5p3zj06 buzlk01 1zitpas 2i8mq1o \
      44w4wys hd6xqu d44zg5 kfbrje 4h2cki 59fscy 6yukoj kzlewfk 1ikxn8 1km1we 5ga12wb 2lw105 23xi8j mee0yx 1xebetb 25gs5p 2pzeyh 2cr97k 24ot0t 6zidx5y \
      1nqt9h 1h45v3 2en59p 2etcgr 21id4j 4oh7qv 3o6chx 9ew0wd eprzai 24d9525 2ozifr 28v4e5 fyea6x 2kf4ye 2esfli 24nd6x 1h70xy 2yo866p 3woa0l c8nyskp \
      3ka0lv5 73eafw 2dwku6t 6rb64w 1muyu6r 682ejym 91799z 192shzr 69xniqz 396c0s 2puu7r apw61h1 1s0g7qn 80j1zby 3gdz2sk 3fyink8 6uifgjx 32ingdx \
      2yl7kce 6gd3w0g 63icipl 4ihp1sb 6oja34x 4v5p611 3puax1i 4zuijri 2y7d8n9 2zszunc 3g94uzi 3g362xr 80phols 32e7p5y 2ynl81t 4b6eym5 66x634m 4igz0nk \
      5enbcpy 7qldbow 3pvodzl 651g1j6 2y3tly6 2zwyhcf 6l01ftc -co0276 wzcvpd -9mbfi3 -a5vjmm xv60ck hkva4h -ok25ma anztep e0p7sq -pw4a8d cfyl1e \
      -3w66pn 241mbb whuw3f -9r8tpa tqfo0 7fkzvnw 7fysax6 eu0ei 3poirdg eurx8 7fvcti0 8alubtg 67kucex 2t8rjia 2ci3xea 23szegg 1jny0rl 5xd25wk 5b9epo0 \
      pswral 2gno01k n4orbj 5b1vr7h 5urv4pq 2zv02lu 27090py 18lrdgm 14fifyu ci4xbd h22iev j7c4bd 4dgaze 6ptla8 4x9j87 53xznbj 5kp6rp5 45u61uu 1x2ku5v \
      1k9iztg 1fkfblt 46nql7i 4k075mp 2pzxfiq 1nvkg8z 12y41i1 zs0i2y 493jhy 3ifzxa 4869nz 18u9dj 18kijn 1hyqo3 1sgbr25 759kq7f 6zmibjk sx5lmh 34wnfmq \
      sabsej 8raexpj 81ud556 9eio33u 2ouahql 2vz5biw 353rj63 9eliq7l 9e7of0h tpy9p 4ozvjxb eu0qq eumlj 4foqrd usyj0 4mgdsm ds455 ed52w 22gt99 70w2tqq \
      5kf42r0 5fh62qd 264do9i 1odvqya 2470of4 6pxghi a97t63 9tf7o9 2klssa 3ra6jj 2gn6ph bqinhe 8mccjh cncdhc 32ctdv 3axgs1 4hx0vq 24s5p59 506kxj2 \
      5cy5l5i uqzy0e 259tf4n wxfg9o vm4tgq mvb21 q1k3c dy0r1i 37nkge wg233 2d3dq7 5ivzke 17ox6q 1rlcbb utw4k 15aa3o 9f1n90 rfy5y m9vov qbqsv u1sau \
      1383y0 27n6in 1hrbou zo433 1isv1g 4714gt nx4mb 10l6ed 2pnlys 10r5rx scoj2 olzt6 hzugg 6aky67 1355w6 fpqc9p 6lf1r4 ut2z5 l3tu8 qegj6 7907hr \
      5qr323 1f9ykc 315sij 9aowl8 itcqh i7mtj 9kj5wk k820a5 mv2q1gh 4w7gq48 4vvhn14 9vbl9rb 3ackf4f 3all9d2 k1gvnpm b5kccso 6w96qgr 9l80qjc 6w7ucd6 \
      e3opidt 6xd78a4 3as1vho 3a3f3wz @d,1 @f,1 @h,1 @4,1 @6,1 @8,1 @a,1 @c,1 @e,1 6w96qgq @i,1 @k,1 @m,1 @o,1 @q,1 14k6g0z yr4h24 @2,1 esoed7 10qolqw \
      9g6d2y -3ai7sn6 ks5sk3 -3eypdk @1,1 @3,1 @5,1 @7,1 @9,1 @b,1 5g439 4m7wobu 4m7ke8k 2q0jf 2b2i9f2 2q0c6 @4,1 @6,1 @8,1 @5,1 @7,1 @6,1 iiwkpy \
      qcpb2fy qbwq1ri 96d5al d1ke35b 9636yl l3vo5p1 ll3y0qi 376l747 9xews8c 1i6dgmm 1gz4pla 59wm1s 9ls33v ar810j 1z5fej 412tf1 27of87 6tg0j6z dodhye3 \
      b7gffbz 2xw2rmk 4u277hk 2ernd7o 8ade7hv aosxp2e @2,1 38z14ub @1,1 2ip6jbr @a,1 @c,1 @e,1 @b,1 @d,1 @c,1 @n,1 @p,1 @o,2 @n,1 @p,1 @y,1 @10,1 \
      @12,1 @z,1 @11,1 @10,1 @1a,1 @1c,1 @1e,1 @1b,1 @1d,1 @1c,1 j1xi5h 1az889 @2,1 mpm5q @1,1 97lxzv he7sq46 6hihcl4 j0n38ax 2mooqbu 2vipl4g 7plzabx \
      9hv9ad dqgjzs gojtci 39n6mj 5qntuj 3yvvmp 69bmbvx @1,1 82be1c1 1wipaq6 2ga7qfk @1,1 @b,1 @d,1 @c,2 @b,1 @d,1 @n,1 @p,1 @o,2 @n,1 @p,1 7z1rzpg \
      1njg72 26d6sf vz6he6 2in3gg 1i7fxn 5619as 46mkt8 @1,1 @3,1 @5,1 @7,1 @9,1 @b,1 @d,1 37kcgr 42wrsy 48ejve 2rmr6m 1sk2gk 1z5j4d 1hvebye 1hvebyf \
      @3,1 @5,1 @7,1 @9,1 @b,1 @d,1 19gbs6 1sastfr 4qvyuz 15my1ue 6c3mxj 2tobh4 jjqbli @2,1 @4,1 15my1uf @8,1 @a,1 2danh45 20h4fs @1,1 @3,1 1hzmdxq \
      bzuckld 41mxosl 41lkl5k a0a6fc1 383p9dd 35mss43 c9hezm6 77ojfev 55j0ubz 6zh42g0 557hpxd 9teoka4 5kfc3f8 38ez1t3 3auiz0e 41dtt28 41uzjbi ci6y9lp \
      37u3l01 35rf64u 5fvue49 9iprr3h 55ivmur 73fct7v 559nfia 8xe8hvr a3ej5vz 38adj75 3b3znt1 a0sqbw9 -bz0wv4 z38j2z -f62k1t -7ieaxo 10rkabj c5aoq2 \
      -1lwodhz a8f4h7 2rjwwf 2hgx9q 5k6cua -1qg5to7 g8i6ya 1112bj5 -4a13b0 7tv56lt ayrqz3i 9e9u61m 31my7q9 3nktz2u 2ly3078 9efzajd 9dq7nbu 1qqz5s \
      4olw74v v9e3l vbryq 1qny84 f6frtui f75jel0 v9g1n 7kyokd2 vax43 cetcdfc co4sjag 2boyxk0 5qke7f3 12ox7hx 11wgtrb 5mgl2i 84if43 90hezd 209pya \
      37ts0o 2863e7 45o8mby 8pi7kmp 7nkssk3 1rilqrt 38y30su 1jtywon 5zqf9tg 7u2kx5r 6jy4ffz 2axlap2 2ipc31v 1xde5mr 893tymi bgli7xo 7yb6fgw 3f2qcex \
      3alqdhe 2del056 ixqpf5 do2gfy nr7q0m 4lbysh 5reh32 7zcilh 55i7e0t a143kw5 8q68vx6 25tldib 3nssmpn 1vpf5rr 8qjk75y 9yzpks4 2wasn72 4164nm9 \
      1c4xtro 166diw8 7e09xz 7tge3x 22dmgn 3cedhx xnxo0 vtf1z 9kh9un3 97f0ero 9cnaufs 34r2ppq 326s6d2 36j4tjf 8zxiwc8 3oun3u4 9sc9cev 1h6q2b9 1luncbv \
      3x24iv0 a6sud8 dbx43u fuj1ky 3g7ity 5d7328 43nqza 3nlau94 3tgua8l 4nbk596 15gc38h 1gpj3nl 1egf483 homhpb e32zbm lpp3ij 4nnwtp 5pvcy1 76gpbh \
      26o07h3 1gfc2p 1qw6e7 mmtsi5 32oyhe 1pmzu3 5cmlb6 4b67po 49r5pv 39jvpm 1l29dw 3qcepw szl1hs 1t9w5j 1iogb0 293mau 2jwxxf 2ro3e8 3b3v60 29aht5 \
      228t39 oclpev 8gnom3 1y7l0l 2340x7 3420t7 32goxj 2pc1o8 2ewga2 1b72gm g39ft6 38wofj fdm8zj lcaq5l 2erhc0 3uires 2ksjbt bqpu6m fhd1b3 39l1lp \
      llgnki 18ljdrn 1osm83 1rab15 1gfwqjf odtu09 5kucy7a 3236gcr 327qa13 6olh8g1 32jbq7l 2zvq1en 5e8y9kg 4sl5qu4 3hbcu4k 4m8q7br 3g7uprq 60jz8ix \
      4bxzdhi 30rifr0 31ut0yh 321w9ul 32942tm 5viof5o 32hn79z 2zwep6l 46i6c40 5pe83q7 3hba6rr 4mgnb85 3g7rn2d 4g0cmvd 6hua0dw 30qqm7f 31w97gn 60e5bs9 \
      -6p9y7k wsr7bt -aoa1p7 -b791ya w2gpup h2uunt -kobucy adwpz8 8i9hek 8puk2j dy9kfs -ppfdmg cbtcde vqv18z -7h1qlo ghbc8 6sf5qxl 6snkls8 888l1 \
      3e5kd1b 88is3 6sm7l5m 7i5e2va 5e1mopn 2l8baz8 21yfogq 1uyss83 17my1uv 4ff35n9 3zciu1x k2ysq6 1tyxgu6 i2305p 3z9mjnk 4rgzuqe 2t3ncvj 1n2qyg9 \
      15ot66p yty57n 5t0l3n 60van2 7nb6pb 1sn8mk 2d5dmn 2a2dme 4if3oek 5pskt5d 4rlni8l 1px3cww 1tf3xoj 1fmqdbm 4it8v50 519cpnt 4zl996z 1kcswlb 1q5vh4m \
      1ju49gu 4pi7f74 56zs538 28pqx3p 20hvg4q yiroyo vajibm 24lp4e 1x39y9 2ettx8 mrews psst4 sls4e 4fp0zte 6bu9yos 6grbtc3 1mnofa5 2dhtczr 1nx9dh3 \
      6gsfcwa 6gk0gnz ghcj7 387zq4z 888er 88j4l 2bhs24 g3uoj 2e7wpx 78jir 7h1qe 12qnxb 60tcq8s 4sys227 4puv3fr 1v0donk 1ghwkqc 1tt0s7m 22y1av 2oskva \
      2mo86e r89d9 yeaf1 qms4g jgwhmv jr9tn0 kaqkfw 6gn4t0 6qjn1f 6n0byw 2an8a0o 3u6dabv 4g935du tyt94p 1m3uyg7 yr5zv9 8gmsex bqqjj epmpn bjp0cq \
      2v03qa flkpy uq3gl 102myo 11hvbr 18tp3q fd9fq 1994iz 8dq15d f78dy crc15 c8qyh dt2tq olcpg xz1av kh5hs cdjpu 1a8uug 2i2p0s dryca iji9a r4mza \
      jmjtp gu5qt fjvyp 98x4w 1t0uyg eos6g 13mq1n 2bvqbw ebthh b7pj6 ehcur 491zdy x93fc emk5l 1wcxhe cfya4z 9xhj2 9nfu9 5rib76 8x3gj2 14mecbxr 4qak0jp \
      4orpkxr lc4kg5r 45jfum4 42wfn9c p8116tv bu5r8fh sx9y7oi po8lxum f0dyfzg a1lsl7c avfpi7s 3yaop2n 40m78u1 4pubt67 4p7h073 11bhp8ew 455hqjf 436iba9 \
      c2zz0fn bu176rp ff90wzk mnzso88 12zg2emc a1o9or9 jm5rcqo 3y16bop 411061g o09wnqe 9f2wx y4j6iq 15pune3 -cvu8bv ztf57q 91acqy -2gdxeyf -qv0fe6 \
      -2rjdqv9 -50fqmjh -t9qyo7 -1r2z8qz edkojp zv0qxl -mkv2ur vn3xc2f 103b0o9p sul0je6 bto39zj as3r5o4 9g947ew susy2um stvws4n 203jen eeo7bo9 zzy2d \
      1013bd 202oyu 14dyx6ed 14evyc9o 1001mz k6ppk42 100v2z 14es3ojz tne2m3z ue9rgw4 bxdleoq 8yz1n3h c86v69a qeitah6 qezqxrq emgzrc d3r0xn1 79ahwh \
      795ueb 2jj9y7d 5mx8zmn 55grwrj 12pbj9r 26f3ioq zdga8l 1394fgd 18uvzcz cmppwa i78sid 5uue9q 54i1of 9y5zgt 5owa2v 820amp 2e0yvg 1xnmgt 3dresu \
      aacrfk 140804ya 142ae873 54dwt6 jy2bry4 54nfoc j1z8x9w n8ycvtc ofjz3l6 6mz2tst 8iertas 6z4yx7y ogys6k1 rff2auj 51xuphz bs9k5jl 2fmcni4 266a9gx \
      vcz3i5 wsik19 2rmas7 fd7zls 1ctd3a 1aomz8 yb20x5b u8ewn6t gvdjpiy cqnn5o2 69k3mcm 73y4fb6 fo5bm2s 62r6owi gxvjlou 2glux1d 2nsf55w 6v14uca 5lkw77 \
      6wuw7y 9o52ue 1qtfqd 30hmss 2fvn8p 9vx6ee 6iwo9f 92qt8r 2j4alo 2bne2s 3iqq5a bmwdmfz 1jsqjg 1mfb9q 305g0t4 235dvz 27zwfa 5z6o04 5gnlbb 35ahwp \
      3dmnx8 2fdleo 2b9joq 2oljwlu 1l1zas 1gml5q 2g0cxw 2l2kpx 1y0c7s 63ga75 2jki5i 4yyxh3 bwgd40 ab1p73 3cqbwv 2eoe42 clhscf 26tylg 2ax7ck 23mf4k \
      1k3sog w7jez5 49o6ql 6oq5erp 1pqwcxy 5o0i3f vbm4el 5du8gl 1ep0zgh 5pr108l 5wlki5 ob4ell 2zfdebw 2vadkc 2qjl03 4a3lihk 3698i7i vss1lmh 4c8fvw6 \
      48d2izb lr130f3 5h16ko0 59l8is8 jxrs7ra cwp7gdw ta7tl1a kvnwlok gxhhq15 dauu7xa gzxe6uj 50kswp9 513szm0 49u0jzt 4b3gmns vv51j08 5dw13wx 5bunw86 \
      gmk4106 cyij3r8 hk69k5u m0hgk6z pefz9ud d9h662j kvulgdx 4yf6aba 53uma4v mnprjtz 3gmwel1 tl5knm 3bv6p1j 1cezhj8 sw5db0 1bblajz -1hzd0wm -rwjuyi \
      -3b1si8z -2j2h04n -lo16p8 -1okom7k 1ntak7d tadzpz 1p6vw97 25igtd ikvpkxe ir893xy 12if7w 9bhdh03 12vkxi ieq4nah l3rv9c8 ica7afd 6pr5mo0 6ov2y1j \
      5u3hwue b5f5256 qgpw0vc l4jsjs8 50ul9si 9in9hwv 40dd4ap kux7tnw n2jep9i iv9xtmb 7nvc1jf 6xjrs60 69mks3a t7cdxdg t6kiawf 47ovet6 dm3w9zb 1ypplzn \
      1yrl5y0 14ei8wk 1mylhcl 1h5dc10 fmb1rn kjp9l5 e2vo86 4qzpnru 7hgic1l 4qmb2o0 23efm02 238it4k 1bqri6i 33zdkjc 26j110x 2pxbavg uhkdl1 qnschh \
      120o2bz 439z9l3 o0149ec o0r0h6a 1vtv0b8 b29lamo 1vvw6ve eqbmflw o43yrdz mv12u64 5r8olmj 8xmjjfg 5gh98p3 xz5qmrj y37vqpo 23hza8 h02hi38 11s2sc \
      11nktn od4vaf cbqvj3 tmtdkb 4j0gtp 5i9iwp avwg48 qzpujt4 ojo8ek1 mo2bq9l 8xfewdn 7hxv0rm 88u3o08 21bhm9d 2e7v2r2 2rvvcu2 od85hq x72rus s8a2hr \
      3m6bq3j 3kbep1d 5o47y5x 103vhdk 1km7xqk 1lfqvf1 3q9qx65 2yjyptt 4c0zfss 101uu8l 15w5ksz 1gsg16a fd63q3l lx4oc80 ls18vin 5paketp 82z0m8f 5nyuibq \
      fo1t3ak vl9b3 z40vx 67knlwy 36tubk 3obihk 44db88 3v7e25 74pevz 7h6sbw 391p33 2uuy2h 70tolkk 144viq 11fv4w 194qon 1bx2kd 20jqln fj3mun 3e0rkl \
      6jvg3l lcitr9 kxhkro 905l0m 3t9jqe axjif3 1zandq 1mycfo 1ke07f yicbc j529mk 4se96t 4ssjlvm 2au3137 fw580g 1nthkd7 c3kbfj 2idgrt0 5979o0l 4c5g7x \
      jqp0w4 2nndw5v 2oggih 2pjwpc 2rs8apz chatbb ec5w5bi 4k7zdrr 4jqsv1z 63esmzp 2zxkkjr 30uc9rb 93qhosv 4mmmawx 9oml5s0 7abs40k 84pfae9 5aqpsiy \
      5bqy4xn 300rx8g 2zjacc8 4jyex6d 4k0se2z fai34o9 2zrfosq 310ejvs 60592rs 4mihozk 5ns9jgd 87jfdts ain77uk 5ar9iua 8p5azuo 2zvpn41 2zpkoo6 65msopw \
      f89jhe z7omqq gav3m0 1ub0i9 106zifa -3jew2w -nw8aof g6idk1 -frhh1b -syp3vc -okhru -kfl905 5t2ldj 10lmshr 5ac1bz 2aazfd 60mvoa3 61w861q 14tgrt \
      3029wxf 1520d8 61w8611 60pfx6s 27r9hr 303jss2 13kg04 13s98d 27jtot h1xczj0 h342hlh 13nynr 8iphts7 13qpzx h2ztbkk c7dvah9 f32aw4c 4p5o50n 45detsw \
      5t2lw0v 89qxnfu 88wq9l2 2pcyz1 43zobkw 1ce38v 1cj0h0 5y7ofu 7fqv7e 3x6k4a 2k1hlr 1ontww 1cj73t 2r4ml9 ivvpp1 i263zr 1b5nai 8lamcg 193gin 2dkjcz9 \
      1gf1e68 2fc76c8 jwmgu2 kbfm0p x61m8m 8fxhh3x bs4a51s c5ehiri 32lplkz 4f6aovr 362f2xg cgsu1da af0mpss g02lpg9 3c89hec 4aboc2h 54oqicy g05vgtu \
      fywlzoa 2a3st6 7z74fjh 14xd70 150l71 40f7od2 3tllt3 3z8b1ey 1w6g8y 1vm71y 1yyvxrv 5ztctt4 5pkgqyd w9jwm1 2psmycs emcmna fcl5th 828vek oj14hk \
      lnntu9 3n8ibm 9sj08r 37vg5s 3zvmbya 1qja0o 24zfb1 e7ampo 1wwas7 1o8kb9 6f2hht 5s36of 2rhqzc 2wikc1 20sxv6 2hfjqk e85nux 2ba2h7 1sgafe 2xc571 \
      3m7msk 2htwbf 2yf32j 1nzhyw 2cfac9 8w3mp1 6vcr4e 1x25rd 1ow7lt 4nhnnr 2ukiqb 3c036o 2phxcb 1bp2oa ba7zuu 426vhn 15c1lab 5p9vvg 1ygfoi 3uv0y2 \
      21p247 4wjl6t 110qml6 4mqsd0 uli2t2 b8cgdo 1k387z 1lllwb g41wlk zrc8cq @4e,1 @4g,1 @4i,1 @45,1 @47,1 @49,1 @4b,1 @4d,1 ain77ul @4h,1 @4j,1 @4l,1 \
      @4n,1 @4p,1 @4r,1 @58,1 @5a,1 @5c,1 @4z,1 @51,1 @53,1 @55,1 84pfaea @59,1 9oml5s1 @5d,1 @5f,1 @5h,1 @5j,1 @5l,1 @4t,1 @4v,1 f89jhf @4k,1 @4m,1 \
      @4o,1 @4q,1 @4s,1 @4u,1 @4w,1 @4y,1 @50,1 @52,1 @54,1 @56,1 @4n,1 @4p,1 @4r,1 @4o,1 @4q,1 @4p,1 @4z,1 @51,1 @53,1 @50,1 @52,1 @51,1 @3h,1 \
      fywlzob g05vgtv @3i,1 @3k,1 @3j,1 @3t,1 @3v,1 @3x,1 @3u,1 @3w,1 @3v,1 @45,1 @47,1 @49,1 @46,1 @48,1 @47,1 @4i,1 @4k,1 @4j,2 @4i,1 @4k,1 @4t,1 \
      @4v,1 @4x,1 @4u,1 @4w,1 @4v,1 @56,1 @58,1 @57,2 @56,1 @58,1 @5h,1 @5j,1 @5l,1 @5i,1 @5k,1 @5j,1 @5t,1 @5v,1 @5x,1 @5u,1 @5w,1 @5v,1 @65,1 @67,1 \
      @69,1 @66,1 @68,1 @67,1 @4i,1 @4k,1 @4j,2 @4i,1 @4k,1 @4z,1 @51,1 @53,1 @50,1 @52,1 @51,1 @50,1 @52,1 @51,2 @50,1 @52,1 @4v,1 @4i,1 @4k,1 @4m,1 \
      @4o,1 @4q,1 @4s,1 @4u,1 @4w,1 @4y,1 @50,1 @52,1 @54,1 @56,1 @58,1 @4i,1 @4k,1 @4m,1 @4o,1 @4q,1 @4s,1 @4u,1 @4w,1 @4y,1 @50,1 @52,1 @54,1 @56,1 \
      @58,1 @4v,1 @4l,1 @4n,1 @4p,1 @4r,1 @4t,1 @4v,1 @4x,1 @4z,1 @51,1 @53,1 @55,1 @4s,1 @4u,1 @4w,1 @4y,1 @4v,1 112tyht6 54rxl22 4nfql9m x1n9814 \
      rre1l8x dqhiglc o5dqqmo by7j53x 43fafmh 48fqfii wu4hxqw hbishue n975k5k 490gjhn 45xqas4 52z5yq5 4ohji1j bvs7zhf rcv8gtr 1216yzqg e2152wl zgymo88 \
      424s9bt 4a1kism oizmp4v hbh35ay se9efkq 47fotbv 47elvg2 ooevuko 9zl8kq 13m5khv 4jahusf -2tq1oqz -1atpmrq -8835ud -5e55pex 2y5l7bc xus4uj -7w17e9 \
      -485ycem -3d9mxa3 206gefv woxw21 268entw 3fre5m tewkm9e thf7ll0 1ppg6p ep811il 1puqc1 tgwba5r rqih9kq 3ck8ybt dhxkspk 1j805ea 1mo7ivj aj0h73 \
      enn6fh 63vydx 4xipol 2uzmhh 21z8ey 3cpn8b6 2jfneed 2txp9qn z535oj tob5bp 136dve0 gngvs9 flj7j3 405fa2 75x16i 1q0prj 1u7jtp 2tfc7j1 3y6fq3o \
      5fc61he wupmri 1r9sw04 194wyzz szqe12e f5hbnwu qvajuyp 66p8ies 5qe2sik aywu4fs 3ad8bb 5o1eks 3pr6ql 1gy119 1ntt6s yph10 62jh2r 3tlz73 40mgii \
      1o1xwg 13qphv 1r44iz 30crk3 1119yt9y 10w7vi29 1i7vr4 igmbdls 1i0h6b 1gd9xu7n 19ewiqrn 13g4fz8o hbwbkvt d1ypcxx f1xo7ti 15qawq1c zzt55np 19gwtca3 \
      c6xr23r da9m03i fehbjcb 1a9p95ly 1aajm8be 3ewtp3 n47ipbx 1pepgq 1pdl6q 5u7v5m9 3sfw9z 5tfzqgf 1vqggj 1vhh58 2vz5a3s pu84hiw nhl86t7 6na9j9z \
      auci7wb 2serve2 32gkx3h 3e93g6z 5kzpxmf 3r0ldol 1hmb4fl 1n7udbg 100ondz 788za3e 5e8r6t 5nlnz7 l4xh3p d8jk2g 33syjt 3wmprv 54o9g7f y5tga u8tmj \
      2e9tkz 264q18 8qu5f95 1ldqmf 1hryyc 4rs7gp7 eljc1p tqvoa1 51k9xy 4ymbke ckjg49 2ug1d7 1x2vzc 13nyz8 12id3i 1bl5x95 2jkgpc 28mc3g 1xkg3y 1znb3i \
      486flkc 3mqjw2 3hj5moq 41jw371 3z5d7in 37ckdoi 66afjo 2j745u 73ueh0 c16of7 7bxt3p ly4pvj y6arx0 3ct6mg 4nicw0z 5dcgufv 4fwrkbvu 8uojuxa 3vqcn5u \
      1zhf4eww 9sv72t6 d5p0hu0 xc6g5a7 mx0kkut 17rp4f8i 18g4zr75 20w3gewc agikfr9 2ohfdny 1gw0w9w 2m4f2lv 8pxm8r2 3w7133l xwp9jsb 97clwd0 dmxm6db \
      1y9y74ik mx0x5eq 1deohwpx 18o2zar7 1m3e4he0 42alxj87 2mvorgk 1gxojx6 2nxbom2 cg7djuo 1z3a3zj 33qanz3 jc5hbx1 jl8o5og 1bju7fl c6t9t3m -2fwh1ak \
      51k4i21 -mm6h1x -5xx38o4 -mjhdpth -lvwjrh 1mn6wwi 1pgc2jw -1b6ftqj cifbr 1ipnqfn9 1j3ol67z 68e6x rg8i6st 69zph 1j13knwf 1g9yyal3 5yyl5p8 pe99z9t \
      2r7a4yy 2wfe206 6u15bc 909361 3lk10y 35zq03 1o0yas 19jnpe 682hald 3ek29ba 5820ndj 1fcyk0r 173sh5q 26t3u09 f96dwx fcz8dn 2ldgca 720ker 176svn \
      16w43z 581e6bd 3qqucuk 669j5cx 1ahifp9 1iy493y 24ohbdc 7hvw5a 5sfmku 2xhdvi 2ocui9 11nrui 1crhof 5xazwzj 1hzqtjvt 1kknzkm7 2qv4xrr q7z2f95 \
      2vla6hm 13y9bifc 143adh0c 1dxn07y5 cbmn0f9 feh8zrf fcjoxrt 1nvkj8iu 1hanj43x 12sdr982 l003hi1 dlqmsyt fa7odfz 6bh8w 2u0qt 5al6v 18mek 11dw5 \
      2bczg 18ja8wlg 3ygmeq3d 4mapdgrd hyi60mg 1v22bivx kyo83iw 4mv0284i 4mqi6ztv caztw 2beah0ic 65epa 65ko8 n4yv66n hjsy6oi cbndrb2 7nrhcks 42vi2cy \
      5dn0w5j 6rlzim6 cvc3ivk a4vv14l 2xb4kz1 4dqfcu9 2axksfk zmt4s8m 45wlm7 214kql 17ohaykr wlaqr gsrvu lri7i 4srncn 5gthni 1m95k 1p3lh 1v1gkkv \
      1qb21t8 1dkth 1dgl3 4gr1kpi 4elgzmg 1bbahr gdq97 ihy0s rotmd 55xxx42 25rja 1pgxi 1w4py 2n4x2 2ciia 1osbq 1gtuv 1pchf pz8fnv0 gw72d 57frxvn \
      iynpl5g 2wanp 1ugi3 1rgwf 1yltc eleviq2 1lp3h71 9sv3zng 2ip67 1u87c 1ox6h 27l83 7y2bn6t 3srcqdyl enhr5zo dd2r2uz 2bhf5oc6 187bp34k 3n27y2bx \
      1xcvwcp6 1etl0z5l 1ylwthb4 1ig0vy8y 2ib68uzu 1pl4ix2b 2h37o5q6 58s2b2k 57x9sng e9us580 dhmssy5 1ef254ds 2pm4a8jp 14l7nler 307ezkhe 1epq46f8 \
      23u11qax 1iltowgp 2m26di9p 1pvzz9x7 2wkxfd4w 56bjm1x 5c4mvlx 3cedqkrf 37cemzv ipsh4w hav5wh0 -evrvbpt -3rfdu3s -n7esnlx -3g0mau2 -427gxha \
      -76qvuw6 -90ekw8j -avy6vks -bvkxqou j1yu0xb t39big 9a7c9gr 1az2532q 29b62zyc 1rgf0ucp jx49xcq qwqo8yp fjni4kj 1u2i58gs 1u3joyih 5xi6xfa vmffitx \
      2u6uxml 2u58vtf 3y6vu1q 5ubv5ht 5mfhqbn 1hw333z 24q00h2 1fv80v4 23h0him 30fiddu 1q3jncn x9l1az rdd78o j1uw90 2fmekrfy 3h6qxkfj 3zs7h123 urefxul \
      1eh6o8b4 zbwfz9l 1sdy1n3 1m13m8k rhq5a3 oxa477 an4htc bt3cwx 408p5i 3srd4r 2orqr2 1g7uh5 z16az 10y61s qzthla 2e4bb66l 2dxcrfnt dgcejy 16tp1pmy \
      df99g9 1e9lw4lw 270jendo 1sox23b7 kh527ha qcoi45s grirqbd 263i6bhp 37ej6wuy 2loyrl63 vdr02xg 11nd1sal ph7t6ny 1yca5sn9 3kcmbiws 31mhs3r4 ta6bqq4 \
      19mwkbow p0dk277 3ru3eiih 4bp435zv 28vzjj47 1kse1cb4 xteo1nl ti3wbm0 a786jf 4i7g50 9zct6j 1v0q1s 1tl09q 44h6rh xqwqh4x 9eyg5kw txgrpeq 4chz8dm \
      3uslpf4 dth49mz 2jwuq0wk 36rkyils 2fqxrirl ztrvj0h y7c62lr re50zfy 7sxjt4 aexs2s aqkhwk 2t1kvp 3v1efg 2w6f73 1woue3jf 1bygod11 24ouyzwe h1dx7rm \
      j0tu82d r8w4vzd bi25djm al4t2ts ccoz2tq 3ja22ni 3sp24ok 44i6u10 1px8lv9t 1zjcgqe0 25fvb9u4 l05j3u3 q9n1khi mqjwxkv 11okyd9p l2xfrr 5dbvme 2qy743 \
      2kq3aq 71a6y9 741msy 89j2pw 3pipot 3xeroh 38tqd9 2tz2ha 1l5s0kgo 1bfg16 1efzfn sjwcve 55jehd 36xuo7 3h4cey 3n23t3 3jsnr34 7et8mf 8ud14g 4awz1i \
      3njqvz 11y28gw 2fvnnf 20wwpx 1y2tdt 2vyjwg k9ih0pg alp642 fszjeiu gnvjd33 hrd0hjt oanbnqz 6oec1b 1glq2an dadrer1 1hgweal bcjzza 60j1cf1 7nse3x \
      9iq12o i74cf45 1f33mgn 1ltfiwet 4lbozky 4cxtdri x0ybc2q rp2gs9m iw7cfd4 mla1k6e ektqixk n41ttoz h5xs2hh sf6js8o gojfa4x kyg2r88 408var1 40j9vym \
      4ku1suk 4d9z1jb j4s7idt kvitdo8 ou38xy3 pv78g9v ekvxab9 sqcm17g h614gle x5n07gt gomcfku 13rcjzvi 3zv11lu 40yr7o1 sy13scs -29bof5w 111diq8 \
      39blvrl -41d090y -23u7vcl -3m0fbyy -1xctsmc -teolh0 -1ph1u90 -4avirkw -2w16t76 -41etbof 108rg94 z152qq -12nvv04 57oytc 11wtawc9 11vgf5m3 2lppua \
      iwrl9wp 2lmd0b xoto1iy za6simm 81nh8ga fflw90m 3ooxzgw 3ip7fop 66eaej3 g0lpl2y gt9r82v 2jbfow1 6wj0por 2nuvs2m 1ksndfk 1kramjg tky9o s6n652 \
      eoh40 eotpw 7m7sah 7ru4bb 3o0ai4 33ulao 1huenc 1grh3h yt3by okpo5i oil7ac h36l1 c1ah1s h1peu cafidqx 79u466a cts8o2k 2rcim6b 2voyu24 4v7obni \
      7wygrrg qxnfhba p8vmybx 3jpqai5 bbcksqm 3bpkktx j4oag4u x6029w4 r08u3xq 800ru1t bam8zjk 6ij12u8 up0yqvt 1a7nvkgw 144q4um6 c4bh4hi fug5gax \
      aiwdnre tpfb3f4 1el8h20f 1azll7q6 bt1onb0 iobyjvr aysicbw 1n7dtfjo 1n8sx9pu 5gbx7b tkonsre 2q2mee 2q09sq 5eyld4 zprnk8 119jdcr 2gtj2x gz6ee7 \
      2ko7zx 51ym49 feru11 gzcwyr 22vqiv 6zl7az 2aip1r jymjk0u b33311k nmdp54d 41pz3df 4sfs5ea 8mi8kx2 5oexu0 3ralgr 59gwyk 1g9g3y 1cfw3q 216tw2 \
      e01tg5a g412y94 ijfg1pe 4mx64y9 650xian 5c2msbv 27yxt4n 2db258t 3bv34gt nxb2c4 zuythk xm7fhy gihhtb6 fugyf7v mxj30ow 4qdn25k 6klg85j 6uk09rr \
      2l0c61u 25qg8r0 31j220r pso79g udmawe 10cifxr mjph5dl s278dmt wgy87lz 7m5xcoz aytt513 8t8ycjf 8sezq7a 2oj92i 2a2h7h avpby0 2t265n 3aw1lm 39b30l \
      3tvm49 2c0end 2fg1jb 20iowg 1y43nd 64qok4m 1g128t 1ge7mg 85ztj0 5bvxq0 2ae48h 58enre 2y0jbj 5rs6dh 3ivige 3805tk 2abgpt 2bq1a6 hvhd69 2d9y5e \
      20iojq 1u2t6r 24liyp 8fj39up 39psey 4bnp7dm 4xseu4s 61afmna 3q08r52 3j76ee 8tklsd 4sj6jep 86n75u bearr3 307v55p b1as0m 46zrwl 3lr2dz3 oud5yk \
      9tcocss 335bhy6 2s7k3gi 6v5nw22 3s3strb 9onwvrf 4nnjq0b 3yeh8wu 54pomo2 3w93n7j 6aba5b1 40iip2f 5y72q3q 33iapu2 34dp79n 32wukye 2s9dw0p 3y1125j \
      6tcieyg 46le0w2 7w34fmz 3yglb3f 6apzj90 3wb2bw6 6vsw2rx 40js16z 7lq0o5b 33dixh3 34kgvwo 7tn0vis -loqamy 12o25le rr0wk1 -ddctyo d9ybaz -tz53eg \
      l9ism6 dxx0sr 8g0eeh -3kmc1c -48zxrw -bpwygc -2re4t9 xfo8wm -m42f4s afwgna 8zbocg2 8y9klax 559gbm 4etteuw 54nmbf 5krnqer 5kaqii7 1iw16o 2rvx8vt \
      rb4cr rdfez 35rzmn 3rghgt 228e8e 1bn9iu v33z6 q3zrq 1o1fh2 4zz2i7 4kzdbh qoi7z 21bd4j oghw4 58in2x7 7ru0sqf 8u3r4jj 1v2sqh3 356pzat 2491q4q \
      11aiepb vk3ubj iv1dzr df104e 6sbb6d 80p7tl 3nqsrj 3cxk7j 1chlkx 1gwgio jgxvk l7lyd ixzo60 58u9fce 5g69mjk 8utad4 2jpfk0u 977001 5fzwigj 6o94saa \
      8ok4bc3 1qvv900 2sa7obl 29t6qh3 6qf01fc 987vdtb 8gdy3gr 2jmagov 371gfhz 2bxza7y 898l0lp anie95d 9rvatvp 32e5pw3 3mol9ex 2ta9rnw bp7wsxs bp9xyga \
      h3xqh 5ui6sht 8jtcx 8jrvh anmb2c gkkqk5 k756g8 3q1kru 722sh4 4jdpn9 51mmyq8 1wetup 511rvp6 y2ybo xz1dw 2i72wxm 3wuxd9e 2p9t26z 42pah6g zlr13p \
      112x8sx 1hp3576 2wfzq52 41b5cpf 45o336n 11zvqi2 1ig6hqb 134x2mo 70r0mtx @1,1 0 3idibey 0 0 k5sbqx 8i8wp2 2003vv 1uhs3q 22qf44 b2aqfk 2qywns \
      2ipxhj 1ispaw 1k76z3 16z9k5 1g81lp fk5dh2 xsofw zy762 gjxfpf 44v4yi 17cyjt 2hsa78 2fmsu0 lgjiar 296ddf 1m3ana yueqm 190rzm 5zxswc 1dg5kr stvmr \
      svyhw 1mad95 nnb3l9 165hpr 1uel2r 7cglfy ciig48 4s6gf1 12el4y 3i3g1c 77zkhh 1b1ib9 1jkku9 g8oee3 2pubpm 1d17tl 5gn7rw 9pt6rp 4sm98ouf jlkbudy \
      apvmeri 2ird0wkv nrd7ggn twlihhl 1c5491bf xbnysla 1vqppnc0 87pvpqm 8mp2qsn 1u1tt80m f4cinu5 8a8tmt0 hp2gjks j7gvt73 arxa6kt 1br2q3lq lyf9waf \
      w6vtqu8 2lie1ogd xed3j5j 26fnzpav 864x4qv 8tjhzhi 4tbe0nop esl0x0s 8a1yejr i1vdvu5 1lxyf39s e2lmpo9 3x0ysgs goq9fxm lsrdeyf r167sl b7qnjxm \
      -3qlpmuq ad987l7 lifdfpb m0dy37 bmwxula -8rnh0z2 3akj6z5 4k0qjgs -82wg5j4 6ovgeb 251y3xiv 25q70gcg 3brolk 12nc6oqr 3ctde9 25kcxr8c 1v09vffm \
      kb3e1jk vit8of9 8946blr 9jxhw2n 849s34 ak5qmb 4ogixt 3o4t4k 245pza 1mjven lqx38xh c4e7rqh ist2pnu 506u2j7 4brnjfj 7rgh3cb nl1gxr nlmzes 5zccfs \
      agw2q9 2nla5t 2niv0z itj9ifz dnu16jk mg2re2m 4oin56i 5kzie31 7ovep2n ai7ruu 800deb 4kkwl0 3n438i 1l1y3z 22x8z4 l5lm3eg 1yflksif 29qcunf2 8lhtwgx \
      x7p7b7q 9z56spf 27xuphwh 1x0r7pkr 2u9neauc lyn2t1w s3gxu86 wjhldyc 2vj036he 2uqya5af 2aic6g 1fjw0nob 1533p3 15ebhl 29ju2k 5b7a1yvq 5bsli3f4 \
      14penu 2nqe7i0a 14ty1p 5bsnstpb 5bk2g6do 6k2iis 2nsjiwc4 39wlek 3a1vta 11fr48o7 bs6gqm 8dkrmr 19g6g7tl 5twtr1 41u2sc 4wf275 5pgopc 1kxnfaoo \
      h563l i59t0 bgxqci6 872xmcl xiruo y4hus adlrtmy 9ny73ef 930s9n 4c72kn 8yikjy 4urf6p 7iwi6co ttrcu rtg2s smg7z 11aztd 1jgkfn 1oq43w 1cv1ns 1a8ckk \
      1bwqkm61 en5utg aj9m03 tmwtzlj 218zv1 2ypbyh 2k5nof 1f3tzu bq4r27m i9t5fg c730a9j 1hpc13 218jmf 4eklrb 2ge8tf 0 b6dnpcg 39xwn5v 2qszolo esgv7vw \
      4wttctb 5b8b9c9 45twgw9 2ujfah1 2v8qg19 b8jh0ws 83reg6o 4c98ipl 4up1pow 311axh2 32zorws 39pt442 2qvlmpn 4xttmvr 53hpc7c 55vufpg dzrtmkc 2ugu65l \
      2vcmlno 57c1wtx dhbaxel 4c87hmb 6p63rt5 30ya7mb 336mmap 94mydy4 -ohybq4 167biez xr8i9s 1rsmrff 12julx2 1ne6xlf km2fzk 118k9u8 q7uod1 -2l37dd3 \
      jroor7 1e56yh 8v9ejk yawoct -i2yq7o cbij6vb drgmngg egb2gr7 46l0qa2 4wnn9j0 4e4v3kx egeejys eboowm4 6w5pq3 75ayakw 3ep57j 3ftiw6 38nscz 40af6o \
      15al23 1joy9m jpop9 fxslt 6ggq63 448x47 5k8jvt 1nbjn1 1f3hnf 284gyp bcyjoq bc2mk7 bomga 5ldm0i 5r4dn 5rkkw 5kucwk 48xvae 7441gv 1ed4ey 1s82db \
      2cc85b 4plln5 3qyeqq 1ari7v 1t5egy hyp8i mkppm 7qaeg7 d0dpkmo d62pby0 3t6fgb 6hosg1o 3uugto bxncl5m ahzmjdy 3xx4red 4r12hdr 1khsaoz 1s7qlpy \
      1nsb5m 1rykc5 1f8244 lurua iq3c3 hi3rb 5035qdr etwrk3w g79ejiv 2249cuv 6o1utxl 28yw953 6pujiiq 7uyks8u 7ipvgdz 2e0tlbe 2oai180 2aaudel 7itrj5v \
      7iys6w4 cf0ih 3rd18iy 67f7f 67b2g cbs3wlz cbs8wej a2uh 65w0ojj 51f7 51f5 23hms11 1n0x6c3 1vb4lvn m2sre3 joo1sk p6c7h5 yrzuyb 2bi3hi 1e3wc0 \
      5k61jiv 1l3hi2 3kdoak dic2w1 64ta22 oyiqw 1cvqi5 17l92a 1k7301 b0gsze os4or qyavn la4fxl jkxovq w3bks 31sd5x 6i16l3 g9rsci 1t9xv9 ur1z5 lfloi \
      33yx7f 19yo8bx 12ll53 n3hvw mx2m1 1nzj9r zxf3i zjlx0 r2frve 19a430t 2zhool 4at7v2 smb6b rf6gz sxc8tq 1kfrif 1obk01 pnb6iu 1ne210 1446uj 3yhqti \
      1vs1cbw"⟩

@[no_expose] def shapes : List PhaseExtra.Signature :=
  (PhaseExtra.decodeSignatures shapesPayload).getD []

private theorem checked :
    PhaseExtra.checkBlock blockSize shapesPayload pricesPayload = true := by
  native_decide

opaque publication : {b : PhaseExtra.Book // b.shapes = shapes} :=
  PhaseExtra.publishBlock blockSize shapesPayload pricesPayload checked

def signatures : {ls : List PhaseExtra.Signature // PhaseExtra.Certified ls} :=
  PhaseExtra.bucket shapes publication.val publication.property

attribute [irreducible] shapesPayload pricesPayload

end DiskCovering.N25.B15.PhaseExtra.Wide.Block029
