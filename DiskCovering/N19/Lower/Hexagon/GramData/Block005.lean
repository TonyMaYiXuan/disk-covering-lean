module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block005
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6669, String.intercalate " " [
  "g fv m8 57 4g 1h 2s 97 b4 e9 0 e p 2k 2 gw4c75 gjdgxs 1 1 5yc1s 4 1 3b2ozk 2 hrzdj 1njchs @9,3 1 tp71 @9,1 6 @f,3 cfxk3 @l,2 1n00ut 0 1 akk7f 0 1 ep89 \
9awbs 1 bbs53 89oqgw 1 2ty17 22f6m8 7 ejl61 @i,1 4 15rzfv @9,2 15s561 0 4 @10,3 1 0 @3,6 3 1 gjdgxo 1 1 44ud8f 1 v @6,2 gjdgvn 0 1 h @i,3 2r88tm 1 1 \
5ighn8 1 1 89oqgu @u,5 @r,3 @13,7 @3,9 x 1 gjdgxu @9,5 89oqgx 1 1 5ighna 1 5 @c,2 b 0 1 v 0 1 7geh0s @f,2 ta9dv 0 1 1j @f,2 h 0 1 3 @o,5 2 @x,5 @13,4 \
@1l,6 @1i,6 @3,p h 1 gjdgxp @9,4 2 0 1 4 0 1 9 0 1 u 0 1 d5ze9i 0 1 3de2k8 0 1 1b 0 1 f 0 1 8 0 1 5 0 1 3 @3,5 2 @3,5 @26,t @3,3 ev37dv @6k,1 -uqb69 \
@6j,1 23efa5 @4,1 1qz90d 0 skzt1 0 mzzhj 0 -ksb7 @a,1 o 9 @c,1 ydacj6 i -5cupj9i3 72l3bhz4 r 36z7l7zdmrp 9h1heew34sg 19 3yjwlmu7p0aiz0jgojqstu3kzolvo44vn \
6kjlstglrncj8d6t12429s3vycnewcmh34 j 1yrwku3fkki92l ncbhd9kgfycps s 24xbhznhtbar2wg63 v9on2tmvj76d0h34 1a -ce74nedb8fvtjmlurfoaxic3c9sfb43g5wduwlx \
lorpbhheg4kufjpq1odjpvuc599mt09yo1dtkhs t 3o4pzue0l6v4djy2a96yz8v 1kpbp63diwocz9ymkz37oscg 12 -pqnpkb4hp9fp12wr1kw 3yuyo84f730kibtryp7f 1b \
2xu0l3ata4xbbhbwyljz2sjfy57hjl2tizxu280fwi2yb b27im8ntrvvcho8vakzifro2ocmfh2suakgq03q0m3h0k 1k -1h4s8nyiohqct3efi8xs @6,1 13 \
-e3qfq67mr6wq6xjnra6gnevf8yq79dudc jqzmnujys5olwvpdhh2mti94h3ugwy79b 1c 14wwsrucpdm4s24dj9gcq5m68czrho3bs74wx2xrxq20a06ekuqf4x7c \
1k1dy7hhxtpq8d1zm8zcwap8yrr79iiyazcr2qvvkj38cnx07qolwjjt 1l 2jokp9hgt0v0d13zjwsza77sv6a6plbsw @6,1 23 -fvl7yk2b5zxfl44s1t1yqz7hyep4tbfgg 0 1d \
290fvd9klo0qnzvpwaisufdn8ypktwpgc0an20xi2g9q0be5ihhobd1plzrgit0k3 9aobtny42z0red5yarhf98rvs9bwkv0znp3a1crkkck0qaw9dyrnrhs1b4bz6kh0w 1m \
-1t1djmla2fey7fnqpzqwl8ht12ftrw5v5w109a8 a0798cajlnmut9d2wf8a8zqsa29xkz2ektd8ibn 24 -3vx073ydhiaahkxi9qszslbvhxc4svwkxwhmgw0 0 1n \
1gmmzvv3le9use9b5y3fs77egxr8ekk5inualdltgyydrma6nfc3famybrs3pc2mrxnryal5aapulwhkcg63svulqmu65z3z7k \
3m49hpyzugfssso7w710y2of9gdvlebg72evvl8n03tog2v4xp7ev5pjpe1lpwjx6qb6x5ubsem9cpe02mh1v4rpf55a142toh 1w \
-2kwdmyrfcpacb0onvh381gr3pc1m2guiksv5m7x2oyabim5tzo7vkxcj1qw7gipewke1jbbqwbkng9wx0uvnwmrvl9ppluups0 0 25 \
-8n9xd4whj7p7cinvy518o1hdxcvb5tqat8faobnipcyj22o8w4y0haryi4v44ctlhyvojj6sm2d5tnm1esiammghkqnn08w \
aucsh5wzjdbeee0nol32u819sd5ms6ycl78nmrpx0bh1c8let3m8lh4n464t5pnrk6xkrhizd7us24607vf5leb49ffu3c8h1f 1x \
-h7qzzn55qcuzbkrcvazzh3ce9foajgtwzc0j0q54izkp8e1ynn2i9zpjdhg2m6hu9467vdg796j4abjrxlrx12xhsb1co1t4sjgyl4uei \
kjuc5n829jxigirdyn2fnkwuaays7aaxaf5jfhud9eirgfkl2tpoosqlt0sip4euv3ha4k4it3np6h8ezol5xp2wfexugvz7nxwq9de1t 26 \
hbg41wyrsydwq6biznrplm4lq2m42ys6imabup9a5xdy0dc9o316xsltpp153r1qgvfn7vckoz9406fqzxvo1mylhu4gzkvgz1e68k0lc 0 27 \
-vs9bbmozh4ai23yfcinrjcou173p75y6lg5f3t3xkyv8kfljxxnbi3i7s1mbnuh76x9svfo16sasm1dq2hstfazdjnjgjikyx8yw6ez1yd67xmo0 \
1la07sxdm15eevndj1cdqb99y29mwu6tdqg6g2l1xoc5t33evo0tl77y9pxl0cve5u8l3b966xxudxsbj0ikkzd91217h8wtgx42dq8sw7gmf8rxj h6n69l @2b,1 11tbegg7xu5z vksy01myfytc \
@18,1 ew5uyj9txdwcae5v67sw @11,1 b114edpb68joaonbpixzi76ave6tm86eps @u,1 3s3d1qab1q8oglu314tx2f22p5jdhup38hqkfytc @k,1 \
4wd02ruhpe9qw5s85pwpkkctr3eg8mwg3ydqq9lefnavc5mbtikcjhyetq699w2bra8ab58c4qwgbr6ckqvxue4bun0vrt0l1q8 @j,1 \
dqaf3t7alydcb3syjt0b0d8ewl6sxwovhgsnx8g39nn3xk0hd3n4935uemn8sp6eceqfktcz6dw4o3ugm6yblhiiowd8vqxfuwolyj3m93u2o @f,1 \
4c4z7mc1g67hx2wewhnye8rzkwazefy6mems3a5jhkp55c39vg7d1wcw99ot74im9nfzxqvyng58ayhjvbyv8wrknakexlrghb4gvnl00wl5jcxmonmyo \
3poxmb3ygvf7njyqik1kta9a0euzaw1tb19nk9qjc4i6ynf9wzwyqy4aliat4ug5t3dv2cqbakyxwkcuf20bwqlt2e9y0jz096p8yqh7le7b8kntk5crcmtz \
92dm6o3t9dq57ufq06aaawzetx94fjc8iyi6064wf7te0lnxobb54t2oys46wo59vgzrjw4sihgmaakbfzy5tdnq6a44mr4jbpi5ut67q67v2mudsgiw4qzeoz9c fv m8 0 1 -3r09x 2z60w \
-e1yhv tro8w -641bi1 @q,1 @4,1 @al,1 97 b4 0 1 -8zhmdx @31,1 -d1ean @8,1 -255iud @c,1 11slnd @ar,1 6zkp dpts qzd jr4 0 1 2cjd 3fgg 5n29 0 qpvab @c,1 \
-4b5xwb 44ud8g -2kctp9 @4,1 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 \
c9tzgwl4ecg9n74qp 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg 31oakp @b0,1 @ca,4 57 4g 3 5 b p e9 b4 fv m8 1b 2s 2y 2 3do5vf @ck,5 l57kz @1q,1 \
2 5awd0v @9,2 qzw59 0 7 @c,3 avspn @9,2 92sh @cb,2 24pzr @c2,2 3m6q5 @1r,1 1 5dket @1e,1 1 25f83 tro8w b fqqcn @1y,1 1 26pmvr @l,1 2 qzw2h 0 2 @ch,b 1 1 \
gjdgxw 9 @6z,d 89oqgy @6,4 3 @l,1 1 3 @9,2 5 0 @bk,4 a 44ud8h 1 b6ldkt @f,2 1c70rv @6,2 4z @6,2 n @i,5 2 @c,2 @u,3 1 @6,2 @16,6 @1f,6 @26,8 @9n,w @cq,1 a \
@f,d @dk,5 @dq,4 2r88tn @bb,4 g @9,2 2k 0 1 tutcp @c,2 5s4a8q @9,2 1e 0 1 b @r,2 7 @9,2 @eq,3 @u,3 @et,j @26,4 @30,r @ik,4 2 @ik,2 gjdgv5 @6,2 5 1dm4et \
@9,4 @l,4 @ih,m 4zzzgv @7q,1 -22uwrn 0 -1r5c8t 0 93lap @88,1 eo2a9 @8,1 ptd1 @89,1 -qf5c9 @4,1 k 9 @c,1 edfag4 i -543p7wc3 8vebs60w r 32eq9bq3iq9z \
6lp9bnc12o74 j 3gtnlonmh 1e0jjtm128 s -22x6fvhnutj05 117zuwp740xkhs t 5ixplx1vdwy1grer9jjj 5b210rdocint1u8nm4qg 12 -357sjumb7nertfk0 e9fwx1h4k7mx6izv 1k \
-3gk2wpqu4yhmdwjk 0 13 76cc36019lozm33mr4p7zecc0v1jm9ds 40kjvpqprh1ww9kp3vpsnct66v9jumhvl 1l 1kpaq07iqmyq8gfhvevtwwbajbpet4w \
i0bg17orc7pnbs44gwm062vwvas4t7l 23 -hez1wv2ox1uuiv7y9ztgnykhheq94zy8 1c6umkkwl5omyr6wdakljs9q2af6m7hyj 1d -17peivk6wqfjl695o265kq4obquus4o1m4forf \
32rdajw0dmil88drik2xzkyhih6p2djract1yw 1m -fvj5bihy8umt64r4jmi4occ5c96u8a7ee1a8 2romrhweqnv4peqsd3o8zmgmymo0yje6k4bqz 24 \
cgfvh39ex0rj3mfyj7ipfsdc1o9cnvv2ilmo 0 1n -rfbm9s6ul7pzzdpvi6mnovyn1jvim2v4zkjbsk8hs gjpa4sntf5y5mr8evlnhftnl43d2cdsm7tli8vphm9 1w \
-18i63xvxi4l73na7zetkt8a9s9ubafxf7sdpakbb7ts 37twyxkmpy5n3famw57ke2rl3snjgeokbir6jq5yfbr 25 -1avc0gblc1lxi5cuhjvxiozofcxzox7c7cc9vrvqu2w 0 1x \
-881x95c6ta8k8b0n1ya18bx9p7efv37c193fpmxm1q8g76p96se 8bg4l03y038d3h3ai5cutzvll34dxc6eivwxnor12gc3wfj25r1 26 \
9vn65v6yz1rtx489i46sy4aoivyaqmk9jattd55d3655giqjtvk 0 27 -3g3b4nxlcibb4kyhzp0lzt1xj9bn714h6ix63biwu0673y60lt4wvb9gnk0 \
58en53o0sv9jz2wva0tmj2w24o7dm76bj4ashw8vw5aic650riyj6c17siz 3lctm1 @a8,1 290vo6xj d7einao25ce8 @18,1 3jnbm3ed144wcrocg @14,1 \
cg0em07eyuu8vyuerhkxh71xizyrt0tts @u,1 1nrueffbu3625kpors5kdhxhj460ihmanddydc @n,1 1evrspaoeo01od8i3iuz35int9xeywffou26tg1ygqgw @j,1 \
rlhdu5tekhnwo8riz2zdv40zcrx2xl4yizzpq5o6wemmpnaac8w0 @f,1 cadgh4hrasditwih2rrrmg42qnz2nprv5hyl1pf3u0fym27nax84atu3w3i3bpc \
2d278olvjipmn4h9e48w5in3qm48hi7np7i0ubwr52bbwlbgia0ccukvqtuqysowa5 4yxf141nc7a6u0dlkmfx5bg6udfrb6j2v45ufrotapr6do3e8ostrvn5iudcc1ehw7xt6o 57 4g 0 1 \
-5spl0j @m,1 gqfnh @2l,1 1zfs57 @4,1 2hrhaf @2j,1 e9 @de,3 -98502r @6,1 1kbdt 5yc1s 77ywzh @4,1 88veh bwo3k @dc,2 9 p 6uyj3 @do,1 5n29 3fgg @dm,2 8wpakb \
@e,1 -7fo65t @s,1 -lu2v xhms -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 \
vvib1me9un783nel @4,1 494szcu1gd207yxy 5nyd7j8tbbfl51y5 ec63in @g,1 @d4,4 @de,4 1h 2s @a,4 e p 2z 1 1 @cw,2 jch9qv 0 1 @cb,2 3 b @dn,3 0 2 l2eldn 0 1 \
ijift @dk,5 xcl5l @f,2 f6zg7 @dh,2 bfc8l @6,2 4temh @dh,2 21w0o5 @6,2 21w239 0 7 55kbv @dk,1 4 9mv6d @qy,2 o31xv @36,1 2 ijid1 @dq,2 @dn,b 4 @os,c @9e,3 \
@9n,3 p 0 1 2ytrkw 0 1 3j8n7b @f,2 v @c,2 n @9t,3 @l,2 4 @9,2 @a2,a @19,6 @a5,11 @3,i 9 1 gjdgxr @pd,7 1 1u5hvr 1 v @c,2 3z1s6e 5ighn9 1 1jepfd 0 1 1g \
@9,2 @tj,4 @i,2 2 @f,2 4 @c,2 1 @6,2 1 0 1 2 @16,5 @pj,z @3,c c 1 gjdgxn 1 gjdgw6 0 1 t 0 1 7 0 @rd,10 3htu59 @7n,1 -1vnbz1 @7j,1 1gf1vr @89,1 1p5jkv \
@4,1 15iler 0 kljb tro8w -7fz1f @7w,1 o 9 @c,1 11mn184 i -t9usrwsv 1age7qghs r c6muje6wh0kz ykmj5vim6by8 19 3q9t6qo8c1axrav7mgbqrqm2zcpde0v3f \
8mrxqkdx0zmtzsmk8pz14r9iha9fj8eznk j 2a2xxtd2yti8rt yemu3efcw316o s 13mni7oftmo56wcso9 8j9rhie8ep01glf5s 1a -lgrb58wa94pitl96momtgktn8po02iu7fgtgob \
wvqmuic3hd2bmmwkjc1fh5cj11wvwxlhx3k9hc t 4u13zfa1urg1sue5x5u6dky3 1x4tc8tfrqtf6mt0kdcwl3r9s 12 -1czi5mxnnhrd9y8136dc0 2kw7atw221hp82qn3fjch 1b \
4x8kvryp08afccbweaz70s11iaan7ulcnreiax26nhvqh 7hjhu77l3tr7k9m9x19vkv667b49n0zuunrf6a8772qy8 1k -zusq76jo1s4wpsvthlhc @6,1 13 \
-agq04xk30ejwnvzabdk0archeyx8q87xvc3k 5oupfucwbyol4xpym9ao5scyflqe10dtha5q1 1c lv4nkiownuyl2mah81pu05g1tqemcy120wgn1cva34u6rds47t8i6kce0s \
1f5f7i5w7hx6gww62zilq04k7k3zqtulb204lv966f985cg4tjdvepmulop 1l 2lqa61ugmgezfisgc5dse6ixfl1zbe4i5atc @6,1 23 -3j0qh8znak3qla90b95wfjo4zg4krdr0ltn9c 0 1d \
-2jcgytqbn6ion2m8k9f4qmm1vqlw6u30dpqkrhct0b6ple9yen0yr4iyo3pbb93iu4j 1vnk1aelbqeo7mcxgjpn0fjlqmdj0wi15qbfamhqdqzdqd598n2u1kvkf3if7xtex9s0 1m \
-7jpc7wc6z9jr0lm2xi6f6l58jgm4azjetfrks9ty8 uc7r3jbrfr764wt1f2zhe6jxc23c46i7dev55olgx 24 -2ief4677a32w5av4djeuv9xt9w2bmghrgpzrwsnb4 0 1n \
9ygut6nhsj8jozzdgx8rsjnnxruudjyorxrwet8xy7oa80g1eu7zsih5fyrno6cm946v9q3etteeluzr5h2nqphxjtuo35dg7klc \
xkzcgqseqqkkv3a3o1zsn1gvlwq4berevvhpffst4mcyaap0cbsc9cvlb9mwf0ufr6mpf3l0yr05bt7ilu5dgnkf4wm3rtg0oo8p 1w \
-krmd0tpj93liw6x74co5nsvjmsqwk29v8reuzyu9y04pzprre0zx9zqz2tz57ocl05s81j155yoyl0210nbq516oes4xm9kddz40 0 25 \
-i2o8b1dcsihzbzg8engg15i8aem3rw1ceflplhhlh2e1e0ood9bonphauztc2p3ue6rn73imlypmc1whgt5f6d9o8z5febmdc 0 1x \
-418cgmmm12y30demj6q948i6k3fil7012micr2lpktr69wrea5ho0omqu1gthvhlmva4n5t10rw3a6bn1ij03zgu5krzdh4vnxheo108xt59 \
4ou9uaw7a4x27m5opu0g4w6837lge11l1bmimh9afa8gxiabwxtrhuk4jxhiqlmcohenjvd6rsnmxxbo76orm76mh56g513794e9mcxrctln 26 \
495g60i7prhd2f7r5a4kn14sg9x4mkputab37qu8odnkmhr1mahzbgswwnwpy8ax5ielc91bfh97tfhdyiki07ecwua6pne7minkh5p21a80 0 27 \
-2mo1s3zn8l7sigueazarf9s2jphmcvunk3kxf2z2jxmkwwowca95okt4n4170qxbonzobpzjjxpg9skqmclbkvw4b9h24ds8509zg1sr31czafvnk00 \
4eknjfuq9ex43rjr57auoezzzbrilzptevgcny01h9h1duxe5sx07zawzu2td7rootr18pgrehp2vlspng8qfbi013f60vqflz2v3zrxw30plwztn85 1vqcnt tro8w rvakryd5rff hab9kxrb35z4 \
@18,1 jiht7l8e5igiqwt4nzcao @11,1 k9iahay2ow69i2ztm1skjtklbfoifx3o58hkw 2j0n9alzab9lieqf498yg6jns06a0cjim48lfh1ser \
niz1hh2cgkl7xt98mf0vwqn3me9na50cb51xdt0osg @q,1 8wuztqwjfumnz7mw3wg2iwxxvzvc2iypsd84lur5mp0tru3xn9x74g5eiegmnpnyd1aa07ekbx0ibpaz03yikh708j9yvp2f2rr40 \
@j,1 3jkmznucugqmgae4a4zhqqsg04l21hrzhbe9dir8lcrp9lyw5ghdpomkqwb0fjl9qnjm3exv4etmfwap8dtgjsuuuo34i15pg8w3qhqe13w0baio @f,1 \
bvlagi7yy3wmuz4vibxon382mag6005niym04fgf7mi6q1svnnkb45svuxbcyx8icog9hrrcf2jpl7ijzgywuwotorl2wiqtswmavs6svpbq1nyrm6xvuo0 \
2vl2b75zyrix9zq1gk7n8heei3jememrg1yytkutqlz4pnof4ws8q35qft1oa6q34aqmoz642070hj3wgrbn4vg0ooa6ledlljdgtizqgzwj5qphim4opog41z \
6oyc2cr48skrunzk663iivbfe7fova3fnu6qbrz2jx28qfndwgya6n8wwsbrj6c992akb9hzqhjh4x1tpjmvzdmg2yceu5srup3ao8j5ev5f3f9byyfzhmbglciigw @dt,6 -1kbdt 5yc1s izogb \
@av,1 -lx76t @dt,7 -gqfnh @33,1 l7dhv @3h,1 46bgt7 @i,1 @dt,4 0 1 @dt,4 ots69 @bu,1 @dt,4 @r7,8 22h1ey4d1bnl1tsbh 1ni1b3qzci23gv75s @r7,2 q3934r @16,3 fv \
m8 3 5 @13r,4 @8,2 @c,2 e p 1m 2 yl5vr1 @13r,6 @ck,2 2bqrmz @db,2 @9,2 7 1 0 4 optv @d2,2 17wxtr @c,2 bopjp @o,2 p9fhv 0 1 n13jx 0 1 bijqd @c,1 7 137ht \
@i,1 4 1aas2z @i,2 1aaq25 @13o,e @ks,3 gjdgxb @kj,3 @13c,3 @kp,4 1a @o,7 @l7,2 5 @ls,5 3st2ot @o,2 1pnexr 0 1 h @f,2 @lv,q s @9n,3 @bb,4 0 @ce,4 m 0 1 \
4rmk9j 0 1 2cqzbn 3b2ozj 1 l @l,2 @a2,9 @9q,h sz9dr ntc74 -90wkh @5x,1 200ait @49,1 7ivgh @3z,1 byvpx @4,1 98fsd 0 -1pv1x 0 o 9 @c,1 19e65fe i -s1rupy27 \
s0qwolz4 r 194vro0gqthf 57ojs7c05vy8 19 yiv0unon2rvy163yb77dfzzy7hyjs2s9 2lq56y6lp3xh7e9vrc74zjnc8a62c8nrb4 j 36o4tbqcsgrquj ta1jgpervgsf4 s \
e96smjplwdtbgghkv 5g3xp1us0cydln8u8 1a -1au8vkyionj3k7nmoge028914aoylvk5ss8hzul 2pxnh042egku9g21y0r1yttbbiqo4imt4jwqrr4 t 3s7m87rr0b4khryikww47d1 \
6cdznotav7vypec7t04frowg 12 -305r1fevf20xinfyjvuo 1no6t0nrhj7h7oatf5pcn 1b 10lvu6mr8h4leg10bbknvji2rm8juliu6q3er829if7dof \
5jlg1d4fdq0suha9soxwa87xidh6k5yjam7dxn9zmu2v2w 1k -m1p0enxoy42zr04qjgg0 @6,1 13 -gurkx9g1w6tsmc6w22q4vb8vvvly8yn5z4 1bac0xtqx6yc2jn730grr9pnzredh5koajj \
1c 9ovagpy1b0z7jjbqrkeqj1wz2e7g6d7q8smbqw791xzins8m0fqojj6o bt29v2j45k3yypv9zg0kprsk4njcdeuk5x2clbljlw6x9irf5uhuwz67 1l \
2ppef4wojfk0a9xzxoxsmssixtu0hnchs0 @6,1 23 -1a5uz8uwyuxy2k7x2xsr268ihn93d6rvri8 0 1d 2cfx0dybegkio8f5yem3i0dh47h3i6rgb2877xllq7bvyx2yq863hr4uboh1938w5 \
kpoumfse3x7ubgd2t2b8joe748002vn5neg76pxya8escytvv1f9ee73cald6jna8 1m -8z0zv5g6v5k558w8jwmr2royg0eyf78maf8wzk0 1jqes2ai4t49l1m8ndwvro0kp47z2y7c63jej87t 24 \
-jq93asvexznatdl4x1w85fq39r7md7fxy6qha8 1i86lgtogcri2ynl2blah6tqy61x5sex8uoptet 1n \
4cdjxv0q6d4qq8g3jgal6rsom2vuz6oasyhn0cx7vcp0f86ijpwr95h7yun12sr8o91tdenj264k85xkkbe9axyzdjxbxv85c \
9e1pn2q1fpgee7nt5yyvjtzqbglpr2gbqb041nbn6l1j2nf1ekwgbumflf86p92udois1avyexofcpt22wnpkxiz83eqf5iv1 1w \
-46221zo37atsh4taiio9omlahqy36o5zwp67nl2fa7e334aqbr1njkbwimpqeepg28bgajegnqi2a5k2ndxpkt9n4y7ret0bnk \
5h6zygl6u5ukeagw0hecekhucooo0sfiucf2cylsiu9w4jnrti6xiwv33hvrwqanpzaycrcn2pn8yf1y7p1tx7k2jpzleu803l 25 \
-4zpk20n3x7marzn0r060kgkzpdlavg16tqdayyky0caahsmfl9gra1k4tioxbbnegp18uw1byhhjh8f59vz1qeqoxlulxq8 0 1x \
-8pl3qilaxpzrmuj1jwe19olz8s9px73teyusnmxqsziege3vg3wof1l5kzid6r794rdojwoihr8jbjz171d0niuz6e9ywo8oxtyye8ph \
b92qgzusm8d8t061mqb909m6nmnh72nkwffzt8ochgb878s1ydo2lclj39ah9qxbrg3apjdhjbhn3vy0weumrlfjhjwf4dy9jk261w8i 26 \
1jvjimo2hpmhphm9ahewf71o0xkvriipiy75q2s7dkko03u3kg66c5iqvbjj3qthm5i9w49qltya09h9lap85gaqeg5vtopoxyw0cgsg \
1vigetz4rpe7gu109sdvi1lp3xrwv6fxheknyvg22wpvd7gobqa0fk3l6jjqvmhjykojs988x7wxunbo5eh3slkl8xbeiqbpl9cd0bdf 27 \
-proipnp81zqu3thpx9f66kj9pzkp4kabv7ib5rot83pi45lcecikpm4cgusrevz0ukf5m55uzwsc9ckgbww06yymw7yv41osry7rfnpi4faps0 \
1e0v4gyspp2lfk9f2b67vj00isxa80ngyinz94lcct3b3xq7s09tgwzm3x53cy29ixbm6j6qpz564c6yp0l2zhevg72q99or82o45xxs8j4rok7 mp32pp @27,1 1bfjrxjkc1an 15pge9mo1b3ls \
@18,1 45g88ajkxmuz028p85jwg @11,1 uuirqv1p1frydqz5mjfw26gs171q3qvsbgg @u,1 120km1yimo0azmjq6c535j6akiww27i5jeedg67b4 @n,1 \
2q8jrgqjupqg88emnsxc1qz9cxr8v9ja5qjp460gzcee5h5460n67mdljxco8f579fje2av79hmktp6umhf9ga0o17ijgflbugw \
5mjd8hxeb46mei30td5mi4t3btbqljbsg7pzwmc68q5m3me0z6u1aoarjmn8mvgnvq1ncroqrnqtjxz0g7fbdsprqry7k6z4rs130y49 \
2z0hngzq6nagkskpt95fmh5q2vkto3g1cac0sc8uqo3h621tht5nzuul2js7c1xgnm8sozuxnekeb8810araetbv6vkvhcw7a5zwjlpd8z5s @f,1 \
3zmbvpaf2r0f5cfjo23ym5n63d5t88k863uscj2241nw0384hdnl2ybbvurqqy8aajo4yqkms1bhezn3vuq9do38e1q6wckbpbgj4ycjbder6rgkcg0 \
datdpz05mscfatft2vnix59r7d0skgvne9rqc3k5ulu8gwds5z7bl0sbam5hq6fvlvcp3qcty851qhsbob67iinowgjquv0ikeiejpekqyo1v06kgu0gsn \
vo6dgg612hybrn5uz8mgtrt9otpg23k5aoz7bud963ez52a5isz8i0cq009h7yavq8xcrklln4fmgp5k0dy76gs3l2m1nwhiawrjz03mx43jl26j5z9z4cwmio 3 5 0 @10x,5 -7nxgwh @q,1 \
-2djumd 0 @119,4 @10x,4 -3a5ls1 @c,1 7f7qdd 0 9 p @10x,4 @9o,2 @9s,2 @9q,e dlcgm4tsm749a5w49 @10x,3 @9q,2 @9g,4 5v 5k @6,2 2j 5k 57 4g 97 b4 1b 2s 1x 2 \
2pbfb bwo3k @9q,4 139lvx @9q,2 6rvsmx 0 1 u5iz @bu,1 @nd,4 aoz8z @9k,2 ke6v7 0 1 4taul 0 1 7fnwr @9e,2 5vw03 @10r,2 tfdjv @f,1 b 267cbf 0 1 133ojb @11u,2 \
u5if @1eh,2 @9q,b c @8b,7 @8n,3 @8w,2 2 0 @198,4 2r88t1 @1dh,2 1d @l,3 @v9,2 @9t,3 @1dq,n u @1b5,6 @9h,9 7 0 1 l 0 1 iusxe 0 1 g0inxs 0 1 r 0 @1bn,4 \
@1b5,6 @jp,n g @9,6 5 0 1 f3fxao 0 1 1fxjmd @1c,5 @aw,e blxch tro8w -i494v @h0,1 -ajm0x @6w,1 14uf9h @4z,1 7ijx 7fx28 cs9r ntc74 -6lj49 @4z,1 k 9 -166g3o \
8mdv8v i -3pl3lcl 7nwbrvk r 2bxifulj4b13 3yl7ch4kk7b4 j cwoh57b 5gdz035c s -aym327n9c0lp 3rbumfu9exzi8 t cbdq4g55wwgq7zxvhfl duoargss8f5fz5wq3zk 12 \
-4hytw7gez9f5s0 qsw7wvnkws81jj 1k -5hsb9mdfte53pc 0 13 1vjit2ada9hvl2u2rds2vo71sen3ls0 10y1v4a55fp03oos2i495jmvxx61mfep 1l tazmhs5jp1a5ksq4ywwr5uyi4hyl1c \
5a09l6lb28pq8o40cvgqi8euk608chj 23 -de73d2a4df5d83og7sv9baq3jgtg9a8 @6,1 1d -az3e78g30ep66898ki0u8m0cq24bjeea6jub y1dlyt7bpd3f0iljpgltqvzguexh3frarv8u 1m \
-qqzzm97j4nzlel03wig1fcaw6zg4v450oao 5o89nsv7y86ki33la8rmyhbwt2hkukmjsn7h 24 dbt8yh1p44o32m3rhw9lc3liwkg0zadzfuo 0 1n \
-9j9tribq8gsscybhjwg01tfnydf6iaeluaqwwsg0 792erhytdjzoryijiwq2fozvuddukfsxtr88nsbev 1w -e25nkqp4t40g2ekctp27sukfedpgyiqqtvb6nmwl0 \
109c1thu2vryfvskpmjmc6gzf7ux8u70p4s57axl2b 25 -eos7dqpsy0vkm5wpvnve5tn13ik0fs9ka8fje2qpi 0 1x -2z2wsag64r7i0zrb2j5nlettfm7crxt9wtj7p3inkkn7fcm11gu \
33ta72a8hf3ez23srbytyccb0tqej0vp59k4ehma1qhldej467t 26 3hq8m75qkmrvgwhodp2an2ev25fzr4dxcgkk1udeg6hhxl7fx1c 0 27 \
-tp9csth4wno6ghw82bv3wp3gjr6clg4p1wlrilmqxdoxxtljkh1d7secj0 1bugvggxrhg21azzt8lz7jyo2kreyyxs3bz638su216d1wxuorj38oko4c5 @1m,1 @1x,1 c9vfr73 1zalo8kaa3nk \
@18,1 4ge1mlfv5pm2xhc @y,1 573gpood51hba6eolrh93alspx4s3j7k h0oszelnuojpi9aruqawvfzqf7gqjpvndxmf 8hib8we3u64yuc9tnidhi7arkby0udesl2a68 @q,1 \
34l3owm3ym3udpn43kzq6bdhzn5iu91imh5b5key2o @j,1 96ksa55eg5jwm8ol0fil5tpymr0g7cz6x7lt5384nscuuzmz09og @f,1 \
39zj2nqlx4ypb8c003hvitbxv3dfsnmz8jb3zvdjeawmzz253fvcddai0xa8bgg afxmu6h2iiirccqoth40dfuzjp36ynei7v5sx3m42b3grylwnxoisqdq78mx59jwt \
mpwnagmymqtaswjmtfrhijov1e5tk4rktmhzi93199t8aty9e128rog5z8giv7br09i8w 5v 5k 0 1 -dfy1fx @m,1 jwn9p @2p,1 24j5rl @4,1 oexap @4,1 @kd,4 -bc2pg1 @8,1 1wq4cb \
@2r,1 51qttj @4,1 13dbgj @af,1 ycp uv4 @a7,2 13542d @8,1 @af,2 @1ba,2 pc2t9",
  "@c,1 -7ut061 @i,1 -5z9cit 0 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds \
7p38zvuj5y1seog67 549m2c942qd9avbi8 pw5sillrohzracxp @7,1 dnvme9 @g,1 @a1,4 @ab,4 1h 2s @a,4 31 5k 15 2 2ap7i1 @9h,2 @k1,6 3flyy1 @9,4 @k1,4 i8421 @ab,2 \
u4f1d 0 1 1vokb @f,2 74fhn @1b8,2 5583v @xr,2 155s73 @f,1 7 fllh7 0 4 lhuw9 @c,2 16ztpd @1q,1 @k1,c 9 @i7,3 3 0 @1a2,4 gjdgwz @f,3 @i1,2 2 @im,5 1 0 12 \
@9h,6 5 0 1 684xnu 0 1 ab8j9f @9,5 @7n,8 w 1 gjdgxq 1 7b00dz 0 1 98dgjn @c,3 89oqgv 1 @c,2 lyuy2l @2h,1 -6bm7h @4i,1 1iztzt @2c,1 1g0fy7 @6,1 cwbnx @4,1 \
bck8l @4,1 -cx9p3 0 o 9 @c,1 ocudnl i -11u98jyh 20620gjk r 16jfh3cc7ihz 28ka1fzi1iio 19 1xojucmfjevdi3kao0lc95mnlwe906li5 \
4nmuykn6yzkedn54ob22f4vti06qh8r08w j 95tlq2icgkdxf 385l77yyfhvwg s 2lkxetwqslpfn0tiv lm042sxwszl5ofsw 1a -bwqh13ow2afly6r8jnxiwke4z5e6921r2rmk8r \
kr5y7wkac4jhx150l73gnsdnmptpefsjgk1rls t 1kfmoq5gwpqgd1upgs3b7gp lj2lza49o3embtvlhyui5fk 12 -bk5kpa04bmz2zj4lmo wjn3qt41onf9rilo45 1b \
24kep26hgexf6ol3llq4i5scprdrjlyx3rn77gxrlke9l 4772cr8zqgtd7udnge1hqp4lw8ywlwunpdgwdb1jvucgg 1k -dhyk1gw5ro41hm7fsw @6,1 13 \
-4mizbusavs36an23838dlmbtft1ml963pxc 11ckpbez76f0z4tnbkhbjroa5z62k05m7bj5 1c odd4xbozf90bf0caa7vyplpmd2r9fwxxrnlaawokb17rw75kps0iqrnq8 \
1amnwerg6notgat6z5k8w2w8yxfca9h9elyx5t866p50n6o270mlfw9kqd 1l 12kckmhz5osjepo2te7qdrp68anl76u2y9s @6,1 23 -qezreibzl3ljo33dfy16mg5w5645tgbrrpc 0 1d \
-97g12e7pfs5vtbo1r8pb95kgomf2uzr0lfnu6safmdgrgikicw4twrxzlph14dzl1 1i9iyxln9g75yxxje03tchnyzj63g9qhx62l3hqkff3vhqfcdamltpryqaou0b1s04w 1m \
-2pd6lrb4ef5f22sd7yfus0khh118osrcmdw8dfk0 boi5wj81x714v1kajs16dlep6lgr2cm6n04nwczj 24 -1qjnc0fz8occdyjdafkth95x28hcy2cyr0jyebk0 0 1n \
4v0rx9bbctg94s1i3qwnh9tmpvy6yvglpefcz7g5t3qeufeo5pjx28wkgce4pcxnvxb341e7p380095ezocgw2f2dpm5m98y7sw \
eqikelredp18mazyebzpe9xuj0wq5hoho1i5n622ngzs757gxmrm8is15m260y5vt5blww7ty9l654gl2a40uhdey2jv8vf6ohp 1w \
-9updqxgkqwpn8jnn6ioydix0eyriir5azvhk87jari24iavqk0640ra57toqdeag80jzfa521o2ihjq4lpxxmzjs7cbvofip14w 0 25 \
-cux4m02pxqgzjftgrh3kycr1ei8an2glco70e8pd7y4mi6ahhzvvuwlyzfmqsxoycrbysijzewghujc7n46zodrcwjhtwwzk 0 1x \
-v6gdb89l5iinckl2vrbmsghsgds96tn8knpmz4pb329rqukfqsx2h8npqdbwxwkdb7xjasvwjoll8v4leq5nojwzsivk1up0ya2wrordhx \
zw40ygdb228ifqzss8uz9lunpm6z0ws4lwkt3bcr171nllltsyp4artgwhp3vbq1t05kdo8ok74der3u23nvnalnkdboji5u8zj2q5mqkq 26 \
gkufwndof0ba91xpzlp92t4vptupyygknbuqu6nj554yz484hubuyexa1bepi7ibvpc1596jz426nrojt14ineat1sjr0pddo3j4l3bm68 \
hy20h86nj1497vhwe4fhmsxbut3hige2ayaejnodilitssswwhck5dwqg8ujxnv0wi2s6u4ca3k6pdjx11txtnats6nu9r2x4hrjd2tdad 27 \
-1n5sniypuuukv08qkqm3jlkgphrybrfskhvodhuiqjvyzekfx1b3idjz9txpcg7gx6iphbcc6yaujxo1ndyr68lmmh56gjqie4243ytad7ea47ssu8 \
2tomkuk4zwbpqwj2q5ae1m6rpdjgt4srydl1u6c5k06j00j2v3cyfz5169d8vviu58qs2imgpap6m5ie1wab208005pk7ya9ofsbzubfgxtttegyrd @1y,1 @25,1 2m334rp2osj @1v,1 @18,1 \
7esz6ce73o3srfxrbi8 @11,1 82sot1vdohl2ymk37047upc2lerdgd8di3nk @u,1 4af7bmwf51h73anhkdzt8udajqxh417pljud5w6m8 @q,1 \
5pvx15ba68hht3cr9bmuqwc9t6a2frbu302qukdbz5qv4lf7cftfs9ngs15ovyig5guhrin49yk8agxrl5ugag6agmtn28pnyfwg @g,1 \
b7271jnwlpcp7trtgui568tpx0shbozp23qptm0rjhaj3fqzm7aoc9n8mhea5uvesskmm1tyunvseg5unavzz6gic00rzir258nclpp47xutq8 @f,1 \
7kouymc31k95bl4o6od7932nf4wqefoe2cz7pzh1t2pf5xhwwufmhlox9oucuvsby3tbr2rbob67o4on7qlkeehh71jci11he15heudojynw5ruy9eig3k \
4ldkpu9867tpcnj5zbdamna3i5i679odymsad72u648gyrbciakchkr0l90vpmu6t9rzc96c92tw70olyoiu5hbqqco4mx427sjg37oz70epbsobybym8y90x \
aq9v4jz8wxfsv18fagpgsoijj8jtgdekrd9qufrcrecc966x4lukvhrsb9aczbnqqd7otnguwuxn1yvkjnmew4mv7lasabt7m2nh4uz6ucj8robechxzp90mjfrwg @8b,6 -1wq4cb @2v,1 h42hl 0 \
-avpox @6,1 @8b,6 -jwn9p @5q,1 hfh4n @61,1 7x5rpl @6,1 @8b,4 0 1 @8b,4 8ye7 yakg @8b,4 @im,8 5dyrcbrk8ns20qo0v 44r39rdgd958o5zwg @im,2 18zbg3 tro8w @81,4 \
fv m8 5v 5k @1w3,4 @c,2 31 5k 1q 2 ix2q0n @sc,5 6rej3 @hp,2 n2qu5 @1w3,4 @8b,4 1awd 2bq2y 1 55jj 1hl0g 1 aavd3 @o,2 ogl67 0 1 no9sx 0 1 4qgd5 @j7,2 bj98h \
@1w0,2 2d092p 0 1 h1pt9 @165,2 @15w,d @8b,5 bwu8wl 0 1 4mj80l 0 @h1,4 @gd,e 14 @id,a @iv,2 7 @c,2 b @iy,2 5ighm1 @9,2 b @1x0,3 @jg,c @1em,g r @1f,a @u,2 \
576qrz @u,2 bc6q4d 0 @9,4 @1c,n 4apue1 @6n,1 -wb4kl @51,1 2cdahr @49,1 v56ul @4,1 gem1t @4,1 1gvu3 @6v,1 -3xkl ntc74 o 9 @c,1 133r99m i -hzyu93vr \
o4zhpxkw r bge35h1xcez wc342gi71fk 19 4tl87jw49pbur7it3wpren30ea55xhlxr b7pafh6pdrpicf9amcc3wxce9s3z59x98g j rzdep2p3ufor7 83570x9qlgops s \
9dwemrhmlcbnm8p5 3905nt7cea6wwxxc 1a -1wmjcrs70jw2b0hs645nwoc8ficlvwel458iior 3r97yrnzb7wz3liikq1a6zi8y4dh11exppv7g8w t 3tu2jqgjcz4i9amf3367t1n \
312ktjyi8ftmmscxqcgnyrw0 12 -29wg47zxlg1yjphkdukg kcskpnptsuii591dpfqr 1b 9ssxqaxtub212aojcwj7it2bpubmrpmlw03u8zpnrcw59 \
11tq7umma6byetf2svvhgepvfcp0qt74qh9wq1ye4dt654 1k -7xvsz1t66uhxj99fmt4w @6,1 13 -1x4wdq8qnsrwdb0jc3rjk553guyv2ejca1vk \
52jylh37oxvpkvxd7icgn0pnqep76s88etcj 1c ya9eolvdwo62l2zkd6s4l6mzvdmqjch2t1qd9j7plg2wuo9env59ruc00 \
19kzbwzod2djf5xkm3v26u0cimkfuxjjtgp40hpuj5s31tgobz61gmrrb7 1l cfo58moy2furbx8fxh20ledi8nb5u9gbaww @6,1 23 -4jccqdckng93e4imu4y1vrp4l03qsws0we80 0 1d \
nz6snfdnttpvwkg58b2qf5rcf4zeq6uxhkwem9db4dyanb71flfwzwvq6h7bvuxor3 65lr2prq5rpjkapqd1adi00q1tub6f5hyxch2wvzgwgis5d0ssykgny4xe6tgq0yy3s 1m \
-c96ua9pd4pbdajasi9mpv85o3gxaqyw9jh7d7ri8 1w57dbxsu14b1p0ax44jxusbea8r6h8nomnh0pf4z 24 -484njqsgg5ju6ubc7hh5906rgztkou3hasud0k2yo \
d90flbklu7u5bv24fsvvkzi7rzpa9colsekb4xxyt 1n 5gshhyn5a1uvdpjl4b50davkqxqjsurp7pf36y3767vwbeev8s36vn4i6wxjze1c1oe65ym78fsagwfb42ab63ko53ioz4ivu5ts \
cza2p7dqojlcmnofsrly30njrlky7636zp2shrv6n3yajkeugep1vvvaw0df6ij94pst5x526ynko0sd6ubw1s4usom0i59bodpp 1w \
-9lfr1qdm17wrb0em3sdz96dpl7g01ng2hhu48e3ij64sg6vh2c82icxcnbabnlip1tbycmffmkdd5p88t98uelahvq03wtchua68 0 25 \
-ch4ha68qbnv6slxwaaau7hwx42r516azl1e7k0oo5507dwqvwfqxdg4j7obm3wmjmu63mmqff4axuwvf2q17joh3xqtkalw5c 0 1x \
-se4am39r2h5l7pb1f9nlunsw3uhabm67iqk1bpvrfq5lp6m82frevut5bowyhmbsb95u0l48cealv7gocuzxn50px81m0svasyq507w84w5 \
ypxvoaataiu5kljhkumi386aat1swtk1gfq7n4r6azx8b7kig5twhsvjis020tmuajzhgi57xdbtu1kxlsck5hezh0e163d07gy685d3lhf 26 \
9vzh4nftruu3ydf4hk2c1z0151dkwyct5l1bj2115caqpw8n494rhxzji3luhkk3szitu9kxa7vpzolwts4qxagn6prlbgawhsf4qdhslc0 \
bknak3flria1uv6huy7i12q3flolmxuohh8qjpl23nz2rqiu5dxytxmii9c0o9vm3intti1qn4fxy0iz79g6ptszto4oe14c2hne2psd75t 27 \
-8fbaspbc4i9sw381o73gscji2jseimh9alszh02ihqwrivbxx76bx7xhoidrz2dy7sdbg0cqo1onyszu20ntikd6romjnffbpnuaitge4l36hombk0 \
fs4dixhlydtrpu5ikeuwkhyr83v47g2fhtrvmgxykt60lpy357e13k1qxbat7gdsycopupk6g6pv86hvc61ucteubelqpz9w2a8si2k56zkvtbjl85 jjvmmt @27,1 13aylwkkouvf zxfgiqc7tla8 \
@18,1 2ak7vo0ahh56tspcy64u8 @11,1 2ub008xxhzg9oubld2392dg3snrrtvx6mby80 @r,1 6zlcnpql7hdwxf017ronzh0jko0crbt7g24y25k9hc @q,1 \
6hjxkary1vuw1gea1zkion3vuq5z72yo619i5lz7x06biloxwdr8qtkmk3u0filksn19zh1o2jm99hzd5yun9hgaby9eie7056wow @j,1 \
jq18x406h24ank07ygftytmpsupx1j2i4uia6pagvd9k6c8p4p1wo7kqq2p54mwy5q0ztk1kfmnzr3g0pgiy2a0srooe697bpznvveltdcyqhog @f,1 \
17yqsrjq7p76v4rlw6wuczvm98ilvf23y1w7ulplz3hajusv9v91jtqfnr5qijlia20iktjehs3tfuvyy9rq7ezyir2n0xz86d12oeoasd5bibspex6vfuo \
6893keua2kh4gszl3ckaxvbbtwg4jqvqt2v0tr39lrt258xwy9z6k30280ykhxwu5qyd6exspy19by3ifwl10khwtbop95xfeuxy9e03h83jpi6ld7arcrxyp \
ezjg108lo3my61kyvh75nnj22kgluon36jo22ziikqrpjnsc1mdz66whi81ebygpjrxmh6w5rlpq7fmqb1d3m0ipvn4a49osguplke4yxz7238wt6k56kk2lswveo @sc,4 -rc9l5 ntc74 -5e4tvt \
@o,1 -2jdo3d @2z,1 -7xn6r @76,1 @1tl,4 -gr6gjx @a,1 -1muk8r @a,1 -1ptnxz @4,1 d98nz tro8w @a0,2 @a4,2 0 @1tl,3 @a4,2 @a2,e 6c3llli9typ9dg60x @a2,5 @9s,4 \
@id,4 b p @ac,4 2j 5k 2w 2 c6lr1 @hj,2 @a2,3 kjb2f @a2,2 4f8v5x @9n,2 1nj3 4rgu8 @so,4 4im49 @sf,2 wlep tro8w 1 41ngh @f,2 2jgsl @ig,2 qkv6n @6,2 qkue9 0 \
b 25f1qj 0 1 25f5kt 0 2 89nb ntc74 @so,c a 1 gjdgxt @c,7 2 0 @ab,4 4 0 @sr,4 g @c,3 vc2sb 1 bis1r 2d1x9z 1 eaq0fg @u,2 6 1i4hwj 1 1 @c,2 9 @9,3 @u,5 \
@22n,c @1d7,z 5 1 0 c @i,c @1i,6 3 0 @km,4 8 @i,3 @2i,2 @c,3 1nbi4q @2x,2 pqf46 0 1 2b @2r,2 t 0 @25k,4 a @o,3 @i,2 5 @f,2 @33,6 @30,9 @33,q @fk,4 @2l,6 \
7 0 1 11 0 1 gjdgu4 0 1 a @o1,3 @u,5 3 @r,2 @1o,q x3kcl @dk,1 -8xk8d @8p,1 -zdbv7 @89,1 10jdt5 @7z,1 71eu1 @4,1 7kew5 @4,1 -cwm3j 0 k 9 @c,1 5ttb4v i \
-gq2cumf wdmtv08 r 6o19oetjl4l c1qqo151m0w j 7wy7kugn 2kdseo234 s -1ewk7xs24x2yr fa0w0wex9l1j4 t 3xekewq9ajgllnuathcr 4tpvrew82xcfyxvvjekg 12 \
-810vkz1ci3naps 160ld0uubt0v1yj 1k -abr34kab7y6qkg 0 13 2nvo6aq0lp9mrctn7j5ljbulgbbqx8n4 1zn2mjb12wr24qvku3g1octpf5ak8wwt5 1l \
a3251z5poh20pezlhkku3jltnffdjpc0 0 23 -r0kcm6pwoamh8ezoz42d28mwxjs0dips 0 1d -hz7oqzf6rm2qzpp6gs7qijla4enlvyvm4czoi \
1jetzj11jtbkexgi7lfv9t1h4gx7a3k9gw3c85 1m -7z51r3i2g4uusncvnb8d0v2xm3dbiyq215ssg 0 24 2x5t2nv3hbij5h4kgmlh3i2uu1694zdqq3ev4 0 1n \
-4iesj7aoy22engoojq1r30jz7phy8h7mt6imha80 34om1qo40fdl8g33bc7qrgxzsu9uinwvptdiz3sih 1w -3wscdzv7woql3wu43nd67jci8zxwxgiwlqtd7bpomx \
9zymfk70td4etzdvl80qhr4ld4pghme1bgu7m5430b 25 -kbantupwtey434f3m61d6386rybpwbisamlpd5q1vk 1dzt45sz42tm25wxdy43ogrmytnjag3y6lc722pkf1j 1x \
-6jrnj07kft9y3mnezyj7ujgnf5u38koypefu7t5kjoletdj30nt 6nekjbswa92mzgx6n90ekdbj38abv7wx8z1bzdvosi8sxdhcwxm 26 \
3rnrivv8my7fcbtslvm1u5u8br8isnix68kayt21az3dkldb20w 3bpa9nwg54jbhqglbmi7a6nrjm55xlygmhinzoxue94egoqoggt 27 \
-3votobax5i5dgfcj9128z3hdoi39mgublevxm8vawx574crd5gy2wqx5gxs 67f1b8m5kltg9mcue08nwrm8wtnksejvpz6pjkjq8e6jay43e0s2e8lwa8b @1m,1 @1t,1 8bbk1g1 1c6yyo4k6g3k \
@18,1 9firro0bn8zm0ow @14,1 bbcu27vabdbdgg4t9bc9yiwgi3zfsw35s @x,1 wwt5fw9n4lyx2j5qqaxhtuwg7fgmgyyvzufg8w 1zzq341ek9toke9z48sy3jtpvfcahxa09hrn4ff7sv \
10nmvqtbewj15qpq96tbercg6vmtt66abzlpja1hlvk @g,1 bw24bb23gxuoaxw911zwukdpmuj3v4ccmyv4ecp3f5er8by6c3y8 \
1sce79oivurhn7vmv3ta1y5txcuzd2r1cybq2r89uxgkja424m41ub4ag7 484hwe1uxclqyi5yiuvb7zvccgv8vfcocaezfxxy2h2icswr15dzkiuthckni8 \
llm9whxf4mp3bs1ntdka4a4khphcrndcpfju005uffz1shb7mxy299jnqupo7at44n 1b5f7x31pv7ztpvkyl6xl7fy9tulvn3csqugnitj8rt1imon45y2jdslpvgbknee0qfkdts @na,4 -6kjz8p \
@2h,1 3ak1m5 @o,1 2el7xj 0 3tomsh @25j,3 0 1 -5hjxb3 @c,1 19ca5z @33,1 2syr4x @4,1 5vic89 0 @na,4 1plfjf @vl,5 iow5f 117lb4 -3u8iwn @i,1 -q1vv5 @4,1 \
@1tf,8 1ub0dcorkvqf0bkz5 16i9gt9q5d58gz30g @1tf,2 72c201 @wr,3 @vl,6 31 @15w,5 e p 2u 2 ckqzpx @na,4 3 @1tl,3 1 @db,2 hkpi3d @6,2 2t @1tc,5 1zn8v @nm,2 \
xbbcr @c,2 2qjbd @v9,2 wq98b @6,2 mhxc3 @dn,2 mhy7j 0 7 60ebv @c,1 4 170nar @9,2 2dyslz @1t9,3 @26z,d 4 @1q9,3 @7w,6 4 @9n,5 4 @1px,2 5cdp6j @i,2 b6zrmv \
0 1 18 0 @1qc,g @1q9,1e f @d2,9 4 0 @yi,4 1 g3a6r 1 u2w6z @20,2 4odlew @9,5 5 @9,2 @2l,1q e @pj,3 b @pj,2 gjdgv1 0 1 1d @2l,5 5 @l,3 @2om,s @3,9 2biq7f \
@7w,1 -16yttj @7a,1 4mwmcl 0 1lnisb 0 r70bv 0 27gyd @l8,1 -cuzpp @a,1 o 9 1jmvg7 h25prs i -5r5smdwl aj3z0pa8 r qhp0adspyi1 1gwg6dclh1xc 19 \
z63ozi8q6uk8d91xh52ikjw92hs1hwrb 1jfbrfulypgu8dgcvpdhjiaewmoyvgaghs j 17jlfk67cjdhcp kqer5ncjys5gg s 6ed262ok3p3zcfbcp 1xfpm20ie0iphnzgg 1a \
-7crh2zhcq45l604ak1j5r7gse2xudpa440nuc5 fl7nzvpdc54h1brqvg005j7ktnup4zutebltq8 t 2qd96oyg9dxe50b8panuq3pj 17bjgc8v93rd48b8egsfuofsw 12 \
-9sehsiwukurf9cdya4 tgv9vvpia970v9dur1 1b 111brnren3opld2xl1grhwzj6db2g5ufgkd3qg7eaanyz 1wxkpyiocjntj14n104e9hk5lfqlcz2ikiur3rnciryjk 1k \
-bzpc0c3fg9w6tinjf0 @6,1 13 -j34psr0up7pg4xla5753p165dpaphy9d1u680 4k70p77gb36ly09rss9q84u0e3qkey0c3f5ash 1c \
soe0azlddylmt40jty5mhvp1y1sxn7spv0jyzmyvvdg3z7vjc9rp4l178qo 1flxb3they9uhcztz2gzq292u5cwy4kk1q3j5oy34hp01tsh91tvuz75ds9t 1l \
4avsnbrmyqq6nisly6ru8fics6qgeeb514w00 @6,1 23 -3agm3obclqb9m8fhrzab7jzocjt9wjwi7y5mo0 0 1d \
-2n2x0cttn1okpm616kf1a4ysx7uqy9iawtckhkeib0q6b4d1p5jx32jjz3himiwzvtx w0nfziut0d33vmn7z8kekij3pknrgy5njkrtd2962eio8imfm9fl70wa3w3gb5qx9xy4 1m \
-ooh2hb8j9gcz3g1juk83gi7tjroz4nmlwin3kywao0 31i1rudiq9uetxm4bwe8g3zy6xa13rymjn3te9mtew7 24 -fc621frwxwxl7tmh5ilvbgylm9wpo50liotjtyps00 0 1n \
lgemgvgr3vsp5tjywjps6jm7igtp4k77nmb57fzc2ko9r5krggnvvmras6qhvnmfd0utcgghf92z2stutd4218hmz0kehzqp2juo0 \
1s538l083gljxtrr6r99f83g3fwe1idd6fwdi84jrlosq8439iyy1qdcilyfa71wcdyg9i2diyemc3kaudpdv3zmrofcw988tmfhc5 1w \
-1615ljw1bulutepp64ul2dsxanl4y7hof6lyy1sa9ftr9uo0rvgb3hppprh49j3gnckq0elqdzcduq3quly98s28fdwpk0zrs631fk 0 25 \
-arzton78b83o0s2c0wzk2mimfnn8tay4lh1e4nwo4e3x7fiq9iig4kqzlj86a60p9nayqzbsf0sssxbxdcd8n1m0szk7z277k \
mf26htsce6u1c5i8ni9l1s486ydztu6pbhyfggyvbfb382tsueb78v87whmgufccpukd3v8klt85mkdkr5q5zapfm62erowfy1wz 1x \
-10de3otrmummgj4ag6w60kjrtdromuxscv0e75c7g4mqp1d7nbb6l864qkis0b3nsdhqaxsa7eej5bm8sf5hfiwn60obsdrvieri3328f34q9 \
17rujjnit2rrcbhejc49qph7gk73xs79k9gzpr6sy7fnp03f2oruekt2dronyxhk4g5qvvgdr69jnbwsbhljx783d4y5w007ba0wmwjgid5tq 26 \
i9rtxhjvjkamvy19htal70o68h5wq5m5brejv8ftwh5hvppisza4msoqdkz41fsyo5i8pmnc8y4gmee2g5cj3fuxzqhp99o646y6vdl9w000 \
lvx9rtrejdvo5qp9o24vcqlqa3jyw3ms4qhuvleh3ptui1pjcdx7aej6vubzgqs282vfxq6vl4rtnye5qsrylm1okh2y003nn0gbg9q96kwv 27 \
-gxqkerzfjljnedpfemw4ni819h6hnks2evbfng1qi5pixcn4yw2uxkvdj2qcca34k7rh7djdhnie457cloikkblp34i8nusukopkjxmqtxf9lcsv400 \
uayguluwp6g9gwnqkxkyqqnzm9b6li93aa2akvll4tzd4jdzih54n4c6wq1d0rnwtkrd0djd11atg6b9clzdfbgv7hgwszw2few94d4kbd2n9b305p7 6eb55x @9t,1 xl6me6v4zgt foa4jyed1wjk \
@18,1 5yb5punsr95qoawzn5s @11,1 xuzww9houghms766hn0gq6y99a5tgvgzh5cbuo @u,1 11pqq6gu1jc5j68izof2xrrozno5pgaexcxcyroueiv4 @q,1 \
l8lkd5ceodegwjgvu4nj4d1f16k1tm92lc3csxu77397t5phljz26vh1u54irydqfdz9z25y7ezmej2bfagg9tuu9rijiquohx8xds @g,1 \
kaz2ofvi9ely2cf7e176c15cgnlaqv825dbkn22hvy34kq1dyo7wjld2axui0ihckyglitjfr24bbxzwpqlxpgtc9ina3cqjsqvja50c1e1495c0 @f,1 \
2b550mbp0fs4lqjkgar61lz4sbvzzjomsgjo45hqq9ee8fzr2xpajxgw533zn7hi54p2uxdbawtlbj1krnablp7oid94po1ld1y0o9ss70mamqfs74tky800 \
vnh6w3sq81b786zjm352zzf1tqllelj6ps4pjz6jabv7evqg5hl5gsslz950n3xiycsm8mrkss0vh4i51zfsortmz0zo2eh3hzqhhuzpipzmtd9jje575h1ptd \
24quzxr7eb1a9hffg0nv65v379z8sqwnjh8q7nhpizujd5azzblu9hb2movj1c10kn28mf4gbphl7wrjxafs2is61pjuba991nydmuyqxfdm9okz4ciybgkves7lybk @de,6 -19ca5z @o,1 cyypj \
@4,1 -32hl5 @18z,5 @de,2 -3ak1m5 @33,1 1yn3vp @4,1 3sj1nr @de,5 0 @10o,5 4fd8vd @g,1 @de,4 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 27d2q610qmh4w117v \
2bg3uyiqeabpqt668 6m386i327vfeo33nl bl8jaslnzfmkq1uv4 5xzoo4uvu6ig2807d 4mw7px1gsknfhmccg 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg 69unix @de,5 @10o,4 31 0 \
@qw,4 e p 33 0 @18t,3 j9absl 0 1 @d2,3 1pgyd @i6,1 2 6b4ofv @dq,4 @10r,4 93e67 @9,2 bp5gf @qj,2 5pqfd @cz,2 qwicf @9,2 p4bnf 0 1 ck6fj @1t3,2 8bsm3 0 4 \
ak1t9 @rs,2 167ts3 @192,d 3 2 @18e,2 9 0 1 hzyec 0 1 g1dihp 0 1 k 0 @ld,4 @mv,c @9w,w r 1 gjdgxv @ch,7 3 0 @rm,4 f 0 1 1i 0 1 59uhzx 0 1 b9iyr7 0 1 28 0 \
1 o 0 1 c 0 @2ux,7 @sd,1e @3,f 9 @vg,6 @30,6 @rm,3 i @f,2 1p 0 1 1i4hvm @v4,2 4u @9,2 10 @3f,5 8 @3o,5 @2x,1q h2gje5 @8e,1 -1cpzcj 0 f1uo1 @86,1 1ub5sd \
@6,1 s6of tro8w 668l 9awbs -17l8z @2yc,3 1o7eo4 jewxw5 i -ibl2pxd1 nyuw2ce8 r 63ghv5s65bzj hu5jxto7k35s 19 aaj3zbt3zy0p2gmnzs5hymcpfkhsyrdr \
fro7dz3gg4ad5apsod3pjyo9smanv7368 j d6fq7xy57giy5 52x3eyqgmunw0 s 127g3p92zzj9odpab h0lckz1nsrj0gew0 1a -h2kq5o3jkxn3h4k13m1k1ecnvxkx8bc9hqlyt \
1443tsigxv7qebz8lk6hjfkvfa3m8kkj4svzjo t 2htrhb7yre97ajfime09dsf5 27popm34rgf80lkhc3xsncs28 12 -awwiajofux4h1d5s4qo0 2z3z66nlqob9x0l77z6p1 1b \
27kmfuiki9jykwio73rc4a0koa89tpojvbg8aat3rfkcjo 7tvcqt8m64claxwxnic5b63l7vu40g3v2qyq4sxnb431qd 1k -14rp9y0mjsrfinnif1mo0 @6,1 13 \
-jr0aum2r66nl1gt1aeo8nu0nm9m0b4dawhs0 1kghpbbpn0cywfzjf7yvzharbsq09c45gsr4b 1c dwi0b51jd5077munnsivc4l15v2srbt6y935sxjndtvo1fo5mykcinnaww \
hqudh6dyf1fdqn96o2os2glkck7swov362b62dwfpskmzgzzg9trrxidhn 1l 3g5ya44c5zj9w8300cu8guncbn2e5yml0w74 @6,1 23 -1fvsqhr93f34tphkaorjpco67zc8pucwy9n9c 0 1d \
2x77npy9utk3yw435oblw27j8r1abnme8q9pm75tbrzufeo135n1ahodcxlbfyyfun p58xhre18txi7cykdkfyg3ukiix9ipvrtwvp39parqbgqj5ks7nq291hjte4an89oh 1m \
-8cc4f16uswdnq190l4jidfef6zwzkqfq29zikq2o0 1bryop918z5hnitdjbsx135op78uf90ey81js7xxd1 24 -f3z3oljsjel9z200ovnvsjf1icnuyl99iq1gw7400 0 1n \
hl94e4v80fr8drv6a9cwkoaj5avqb82kxxufwu3v3dhgwdzvuh66lj1geq21bkr1p26o3vhbon2l8tltjegjjjn6c9o69n5dpw5c \
15el7s031j73lxqi7bfy1rcypwf7n2yoycnh6hxu94qtpqi6n7kcigy79kfxddx14liphimvk48g1tdjnt3migi8klasm1z7nv9wv 1w \
-u5d1y0gb25f0mb6vuav1gn19d008w89xtemtc5xreei0p0pzh6brml25oswuyewa42e248qo6ppjztezu5as9ztfzq3x5pd9q39c 0 25 \
-nxpbiegwddtcwqrzbpyueio2lf2pk66i19f4xwo9wv1x3kqjfb20e5fj0fk5x1zjdnah4drv7014dcehd65r34p52bfdxlkhs 0 1x \
-8ap479rr8ij55h9mtfmx3aj1trgpaxduyxu1e0lq75a37ncs6qyo3s1iih2qelbu9dexf2jqghw2jfdpgme2b18pppu61lob7mdydv9urafq \
aenu3ma0rbmggicgsc3i3vaaqzb96vf1imajg8fsoz4exs4brh2wv6lbgmpy32owvxpoowj17wy0psyzqdya8v2t1zbd8xv199i4nm7nc5ir 26 \
juvx5z4x5lssvul3sn4vutmkpyejih0zu05r8pbq7q714sf4lqy5i0avs5nf82sj7is8gcqfwrq6a8z4bhtlpjnooc5viac7dsieglmu58g \
oz6t1hgumdhwatmpw08enoopsr5euw7auaawa5upnxw71vhl14zsh8md3wxh06glbuig262hbso1pxj6k4ool9sc4r5olggvtflwrvpk0d9 27",
  "-eo13izs72pvu5wkiokui0dr2umeubuybxtuun4jwoixf9yekt4vmt3ss0m77suqkddcly10chqp2ksgjccftg19rhdwxf63mme48ucsbcb9kz66uneo \
s08z9me98ypgau9hrftectpmeeb7etgcewikrhnhbzkgu30tmpnsgekqnuhkpawmuizb5nl8sdmgnshhf8n4cxipg84rnar2k556kq16l420a7f2yvn 3vs6s1 @az,1 ggnpgt0rz5r 8x2rywu3s1kw \
@18,1 biz0la5jmooaim3i6uww0 4pdh3xz4x12wpbym9nwnyfw9ze60s0cgee9cx 2lgl6fibu26n6h4ijzpo77325a9pbvrspx9gcg @u,1 pxpp437yzu7bptmnu9upum4an3fvigwlztybdu3xfk \
@q,1 ij7gy2gbvmckw2j39pcqt56ppwn4ff3acxko277wxdxkzx11uzofvoa4sphthw1tf0u83z9rbe1e0pgvjag03hjkpng4qxl9fr0u8 \
22xkf4gejv4howgw5o0p7z225e9g8kolwiuwouhk4ztol5mgr3ezdfpv3bqsf0jdrzjjc6i7fze055sljoe21rtd0e9h1sdengatqbn4o13r \
1qwyjvqiaiqv65kkv3t37sj8wxztky7jth7ye5hgbz4quxncrkne8l70r0dp6um76afzxf8ji6lksznnk7x29mg0qh9fwv9ca1a4ld9se11uan7k @f,1 \
272i97owa1p8qvi104xmv3m9glihoo20978xz001ayem8tf0ubrzt3pj178jm1lmm5jfctems8cep42x8z711syr41kykihu8kgz5afcw15xhlme1j1hpxc0 \
cf52n773v2qlxa1ty7c08hhxybjg2sdt3e0ft8hbnv659iq1lrx8603bgozxxv94bw3x63zyekd34j5kwiw13ppxb7gj09ucuvn2tjprb3g67195xhicansyi7 \
uebciuubb64z02itptcmk3e4v8qmnu2r6he67m8d1hsz287w6nt70frb05evi510qqi1e46xrlfxlq9jyzxnfqwe3a4n0b9fxuqc80nfa0skg267q6ux6ic19ukw74 @14r,4 -9a3usn @2p,1 \
-1s1ewh @cv,1 -1cm4qj 0 -pdsc9 @6,1 @14r,4 -g80e8f @37,1 -1daax 4ng5w -qldl 7fx28 6qf8bb @6,1 @14r,a @e5,e 3ikpfnqu5c01g2rzv @4,1 @e5,4 @14r,6 @2yc,4 \
@8,2 @2yc,4 36 2 57kq1 ntc74 1 @e2,3 3vmdz @j8,1 2 4uc08n @dk,2 vt7m5 0 6 @5h,4 @f,2 tp69 @rj,2 i0spl @f,2 4ebp5 0 1 3d2rr @rm,2 4bg1h @c,2 ll7pp @2q,1 b \
jlqkl @9,2 26euhj @fb,2 vt7jd @2yf,f @8q,1 7 @72,c @150,9 @9q,3 c @9h,2 2 19sq85 1 c @9,2 2tmu7l @9,2 1zymt 2erwn 1 2f @6,2 3 @a2,2 h @aq,3 @6,2 @126,c \
@129,12 @cq,h @i,e @3c,9 6 0 @i5,4 @18f,4 @2u,2 2u @2r,2 7wr2ie 0 1 8mme3p 0 1 37 @o,3 @36,2 2 @i,2 2 @6,2 @18o,3 @3i,f @3l,w 3 1 gjdgxm 1 1 2d1x9y 1 \
gjdgp5 @6,2 3m 89oqgt 1 f @6,2 3 @6,2 3 @i,3 @6,2 @u,4 @9,3 @4i,m 4faxwp @8b,1 -22wxnp 0 -77ic7 @ee,1 8s7wj @8k,1 9nyiz @8,1 559 yakg -1r023 @ar,1 m 9 \
-su1cs 6lpw71 i -75hd27f bqm18hs r 2stth8aswqvj 62evumo09urk 10 -2gv7kh 1ilpyno02gow j mgitgoz 8ap7om8w s -7tq8rj9zq5jt 4adgauihhgxds 11 -3q079k2auq5f \
h5ht7e1xxvpj4 t 2ko9o79lu764vkpfmyv 2om9bnh9rbqyjfpgljk 12 -21omml2b05wi2rgzdrt erefa34zoam9ywe1ahk 1k -erocnscxcsl05c 1l4fla4s3vke15b 13 \
7fv98d9oe8r8o92w0bexorfoepqx0x 5zpjqb13qfg5zn05byn8f8uozqhmp08 1l 2d93dr71bsuiu4a3rx9b93axsnbrpc qyoysdmysxiqydinztwjwlu4gt7c4j 23 \
-9r1epedsrvccdhcwek31qctqkmwz5s 0 1d -2xmkq23oemd7x4hpx799lqgszvwjom78cji667ashmakg0 6ozvjhaxcdqwui4lzmukxyvb223vdppgptrsv2c9rynid7 1m \
-13mosjaj7v1v85ycgow7xzqushtqlj566rxnrkxktmblhc 0 24 vfprlxwluzefccls161xn7bdsbvc7rfcv64u1rab8ejuo 0 1n \
-138dxgzsz3z0plrkb6ddbe4xhp6xt2ou6hftudo5ddp6kvf40 qq10ybbi1u668ny79txqfm9d1j99zec1swi9dskj5upaax5fn 1w \
-7i6dlalnf7p65y5c7okrbgws6dznlrva21do32d3v5uqzzw0pr ik2pntuzj9yac0mr1tsfcugi22dfxkyd92koiku9b2bk5l0ruz 25 \
-1b7bo82c85c2pokiuyycc6vxs2fi1e1c0zn90w1twhg8yrlcxvv 33cg9yz5x7npq03siayqk52r0ce8nlhq7ifg33h1judxcxi4n5u 1x \
-1oq4jly4ob1316z8yhxraw9gux49nifp5j46ark906pr0ai3pwde0ya1y6ln 1sqmbh4ibg9huwzcjfqb0u7lz1omgvn7dg0yw7t8mwo58o0asvh9halixmwx 26 \
ovozlzs5a8lnjr9impigwowgp22em4sxxf7vajp28p0lyfpicxfqtevnaow lkvftpi3tf5yazs6h8roa2jbok7hmjqghcbmqlqvmw1qw03lmhr5rj6b7mz 27 \
-2dgdm93d4lk5pke873aj65qie97hzwsqymnpopjde8sj1ea39q4yflo3fd2x6gjvlm3u 3v7cw7jbvwvpkvq7arxr7p509b4mkw2k7zdafjym8rcae6uc63anweatgkbk2yn8jj6v @1s,1 @21,1 \
9c1d571 @1m,1 @15,1 djwamq7r9fpy7ls @11,1 29k8q35mpllcjk3phum6674ee5yz668 @x,1 5vqxlt3mn8rg3jzyol6z7lbxrqqep5pigr9ah522gpjg7b4 \
28632uxyi5iiipzultht7aus34lrty705epis5dplhk3uwrgax 13utxcr4shh9u8pruhdwi1iyyjwvdhq9q8suwr7p1fn4oq5szgg @j,1 \
5n11hyskdpj8jku9clkuj35l1ggfq0zztpfsu9e3sboeausyl2smafvxt14hs @f,1 9hkhy3u0vuodey4a944gc1p2cwag3mppvbbsirfntyxnfqemqnxuzkjaeno0d4efcps4tslc \
cvn7gab1wy5t2fa15ro4c236lcxtrsj2hidrtqa1hvuqlxit4mld8a9erum2nhtcwxfwgnzi2qdz \
qxh4cgs0p2hgqj7gml4xbg38hnzqdldr0gdaf7myn5bwu6x13j4v5v7jnckyziuoaot1vjgpc9e7usqo @sd,4 @2z6,4 bs1vf @bj,1 5vyzhb @1t1,5 @2z6,4 3au5rv @g,1 tpu85 @31,1 \
@e6,2 9 p xfwr5 @m,1 @e6,2 @eg,2 1axjmh @3l,1 -djv02l @k,1 -1y2xdz @fs,1 @15r,8 6uv62zprycvjy8sd 490y2xdexpq1p3wg @15r,2 to64c3 @16,3 @sb,4 @2z6,4 @a,4 e \
p 1b 2 5jzqdn @2l4,4 @15r,3 3 8cz2lb @9,2 mrmor @6,1 6 117bx @1t7,4 4 14m57 @1z,1 1 uu935 @e8,2 20ij7 @sg,2 ttbgh @6,2 7fhml @s4,2 tq0xd @sd,2 fsuln \
@1t4,2 2chbzv 0 1 2ci5f5 0 2 mrmlz @eb,d 8 @zu,4 @2bq,5 1wwcvl @10c,2 asoea1 @c,2 4 @2kv,9 @10i,7 z @21r,3 2 @bb,5 1b 0 1 gjdgvm 0 @o4,4 @29h,e u 4kegh5 \
@21x,2 byz0gj @c,7 ium0sz @2t,1 -1p4j2x 0 lidgb @58,1 nmhh 7fx28 2bvfh @37,1 1tww3 @a,1 -rjejn 0 q 9 lidgb aljoef i -71eqktj c2t6zi8 r 4u2mbg58fylz \
9qk5ztnizpxc 10 -5sumvras1 1spvkgjun7k 19 bb1ojfy8i97k6qaefyo7ls3t43h5a41z mfzup8s24ohbb0eser1mwg14ikt2g2zgg j 9brjdu9vcxsq3 3t2wd8akoc14w s \
cds1qd74c9nyalh1n 2u0n0n3w8saxu5l34 11 -8l8prhc81jwtdzl 19woraecpjxq0yww 1a -3xa9ggq60q25jq5lsgig8alzy4zfpcnoz6r8evf \
72qdem162437rypv68j3a1py4scxlu7kdoi4c1s t -1hwcpk44vczjhrew3jng81t s8g5msutd3dpq074ciswb9s 12 -3jqtueddbyzg8ir0ixdcc17 ml5q3ua939wkksyhvm8pum8 1b \
11vn086g68gw6od5t4dfq6g7od7gl1t7oe8lucpc0bt9gr 1yi0jgunxb88cyohoejkbc0okrlj6y7ov27mexms27w90g 1k -i4eq671u6o5dllex14w 11xsm7w6s11gdvfh0jlh 13 \
3hr7cg04ensbv1ox8gd843adkuf3cvmsktkt ww5jv9mr1b994jnemkal2989mvy0n609koug 1c btp30nhdfrhm4i3l6btjsajk00xza1yfjipsxuwqmo24nd8bpuay1ewj4 \
10yjlwx1uq58v7lkmrhn7hl7ou1v0v4qnjesl7um4pdxpcftmxl5zd2fd5 1l -1mx6wu22x2m9015ylxitzu1n6xp0jr9awhs 440ozepcdnwnn2gfbtjbms5j7czr2w91733t 23 \
-2f22nvyhacmffe9typkgf5hqnagi1rr6n5z4 0 1d -jzmyiqo6rtl7nmh9m0b7k423tx5p37wtb6adu58lvweq1g23vt53rd8pnhwoq95xyo6m8d0 \
19cd6p7s8bb91okb7nkp7mrm4p0k68l3yf3xsoiwh8i57n98fspfsly006i34h6nh46nbi9v 1m -r8dkj8uwjt9108l1jclkr08wv0nn50qinwco978c9y32p18g \
79hxu5g5uea4kruzm2zaie619qnlavu6wd65jxjty558lhcuj 24 1huqx4hei9rne0oov8eehbsqn378y1jq4uiotcothrmfrzk74 0 1n \
akwq8k1uhuaaaket30g1gyf7w2tso4kno79j1941bzjy5qqzdroi5rk4g0ch83echue2gqaisjmp1xql6a59kbpdc42nx3i0mv6slwr33ls \
vbmuvj5gd0941ksoswym5fo17z2onb2clzw4twbd0cjibh62wy23ifybfsjd36u11zi7h1wcqrgndmopi8jr4knocipcw2iptgter4sn9f7 1w \
-6etcs8nhr128izlig3og2ch0dm0d4xq6n6l53qc60uir7wibyz863k6jll0dor3qw3r7qm2f8tsv9aefp9pr9un8ibuwx9jy7v304pmf6jnk \
9kjzfmunzz2s8hcrku2krnscdfptj4dpupyth4vgz3tyli8uw2en2mvhhtpwzz36bluka7kvw6e355xjskm1aeb8ftpqxsrpw04ziagr3vn5 25 \
-5osyydr953m5pfcevfya3k3b04kg53i4zk3rprp9ixpm1ho7le70sbheuwiifhe9evrftnvjnbnxqy9vk79w1ff8im3kf9a4a9lro4ge8 0 1x \
-3bds17cnppc9c6ofyiotr37ie4cenhiyjkdz92vhj3rt0c69xtfa174y78red0i6lhbwdohgg9cc9nc88qb15y448w6np8xy1uisludzuyatwqz80ti \
41mboi3ahw99b4hojjucj8a6rkdz68gg0zi6sb2k3npr49fog75pj3ci2efgu7m7fhiqdru57fpsj43beeulzuirca49m40a0pwaxcos4z8nm1nptlp 26 \
3iyavyrc0ag8ele2f9ef4aa9y6tpyu1jm4etptvhddbq4mh1cj1en6c2pdos55we9u4jdef9eznhm1oimmnpytx1im8mbprn105v36selbimqdom76o 0 27 \
-j61luyr6npb1rvei15r93o3a8ldwyvi71astw4mcv3iz5d46d0wdgkll8uo18olkg2gezd0co66qrzdvufpe8a7foyoxez9bcj1zgfipz6kxkzd6verz44p7k \
yr85fosa0f2zkxqd11zohdop709mti2ngsjy6vulvrpha40kzktwou26s4nj8h0zhri7e0wt11p6k4yw8euecup5z2cba6vb8vhrumvvkkhxeg3b4y50ht2hp @24,1 @5h,1 3319nocvv8b \
2fn1hyevqxhc @18,1 9pus9pgv62xv1xixhf5s @11,1 gjve50g5lq57bds0cf9bi294yqhusib4sj5s @u,1 2oexgb2ewgpf04obzmx5cb192sqqfnfp5e323azf8i3iwrgcu8 @n,1 \
3k18ftd19y1lcrpc4jwtnsp8dt4r1dol897ziyozbw06sxbnriujhu9chz26eorreilmy6guglcleojxztjj1r2v8o7mh1f47yfb0cm2yntog @j,1 \
3azmciz4laxnonrp0l4vz7w884fqpt2tggucn494al6g5zile6olo783afcx8x4tmsnadxxg3qvtt4pid874udxkmbt33t9nifydgmwbjcezvms374iyc5c @f,1 \
2pcxe96uf89xzrkkvw8k2b1unb10dpk9eedu0c0sv50do7r0mlg6isxevoj05bfu0h4p8l86yj0kcxenggixkw3pzuy6vv4bi5u4yqenozu5xxgwv6mb0qt62f7jls \
34kgejkmy81ow2lcijw5b0fun2duryumryrcndilu42xy8j5px20my5cw243c71ycgi0m3r88tfrg4xp47x6h7q520onaywoahqo2s5b8t1gdgiiw6gdo0n55w5qlsatt \
7c28cadsd3e31e6l883n80jr78nykwq4ohxy7fuwlrx2x02x7ivbio7gn1arpx042ofax7rmuzh93i3r5fepkzfx5ptbaix1o96asnm42l4tmuphb523jdb1ei2rpwzpdxibk @8z,6 @2uc,2 1dixn1 \
@31,1 2sab03 @1eq,5 @2uc,4 2cpd8b @g,1 2iy6s9 @4,1 @8z,4 0 @11c,3 @8z,2 62pnul @i,1 @8z,1 0 @8z,2 @1ry,8 betv397e3tzzee6ob @2km,3 1bt7mb @220,3 @2uc,4 \
@220,4 @38d,4 e p @ud,3 @m1,2 2chgdr @8h,2 @7q,2 6 1cxfev @md,2 @6,3 b0rj @22f,5 1kbuz @9b,2 2g15mr @9,2 ak2b evu4g 1 17avx @1s7,2 ohzbp @9,2 b0w1 7fx28 \
7 4re13 @116,2 2lnny1 @9,2 bpguv @64,1 @3y3,e @20o,2 1dm4es @20o,2 @2uf,8 @3,3 19 @r,7 @8z,3 @l,2 @2u6,3 d @6,2 89oqej @c,2 27 @u,2 @20f,3 @3yx,t q @1i,7 \
@1f,2 @16,3 8z02h 0 1 2o8ksj @19,2 @yx,4 @3,3 @236,m lin6oh @3w,1 -10r7c9 @41,1 eqiov @64,1 11987l @4,1 4d7v1 @8,1 cw9f @43,1 -3jdif @4,1 q 9 21olgb \
1c8lp90 i -1wihl9dv 1uzy52i0 r 2zo5css4x8h cgr4rp9le00 10 i5v5no1fb 3oypevhic5c0 19 2vaisunadgpik5y2heg03zmay9okv3xp 9804svbuwxz1eklgjftmj1tn4dlne3mdc j \
1js3wo4e29elp du2j7bt807ae s 20v4gp9smk4mdos5d pqojvfzk40smp99s 11 -29s0jsrwvojgq0p3 bfuwtz3sxscq384cg 1a -maz59eosihx0wwiaperugx2pxgo1jag6r4aie9 \
1ff3ixuk7u4dpfmk6ws2s6l866seoxkvusi537k t 99z3d0w4i25t9bdq7sti1 1s476mup1blpricg3xlimww 12 -fc1qsdxwup6rtpy24u3psd ptow67d3168vkw0hl16088w 1b \
1dtbj8uvi29g2qxeaxfffinksf2xdvs3ws541tryr2aj9 8268or3jatcy1ffnb7qx3577frrdmkgps4owya5sr0u5s 1k -39gzq2hwlqtadcdpyei 8oaz7b8du8nxjpq192j 13 \
-qeorb596l5yhw7vcpp47mfx2tius9d6hp 7vf0e1kmryctk5mdnw6ww4qmgj8d7u3ar9 1c 5x2fzd17ro6c7qlszcagttanec9prreuq6rpipsthxl68v97w0lwoni \
7v2jajfd616h5tzag551fndk7av5ci4ifnjudl22vf2xnewsxln86hp 1l eh2wfyd3in16oebdfcosardsyvqa3pq8 vho1k6aj3tfa8mhinkrnkiyhu4xgvcd71 23 \
-7yr073jnk64lzdhz5f4kpl4c1n307fgmbk @9,1 1d -13vs35f6nmko4ssrgwpvd8u5izhabyast3yh8y9h50gqzb6o179zwcg7svymdqxcldpv2i \
k762qt6pv8308n0e1esq2w1rdub9jxrnk4g3921b6ktc7sbkmul1oulvf2g6cmbdfpeuq5 1m -27r2mw5vs89jjvy5hh4v06596ogtjhpttjbget0vv90wyiw0 \
g6g3j4224glx6cr0om8exgj324nz6nunyi3issci3ddk4crd 24 -42tk8lleimb7sbt5k6vo166kicwo7p5s0a62jjfrzd6os074 0 1n \
e5bjcevduanr4cg2sczpdmb5yezxj3o532tokvz67ttjmeq8iu5ab1q1olj7kqdhbgvppshzz5uj1g5q4rrtm3pqy32lh80dl10t7lq2gw \
t0kk83xr5izs88o11d0nkcfv61ojj0fsix2rt8osysdtysje0uegqa2trq5d3j9ts78jr2clgyu1ri5r5rp58jb4dx9qufm79avsga56sf 1w \
-1x4yeo254rgd8lbifdacmghlebmwcrupyzv8sy0czdsrfy982nkgg3awur6kop1ws1ra9rnyw74jlxhabmb8pra7t2z8ig9f1pu3qxdt88w \
2f1poobt9gkzcoq03431yp1bli51ml1bdkr8bfq2ewd5hwdm62j7e6u8hb6g3althclpn971sewi5aih9hb3fplxd5rt8jaulrwndcufkd9 25 \
-6t3po1rv9577gkgk4pp8p4v99z9wxjzeeimx50mldtdx1hekmblk4t7wv0mrx0jpt97ei0h9yxg0eewpfo78t8p4qdoscq6pr51yqx34 \
795520zfsdqy22609c95w33ysif4vr3y4q9oyb678p3ghp4ui7lm6kipfxjc9vtgg1t4xrl5d8pifvjfsfxab4ts3hbfplwjtbpy42jap3r 1x \
-hvgg4kob4sbdodwe36y375hk0h0nngcfemdzvxjlhyqaw9sta2wdjp9t4obwpdzn0tiyzn0cdiab9bhl4fsra1yscxmlzdyqi647w4esmzz2iplrk \
nmy4f725lezg5v9r40j7jbu00096xbh2rmb9d2a0g6preffim0o6jnvfw4l4azso6gi174z0m3bgpok98cm0lwknnqs1gpxymmjjxkc1ypbrgzcnf 26 \
1m9yo6y70zod29d1ezca1hsc5cz0etcqtc82qa3eh1n14hs54nd2gz9hio9cuyin76jk927tdlbmhnuugfdvn4n8fh6t47o2ir4vo4n5c0a6vptu4g \
1ywud9l6gs8ychlt9c1lmlzi000rkryf8auxs36u1ck5a7aaju20jmzmbodrcwze0jdi3lex1u9ye51orp1u1tppyz8c4e5tvvvmnsp05w3zaey1y9 27 \
-9xjd9a1ez7entnvnhnth22vkea8uync41ukkp8obuoojbgez1pstzkpw624qotjgvlc985mgvenkkl1lrlei4rrow91xpw3tt0m83y7p7qkx093cfmr7ri80 \
kjcss6rfiemnpptut9mqg95ur236rks27ljomvs1llczr7s47lfehq644j3q2mhmqkphab5p8rhdtw14675cmb3mp9n26oz0m8ksbl2uagf8yo71sensh01b c25fb9 @2f,1 1dt1x4s4ef4n \
18bkgyhu41s00 @18,1 m2hao1lw5mcznrzxs74 @y,1 4p53q6fxhbkupmrvbwgqau8qs3lsxopkuf4 @u,1 ptg8273vfzmdzmxaw6ukmm7zgnfg48qzmk428o439ndezda80 @k,1 \
3yl6g4ce5s9curuhyazne6uynnhbme6vl8ywnjvlcigauhefmcap9aem9xrsrbbg56ty8490qp0tf2phzd96l6zajmjsk6n0e4raytsavjsw @j,1 \
c8wbnrhv62h8k61wui8i7aoqkcrywdo8i64bbkly21s289shdmrtm8blt08v9gpkcw9h9fnii9wq5aujcttfc9ado26hih9kz08ddlqkm4h7t0qjdwzcw @f,1 \
1nv18fl3pzcqp4bs0hstwpq75vp3sacblhiulgbprfl9afquzagcltcfo1958n3wsz0ud7ouh2domwcsmkb7evon2f2gpbvkmimalqk0d0n05aec2t9ldqmoup91c \
1nfzyun8boiiexpa8prrytv5gc62admmxjxehzuvz3r4mtjuedmsvsy3joxktw9wvcujq548dpqnfhdg8nfd4b7xg28ufj62y2whlnp8sa1pq9dxcav93xdmmism1eop \
3wfjrmi18sc2vfr9vfz3jjbh6n8uzsjz9jhrzxdp4f693tcs6n0qhbfg3jwguasidmckx4o39x9m45su3hgivzjm6rd0jkkfnhitwjzb1n4ir3h9u06rsykyel95uhy3klc0 @2ur,4 @223,2 @xc,2 \
-3ja0gb @q,1 nfzpb @2ur,5 @xc,2 @223,2 -36347 ilsnk 4ocpjt @4,1 9 p @xc,4 @3vu,4 @a5,e 71fawz3xc5ypdotk3 @223,3 @a5,2 @9v,4 e9 b4 97 0 j 1e 47 2s 5v 5k b \
p 30 1 hasb1 @9k,2 hayn3 0 @9t,3 1 s3kh @9k,2 f2t @id,2 @5n,4 @1bk,4 2 sn8f3 @3hm,2 4722h @r,2 138db @j1,2 f4ir @at,2 1k14p @jd,2 gts9z @a2,2 8ex3j @xi,2 \
2ecab3 @6,2 173pyn @1bk,d 1 @2iv,2 @1md,7 @3,a @2jg,3 0 1 3 @hy,2 2 @9,2 @1zu,6 9 0 @1cb,4 43 @i,2 gjdgcb 0 1 57 @l,2 1x @9,2 t 0 1 8 @9,2 b @9,2 @33w,4 \
@9,2 @213,7 @f,2 @1o,6 @3,b g @2lv,3 @2l,u 8 0 @1rs,4 1i 0 1 dv8qpv @l,2 1c2cy3 @l,2 1o @30,5 a 0 1 d @f,2 @2vl,4 @i,2 5 @19,6 @6,2 @ce,4 @2o,7 7 @2f,7 \
@3f,5 7 @c,2 a @9,2 3j @6,2 gjdgq9 0 1 1j @26,5 @2yi,6 @1i,6 @1f,7 @3r,f @3,d -26d8r @7q,1 -h8orp @81,1 -9oj @4,1 7jr 0 b560z @8d,1 8fg4v @ry,1 -1s6w7 \
@a,1 k 9 -9oj 4obu4o i -k94zcr7 pz5rdxc r 6xdqm0ppv 25bumg7ikdmo j 4r3erbb 41ctm1uns s -cc62zji002n c0pfqokrdtx4w t 5wjvalfwsk89n7m4t4tv \
6rqa93sk84chdr2429a8 12 -1jjqbqtfvnv7crnk 14xqqtf09djrly2z 1k -5fkcnp30davvegw 0 13 -6a8ssm24kzzskwxla3hy3jcuy9f7jk74 1lnvw641z4c3lopewzz4smhytwbqzpaq1 \
1l 7aqwl675o9u8q1s88one30r28kot77r4 0 23 -opo9ssm3zo5euqf1tf2qibwhc5crtiww 0 1d -6pyi29h71j5vlvqvlbk8n9tguyo6s65416kch \
1c6aj7mvb8sy5goxbt6suxhi1mqk96owdps4he 1m -6cdhwygw335gwy95o53223e7l5mif1zs49a8 yoov422duthe0hy2qrxql8a41yyqruvycsw1 24 \
-1m8tpdvcvc5ianf9uz4o08hlngdblzsibbb4 0 1n -1ohvy8284jipggysr6bc6x5pn5zexxd13siwfamm8 p384dj4ugc3pxlaripx01w3o05qckr2h8dowklrxl 1w \
-57g93tvlc0f6ag1egnd4bcp2w3fnrheigmfov0832t fbyyo9oylze9uj0ktfu615m8o3i3oojij4d7wlb2iu 25 -2s03pv7tmqawofeqvzd9xiw9j3z9nhas3vjnqv62aq \
7nzhc4uhazp4x9iaepx30kt4c1r1uc9r9k6lyanj9f 1x -pdmoo07ivt6ufk2cuigqwh5sxq7isxs9zlxkekpiqnrgud0lmw8 jpc4s0gihxm85xkhxdelfkqxntzc9feh7zqs1eb2tt1tesnjwzd 26 \
p8dg81hzxajwg8il53cx91ngqkwrck9sww2voedq96a8lej9ibk 0 27 -1c4rupsdsxvapnyahkz44zg0v8s3qxygrx013sw1nq6sie2xi1099by4gfo \
1w7666nt1jwdf7iz74ntvmpgrepiobu80waku6x0eod0b8tz1jf5emupl5v l1h9l @a5,1 58dqkij uxjg6hemjuo @18,1 aaz53m7ffevwxk3k @14,1 \
fviywza157e94noaqgdz1ykbcswmlq9kw @u,1 9jbaediuaaovvtlpp21cvpqtxc2jip65rle9s @k,1 5j6i9c0ghtcj4but7gu1aecgk94j00hkbxmbm7dfwu8 @j,1 \
5ama8w9o2q35rk5xad3jafd3d8lii3t040nngsuavympibrj9fhmo 5oliijzf4np49mkxldzhmw4ea84k0zio2ovqikr18130xqhx4m9g7wk4rhl \
95c9fwhnlxhd9dhlmqarnl52kb6z2qjw0zk4chvo3lv316mfzy4mlv5co3mspvk 5wx53ah8en49yv4dpw8ys6hxs71hqwsjwkcidayau8y4jzsn725auflzo8xlrdaoaz \
ee58p1gmqz3pjjlbupuyyke2cvxvc47hw6ufj135e2qs08x1rzh79qv5j1xv40mrdpsu0w @3hp,4 -g80e8h @2l,1 2iokbx @ae,1 2hs0jr @4,2 0 47 2s 0 1 -4zkkcx @a,1 bxz6x9 @a,1 \
4a4mql @4,1 4tkwet 0 @383,2 2cjd 0 0 1 hld 7ps @dq,2 6yi4k7 @g,1 -1j46dt @mm,1 -csllzb @4,1 -7dr4xqu5l p3stis7qh nzugr2a9s 0 1xuwxd8ifq4rwcj \
2vssvn8egrczgjk 5tkqs3pjb6ebp1l ef00e860bssxaps hg6ugjamyrbq7fl bj77ikxlv1fxu68 24rus7pcdquxl7y @7,1 r9kc7d @e,1 @da,4 @dk,4 e p @a,4 v 1e 1a 0 2v2gr \
1uz9k 1 sy0oc7t9 @ce,2 a4dn8vlb @cz,2 8wnyv5 @6,2 555y2ml @wl,2 2elzxbf @6,2 8rz7d9 @c,2 42hcyd @9,2 igt5u9 @9,2 1os0mqmx @dh,2 3e10sf @dh,2 c9p3oci9 \
@9,2 3xnb4h @9,2 1pluab @op,2 80u6gj @c,2 21ls0b @o,2 1gsfbv5 @u,2 cn4f2h @9,2 2o88mt @f,2 1jh1l4l @9,2 4bl51h 0 1 1hc65e8x @c,2 iovvepp @9,2 j6ki5rv \
@10,2 2ia9u14d 0 1 14uvoeox @c,2 4jfilud3 @9,2 etag4v 0 1 5pmzt5 @ew,2 29fxat @fq,2 jl95qv @c,2 28ryr6n 0 1 8sjt13 @u,2 6n5lzcg3 0 1 sw4egq3 @c,2 dnkkjct \
@l,2 nmkywjh @20,2 1vpht12z @9,2 1vphan9r 0 1 8wnysd 0 1 1p0idv @c,2 sg0xv @4c2,2 9j8l9 @20,2 1p74kj @x,2 3w3y1n @l,2 2214ov @6,1 1skq9mz1t @5,1 5103d75 \
ntc74 3ii915l7 @4,1 -2cdy68t ilsnk 9del3ytp @a,1 e2uztagr @6,1 advai7r @4,1 q 9 @c,1 3owviw09k i -d6qxrpgwsb kien4xth34 r 18c9zrc13m2ozf 7mrmxhjlmw78cg \
10 -c5erlbzcezmj uj2jpy6ejksxds 19 2670vp6qjadr1kxg5dqk1vcoj169j3xp6zz9mj3oytxxth7 ic72q2mep58zi2wykm5aqgbkewxs7pd4nbzt42wojrhvugw j 3lq9owgu7e525via1 \
62hbxpkcdc55mo0y9k s kbwieumc3uogvn8l56ikz g9co31t3pl2403e94x70g 11 115lf7e7prrzumc54f5fl 9171dp0627p681vx2qfw8w 1a \
-73dpv6am96dsrpyzeg0cbiqc293soy8uccj3g69elgq91wrn1ojjfm1 5fc96w6w3f8ng69jdsij2wv8wio1dadcte0azu9au18mndidicj0p0g t 6u6qgr6t1dcss2p14ruooth1a1rfip \
b62kijw6xxhoqqh71lo5c5f9nf3tds 12 -1g9l59ioam4o949oza99qruqqskm8tg9 v0v4zj9fa914q9jrkg72tr2et1ylm9s 1b \
jjmqu9z5fug7iwcfmumahhzmp9q4w1394nyyv9950q2hm0d4xod2jb2ipgug151 15xhpfty1zwq62u575rgf7998gwxbevubs4sr7t2987uer9b9c11thr6b5bl9i6k 1k \
-4djsnpprzk4qaafe0xsj83qg8g 1awbaq1g0zw3nh2nfgup895o2up 13 -1fm0n6uuvlilknz1pbdamcfxdzs7omjkikkk9y0q1fiu21 2s5jta8y0ndrtsapc9fe3akz9g0uygrdawj7x0ny0fukf8 \
1c",
  "kbci9hll45uuppgxsgf4vxwmzofmosjufzsfubwzj2h6nlkzigj8tw8xm4scqe9nkememie5pgs43k \
o2bkt30v4ek7q4y0jtbm56gnyk8vc5o179xij03ywy6h5oojsngxsgp0bthekt9qhzbyqfj39bl7t7 1l 359s3i626cafwtgdhez3alra4pftz9bm1elrczz06f75s \
p1dybk8i5ufyg2oc2cuitn8td07qm6ubq4sz95zi3yn3t 23 -jlzeehk1pv622aguhwl6hvf54mkrrw4gtmfl92eyrb1mo 0 1d \
kxnuycdkb4v9cdp1rq7jxbjhrwuo5fmpu9zgzo5p17l3as9h3dk75g6i4pi0dlko8cr58cf8cqjm3p57wzbvj7sh1z89v \
oqkt3pz8oji06ia3v58hmvdggpj2286fykqz1pj18k0598ivmi19vz2nqv3w7erahtkmyuehklb4hcgwwyk9g552myybk 1m \
-92o3xpeefs1su61bgqvbboz8u80lx1lfza19zcx81otf1awo18wkxzdmqb 11wo0ktgpviouikon3qa7c0gcifuqzmp66hzs6ik2k049ykiu4pgiokmxis 24 \
-fxh2aenfsh7egw8t2ctxy7mf16a0mc50a4c85if6careck6ld2o0nugp7tl 1abxcpg0fmiudapa48k4gyojzajdkzjqrjxzqfyoj4g586930tr46u180yy8 1n \
qavdy7dm87j2lwwf93nryzb8robea91n2tq1jpuudsb0scdtk4hri8ufijxq3kul1u49tcb9dla95ez6zms768niua1uzjp1uhisqrmxtqg8m1a2iag57igy6dmc9up9ird4wwqjkk31j4 \
3jc03nnsu5ldgckcrspnxm8zsj4igdi3mp0pzej6afqexb5wqaou2681k945b52s9c74iirukksyvwj4cfp11qh2fdwqg3f9n75z44znsm840fdhxd37zuh2k5oonhz7xk8rarlwmy2cjc5 1w \
-1lc3t0q8blmkbdrk92uojagya5fu7cytfe136sbgh537afw11ygz71x9lt7d50ckrpzgcduvs4z4tbbd4basmb0lsb8635psl21l4fy9mynvymjdm368lhhcfpa6shdz769j9i6rgr1xaf4 0 25 \
-ziyg6wj8r3i7lnzwog1m4gmmjjomt1gskwezm3638y2q9jdxn1jm0z2oagph3omq5x43kg5tcl3ikl6arqmk13xma7lmul4y6ae20gfluior08z1onnb2v50sehny0oe34grrxmzppduo 0 1x \
-7jjmduvwrq4q2azaheqthqu4egroawvryrqxmzppn4rwc7ljdkxgnixqz7ttvk6vcbrkpnuwqe1ecj18ikpui0ct1ysqtgnhxt8ewv2w9fu4k8flyld13yzn6jb9hxn8lz4md6lqlex034oplenfg \
8f67b4qrrytqd2zt5bsxa7mjy9ev46odbpxf28pni3b0plqkx21e7dzkup0srh7sjxbtljvfltflsq9mtnis25ejr2a6b72oiuvrcdnhdsj5e6e409uqs8p8l3l8w3wo9jo4krsmo57a1doe76pz1 26 \
7cxjt0yttihz0pn1j78lv12e487k7msd5ilid6x59uyfe9q6jyldecbvld5acw55b4lt7cwqkpijaz2y1xjq97jex3leqjsfb9kximsvsd9eiib0kc8q8kr7pipsvx40engi66gsw12mq3iu3c4wx \
6qjd1pe7tknsagsnbgn50ywfylxhoy53gkqqg6yx79ueyvsgqg145wsgok0n0dru1jgnofwchgchfs7pgitf8x4fsumjg5nqthi7h3pzi8fbijihlthe86yl9ogzwvxc7mxp9f1axprf8axwyjrz8 27 \
-3ybih0ncye6e4f3yekhcry64hymoqaxfgym7db8zt9i059j3ukcdheigd7uhbe7dd5wi26kfiqmklnjwswhq1orpdymo1n9qi9wbzynb6mnw798dafcf8eti9l4d49czds56dacujgmi1fjp5no7d0e0ie\
x \
5qssp2xi1zhzrwfuxl79wcotay2uf3ghogj9rgyhdi1ipbl30upr03mzglnhneupsciphuctt57kz3secmshwjlw6rp8rcpon9wxnlmfm1obexkggntlnn8sq4s74llmsql3p708luf37l9wr7e75qfx8p\
k gm3xv017 @4b,1 7v5gwqso3glnpmsb of98krcbmv1ji8 @18,1 1xp833g1qrqyogss2brkvhh4w @11,1 29ubpd1eewh03rpaj0x6d6wq0p0vxrxerjxmklwoo0e8 \
2w8u1l90z5oebx2vrj9a2618yeplk7zf7zvhehx1710bre2fsuy0fdkr26n 829ph0h4fnyupwyd0t2mii7ynwku67qikvrmytvz72ld41hum2iu18ha8 @q,1 \
ai3gejn6fa9xhsi7pjbye322bmcxmdlldqy0b7ppit0p6nh35hfsed5jj6pk8hx2374egyvdg47xxn1msp2ydrf184bd4zkrkisrrq4fgcy61pxvuvk25eupt1gperhsosnozfdyhuups \
1omu9fcjye5y2m75tv5s98q3znhdf8j9v56om1qqatglqpy46m0a1h746505r3fyidv5x3z34d34cy1xd4pct8a3y7nmv1expddjv9xhvk3tvmvmegdck1qnbf48z7zc1wqfbcrbqffut2qh8mxzt \
1asotjfks4qpawx7cduyr7p3mif36iffsq1xyrjptlpznqki6k69ahn9mamato05ixotwx376jb7b5h561sizalfvkb0ba9l5eolwdvphzdgaa70nluy6xduc2slaoxb2tl6x13a4kd3ew72cjif4 \
pull4v6r8xqyzjzd75eqjl3nv9csvxk7k2epxmb66r6u5y4vlu7vigdfkpfpfcu81kc6qalq55g4dz1skuk8kg8iugnlf37kwqm7g7ay97jfd7222z77gell9liw2p7clbmyndj2qavwg5qlef9w7sznl7 \
1xmyhcf2tvl4ulbn0r7k4ob419ppkdnbkiv41bm5gobgfj7re0a3nvq0qrm7c2uq3z4mrdlksy3a02apau0xqgtjcg9eq2zxrsyji8s75qepkgbyc6kbq9odnazu64ip6yt5vv2o7hsthb3vatohxyqhdk\
w \
3b5w5x1ntqtmkybqstac1oncjedvo75wkmzw7x7arco972mnlty7d5r7emhe2bg7q238o6mmdxqfpnqz4ptqttxa53p9ldjq40b5dref0oema4u6lzdipcakvuk58chqv98vx7ubdk10uc1tb0fga3b13m9\
l5cl8b \
ak0dbyxyghputol0378a20bv95bdf20ygrj5jd88rqmdibxgxzikxiqo4fa3ai4nkd9beztjbzh1uiehuhigcayjxi3n1sibonqnc87268nwa5ngzv7p16c0r7lm9ndnfwu7ine9xp4kn0t63h4womg7iyx\
u1ocu8 @8w,6 -bxz6x9 0 2kmf7 tro8w -5yzlgn @7q,3 @8w,4 -2iokbx 0 7hxpdb @a,1 kqtij @6,1 @8w,a 3qruyh @8w,5 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 \
8706nvhgt5d75eb 8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg 1nx0w9zvlz6o99x 1p631mawiliy6ps 8yteys382copkef ws0qnhxv8lgsll8 oen4kj @8w,5 @4ui,6 @8,2 \
@c,2 v 1e 1w 1 @2b5,3 ewdwfn @wf,4 @9,3 5 r3x5l @36z,4 1 5j7g0b @15q,2 @wo,3 1gvayb @o,2 14la0v @62,2 ah863 0 1 1sypf1 @9,2 amxhb @x,2 8icap @2yr,2 3gjlst \
@na,2 3g0ss7 0 1 fi49f @wo,d 2 @tr,3 a58t5 @u0,2 58b8tx 0 @2xf,r @3,3 y @r,3 fh4d1 @vc,2 dyiqqp @r,2 5 @vu,5 @272,t v @6,4 @1c,2 5 @1c,2 89oqfh @13,2 3 \
@4em,9 @28k,y 1diy3u5 @4h,1 -pt1h @6p,1 269riv @50,1 -7fu3d @dg,1 7zzg1n @8,1 7kh5yb 0 2bwut @41h,3 @c,1 1gyywmc i -8nnerf6v 86a9x82o r 4urixxa9vi9 \
1meip4s07y0w 19 7w9jrew1nmelf3egzm6njefof7gjuh 4r8tko8pdmr53x3lmcuprdi7wwersow j adi01rv8en2ld otucut98gdprs s cx0coyddxj5q3p2mr es65v90jt7xvolwxs 1a \
-v786uvsth6tm3907s45lfwax3nuu1ruyos2l 17cdve5spsfkd5rlf14s7p50xdp2qg9tpka9s t 41xip8grtswuzyjmfh11nv8l bb5rlm8kiy7q3elnj5fihpfk 12 -3txj3cy7hteeg6h86148 \
4qyurwcru1hdst9qay35 1b qc887cno43kttdb09ka7wbbx1cqgmb3x92dsyuevnd 22m4ytu6o1myrpr5sxasaay7o9j5s4jwpmvwnm1tki8 1k -12vrqltfjcxkuxez0hzk @6,1 13 \
-dkkln9y9sir9fcha0ejt0cf2u5k95pstrg8w 7z9qw6184pscuqvoif6ovjx0uw915kmuxvc1 1c 5iphg68gpnneocx7654crzmkc18v7hj5npw2ioc5ofbzepu3g30oec \
xoxcfle10u50om3so04wv51gs3lwqx2p3cd4l5mxelayh160y6rexd 1l 2bzkprev8jyx3wur3eu0w5nkuvykgq6eus5c @6,1 23 -2nwg5y5np63cfg7vw3pdswtho3035cluyo00 0 1d \
tly5mhd31gpuat4omgjur93qg37d76gpnvytd8fk0lpbi5cjebkjkmjsm8whafot 101awpbo43mfre0xpltl7bj83ygq3m7cbsdnseg3iltbsp43ztlwwxli1k7bjwmkg 1m \
-44crcrv9mk9iykk1dom59r9172bbv8ipuur4ezy8 nz02fixbcfi4ne6axl92zm4cn3rwff6oiqzmmszv 24 -ciw8ets9ulguruksx32abrt5wvwel8y1q8p56dc00 \
kn523daorpcm057fexatko1qvw90xa2r458ohmyvp 1n 4ztja3rc7m1osl3ue33byhui9itl2ut1911tye7vdzazavfn987erqilxxlduiv35948qhsckau4rmynfs2heaq2zuyxvk \
fhf82e9xgwt6qrut93fvw7280dn43sj5zycs69hbhws1q9a6jib8qt3sluvzzu4ejiwvyoahtugg0p7czz69pygtr9gh91 1w \
-8rc77wwobngkyw62rzp8pfk8ryt3f6vh3vl1qu4vll2kmtbilgs5l4dfsyjh88yslsp4rbfp7xs7rw5nlhq1qvpled0rgg 0 25 \
-1zo6qrk92dsrsyrtlyzerdbx5qkdyxs6241s9nf560y7ccmojcbuop1rijrt34ssq5c5ja4uxkdmp6imx7opcq99dz4 0 1x \
-18q3nnxcdt6ebrloef1mq1e2re5c686hbd93m61q5itmf2qyud7h7ug94bgzyn16tg31csqux4vdludwsg37i28c7p85xdr00f4x8o \
1lb0xyodudqwjls68bmoskiiw2jt5z79shzbfzsrczydz7jlxig4hn1bhd5hh1vh98qta9p619rfev7lbngdqtco65471ji8r3zxr1 26 \
1313o1u4jbuu3jp9wigygll7zzwty54ug7dl1k7cym10x3hfraob6k6llvt2mk97hr7opkjodk497ro6sxznoppsznsrzp3m4p45xc 0 27 \
-aps0ngm6tc1woqi8s3mv6lcfr7s58kq0m6uzs9nlaht8cyzfolzmfybzxnem5mo5akeq1xil94uiehfntji2jf5it0f1b92afxw0brpqt2io \
h80lsvvjzltxahq16209bvd9upr4ktkllqqnbvmicm57j2nim2ubffwz82c1eb6d3dck5uj0tyra47oew9u04bm193lhr4fubwmcsii6b2b7 d8qq5l @23,1 4gw3r59kymmn oc1sgzo3b6dc @18,1 \
7x5nbv1om642nuhepssg @11,1 1bqk8sfyrvi44l4niqpj0efstssi2t3o2z0n4 @r,1 3nyxl68nywzchsq4toyhd9pl18fc4o4xttdvawru9s @q,1 \
289z6fn6tuh1zmmunbjek9b3080xrmcx7i4c2cpnmzt27sk1n0oohe1p7j56us22ij0h11qx99ief6bbo72ng36vm9ubksg @j,1 \
39n1cyqhcdjho4iz4w1akn2mhuaemmsxhlw9cw8vtwstq0icgobvilxzfzy4gstkczz10qds0e6gq5m2i9h7xlndvi8x831r1q23naqp6o @f,1 \
17je27a2x78l984bodun43vnpqmcg868api6yd0zchp1srriun4lpmqsgnnmv7pmttt130gbctbxe5nfdyt3fp4g97h7fzqhcwg2l8dfcw7dfp2io \
8sihi77oqt24vh3nkmvidrb058tq4g6plnfyvicsok7ro43q887zs623gj3cn6b0u8hcxjx1nsmy0yv9dvdvsm4ah6nsqa3wdw5qv83ryrctpppmkrt \
lt3kza4mvypd0c220q4ai7j8a1f42x3txpgyhlz1dkplunida136b0xpkg49sv0wfajjh6po1vljq9msucw3nzc63pk7wvdcr2psh94n0i6ls1ft63sgvls @1u0,4 -blxw73 @2x,1 -h3f1w3 @2v,1 \
-3585xt @4,1 -49urh1 0 @17h,4 -1xkrwf @7o,1 -7t35x5 @c,1 8xri1 @12,1 -517ff @e,1 @4si,4 0 1 @ai,2 @am,2 @ak,e lpvzob2pe1z0gq1 gzoug7115z9hv5s @ak,4 @aa,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0089Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0089Rows : Rows :=
  SourceModel.build half0089Geometry HalfCapacityData.lines
def half0089 : Input :=
  mkInput 29 2 .bound
    (12488618689517407885184358087474258788573942870071495565901714487727795304766265620857 /
      75100221132189238638008883621298525221128056543595876055233750000000000000000000000000)
    half0089Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0090Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0090Rows : Rows :=
  SourceModel.build half0090Geometry HalfCapacityData.lines
def half0090 : Input :=
  mkInput 30 0 .bound
    (1005292291371610216708515425144942424976671231002021 / 5208333343749999916666666500000000000000000000000000)
    half0090Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0091Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0091Rows : Rows :=
  SourceModel.build half0091Geometry HalfCapacityData.lines
def half0091 : Input :=
  mkInput 30 1 .bound
    (3328764103007820041140166125473003894848307261957442362091512780825127142190458083147 /
      24032070786332627126463398834593519663275875091271341807364500000000000000000000000000)
    half0091Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0092Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0092Rows : Rows :=
  SourceModel.build half0092Geometry HalfCapacityData.lines
def half0092 : Input :=
  mkInput 30 2 .bound
    (2076150373393314853443555671046874151663894448601689766895468682560770644043 /
      13518039749721903766701426542658588423501525158285062500000000000000000000000)
    half0092Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0093Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0093Rows : Rows :=
  SourceModel.build half0093Geometry HalfCapacityData.lines
def half0093 : Input :=
  mkInput 31 0 .bound
    (50134557311834229219201061740296152948274969 / 249999998250000003000000000000000000000000000)
    half0093Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0094Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0094Rows : Rows :=
  SourceModel.build half0094Geometry HalfCapacityData.lines
def half0094 : Input :=
  mkInput 31 1 .bound
    (347826767160965835131711368970575812225923109040165749322563813584812960762044911491559 /
      2162886357792618247042496381367246055135726988019542712011585000000000000000000000000000)
    half0094Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0095Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0095Rows : Rows :=
  SourceModel.build half0095Geometry HalfCapacityData.lines
def half0095 : Input :=
  mkInput 31 2 .bound
    (90894843023025025490171857726637486760891972920924881520396729592870987776029 /
      540721589988876150668057061706343536940061006331402500000000000000000000000000)
    half0095Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0096Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0096Rows : Rows :=
  SourceModel.build half0096Geometry HalfCapacityData.lines
def half0096 : Input :=
  mkInput 32 0 .bound
    (5188441287839186971710148262041424897892613 / 24999999899999999875000000000000000000000000)
    half0096Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0097Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0097Rows : Rows :=
  SourceModel.build half0097Geometry HalfCapacityData.lines
def half0097 : Input :=
  mkInput 32 1 .bound
    (42655298871263749895168894970272888999265726076177963353495755572501139994301 /
      283608753969015862589999888213023312551285307393066875000000000000000000000000)
    half0097Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0098Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0098Rows : Rows :=
  SourceModel.build half0098Geometry HalfCapacityData.lines
def half0098 : Input :=
  mkInput 32 2 .bound
    (166501863766448446136742046193057845061923705792471093517880139734943321556350747574851 /
      1047170790168621752217023615903806400127245953207379705888367500000000000000000000000000)
    half0098Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0099Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0099Rows : Rows :=
  SourceModel.build half0099Geometry HalfCapacityData.lines
def half0099 : Input :=
  mkInput 33 0 .bound
    (625938844602649043603448131354898939564091 / 3246753230519480500000000000000000000000000)
    half0099Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0100Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0100Rows : Rows :=
  SourceModel.build half0100Geometry HalfCapacityData.lines
def half0100 : Input :=
  mkInput 33 1 .bound
    (98472794107377484240371913607717129267919580179358780143964630424594742283887702942799 /
      675901987486095192390483272326560277153658500604740865502896250000000000000000000000000)
    half0100Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0101Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0101Rows : Rows :=
  SourceModel.build half0101Geometry HalfCapacityData.lines
def half0101 : Input :=
  mkInput 33 2 .bound
    (103229227321038293443261298812967202252312660549041911443951188251163 / 675901990865605142663097040448414623417149375000000000000000000000000)
    half0101Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0102Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0102Rows : Rows :=
  SourceModel.build half0102Geometry HalfCapacityData.lines
def half0102 : Input :=
  mkInput 34 0 .bound
    (29471016970579179827212745344244259 / 124999999750000000000000000000000000)
    half0102Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0103Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0103Rows : Rows :=
  SourceModel.build half0103Geometry HalfCapacityData.lines
def half0103 : Input :=
  mkInput 34 1 .infeasible
    (-1773985648649740105174837043534512216276155772940615936769 / 43549984273211838434122489201000000000000000000000000000)
    half0103Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0104Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0104Rows : Rows :=
  SourceModel.build half0104Geometry HalfCapacityData.lines
def half0104 : Input :=
  mkInput 34 2 .bound
    (5492388525585889003037673040227548599012086804104956013898252011 / 54437480123764876676593919330637553995000000000000000000000000000)
    half0104Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0089, half0089Geometry⟩,
  ⟨half0090, half0090Geometry⟩,
  ⟨half0091, half0091Geometry⟩,
  ⟨half0092, half0092Geometry⟩,
  ⟨half0093, half0093Geometry⟩,
  ⟨half0094, half0094Geometry⟩,
  ⟨half0095, half0095Geometry⟩,
  ⟨half0096, half0096Geometry⟩,
  ⟨half0097, half0097Geometry⟩,
  ⟨half0098, half0098Geometry⟩,
  ⟨half0099, half0099Geometry⟩,
  ⟨half0100, half0100Geometry⟩,
  ⟨half0101, half0101Geometry⟩,
  ⟨half0102, half0102Geometry⟩,
  ⟨half0103, half0103Geometry⟩,
  ⟨half0104, half0104Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0089_accepted : GramData.Row.Accepts ⟨half0089, half0089Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0089_check : half0089.check = true := half0089_accepted.1
theorem half0089_source_check : SourceModel.check half0089Geometry HalfCapacityData.lines half0089Rows = true := half0089_accepted.2.1
theorem half0089_box_check : SourceModel.checkBox half0089Geometry half0089 = true := half0089_accepted.2.2.1
theorem half0089_geometry_check : SourceModel.checkGeometry half0089Geometry = true := half0089_accepted.2.2.2.1
theorem half0089_role_check : RoleBinding.checkInput PartitionData.boxes half0089 = true := half0089_accepted.2.2.2.2
theorem half0089_source_rows : half0089Rows = SourceModel.build half0089Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0089_source_check

private theorem half0090_accepted : GramData.Row.Accepts ⟨half0090, half0090Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0090_check : half0090.check = true := half0090_accepted.1
theorem half0090_source_check : SourceModel.check half0090Geometry HalfCapacityData.lines half0090Rows = true := half0090_accepted.2.1
theorem half0090_box_check : SourceModel.checkBox half0090Geometry half0090 = true := half0090_accepted.2.2.1
theorem half0090_geometry_check : SourceModel.checkGeometry half0090Geometry = true := half0090_accepted.2.2.2.1
theorem half0090_role_check : RoleBinding.checkInput PartitionData.boxes half0090 = true := half0090_accepted.2.2.2.2
theorem half0090_source_rows : half0090Rows = SourceModel.build half0090Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0090_source_check

private theorem half0091_accepted : GramData.Row.Accepts ⟨half0091, half0091Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0091_check : half0091.check = true := half0091_accepted.1
theorem half0091_source_check : SourceModel.check half0091Geometry HalfCapacityData.lines half0091Rows = true := half0091_accepted.2.1
theorem half0091_box_check : SourceModel.checkBox half0091Geometry half0091 = true := half0091_accepted.2.2.1
theorem half0091_geometry_check : SourceModel.checkGeometry half0091Geometry = true := half0091_accepted.2.2.2.1
theorem half0091_role_check : RoleBinding.checkInput PartitionData.boxes half0091 = true := half0091_accepted.2.2.2.2
theorem half0091_source_rows : half0091Rows = SourceModel.build half0091Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0091_source_check

private theorem half0092_accepted : GramData.Row.Accepts ⟨half0092, half0092Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0092_check : half0092.check = true := half0092_accepted.1
theorem half0092_source_check : SourceModel.check half0092Geometry HalfCapacityData.lines half0092Rows = true := half0092_accepted.2.1
theorem half0092_box_check : SourceModel.checkBox half0092Geometry half0092 = true := half0092_accepted.2.2.1
theorem half0092_geometry_check : SourceModel.checkGeometry half0092Geometry = true := half0092_accepted.2.2.2.1
theorem half0092_role_check : RoleBinding.checkInput PartitionData.boxes half0092 = true := half0092_accepted.2.2.2.2
theorem half0092_source_rows : half0092Rows = SourceModel.build half0092Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0092_source_check

private theorem half0093_accepted : GramData.Row.Accepts ⟨half0093, half0093Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0093_check : half0093.check = true := half0093_accepted.1
theorem half0093_source_check : SourceModel.check half0093Geometry HalfCapacityData.lines half0093Rows = true := half0093_accepted.2.1
theorem half0093_box_check : SourceModel.checkBox half0093Geometry half0093 = true := half0093_accepted.2.2.1
theorem half0093_geometry_check : SourceModel.checkGeometry half0093Geometry = true := half0093_accepted.2.2.2.1
theorem half0093_role_check : RoleBinding.checkInput PartitionData.boxes half0093 = true := half0093_accepted.2.2.2.2
theorem half0093_source_rows : half0093Rows = SourceModel.build half0093Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0093_source_check

private theorem half0094_accepted : GramData.Row.Accepts ⟨half0094, half0094Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0094_check : half0094.check = true := half0094_accepted.1
theorem half0094_source_check : SourceModel.check half0094Geometry HalfCapacityData.lines half0094Rows = true := half0094_accepted.2.1
theorem half0094_box_check : SourceModel.checkBox half0094Geometry half0094 = true := half0094_accepted.2.2.1
theorem half0094_geometry_check : SourceModel.checkGeometry half0094Geometry = true := half0094_accepted.2.2.2.1
theorem half0094_role_check : RoleBinding.checkInput PartitionData.boxes half0094 = true := half0094_accepted.2.2.2.2
theorem half0094_source_rows : half0094Rows = SourceModel.build half0094Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0094_source_check

private theorem half0095_accepted : GramData.Row.Accepts ⟨half0095, half0095Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0095_check : half0095.check = true := half0095_accepted.1
theorem half0095_source_check : SourceModel.check half0095Geometry HalfCapacityData.lines half0095Rows = true := half0095_accepted.2.1
theorem half0095_box_check : SourceModel.checkBox half0095Geometry half0095 = true := half0095_accepted.2.2.1
theorem half0095_geometry_check : SourceModel.checkGeometry half0095Geometry = true := half0095_accepted.2.2.2.1
theorem half0095_role_check : RoleBinding.checkInput PartitionData.boxes half0095 = true := half0095_accepted.2.2.2.2
theorem half0095_source_rows : half0095Rows = SourceModel.build half0095Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0095_source_check

private theorem half0096_accepted : GramData.Row.Accepts ⟨half0096, half0096Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0096_check : half0096.check = true := half0096_accepted.1
theorem half0096_source_check : SourceModel.check half0096Geometry HalfCapacityData.lines half0096Rows = true := half0096_accepted.2.1
theorem half0096_box_check : SourceModel.checkBox half0096Geometry half0096 = true := half0096_accepted.2.2.1
theorem half0096_geometry_check : SourceModel.checkGeometry half0096Geometry = true := half0096_accepted.2.2.2.1
theorem half0096_role_check : RoleBinding.checkInput PartitionData.boxes half0096 = true := half0096_accepted.2.2.2.2
theorem half0096_source_rows : half0096Rows = SourceModel.build half0096Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0096_source_check

private theorem half0097_accepted : GramData.Row.Accepts ⟨half0097, half0097Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0097_check : half0097.check = true := half0097_accepted.1
theorem half0097_source_check : SourceModel.check half0097Geometry HalfCapacityData.lines half0097Rows = true := half0097_accepted.2.1
theorem half0097_box_check : SourceModel.checkBox half0097Geometry half0097 = true := half0097_accepted.2.2.1
theorem half0097_geometry_check : SourceModel.checkGeometry half0097Geometry = true := half0097_accepted.2.2.2.1
theorem half0097_role_check : RoleBinding.checkInput PartitionData.boxes half0097 = true := half0097_accepted.2.2.2.2
theorem half0097_source_rows : half0097Rows = SourceModel.build half0097Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0097_source_check

private theorem half0098_accepted : GramData.Row.Accepts ⟨half0098, half0098Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0098_check : half0098.check = true := half0098_accepted.1
theorem half0098_source_check : SourceModel.check half0098Geometry HalfCapacityData.lines half0098Rows = true := half0098_accepted.2.1
theorem half0098_box_check : SourceModel.checkBox half0098Geometry half0098 = true := half0098_accepted.2.2.1
theorem half0098_geometry_check : SourceModel.checkGeometry half0098Geometry = true := half0098_accepted.2.2.2.1
theorem half0098_role_check : RoleBinding.checkInput PartitionData.boxes half0098 = true := half0098_accepted.2.2.2.2
theorem half0098_source_rows : half0098Rows = SourceModel.build half0098Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0098_source_check

private theorem half0099_accepted : GramData.Row.Accepts ⟨half0099, half0099Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0099_check : half0099.check = true := half0099_accepted.1
theorem half0099_source_check : SourceModel.check half0099Geometry HalfCapacityData.lines half0099Rows = true := half0099_accepted.2.1
theorem half0099_box_check : SourceModel.checkBox half0099Geometry half0099 = true := half0099_accepted.2.2.1
theorem half0099_geometry_check : SourceModel.checkGeometry half0099Geometry = true := half0099_accepted.2.2.2.1
theorem half0099_role_check : RoleBinding.checkInput PartitionData.boxes half0099 = true := half0099_accepted.2.2.2.2
theorem half0099_source_rows : half0099Rows = SourceModel.build half0099Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0099_source_check

private theorem half0100_accepted : GramData.Row.Accepts ⟨half0100, half0100Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0100_check : half0100.check = true := half0100_accepted.1
theorem half0100_source_check : SourceModel.check half0100Geometry HalfCapacityData.lines half0100Rows = true := half0100_accepted.2.1
theorem half0100_box_check : SourceModel.checkBox half0100Geometry half0100 = true := half0100_accepted.2.2.1
theorem half0100_geometry_check : SourceModel.checkGeometry half0100Geometry = true := half0100_accepted.2.2.2.1
theorem half0100_role_check : RoleBinding.checkInput PartitionData.boxes half0100 = true := half0100_accepted.2.2.2.2
theorem half0100_source_rows : half0100Rows = SourceModel.build half0100Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0100_source_check

private theorem half0101_accepted : GramData.Row.Accepts ⟨half0101, half0101Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0101_check : half0101.check = true := half0101_accepted.1
theorem half0101_source_check : SourceModel.check half0101Geometry HalfCapacityData.lines half0101Rows = true := half0101_accepted.2.1
theorem half0101_box_check : SourceModel.checkBox half0101Geometry half0101 = true := half0101_accepted.2.2.1
theorem half0101_geometry_check : SourceModel.checkGeometry half0101Geometry = true := half0101_accepted.2.2.2.1
theorem half0101_role_check : RoleBinding.checkInput PartitionData.boxes half0101 = true := half0101_accepted.2.2.2.2
theorem half0101_source_rows : half0101Rows = SourceModel.build half0101Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0101_source_check

private theorem half0102_accepted : GramData.Row.Accepts ⟨half0102, half0102Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0102_check : half0102.check = true := half0102_accepted.1
theorem half0102_source_check : SourceModel.check half0102Geometry HalfCapacityData.lines half0102Rows = true := half0102_accepted.2.1
theorem half0102_box_check : SourceModel.checkBox half0102Geometry half0102 = true := half0102_accepted.2.2.1
theorem half0102_geometry_check : SourceModel.checkGeometry half0102Geometry = true := half0102_accepted.2.2.2.1
theorem half0102_role_check : RoleBinding.checkInput PartitionData.boxes half0102 = true := half0102_accepted.2.2.2.2
theorem half0102_source_rows : half0102Rows = SourceModel.build half0102Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0102_source_check

private theorem half0103_accepted : GramData.Row.Accepts ⟨half0103, half0103Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0103_check : half0103.check = true := half0103_accepted.1
theorem half0103_source_check : SourceModel.check half0103Geometry HalfCapacityData.lines half0103Rows = true := half0103_accepted.2.1
theorem half0103_box_check : SourceModel.checkBox half0103Geometry half0103 = true := half0103_accepted.2.2.1
theorem half0103_geometry_check : SourceModel.checkGeometry half0103Geometry = true := half0103_accepted.2.2.2.1
theorem half0103_role_check : RoleBinding.checkInput PartitionData.boxes half0103 = true := half0103_accepted.2.2.2.2
theorem half0103_source_rows : half0103Rows = SourceModel.build half0103Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0103_source_check

private theorem half0104_accepted : GramData.Row.Accepts ⟨half0104, half0104Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0104_check : half0104.check = true := half0104_accepted.1
theorem half0104_source_check : SourceModel.check half0104Geometry HalfCapacityData.lines half0104Rows = true := half0104_accepted.2.1
theorem half0104_box_check : SourceModel.checkBox half0104Geometry half0104 = true := half0104_accepted.2.2.1
theorem half0104_geometry_check : SourceModel.checkGeometry half0104Geometry = true := half0104_accepted.2.2.2.1
theorem half0104_role_check : RoleBinding.checkInput PartitionData.boxes half0104 = true := half0104_accepted.2.2.2.2
theorem half0104_source_rows : half0104Rows = SourceModel.build half0104Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0104_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0089_check, half0090_check, half0091_check, half0092_check, half0093_check, half0094_check, half0095_check, half0096_check, half0097_check,
    half0098_check, half0099_check, half0100_check, half0101_check, half0102_check, half0103_check, half0104_check]

end DiskCovering.N19.Hexagon.GramData.Block005
