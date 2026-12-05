module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block024
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7047, String.intercalate " " [
  "g 7v 8w 18d 18g 5h b4 kx m8 5v 5k 1 2 2e 2 4u7cxv 44ud8g 1 1 5yc1s 4 dsxpr gjdgxs 2 gp2ibl 0 @9,3 6 80bun @9,1 @f,4 d4p7p @6,2 2kh9 16v7k 1 3md8p \
89oqgw 1 9sp9l 0 1 nxceb @c,2 nxahx 0 7 bhuv 0 4 19g9w7 @f,2 1teon bwo3k 4 @u,2 1 1 0 @3,6 5 1 gjdgxo @9,5 89oqgu 1 5 @9,2 3 2r88tm 1 10mter 0 1 57sa7p \
@c,3 5ighn8 1 1 @c,2 1 44ud8f 1 1 @9,3 @f,2 @10,7 @3,d v 1 gjdgxr @c,7 2 @6,3 5ighn9 1 5 @f,2 b 0 1 12 0 1 9zwsrh 0 1 6jgo22 0 1 1b 0 1 d 0 1 7 0 1 5 \
@u,5 2 @u,2 2 @16,6 @3,p g 1 gjdgxp @26,7 5 0 1 f 0 1 gjdg42 0 1 re 0 1 s 0 1 a @i,5 3 @r,5 @1u,n 68jjm9 3b2ozk -hyt11 0 -1pt4tv @6c,1 185n9 evu4g ohzlp \
@4,1 j5vj ilsnk -wqd5 @c,1 q 9 @c,1 1vf8jra i -awmr4zgb kt5azj34 r fqm9m0laxu2l uz22io6lhtds 10 6wkqoa8g1t fhj19c3aqwow 19 fj80shgppn5hhplg7wtc13wagvjb3 \
27he1b9hi4n312cxavbrbv2i4wvdgfls j 9mv7w2l4wdpfj 9aa5mtogat2o s 4edxtma0yr4cyukkd 4luos5i9svbpkb28 11 -3eh9r4akbdi6bnkh fjr2n0l62xq0s1c 1a \
-icdtdjqtvtb9wu18wxusknbf0m6xei40t66d heksx25f5i2q7y5lc2x8bim8f4i1x7awe0hs t 4ci0mitjw3055lpk5vwenv3 db1u8zf6r7epmlbnkycfmcg 12 9sy3j6ylqhpivme9jvrunrv \
qm3ohyudietf96nb5wov8ow 1b smcuxq35rpadkddius5foj28g88es0wpkz2visl5dl a1yoxnzcbim0xals7djwre3jh2lisdfox8s21n5mpr4 1k -kg7vvy3gie26ydog00 \
1sdb78it1pcsqex6o3b 13 rzavuqa02rbsoicp0qxum325l6sg7m8rbyz 1i90sxu5ggve4522513f7y3uo8w8dlhlv05k 1c gbsq51pcixw142bahn2w2n1usz5r7xaykb19srdz5j9jewhzdp3ro0 \
54gj5ad3lfham0uh2cuo4ma2bagx6o41nc4jycti404b1at01s3oqld 1l 1dhca3p4ammgkfp1zlwjkon0oufxnkfb400 6s4lm89ok3x9imr9mmxehrhc1411p6p8dip 23 \
-3cv63fi4hse7id15gak5nl1px7w3d0rl0cg 0 1d -bpd0s0vv7tzmf8mj20vekdd3t608iskh8tr8klh358s1egqzkz8soun63osvws9ps0z7s \
a957glg9lno3tv0hkzf9xm1425aeizl7fd0fm7ezlcr33grjlwjxyoictm3j4vddjh0rt 1m 123fxitqfudyb2s1dup4b8tufir0w6kr1g87rs07nwvcsydc0 \
2pplg3fngivjmob37htw98m37ccmzfg1d2ice3r4q2wukv17p 24 26ftz6rsfdmn435blv1876wm6j55f3w207eqwsjcjo1e5c1kw 0 1n \
7b15q27exdoct966k06vb1xb863wz587wnm3miaeh1iwaihrv4uvlr8qsr0wb3wjzoifixan5xs3vozrbujvsaoonqiq12tcyq3sk5c0 \
jygk9hbysbw5s0z9hupoz637e7oosur760j1psikdrac3p81vg1wl9xh7aaf9bo799pc2us8oew4a0e3xaxbbjosss0w1pfu511qx2wb 1w \
-ef1al9la39nzidjvmye12hwqxkc9p7l7vfkd651de78ung8gy83c35yf5qka1p654lnwlh1zu4r9fi3uoe78gtw20hcmp2jzk7q92gao 0 25 \
-2lutzc1zy7k4ge3n7q4s4abtt137a6oyl6p4h4vztegsgf0d3ylbs0dqc1gah9d6tabzqqo65q48z7wjaeas0lx7vesamxnet9ejtvk 0 1x \
-mrokwy535qrx1lt1y47nyrxhnzgfzntt19hqjejvenikfsq7owokd4d4lri6ocb8njpan9pr4jbuzbk6ly7hghim4txptxxefhf3oplxlgoc68yco \
q5pia358dbzuygu4a1d1hvo7dwd189ff0i5f0jh74c4ghj3s4juqbhzq7wpldep8adhl550yjzsytudwlz3uo9ypr3dz6nrwse0ezoxh0lqeff3jz 26 \
5dx3xjwxn4hznnmb5p9pkdyaybdufb6m9ugqjg41y2uilg1zrnommi0h8mr9m756emwtp0lm6xyp935q29fks2jgiqv8mamvta3hhw1173f8qio00 \
58cautfg2nzyzoytnlvep6c1h6h08uoolp8a7b3fto0w3i7yfb659hzy1kxx2ojg22p4887e3zyld62s4e7yxnlccm9zu4r6k2svsql3eiqvoomb7 27 \
-16hrpkfsrw9hhtovrfpckt31lbtqlcoz0apoylu5st03afqh52qm3kp11604sfanhbg3a8ir4zth0k5t5gs7mia1whyqgt6f657kclh9u4ltfhjxdf0bjpc00 \
20pwf3s6k2lh3sc49laou9oeqxhhrmsixu61b98dm1w1dowo5fsd8dip9b062pyxx85ox96ixm5mf6je8k2ryreu2elcnp4unvwnj6my73hwop8rqlx268bd7 xpm9vn @2d,1 u32o0iefdf \
1py451cd6zmrk @18,1 9h9d7pemu2j22ywpxxc @11,1 1y7i58ctvfvq1dufasaahzr9q9yq4tvc3wn4 @u,1 2gcbvsnfw2ji2mjbdd1usqvfsdd28zubc42gtgfg87hzt9hb7k @q,1 \
c62qtvdqbs622hwy1xerrzl9m6qm9blht5xidjhfi8f0mat46s974hj193cp4gv24un0dea30dfoo0szv252ulnyxxoz8vru3zc9316v4 @g,1 \
ubpd4c9k6v1hqtugoyfm4n82po6c0uzocut72ufz8tlap0dok7p165i51zhc5s64xbr4tka47o6mv834ht99rhtrpboxmia03o1oiis082l2v8aje2o @f,1 \
5iqnrg58o7ui0ph850vrahqbs4ul8e1ildqjngpuwlr7fd8trbfnf3p3g7wf9lsvf5klz2550ppyzi6ahng6w72hlwbkiszldh1xfnr4qb8py05chgb1xey10gw00 \
9rfn47sj0wtt6vdj71j9aq3i3am3oby90fn8jgpxgp68yc9f6lw03r71nju3roiparipn5fes6z9a9mvlzovvm01aimv18vuxradflvn5ufx1a5uwgxjhun4xm0ss4f \
m3kzvlbrf05fy5vfqrbpw4l4tr45eq36r188h0sfpv3vvjbbryz0nu41irv22rc5th7xkezqppuqqjb1qtd7ndi88vu3d8vtlaral3oddiauf5twar30v9gymmtttuqyscg 7v 8w 0 1 -8q25lt \
@96,1 -1 0 -1esjjp @q,1 4ajxb 22f6m8 kx m8 0 1 -3apwn3 @37,1 eslcd @e,1 -ba361 @c,1 19pdi3 @6,1 1psp 270g 1inwp 1ivb4 1631 4ng5w c5i9 dpts ycp uv4 147oxr \
@g,1 -gf7u67 @g,1 -1ghv93 1njchs -izg9m9ktx5 vajfovj9fd ovjbbw4vpc 0 36tbvpfg57opp6yb 3ldq6um1kp0y1aps 9kfzn4acfn253kux hywmy927vh4q6hkw ji7z3t33qlfqhb2l \
ediwreg6as3s56v4 1nn3ckhb8l3vpb0a @7,1 bb3l2j @i,1 @by,4 @c8,4 1 2 @a,4 5n b4 2n 2 jk8g6n @bt,5 101ah 117lb4 2 81qicj @bb,2 @c8,3 ee7r @25,1 @f,4 1lg45 \
@6,2 99ma7 @cw,2 49wj 9awbs 1 kjiap @u,2 nuo5l 0 1 nuo1p 0 7 2kor9 0 4 4j3ej tro8w 1 199utz @10,1 @c8,k @bt,5 5 @bt,2 4gs14t @9,2 1kioqd @bt,2 7 @9,2 5 \
@cq,5 @c8,7 @19,6 @ce,j @3,3 r 1 gjdgxq @c,8 89oqgv 1 3 @c,2 3 @6,2 d @6,2 17 0 1 2b25mu @9,2 bx95j3 @9,2 q @6,2 9 0 1 9 @o,5 2 0 @x,4 @13,3 @1c,7 @1l,9 \
@3,m d @cq,f 3z 0 1 gjdgr4 0 1 x 0 @f5,4 6 0 1 4 0 @ct,u @3,6 fdlrxn @6n,1 -8vix1 @8w,1 -oow3 @7c,1 51t6d @4,1 os1yz @7a,1 4erc5 @6,1 -f48f @6,1 q 9 \
-88ap 5jmwnn i -1838tl6o7 2a5kp4veo r 7l4o4ioi0k9j fa9ptnwrdqtc 10 1xs4nvcxr 965tw75988w 19 vyfs3cu6nnqo46qd192bqqq0fz0vl jjgeh32qewql90at5py8u7yl4gy8u0w \
j 9boam5cpnecu1 ohtdzcfdkb9c s jlt7wi209exlfput 1iosfx5ynh0e07i8 11 -cb7xrn3iwi9kyl z5nfdltznsjaf4 1a -vkjvaoquevhd4q8ten6i1fgl8de1r74aux \
tyno1p54sor4s15lus10vaj1bv3ybpd7gg t f2voj9ymbnuucwdwgzpc9d db0rmmfu5vxxg9sb19qfaik 12 -199gipzgltxtxg4uu5cvwgx 6nidtb7x2xyyq4w5imv7n9a 1b \
fyw031zjrzdfisl17i0v3z0u3tyvwyz3a76s6ciu89 1f148ql456cexlqc2d4jm38x1vwelcaji91gqjvgz8s 1k -v4zdez8hm11bvd29g5c 1zimoglkjnsvtj3ehw2j 13 \
-1frengplb489hh3cei8vnmyflw2hposuzgqx 514fwodfd1o2edn4sovbi6ng2a33110gtj9e 1c 1dcv2rwyd44f4k1ztkef0efyl5avw7mfw3twphrsat15ji74dxmw4s0 \
1xgopd87iozr3bx14jstf2k2345v4x5pto1tboepcrlx9qbvxwbkkap 1l 3avzuqz7nhj9rwry5cdt9ysfq5pxg76ox6o 2ik7yc6poiu176tkecfnr3bq151jiii8ermp 23 \
-27du8fqrcpi7rce4zh5ms5z5r6tblrx1z6dc 0 1d -19j472w5i4a6bztzy75k8h7vmxkcmk066a8xj7ozhczmksc5vtjlamf3mpp7meamgsm \
z2nn9o1qb1v4xz9iiwszgtyyws25la0aq75hpd73wuo1h1uuac5ykfwzstxraxf2y09 1m -4nbmjw4f74qg114q206odyla05wxr30jtdaw714n25ufws0 \
10kxj39bg2k36m7cg3fi7n2bnfjjvr0hj0689wsuhwytq70t 24 -gr51r1wawdxshi6j0f97kp0eqt0pwqftfsft6jp82i2edjk 31qsl9ryc7o9jum1caaimx6yyamnn91gl0iotqejhqwh6l2f 1n \
qwj8lbhqgw8hc9601bhzjxfvn3ualdehz4t2au6vzrrdz5mqp44jqq223upnii84l54vg0s26y1g6wlqsn6i2d2u0epxgqwdwxs00 \
20s5hoocuy64ghmswmsajz6hffba69266xb8rox4nzot4e64w5l3xgsra9jy3939qls7c7gz1zbv4xgg6udvzfq6weozuj78udp7yp 1w \
-1ghdvdjnr0qfwhpnzggfm1u3dm5mt032ox5yqxrt6dn4g3iucdyeyjxw1eb5v9fhb7y7sz57zizs874twv33jvbm8w702yuy4lyww0 0 25 \
-wskinqviq84ntq9l6g8h8tcc0ws12h0ecgiimukaasvng1p211ghzh67dqo5uhpii90djq6cq2vjkabx07lk124zym78ggnoa2o 0 1x \
-45ju5r8daq5x6dx5wax80fxymqe3c9jze3oeivwp2asvrs6vfdqyynjiml5bpw1tqwpx167unnvmw57t53815rbolf573iww0fn9n8mxm0xytc \
4qkcyljke23yl12wn4rwzgkwrz0cnhh3hk8h15qaynwx5dpmxlmwtolahid6iqahkp0o82ap7om0ipbute6p4osfjmuztxqw4qeugrcpltknmd 26 \
ywzvoez1d60re7h39hmabab92c887dem3g4tt0sma0a9zmlta3nik99rx1xiwijf3hkzyjb59gi5o7x38fr8z7238e8888ada8ssniwu38as0 \
y42lbiba0f6x07s4mjzeaikye79qap0p41p08cglbzdtvjiziq6kc49ap9u3quwbc7c1m251jblpc9kka1c84yhibrsrl5dmjokhr2jirij4h 27 \
-z0lyw11iiw62y8ywj1o8jldc7bqn1ijzmdwf915luwxlhtfq67ajx78uyt5rzzzuw87q78yfzmzauksxxpr0shre5jurdzzhih1hj4f44wbsskg87zeo \
1nos1zeevv7ujm287ucvzksqtqyqksyz3cpe5hgk5pmawrhpg4z17ysop2iw1p3qqqgpz3i5b7k68ypi76l2az13rbom7opm8aqfhnaj6u045j1w9xvqd gmwpyx @2l,1 4ykfvq6pp3 \
19ut5gzqa58g @18,1 dw4hc5f63bviwaki1qtc @11,1 1aswbn5f25jbgh61nyrkbep7264pbpusebf9c 958drtbv0n0snju40uvjwrkwuvvyxr4dr1k2h77mh8pfjr79 \
2vovuev43ut55v53if697mhds6ejyyq5z25dpsirfosnkwkjk @q,1 \
1694ttqpwrpn675u2x6369s9c4xq66wdo10q05sd7fup43ve3o5zl8lg2vbpkregujponkgct2yxfegf3ejpf1m80z6aro8ia6vvnk0 @g,1 \
1jao33b2okgxfnlp2fdfdoivvslbsokqtdcz8g0yrobihypwuphe9pkisp4pg38mz2jd33cp8kfdjo8i40hahnoghsai60fyhelo3cgma1afvr1mo @f,1 \
4hzg3fjliupgibmoeml1aebqybykn3c92qfgrrhaexax0sx4g03jhz6qhnmh4pntgpjlw7m7z3k3w0alv8eoph2wsqirta87bq1ve4y3gkri2tauehrg38h34 \
1ei5vxz3emzozcbt900zk54s18frv5ztvkzydhdadcn9pybzhcx2djkpx8h9i77re6oewnmoxokl4zgjfjz6258xro9avjg907sfjpdfdug4x5aeb3f61bao3yt \
36yu6fzo2lex6ppgpu1eqh5qassepbn739s5b9rsb4qo5irh3020w2ay5cb26oxs1zt1us8hoxoaallgu169h4pmlvm02rbjxz1vv214f7xsc7ftdz03ojz0u11don4 @cz,6 -eslcd 0 -s21pd 0 \
4vyij @33,1 @cz,6 1 @e,1 -gln11 @3f,1 5xqa63 0 @cz,4 0 1 @cz,4 1yesez @e,1 @cz,1 0 @cz,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n \
lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 1m6q6ll604q2b6c1 17gag5ropafph14w 9k3gry4x423jqh5 @7,1 280fj3 @e,1 @cp,4 @cx,2 7v 8w 1 2 @8,2 @c,2 5n \
b4 1t 2 4xgsth @p7,5 2qd2v @ck,1 2 jgyy8p @d8,4 6 5t9c1 @de,5 7uu4r @db,2 5wk61 @28,2 1uuvp @r,2 5ihor 0 1 3nshd @db,2 wy49 ilsnk 7 2nbyv @o,1 4 1adk9z \
@l,2 4mvvd tro8w @cz,c 8 @bt,4 @c5,3 @om,3 1dm4et 1 5z5j5n @c,2 vont8 @6,2 @p4,3 @ct,a @cn,d x @9,7 @o,3 @u,2 2 @1f,2 v @u,2 44ud7j @6,2 1h @10,3 @1i,3 \
@e8,c @1i,d n @be,3 2 @at,5 8mr67v 0 1 7wmap3 0 @de,4 @az,6 @10,b 8kxn0n @4n,1 -3mw6v ntc74 -16x1l @4c,1 c383d @6,1 ryug1 @4j,1 hthxp 0 -741k1 0 q 9 \
-eb0j catw7i i -9zv2frh i81mds0 r lrfkp5uf8cb 197gubuysveo 10 -53vsu7egwn gyatdg41ts00 19 59ofkh6iufkuy48rhoru6c5xssw8tp 3m16ohjfmducs5qlgxxrwe1zag9oxs00 \
j bwpllzl012q3 x28c59olfvk s 2tvoakk9v0k1pfdjr 6u1wx766a9x8wm4g 11 -6hb5e138jg8cshfn a92vdsr9fevvcx6o 1a -28u84ojs7b2obphnk56rgmya8aj8aad569bt \
26my90qsxisa5jgszmbo2upg486g3p6dxnuo t 62utsxg56rxljuvgt0n 2bv6794uosxclhw6jyprm 12 -474ao1ftkd423w3wmlz4kb jsuypnn8utvh2q3jpp30p0 1b \
1cjskoqsx75ufeodkwwj8pns7d1l7kaap529cos5cb 3dia1jpzanmxheqgxypblu5549syh0pz0cmzy9phk0 1k -o3m23s4h1q40o1tkw 1f33mnm6eazrpmcikf 13 \
-2bjl15qq9dmlfrbnsgscaqg71j6mq1aiq 570ios5v1hntwwfmamxue9qyq9hnidxwfn 1c 2fnqi124zfg95fwo76ak9akyjo3mdrx4a2vqwltp8fhzb38wqiji8 \
3zg1igibh24e4di5d413cy9p2616j4vujomeb58o05q9kdjbnpnrn 1l 91q8ehekvx9j2a9ceg5qys76ufrmu3nk @6,1 23 -49w7vl2oi2gqah2estgm4poqs82c39mpkw 0 1d \
-7mxcdovtsxpnz0h8ovzwfndftwvo9gw9sdlr4y6h6lf43w4hmtanxp9eeyt1kxstow0d 179l8y7vak5hn3vg4zyy6cthzrvgyu9mq520dtjr72yi6qf2dmpo7h4wb188ss9bul0uw 1m \
-4zcdtgpsaxq8evdorivxggsqn5yplmts1su7bvuiqvllsjo6 1erlypu2wexc4fl4byxnc7w4e3nqs3ryrywfv89n1tf2cfodz 24 -cy0pzhovha8ejgdm6nkytfg8fidha4h06mqxyt55wmyklo0 0 \
1n 2nfxuu8pksn1kns8s45zysdg871fgsau7uxgehc0j6gcmoecox69i0g15ep7y4txe9ovwtnhlwb45mb643262tsoreqkwr0ml35kw \
7vmggkris7y9lx35ife6l8zkfjvowwhwaldazvxdkwy3tlmvdvv2i5ntefeq08x7caw7tdgt17vlqdumxv48w9q2157ii623p0nzl 1w \
-yr66i3jg1dhyk6upbvissg6hzamox3e0f9c6my5a8b6bzvfrrp9awmqdgy7z80yy8m4yn7nj0bl3oes33vjdvkg4x4uanb6efojk0 \
1dwa88ziayqd0utjywphtqkx9ehwpsdtcj3c9na7e0go07h0urxsruzuu7dl8pkiahx01i1afvpw5n3q1ah2wcdl0v8zl72dbeg7xd 25 \
-5jul7gdt4qwaxnp5b581h7aap82asn1906x7ntya3uhcqukea62n0tljtupkkxkb6ctzg5w20lh2wgh7zb9d3l3bti0j7zoxi2v4 \
ch2k28vkqol97pdzq6dgfn8bcmh6g3gc4ru2etjui4601v97ozg6yqypjueb6e4kmh90diblyxh1erxibm9q33e97t8warlbum1zc9 1x \
-aym1dfeivyno83xklxkg2pjpxjwotq00vft64sncgirvneh2s16u1dapatc4s2ebv5uhcj6cy87qciwtx7gru4ub5f7zkizfa3xf9uht2r72o \
c2qymyx3z2igfoj97u2ryx8753syzslxt0emivfakvrb02txcyno34qin268inexmlkxrfb5aq0435cz9hpoxreeo9sza528kjkrfn8swfp2d 26 \
cwk4q7pyimodr48vwzdhwdb0jdjugjsjn5hoi014jg1rf2jj1fsci10vexdvtcdstfe986jvd5def9vi8x99tmiqve7w192xure2ki3e6fdjk 0 27 \
-4kq6ci4zszyutrej10t4ewnx0knzz0wbyps52yqxlz0ukb41zdsis60lzt81awgpwp7a4b6vhclkhxk5gqukhtqk8ympgqhyx2lh1ctz9n7gw74od4io \
7g2b3kjbx2ie7r5bnh2qve50jzxl5by3ac1dx8kwgsoajzx9cvj4kbb419ed654coxqhy6gdk00dzbp5np45029lbfxf8slvbsf7m1epckykyobvvrnd ig8ub9 @2h,1 7fsvj6ofmh 1vt79hsg7b40 \
@18,1 di1454tz2ypo9b981s @11,1 1xx89nu0i4nn1qcl5isp48w2qtzw1sonqww @u,1 d5zaildht8snk1ykq3zt7qx0rz2z57qagq7kzyxrh69qi7eo0 @k,1 \
6ijzrwp3gdmq6gaag2ffamfuhfkffrd6hv8m6vxwv0392ob6v1hvk64w5t3n98v0zi9rq5w25fgqa9zaxghahrbydwjv8ml42odliww @j,1 \
jya37c341yk0ukbul0k2hg2fidrlj1zms7grbt9iqz5dk1airappo5440zijpiuouh8jq0pqn5fggt7rqtgdvjxdutz87htblxgavggcagsbbu2o \
29wpe39wn3rmcdamk67u7lbj63z9gmnf05of95mdx4rf83z5uxmue7ge8dve0vkbvmb3hfz054049skoq8o9j0oxihv7noqoklonbqfhquekelfmqpg4z \
61wo3in8lhjqzn8e6reellvbzw27ca1cpixg3b6bk8ked11a6jtx4cmohwtdwoefp8cjj0g5e8ujw00rwy520yfyfdgivu3qj7ljgy3pi99vxv1tvdizhsb9c \
6byz9tmvhmowsb2v5aavg1907xegk9lp5ejm97e20l9g6jdl9eihn90y2q7b2kbzkgbi3r91d1yle9rqixmxy3w5y70s7v4t9gi695ctrq65bootum1cq0ymu16v \
e55mnvnoesjdxvbe4iuxu7t1ga2aaj60qd74wi5td73pqlhmpw572ey20hmizg1a0wotwxgdj2gsqn1q3ig5l1lkqjm0z9dtvn8ubb18pcpipme6kw8m0jivojtirgg0 @8v,2 0 1 -fke95d @2z,1 \
-6ll1d @33,1 c6m5x @4,1 ugbz ntc74 5v 5k 0 1 -wvdwt @lq,1 1 @a,1 a7t9h @8d,1 @ah,1 @4,1 @af,2 @aj,2 0 1 @af,2 @aj,2 @ah,e 32526v52h3phm3x7 \
2ewkwbjdekvey29s @ah,4 @a7,4 @ng,4 2p @8,3 @c,2 5h @ng,3 fpj3e5 @a2,5 ai3kl @2o,1 2 6naiab 0 @ah,4 @ce,2 @f,4 5yhnn @6,2 yvgxt @o,2 6pq4n 0 1 i6b9z 0 1 \
mkdqz 0 1 mkdhf 0 b 8par1 @1n,1 1 2f14zz @ak,2 @nd,d @j1,8 3 0 1 8 0 1 r 0 1 gjdgs2 0 1 34 0 1 k @f,5 @vu,w @3,6 r @c,9 @16,6 4 0 @zf,4 e 0 @nj,4 821szw \
0 1 8hbnsm 0 1 1f @29,5 a 0 @ld,a @2f,z @3,6 c @9,6 3 @1o,5 m 0 1 5cij07 0 1 b6uxur 0 1 u 0 @nj,16 65du8z @9q,1 -2cljn5 @6s,1 -2pafsn 0 ptirr @7h,1 bu6cf \
0 h1rpb @8,1 -2akpj @6,1 m 9 @c,1 1i14p0c i -zemiaa7p 1upe8nitc r s4vdxqgerjn 1juk0yajovpc 10 dlvdj 33p41wl3dreo j euagkian1 aco2j3rjcw s -2np8434vkab \
4zpxvxod32rk 11 -rggrokrl39d 4c09nyzecx5f4 t ycqx1xfst4bmfv0l4hbqj 1a8ttj3tclfavzcjlsatsg 12 -34lg3zoaj3v72j56vm2qh 0 1k -8wwgezwuf1ies6ww \
2hhb07bhfey5m1zch 13 e58p9u34xmmqs6ff23h2obudeu7jqash9 1oatbmp8t7o30nbjk08wwnp68t9udyvgjvt 1l ivhm4hfq70q6t86h0jjeim3ck067ymqm0w 0 23 \
-js6mpyko2r2na8oneql7f66ufnlcbnpyww 0 1d -1jyqxjck3xl44w78ixf4h25e4z0vfohhdr5cgrizo7sdye 6np75nl35797ab2cu80ur2hbpppokistc5rdgxjibsffpp 1m \
-bvbwr97zakr40zxuc3e6t4uoquyndj3a4otfr97kv4ml5 0 24 twznvlsmeb7j7147qgzfia1swlnrikcokrs1d6dremn9 0 1n -1yq2dy484vj09rf0cwsw22n0ob25k9dy3lyb6f4hvwmdo63ap7 \
46rrpokqs7e8pbvzcjj123rdrfbm43du1pm5yaf7o85zpi415vd 1w -3d0mv49hnynor1txurbi0b5v61gr8mqx8fcpmc5hzr9lvr2yc8b \
8djjfd5hkeshenryp32247iriun886ro3f8bwkufcgbzf082bqq 25 -3bfkv07hhjhar09vz17natyfg47qu64l377phlf1blg7lojdnzf 0 1x \
-3cdbhh9xvguxz5e8yja37ngry91g4mfbaz0g1wxcot2msp800ozu4zs917ky7 3ucudrz5350vze788t5cun2h1tuxh0lzodfs1ix2dkh8k8y28sbqp92rjj8mu 26 \
snln9j513ptidk637bvd3ygypvcn80fbi8rercvf8tptkefbbumtqk13ope7 ro62r710mlrzvn1nd12kj0ht5yzhsx74vhk0azevihuig6t8ygqxum5ib1q6 27 \
-69w8n8ma6ye6hu69w7hp2agtfb7v4scwu95g64guenwuo59u4efxnzraieeg0yjbxck7 armpazk7qzv6c4fl7jl8kw6ydz2x4qmeyy1e4jt151wp5aek5yu684gne1zk27hci83z dia693 @1x,1 \
8dv0lydb 1dn5suhdi46io @15,1 486g8rl1cxe26azgg @14,1 c1rjcebcyw2xqkndu71hk7adfswlfamsw74 @x,1 25o892yi6p3humvvspx5b473kg79s5aqy8kqhf1e4l0ypkw @q,1 \
1j23l32scwqxnldyojoi0wv8kcmn78istsac40t0uxj4azpuxfy8 du31dliibavzxtitoija9i8wkzhqwglkfqs05hpfr8x983emh8dgxb2r5iv3 \
smxvvcym8vsgt3lp4frru66m4zar6w63psxx5ed5aywxrrts60r3tyqkwa98g @f,1 t7647y7sjaf7opt148xun4nzinlj150ljsg4vfvouezjai09a78ls06tapt4u6vn1sxfbdhc \
10ehz9jsp57frvb4x04rv3voq5snyw6o9tu37qkn4rh95yu9quz7u9559x7f7ppexyn4etc28xox \
29t1agb2juack7tep24chfmkxq8msxq0cp5i886du9fn6759afz87uabxtfxrcpdy6jn6tqqdcqmnvnk @n4,4 -hff7ir @2l,1 1m1p yakg -cdpzn @2z,1 6c9rf @103,5 -3abo1d @cj,1 \
3p00j @cp,1 -b1ch 0 1yh3b 4rgu8 @n4,4 37wmn @1a,1 @n4,4 2kbclz @u,1 -21tiy3 @q,1 -ej7pur @4,1 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah \
63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 23sk1hlsz8brf4c2j 1iv79ikepxlecsxvk 2xq8qshidcmjnqsxx @7,1 biwnmf @103,9 5n @1cb,5 2v 0 3l 2 jtik7z \
@cn,5 3hutp @1q,1 2 f2nkbl @n4,5 4djd @nj,5 cw89v @c,2 4np45 @mv,2 1zwf5 @c,2 fhrn bwo3k 1 c41g5 @cz,2 o831l @f,1 7 yo0d @x,1 4 18r307 @9,2 2hfy7j @cq,d \
4 1 gjdgxt @cn,a 2 1i4hwj 1 3l @f,2 gjdgp8 0 1 6 @9,2 o @9,2 c @x,3 2d1x9z 1 5 @9,2 @8e,c @an,12 @3,c a 1 gjdgxv 5 @dn,c 3 0 @f5,4 9 0 1 j 0 1 1c 0 1 9k \
0 1 gjdgf4 @i,3 pvw1h 1 13 @13,1 1 l 0 @1dt,4 @r,3 6 @10,5 @dw,f @3f,1e @66,4 @ee,6 5 0 @5r,4 6 @5r,2 30hnit @i,2 189fr2 @66,2 @iq,4 @c,2 1 @9,2 @69,1w \
@3,3 tvebin @9h,1 -gtzk9 @9p,1 gzu7 5yc1s pxwwf @9q,1 ck7pd 0 hswij @a,1 -20y7b @6,1 q 9 nlrxq wcwhj1 i -18o5v2quv 27wavq3cw r 1rsxwlxhv1vl 3psc7dt91dog \
10 2czhu6i15 1uw63owmiou8 19 4cl689h0t55hmh03w930dxb7y8kzbw79 1cljnwyqbexevcj3zibjcqoz0rk6vha48w j 1qjjxrrpabv4p 7o40r2xgrj40 s upc3axdngn574j73t \
3yp6hrt7whnv3m680 11 -riqs7nhewujqqt 16t5jqcd65arbvuo 1a -dmfx85bym4t8n0h4lxapllt4g2rw1q6gyx8z insk5pfo1sbr754he6r3vq75xqcow9jb8ikg t \
10elvrmew4hwhcpgkp4m346j cl3p403xovlukw10kcnau7mg 12 -exgqadfmclyhc590i1o4ruf 1kmyn00hply8bm04kjkwuryb 1b 6piyaoj7mt81ycph1pdvilw4aaqtkyhmubnjnev9xppar \
kknodxmmhqucj8atexeqem22mj0bxn4agkgrycxdwcl0m 1k -dm3dkjop7n3gigkq1vk0 xtntk3hddoxw8lr76hgv 13 -o3mdqwvey22k2lqvkn5454wxcm4bv352agbg8 \
1jurulay8l7fasbdcrmesl1h5l9ev08lejmlcp 1c 6q13xr90ow4bx71vgk6aismf2zxynf1cy4frvf4twm5cgx8b44fy1ab0qo0",
  "a57iyatz18bmpkz25mjhbobz2ucyw5ng9barpf503u0pk5ojg7letj3hmsp 1l 4qznrzchuss79q48q1um3oprbaqcrryv1nda8 @6,1 23 -18utcqr8e2nb4wb8mzx89gxy02ozqtu99r5vy8 0 \
1d 15j4l0jq7p8vdjpgpoahuke0inczlyl2kh1krdbhr6z17ggxrj1f7q2nnb0trxnm00607 9uuumdvr3crj1phs5l4h9nccrghqelybgw181tnut1la8x81hgynckcr5c9jt5f74ez2c 1m \
-2o76bqoqyqzvw6zgma7fri89gr5tmre186rqihaw5qd0vbw dkfzosbd6q2emisg9k0a4ntat3menq98rvd7qsrt4af54fl 24 -3tkzcb4ve779iqpmyp1hap4rq61msn93xcj2bkqve2ztkwa 0 1n \
h352795nyntp4nlzlxpabnage7zouaj8ab2o1kloyrlxafmayc9ar8y3iy4mkrej29236x8lruzbq44tm5jze9yskfqyyzyo9fvhnuubk \
1a1gqc8oruzjmm3zdtdar5zthmd1hqo3kofeyn1o3yh9gte9avb7lt13oi6bd9w3v4p9l2rkuuiiyd97lgr6do5vhlv5umqk7svdljhwc5 1w \
-wxfeh3azxn49iye4cuaxwzi8mgno0ejlt6z61akvqa3r1avf77zvicnjcpsmkkk9m769wtnprdhqgmeyo3hxmxi2tpi3buxbcpm94j3eo 0 25 \
-7fmiutzmtvlwkhq9fa5wv2j9okmzq3ntmb88sodxp9epea7jk7tukkk6njgxsxrc194ai30zqghzbmic0435fmsyl8gs2bn0m2cegow 0 1x \
-1puwuu1ovtwo4204dr5xkawwvhp8fayv5x0wxxpthuy3ngmo089ankgj4il01272fmjwwrrg0ip5q7w21gxy1slj12xogq2gcw8k6qxk4i1ib58wy9t \
1ygpyjdnzwtvjtw6s6eapjhu457jc7kshljhmhvv5w257zzgsvi35mee5idh0665csx8pvaq7brskmb3oohusc706p9zzyrc1ms9l1zzcf1g4q32wt6 26 \
brkurm3ziz7brvuulb3ky0vf3yq1u6jinc1sydf8yl71v2d5fw8tagr4mvjmo9b1icjztuzapq5a7bvsg2jsks1yhj2i0bzwtfawlyao9josdv2xcc \
bqsbr89zzgz9azd4p2ds98z0ov9819gqxl8xqzb6zccvbzwst90ixqecx28u110w4tjgb7sd7ymrfpum42z4q16147nzzsk09splibzw2i8oscihgv 27 \
-5rsulhi7pob8h5xogr23u5lgo7uzbcv80hy1igszd3u11sf1ipp6wiid1pdj3k9y5omphmrzirkcs1omsa4epw4x3mds7o3wzfl2vj0q29d32hsb24rg5ehzc \
9vr8cu4wbk0kpzk7zgv5w5x3suz1g6dfum7jbvj70sd52tb44empqulaspjxtrdsprlz4pm4xr9at5y7w4ppiksey5j8jlgalk9uce8g1s4m10nik2jocztt5 @24,1 @2b,1 25nmpm75u8r \
7fkoermi2rcw @18,1 61hvgssxhk4t7gizj94w0 @11,1 q8fmh5iaacae22klwwamdeoi7p6g1af44nxo8w @u,1 56hhklg0knfz5pshs9pffhbxm1c2yx325gt6qjuhubix31q8 @q,1 \
pb1y8yw3akwcezn864spp2kmm17yjbt9wpsyi0s80pzvsezgcz236l34cec0151pfj2zu7wfeq1wm9p8esj005g0awmsnijoqj6kkphuyo \
z8cz9otzyexrwy3e375crqx22lro3se8srqt8xxky12lzzqefr1kt772r6qi332oegmcxnd3nvwab5juc8xe63i3cmzzzdo0te4sizzo7iq2d1jgel \
47tk05rvkc88puu6q4ft2wy66v1thxh6rqrzms6dztmdnp3nvkeh62yrlnet856pi9cnod5efqcbk0hi3c28bmhwu0uqfagv1if540b8qzy1h5mthwny9s @f,1 \
qrn2l3qabtal2sakgw0sow8axpt2v6qb2dhs15afdune2w184w2dppr3lhpi94oh4qnputsf4d9t8bplbwkkiunjjn6jnj5qjiz9z2flk4oskh894vtrjmf57bx1c \
6jck7vq7jqpdr2zaad66ujmop3o9wiwkxy40l568ijowr8w2lu1ctftn02cs4rxlmf2rm52iu683l8wtuubp0tenmrbil5sai82kccx2y4on4226ob8byf9k108qhzcz \
f0ko36nrgr0l3xgulb5111q0ugn1170hjngou45kevz9do38fruaao3gzo5b4weulw9hyb1auydrrmd4vkcxsyhzb71ain23tcg3cpbcvd7xlmaj79f5vdr8ky2n17yjdk3k @ft,6 -3p00j @fh,1 \
-1wsm5 ilsnk 76a9l @6,1 @ft,6 -1m1p yakg -tr9h tro8w 5l5gnh @c,1 @12x,a 1yj76v @ft,5 -9ve9nptyzah fcbocvl9ve1 bqsmceh9gqo 0 1lludeohixfpnln4z \
1rflwx0h1ep5s9fgg 4stj481gksb4ysxex 8t61kl2d71hsxb5a8 ai52r40zvlobclgl 7xg8m4k4oc5816fk 2y87xbuy859ads0f9 6efdhmpy3pqumekjw m8aq1r @16,3 @12x,6 5n b4 \
@sq,4 2v 5k 3l 1 @ty,2 1 l89f4v 0 1 @en,2 3 @9,3 5igc7 @fe,1 2 4tb9il @c,4 6 e2k3 @12u,2 @fz,3 432h1 @ft,2 32spl @s7,2 sx0r 0 1 nli4b @r,2 fap5r @fq,2 \
uleax @fz,2 by1d @33,1 4 1apmsr @9,2 2lf21d @fz,f gjdgxu @9,5 89oqgx 1 1 5ighna 1 5 @c,2 5 @9,2 9 @9,2 4h @9,2 5ighjr @6,2 2d @6,2 d @f,2 d @6,2 4 @u,3 \
2r88tn 1 2 @10,5 @19,7 @8q,9 @1r,6 @3,11 7 1 gjdgxw @g8,8 89oqgy 1 3 @c,1 1 1 44ud8h 1 7 @6,2 f 0 1 j @f,2 2x 0 1 89oq9r 0 1 1p 0 1 9 @l,2 9 @f,2 b @o,2 \
2 @9,2 3 @9,2 @10,3 @16,3 3 @1f,5 @23,a @1o,3 @39,14 @3,6 3 @4o,7 @5c,2 7 @9,2 p 0 1 6jp8m 6x85f 1 r1tj dugau 1 j @5l,2 7 0 @fw,4 @6x,3 @66,7 @63,9 \
@60,14 3kdxkx @9w,1 -2g0wt5 @9d,1 nstcb @9i,1 1emwj9 @4,1 tiwll 0 iows1 0 -74325 0 q 9 nstcb 129aleo i -arfrx7yn iw58ckqo r 20h93494ukmv 4e6hd613rfuo 10 \
-yhtutzhn ajmra02nfgg 19 abea58ws7iwatgbpcnhttv9kmwvbqn 3kkhjirjenn0wx2bo6f4d5c4yb1l2cqo j keh6mjf0jtsx1 2m48kq4r65m68 s 5ivuup9wkzq2j76dv \
lvzupkib6c7ujpfk 11 -b0hjsodglbvok9x 4dlkjii28gudb534 1a -d8d50fzmksajunht87kvd2q4ff824gh1ck91 hshg877qyr9x8kpwxsnc15ux4oi8g3a8d6i8 t \
3rcbddb4kyix4k8s8lgybsv 18liy8vyyplxi1s5vl05t1cg 12 -385dqx826o09aiaxvyic95f 8x3sg6e6xx6p7k16befk7gw 1b 1hvnwwa8o52b3eb0wz1jsfdeh1fk70n1w1dealvmhug \
3mhwsl49t1anfdvi7j1ru2ppshghlclsx9vifo4dpz1 1k -zreppj3bta6evt8dmo 2eak7k54i27qgb1odvh 13 -1uvki30r2oubtphw3inneiblq0q2lxb8voh5 \
6u9dt9rbzrolm7scjqw3l6h1eh0jpnzxs089 1c 5f7xfuj3hlaaqgcwbfj8bbb1olorqtt24flzmb4uiymkbz94gu58fugw 8w9a86mkc60xvy6x3x9d8ospr98s29zfqmnoe6509wt1dgunhmkxg0z9 \
1l 4dhunjj8mfqzuh31nweuot26t4k06h2pybk 2a34lr93zx877elg6kyp725ogto6kjzz9c2r 23 -5ar6v28p1zrw71hc9y77ih5fzny2o7uk9i4g @9,1 1d \
m34wie5pbvxanr14r1zt2eiydf0apgoe0gzzs6mnwyc9jzsnz4vqnu29xbkvfi0wnpm csloylb71zpxxhreywgzrnzk7ap983yna6pvod2yb6n1hwrsg6qdx27g8aof0jzhmij5 1m \
-2s095zusef1h42mtwp5al17yahi9kdyx0ttau6preyop386 e60l52pbbvctwn23r6x0je2vmjupde66lobu79z5h6foh4t 24 -2q7fpze7lx2bdppbjev93plslhwntnynnjp6zkpt5gywzcz 0 1n \
89lxygqkidlm2qybe7xjjof2toot8pfrwjs4k2kfb4zyqo9i281lp1jvvtb8m9sslslcx8gep97gu1a47zyeqrgelnfjblelgptz40 \
oal16dby9bmh5y4yv1rtbma781x74kmkp7ny8uiehpov188t04mfskjq7nh5txxmv6i4olprmfbobg4091mqsgch0wuht5mhxyn5v1 1w \
-gs2lg6h74kohsxcbfrr1rg7cyul9ehdp17n82hsnnyoa9lm2no4ovvep0a05drsaw1ekybcia2j2nup5p8mh601x1pdh2ckjqb4vls 0 25 \
-3vv66vcoy7lb1k3c05wi3aldkqc20vm90mzvilxhm21kw0c48skhg3yp0zkuslbsjl66s5z5r9nj5068s9d4n19ysj4ev6rhx81s 0 1x \
-1382gr7qw7cz8jq79dectreoma56ca6pyditizbs2kmlbmn14n2i18l27ldp8kwjv80t2uonr26jkm05on8iv1wzvhaduk6e16vhct9vryqos30 \
179jdwn5iv3s88co41twfkj7e7cojo4j0hf78kl75n51wodv8vsnr612jys0bfvq76ppso2b0g8q9l9tvwx92dazy0mluhd1a4pgb4jcoalejmv 26 \
195zq6wsp3fxoh62t7uhztmthlimv14n54wexls9jsfnkfd05j9fh4ddynm3svez36o0xehod2eavmm89a1g668ezfsa0tkdv7ylo4udphj53i0 0 27 \
-ezkx6nq0dss1e1m7kj1r7tephl4lq25af14ej3xhftkhhebgn653hvyyy1xxv775zwo3yr7x6wn1k9mlwczanaijra6i3dtztlk31inbq5i4qlczyvum8 \
oo6oha1oxmvwao1hg2tkn837g52gispv4i64563sg9d1quwh5cts5d6m1usk3m08dvimei2u8wk57nrxb6xnj3xski4o5p9bz7vrbjhgte6rlxm7u8khv 171gf3 ilsnk 5al6kdbff5z \
hkpxgo4f1reo @18,1 j7sk8tgm97wtdw5k2rk @y,1 2bnuzv96rygb6r7hvaqiddusbe6qqzhlv1qm8 @u,1 4elr8ibz22p10ufk4nqq0q6rodujyf30winbd1xs8uif8lc0 @q,1 \
brd3ge2wmg549w3jb1lw0n2x9jo6ujfxzk7h4j3j8jysu1347s2z4paokpqr1assrj85j2pst42vvfmi5spybes1q013n7xcuct7aww @j,1 \
54koinr6pszdp1gbp62rr941fr6qbqqg3d6he0j0rm341y9m6wt8e8jozjzabao8z31mv2kxox6pyc2l5zkkqoe3zdwke9864i323njchh6twttg5c @f,1 \
1tqotkrgaxy8rdgrvo2ra294nzmrjdy32hcv6zzqth89ltd3ar4nv7i9rcuw6sv4mrmxha1b9sey0rj39urq5uloct8wfwomdiwqn558f3m4htfm01xv910w74 \
krbao5kg5scnx7pbvdsay882tffji5msuv3bj2bmk4vs7nob4kljdh2xuc0h6yl0jg7gykoxk8nl7mcg66xv2mnrn5e2t0plj5krd4uct0w439ro4tcsen6y8riv \
1av05nsumflkw21hby4xbdprjn55u5g309kk46ie7q4cpcpc33pdkai3c8atf7zfykvnzg8cbmcoonbxach1x903i0yj8rh9dnijvp1sy2h4h7s2z30irvgpemtpfqxhc @189,4 -33yddn @dc,1 \
-1gqkcb @33,1 6x57 evu4g add0b @4,1 @189,4 -ek73nj @6,1 -cegfv @3h,1 1ljfl ilsnk 5mrdkh @189,b @ft,e 7xztm3yht7xmi03h 6cczowg3qo46fccg @ft,4 @189,6 @4,2 \
@27x,4 @1vv,4 2e 2 f0o7ud @vm,5 3h0ix @1iq,2 dri1tn @vm,5 xt07 @1uy,2 @f,3 2uavx @fn,2 fiof 7fx28 1 cs3n @c,2 9dphr @fb,2 s1ad ilsnk 1 ox56z @r,1 b h4gmp \
@gb,2 2dl5bj @fk,d 6 1 gjdgxm 1 1 89oqgt @1ra,7 x 0 1 gjdgtn @f,2 v @c,3 @i,2 5 @9,2 @bq,4 @9,2 @13,4 @10,3 @88,g u @27u,f 4 @f,3 1u5hvr 1 n @6,2 5d 0 1 \
gjdgnq 0 1 n @i,2 j @i,5 2 @r,6 @27x,8 @ak,t e @1v7,c g 0 1 8mwkx1 0 1 7wgvyj 0 1 q 0 @zv,4 @17l,w xptvj ntc74 -2bp1px @61,1 -19f9xv 0 1hiyxp 0 3p1fz \
@6a,1 2veut @6u,1 -5xqkx @a,1 m 9 @c,1 1fl443c i -1gzdfo3v 2romk2yo r 64m05vskxz71 bukmxyfrvsao 10 pm64au7tz 16nnw71ksdmo j 1fzcz9f142dfnd 4q6t0ijgkimrk \
s 97hndcb6ps82dgke7 vnx3jgame07vclj4 11 -fa8oi5lf87ft1n57 35zpjy128lmdxnr4 t 64ahovu4fa12cp9r6xf11y15 a8pj2bafxu6o3usjlkdhmz1s 12 156f5y5adnj094yvvpcb3xh \
3oqgxyayjdqvpv8u3fz3gws 1k -2smyi56xnbjh1v4zhw5c drfjnr1lzvqivnblza6z 13 3xdldg7cy8frzjbz48rbc248x93hhy2dhlj70 day1zw7d7c5j3174nqmu4dqybk7k85twew4k1 1l \
3booi9r3y8xq2kyzj9y4o9enmj0ux94poofeo 0 23 -4z8tj53s9e5em6bfgdryydm9be26gpxc540e8 0 1d -5nj621w9324wecw6bcqe1zoz3x862bg2xhe9s5k3wormzuk \
2prhi0dnu6suco0gqj5m0oeirejrthuhaay2rtn88oqr49n 1m 2anueggzyob20dqfb6i0krvs1e18igsj3kywqvfmveqlryw 0 24 4j3jpn4xf54mban6lqb32nf2j3eqq6hd9b02bt8myb9oeeo 0 \
1n 8p7eqaaqqmqjb96h718onbplrj8efhk9wk0frcyx4u0nfmcjfds n19xlm1ra8niryixfxm3dukwkhhx4eybzjd11uyi2aivjmhe49p 1w \
-gzecqpaivxf8o916k5bxz3oh5tbh1sccctrmcggu3hz9rbdkhe6 0 25 -1ypfzudd1xsakhzt07w4zp94ollu40sogchnqyeit47nmfnjrp \
1x3tssu59upykbvksbsua5jqppghrd8uzym335kvi6vkmmvg6ct3 1x -5grvmghjetomhek5bc356c2hjgl08rwf97bsh87o2fwsjp9rme92opx1cz3s \
6axgx3752ziq2mbshdmf768s5ukf5uwrz3kaythwj039xu2emtl8pn1m4fqj 26 6h3oqc5aghmpbd40ju9iruk2wm3uerm1zc857hxcc19wzzoyxttwct23xbcw 0 27 \
-9z1tx1eczkps26lv06qzzap62t2bh1nkaj24hbs4czb3txajr5141z8vw4uggu7v24i he54qkulwqjt9pkducxpxzb2j6jvgadw50ljb5sucy4cmsdbw6qmc5ibkvcvv98k40b 1afei3 tro8w \
3tupntf1jhz 1beajrtr3j56o @15,1 1c9f0mzyavcerfbljfocg @14,1 2o2davqf0lw3ov8k0l2mufgl52jut8svq15b0g 85agi14zikej201e7lgu217ka7nbghjfuwu8bgxoq289csx \
oodpaoodw31qqvrz1kp8es2dp35jwe525h333ygmq0rxz3ls @k,1 18wtv5xsd7zq2auo8omq5suenx1zq3zf7be5aw201fp3l8no6ldkw @j,1 \
4v0g6s1ll2tug2jjxsxlrb7cada7txuc0mgzdtojlg73p0u590kiffprs3go6ps @f,1 1bw3swit23gfhc2qc06wus9u424f74pq928tejf644esyowmlrmwk3dtp4st5ue8dvwi7400 \
4w4t6bjhv6d72s9xfox7taxvqgkfrdhsksv25arjtad825h1qvfnfxbgbcmqruskautwxrtko6b \
b0feuljrpxtl0d4ysc8znogpuqczc944jh69wxv6ot674mmceqpwey66oakzlt7ce7fmzd0ylo7ay2o @rp,4 -gi9a6h @2j,1 -1 0 -xv115 0 3sv8f3 0 @rp,4 -fjruw5 @c,1 rzrf3 0 \
tmi9 @aa,1 7kporv @rp,3 @bq,2 i0irx @17i,3 @c4,2 344qv1 @c,1 -7ro7oz @8,1 -dr1ss7 @4,1 @27l,8 k3tsp3w11e7dapf5 @27l,3 npr5v1 @rp,3 @rn,4 @6,2 @27l,4 \
@17o,4 1b 2 3p1tgz @r4,5 2ea1t @bw,2 ha3y8l @bw,5 hrahz @1k5,5 18rsr @rg,2 hywyp @9,2 xx9v @17l,2 a33rl @6,2 czsqn 0 1 czshl 0 b 18yivl 0 1 2hx4ix @bw,d \
8 @7z,3 4 0 1 7ty93o 0 1 8pf7tn @82,5 @7e,8 17 @x,6 3 0 @1fw,4 gjdgvk 0 @150,4 6 @f,5 @7z,b s @25r,4 @263,2 7 0 1 gjdgwz @26l,5 @l,4 @i,3 0 1uf6c3 @uc,1 \
-17axf3 @34,1 -686t @8h,1 1fhkjr @2w,1 9dsyh @6,1 5ks81 0 -8a9p ntc74 m 9 -686t g0bxk9 i -8bvkka3v ft7s9c00 r 2kbrq7slcjwh 4wib8sks7400 10 9tlb6s7e31 \
7crgv6v6ao00 j 5m336er3m1bq1 q6vw1m44tg1s s hxtvrgkh228c1lrl 2fppeg1iihz70s1s 11 -15unoxa6l3a9z4jip c6kj087kkhvz3w8w t 2eikrjc97j44wpu5hxkp1ec5 \
3rklwbolu1hxa5299x8678hg 12 nabfwvqryywxshk1i1j1pmx 1vsay5uax0qyn2j4mym33m8q 1k -ptoqap39ye6ssb3629s 41qfi05yt9k4jwyvtdxp 13 \
njn9kis9kjqwl8aj1duy370n09pub6pu03ck 22p63a4td15mnhe2frdzikhluw71wcdra8ndt 1l jle6fl7sp695bwjcxpdnz7bafm8rilmo1ekg 0 23 \
-3vgrzpydf1tk0lsdno6ud10jneeir9fvx4hs ao60gvjmfldis75hohfcxs89k109rhe6lt1z 1d -5kzr8qzsjgjeyvnp7gl0100j81lqy85ere0m3v9e9uebfnz20 \
2rfjdc12be8oyfta37wbjarza5t3g5s9mfitnqzchpdpu8ro7 1m 2ap5ak2ep7dzhgbk8hiikbnpzaqdnq7kb5ugn6gom28rr8qvg 0 24 \
4hp5w5s5k0mxns4b6tpuopjupjg67zxaezuftdydlqppaps4w 0 1n skhxqk7qzjqn3n9lvttfn06ok7wb04e0s5vb2wri2hg7y6w4804a0 \
24iphaa71rxhpmnqyhh092m0fy180tbjr3p55d6tf7vxg02ryk6b2j 1w -1jps5lg02htthec7w8z3pmtkgvce4ywhab472q8jjzms04en0yxqq6 0 25 \
-10auvzfzlf0rl7vvght0vai3q350lkurugy1vl3j1cae9zoycwof 0 1x -90p5527rzri9foprxwj6y7qn8bogketuivtu5xorin65s0m064ailtj12oad08 \
afofjwx78cw4hsomv0n3mly9ewzl6liniu59td61yx18xtesooyqurb6zo1iit 26 apb3cbc35v4osy5vkbvo37t000z55hqp88g45opi4fbcinw8y2aojdjstgux14 0 27 \
-gn4vqka5m234yxxdbrrlu7jnbs2wd3vjgzqldnws1ilec25q8yynb604lhqqwmw6n515m snyzy28xubx75glhu9m4atn1fg96szkcrsjcvk0tmjokrrp20h69sj6bb6hfcihvcipbr @1s,1 @21,1 \
1h1cdl9okk1 @1m,1 @15,1 bvt3e1zfglicfw5vsv7k @14,1 e4ne73gvtxiycj39j4h922o11ofnjrzjjme4g @x,1 7fa09dfhwmprzih303d7ip1banju2elykfzwoauq8vfaboym0w @q,1 \
19of0jktpb1uu6zxlc5bhn8zmp0dlui69bnchya1c21tp9bnblagt8g @j,1 g5cz7s54qywkl4l6phnv3ue22fgp861f8sf8rqwtfchu7se5ufdll8cv8fg1bgd8g @f,1 \
27a8akukil5ragm1uupvtkbfloprbj7nkfoei5gn180bbxo116fdl634ef75o9rbivh08sv5kw 9mc5ywoa2bnmi1fwyflm960xu8pyj5unkaqrflanqwyle2mbl94fudq1pes1qy2ek3skmhnqyqvn \
ls1l4nl9w9on4av4corgnqwocjypl17us1lfgq9pehvqtcx8z21wntfe41nxqlydlpmhdmixhp3rvr40 @8n,6 -rzrf3 0 -a17hn @2v,1 32l0n evu4g @8n,6 1 0 5lkb @12,1 1sog9l @e,1 \
@8n,4 c3zf7 @8n,5 2sbo5l @8n,5 @1ss,8 u0d06p1fh1v7f0b @4,1 @1ss,2 nbrsvv @8n,5 @kl,4 1 2 @8,4 5n b4 31 2 z334n @1uc,2 @109,6 a9js7 @1sv,2 9s0k2j 0 @8q,4 \
73gyv @95,5 dail9 @i,2 vbl51 0 1 6izd evu4g 1 a6f15 @8q,2 6zu7z @ky,2 1ytt 15v1h b 18sb4v @9,2 18s0gp 0 @1sv,e @j1,5 @1qs,6 8 0 1 n 0 1 2g @ia,2 5ighjh 0 \
1 1e @o,2 g @x,3 @iv,2 @2rd,3 @r,3 @2qs,12 @3,9 j @uu,d @vl,6 @120,2 @12r,3 4 @6,2 o 0 1 89oq9p @9,2 21 @i,2 d 0 1 h @13c,5 @x6,3 @c5,4 @12u,i @wr,14 6 \
@ck,6 5 @6,2 h 0 1 8r 0 1 gjdgmh 0 1 e @f,3 0 @m1,7 @2jh,a @2je,s 776itl @82,1 -173as9 @7y,1 hyv7 @8i,1 1dcy5b 0 9nwsr @6,1 oe13 @9c,1 -1sk0r @c,1 m 9 \
hyv7 1qklf44 i -2c072ouh 4tt7hzf4 r 872iffmic0vv edewg78he5fk 10 -ebb3wsy2n es73jqzgv0g j 6nh79hwq9qtqj wkhyar9el470 s 9v106q3xh8frq3h5 1ajdpv5nih05zhmo \
11 -k5m02w2q1c9aqvj 5ysj0avmoc0rmkg t 1edzl5l24qktnkhjc91vjqzl 1x8b16jqz0p28hiroxve31ts 12 anazz6pdycs5amb3ow9km89 rox7o7we0a0w70b2ry5mtj4 1k \
-3xoo8mu5tx26km9fz0 kxi1kc883i1ybftvbn 13 42zrbwoymugk117a16fciq2t7ssua0b6ackd divdwet60lpz0vm2mjpqcs0b07ynj0w5zufm 1l \
1jy0ga876azzf1pwigvvkp2stfh22jx0579c 6rfoy7el0auzift1b9uv6e05i3zbrig2zx7t 23 -2e9pbv1ejtg3ek37ydxxwi3z24kxmhj0ftog 0 1d \
-phl9fkq7hvmklcp9mdse3h1iejivk8wwgopl5vxlg3vqjgg0 d07zgpm43bz51hvk0ram9u5j4zop5itqs0mh51hyay7yu3cz 1m 9w7tw3akbw11olsupekv7ep1qwa4s6uw66nxbui2eqm0qx6o 0 \
24 kcol6qkz9tj6r39sinhkyjlmjwc7jjgxybb77q8ybee2lzb4 0 1n 3nivx2o6460pxj60rzyeums925act4oh9ny2nxlcds2mw5c1036o0 \
a9homqivzef9keuhtixwz7utsi4tfe12286j16ppd8zfb0mluukzt 1w -7crddduxrpintdws0sti9gric64djejnruvsj27vbynunwvjx0tjq 0 25 \
-4frdgmdcuil50j11zb51e2jo2x7672lgezex8nizmtb2mkz8nn4 0 1x -1cvku1cw8jbp9hszgkv3k2rhw6epa12mr02gcmev6d8x0k6b879lbdo0mp2evi \
1jhlacqg5epy7i0ygdddbdffxlzlmv5zi9qxhukvylhazrob69mgm9xiqhnczb 26 1m85bzchj2pl9qlfku78qbk0urzt5gze8n9yb7mqte8bkjrhtw6huuxkoaac00 0 27 \
-2jfcbe1nnxf3b8k9v7kwdgqvgchp30v1vxu8yb38c1sxs66vfz8u4o52h8kw6kjx2x0lc 49zt2byamqa3opvhe7943eup5fpga59cah0kxbbcz2fbpabajymonis9zc53ex3ufbqdt fn5cs1 @21,1 \
bq3kzjw6ovr 1lhnlssxxklq8 @15,1 22t6x86ehdo2aegwe80 @11,1 14l29m0v83z5a6fvmmvxg538oqrwt1ma67aps @x,1 vpo9l2tch0hq8k9iswsquxpm0cj0tiu9c7akxmjjtyjo5t7gg \
@q,1 5z3j6bvmvwv5jkqrmjc4lcysd25n5yxq4bi8u6vap2nfbkdt4bw268 @j,1 2ph0y82ztrhqoima0jlcw2i4nq5848x0vy6097q0wb1ucukil4uwk36s1hj82ns00 @f,1 \
bpkrg2opppz8l4u6nor5isv0rfd6zys6jx0y1knteaoddfp007p7wjf56bo37zy3okx0ad9mo 1mwmgb1cub27fpxd3cieauq1mv8xu0kzb5tx03jr7iqxtku1byumyn2idmulgknj1syy404oaz5 \
3nmeyj6ny9odf61q2hxbore6jtaecgxlz3oo5yfzc9i0gthu6bjlb5ue1qlo8p02c075czcl07qg0kw @dh,4 @26l,4 -5wxq7 @4,1 oqg3h @bl,1 @yo,4 @26l,4 6twrd @a,1 @dt,2 @dn,2 \
@dv,2 @dt,2 @dr,2 @8,2 @dt,e 38x0l4nf4589vm33 @26l,3 @dt,2 @dr,6 @4,2 @26l,4 @36f,4 1f 2 6kl24v @m1,5 6gb69 @1ty,2 1c5ozv @2tv,4 6 hyb7 @e8,4 4 ai8jv \
@dq,2 xhmm5 0 1 6nbw7 0 1 jpc3 @y9,2 5xgbb @dq,2 buwpx @10,1 b tw8x @dk,2 8as7t @n1,1 @mg,g @9,3 5 0 1 98jmi4 0 1 7atuf3 0 @lp,4 @cw,b 16 @2us,9 @2ud,3 \
3p @2g8,2 1dm4b1 0 1 b @i,3 @2i8,3 @2hq,d r @2g5,6 a 0 1 gjdgww @6,5 @nj,b 9htrrn @38,1 -k9gmr @3d,1 -8rafh @43,1 ey7b 4ng5w 27y5l @4,1 bbyxr @3x,1 \
-5xzx1 0 m 9 -1lbpq yulgv i -et88q8fb qajgfaf4 r 8k2w8xqrxvd hlzlp3k2xa8 10 85lukboat 180z08qw7b7k j 437a5k8d6jlb 7dzsaf3hu0w s q3k5ulmtsg5snz7 \
1dhm84rxv5x701s 11 -6lmnjgnjesqf07 ru5r2opss2x6s t dtokxecwpptyjfrxt88mc5 p0zgcgqpiq63h9kc1zyini 12 3inmeccfx8zgta9avbtvlv cihq68dcrd31qms60zz9br 1k \
-56or4rry6xsptv93x8g mf3iv6hyfma2lgtb5w9 13 1fjvtcm4nicfi59pgeui6di1b3bcbb7yjwk 52q9ev3iwk2i3vw9vapmq80fmiw4ysmxsoh 1l \
3nafld6pav1nsgg4gqz3kq7yhrz5xwzen7k f86s8lakpo7ibnotlw4w6o1avkoewdwte1f 23 -1y65kb4f9gnj7febbr1k3ldmtb7t6upnsao @6,1 1d \
-45j53ujqs8unjrw4ce4ugp0qkj4ifjikhs72utk3uizj0z 1ynuclwwpiacj74hyg1g0akl6bf69ipodxklvay36blwj1 1m 1nq6wng14on9tqtwr8jzu8bm4r8ewjh5cgubtz3f06qou3 0 24 \
3b3j15x5qgv8wixiphj9p3bjl7z2l8wr1rp43z2xqs66qk 0 1n hfj7ammpx38ae0k6d5xfqb8me5oytvue8x7dlvionborfa9xhl \
1a8tmaje22f54vgmbkg0mwka7k4blzdw7enk9406tjvofhljcwd 1w -ydm1e5m734cgpw8ifrw5evogp21xoavrh17qk0r7e5bsst3xeo 0 25 \
-4jgj2de4jviqcifkzsr1tcmez5nz90xclk4swsansqg2ne7lz 0 1x -8u4jk5604lomant6aeneaxfd0xpyu0rdd2als9x1g6p04ecsjnua5fuaa3jr \
a5nb11o1q6s2a706a706y3xlyqyrukzdy4a6cnd3lmcdcndurpjwvosju4xk 26 ahbs0m40mdj5ptkiyxdmbfxex8y3puzeaa9mams4iei72kpm2wmjx8b8i1c3 0 27 \
-41k5z52nc82zud502poy6yzuawgcvvwh8jxfdwyhjh8bw33fk6sl8l9fiagtjg18iv9 72q93k4b7uy96x5wd7l4bkgw9z3dji10l40r82xlz3pdc0ij9q2fq1bc1cmzpl7fd9h anck5h @29,1 \
5zgdwx3wt 806d4v2kyrk @15,1 2k6wihob1qzjrrrm914w @y,1 134hmroxkc0jqgp2kt4dgwe8itbhj63kd62o @x,1 6jdgu9coal2aop3d8i4qloj70ie3wgr8qu5way9kxos1nnk @q,1",
  "wgmih91sdx7ju0yzx96xrrr0u4k5cqax91u8k1ycd6bfyiyo6ps 19pevmpi7ruia9vis9viv9hp8udchbmf8rj9skx4y7ajo2x8cgozlylkh9m7 \
az9lzdemetlcpgw3vqa7bldg2pu3sbpleejln0yx4aar9iktu7tvt4nafkqfk0 a6t5whgae74or8vj8xyqds1ah8rwgk781lmosx0vn6rw5s3nffxqym1x69k5cd9965 \
rs33uis5cl1tysxgh18v31ijrqkdcqi5rvng7phi7671pradcqi61jcj39vjdmdctlnx1c 1btkq089jtyqe1j5c0bbac4k6q8felikd45j9cy3d1xm2p3gwq1etu3earty62bic80cgpov3x5 \
2zimk8ftovbpenqrroj3w1jzh27vr8bmlge3wyw0zoyt2jdtgx6szcgst1cyohwjvx6o0ae5u6trk74 @ms,4 -ghlj7h @2l,1 d762p @o,1 -f3fj1 0 7iu59 tro8w @9b,4 -7qycyl @a,1 \
1jxaad @e,1 du443 0 ss4yx @6f,1 @ms,4 5biqb @3b,1 @ms,4 1qu8i3 @i,1 -fiq2n7 @i,1 -dpef9v 0 @22x,8 4bx4sx0tkuq2rip3p 31qej14tfv6splvr4 @22x,2 c2gj71 \
@22x,3 @vf,6 @22x,4 @a,2 2v 5k 14 2 4x12iv @22i,5 crgv bwo3k 2 hjizjt @vf,5 8nyah @f,5 cu10n @c,2 11g78v 0 1 8453r 0 1 5f16l @f,2 12ro5 ntc74 1 622n \
3pyj4 7 1vic9 @vc,2 90k9p @w0,2 191vvv @330,d 8 @g7,3 2 @gg,2 gjdgxf @6,5 @gj,5 19 @r,6 @f,3 gjdgvj @f,2 1t @9,5 @ha,8 w @hm,3 2uf4ww 0 1 auj73t @hv,6 \
@6,1 fcyvkr @22,1 -agz33 @4l,1 1fdhcb @2c,1 2ny9l tro8w j9gcp @4,1 14yt3 @2f,1 -2ud6r @1vi,3 @c,1 1ug6row i -b2zztsdb kibv7ojk r 3481nnfbb16b \
63shebz71wxs 10 1g8eozlxcd ycbpv4dh69s 19 hbnodl2iu1a3ylx1uk2nn1dxny7ox80r duzx8sh6wug9v11tiahozoi01a0kij7ny8 j 1a6o8oyz1x36vp 6l4isnzzxwsts s \
1uu08h8zwypxgvttqz 9sy28k2cnk2jq658g 11 -jtr2nw1hsd6ww1tf b12bimkn8i2v6xww 1a -2z8uk2g1nth3mgrg5opsdzevqo1zw8tdyouuh9 \
cbsr3d1t2ktwrgpkg084mbogjbxdaigrgxesxs t 1afr4x9o5lp7svqt4e2s9a6f 35il9xlmkt4a072kbfytj0cg 12 8831sh92n7yno2jhmrivfm3 jv5iu6hg8p1r18jr7ald85s 1b \
75o7xkgti2gfcgbzzaizx8f6em8x8mckb0k76kr77yjcr 2i79i8yhqzaz4uvim7dxnbb9d3lj2u7dbgjyj7rkyttogg 1k -122fcjgjq0h3p45l50u8 3pgqddafy3omep1b1o1d 13 \
wn4eeijnvswfdh5s8wykbsly35secj9wvwtk 1tcab57lbkgdeb3x2ej9zkypqywwj293egsvr 1c 319j7hl7zy02ktt2jszpp7hf35n2vf48dxj5j8bqogc1jv8b2xwpwof40 \
1bgy35d5yez7xw90yq6mkbhur79rryrd7bh673u0xbryn0hculjidofvzj 1l 4kdz6bd7ttj6gsczbtq5cphneavobl5d8v0g ls3fpqj3utggrpb0sufbuzkkzmyucr14tlml 23 \
-t5q15og33ym8c283a0b5c7kmxkd6sb3ao0sg @9,1 1d -8s8sy5u75wi4w8fax8e65gs47wsifh6hzw9rj2b5n7zdp7z5weysowe72atmo5jbc6rj5ar \
7h2nh9rhlg6xwns6xzlhqah7ppqiaztd3m278ptlj29g8zqbfgbwzsh92oebe73rqmj9168 1m v2tfc2o5le4qtm3ecf6xpsapnvijn05tp78xhby7eykta67x \
222n8yki9znvliwuqbvxndl8g7yps2bijgp800l373b4a51y4 24 g4cguauqkypwsfgn49e5mxkxiw60ipj5i7aq29kexra5f79s iint8n4khwywdq7okyzeueb41zog0kvmv6b0059srts2j9hj 1n \
39620nfwd4m0warwzd32y42zkp9wvv67cyz3q4o4j5xag4a5kob5vbtkkjynz9v508cvckrpdv7tmohbcwbjkghlbolm9l4f2aasuxokydc \
8ozu5vzig8jab4k1h1wi9jpvanmq1z8vpgznj1fuvon3khnrply2ssrrl48ktj6s9v29phuqpvd5k1hi7ek81fr8qo3q9ggs9gy6xk5inkn 1w \
-6aapn700wi8e516s2mb0xascz88f5vkzx3rqn8ubqx98agwhsocr0pppf92esdg08e73n9vqwr9ynvltwqqfnaw8wd7pbbphx0kitrg0glc 0 25 \
-1jpastp3gy8264wieuznk9v5xatyyih37qriimhhv9eaalwqhmuyiyelzpgwg5vbxkrebcbz5vz1gvpyh4aii3xvtjaegtv71nw3p4d1c 0 1x \
-d90b2cpvpaeb3hjqjvu8ypqeul598dy480ueac7on1zmizg5psiowcht7mdq26jqltuwvcw5tnbbjzmvdreh4oeqd5nkxb826cm0faehekxhvdobhww \
fb660yuf20xdlzlykppmdg5f5hvjz0n3ulohza6zs482lltof3jgewwd8hrbzhj662zjq8knj5m365ufolqyrsuxornq5abd3efxva44qw2qpq2vio9 26 \
ccafb9mxwspqugtfrfymcn6f95s9lcntr4akcslpr58owp8hp65whs7i1kxxeegn879xs2dxp5nmhw4o2y5wnaw2p6dfmqgl259fopesfsrbm67800 \
c8xqf69xn7xwhlad9ddap5pxpzwfz7poohcedtr70w6gha9cc2tyqbx3dzt2dzmjc2e1dsgitq39qj2qy2zz0n35cm4kx11w2pycp0w3spnskkv3m5 27 \
-g7zgtw8v7f8ogtskjz9mz1oxsqvbc5exxq31shl3og4e1b7a0p3apu61624g99jfyw7mjnsl9ftcyn0g44wp94fxv5iotkhp0ur529xnfseqae0r640qqi0qo \
s1huxmaetolgwke29nckvoyyywhcoi6iodg0fv6pfdcto7k9txgv5q9icv4cyo2pg5wcxlkgcrtnvtjwjz5hww74d54zcvyn9mmjwz3pcdmankt93yanskzmv 45if8b @2j,1 lcabxu8muo7 \
1p1wtzbryj5ds @18,1 gt6stoodlku1q5p4gdfk @y,1 esdfm1r3bwkyhznzoyf27keyefhbv15mis4jk @r,1 gd5vt4vcrz3t0ajtylpubizsoomfxuaosq02y2bh1fmfb4hs0 @q,1 \
4spc8dizno5ea30mzdgbruqu0iw1l158v3kodi18neg31k54sgctqprf3cv9dlj91hkps0kdqrmrvuzpe37wz17f2vb6bcg0vo5gv5sj8hz4 \
rk3wg54cp8va3kwbu32x2lvcvhrzy8csj30wd3y6t0ej2w30r6df58tgmhkedh5pi5dl4116cvpcwox6moqxsfy31dsb2bd964eakb08jlqjaaxz4t9 \
2xosedeu89tpdi38c9c7icpn8t23yoxrwl4jxpssnahp3behkiuthtxd7v6ayvu81newmy26b8k0advd7kq24tgeciy8opdffu8qt7s99p3obdgscb3wxds \
2c4hksuv8h1sepp66sy1qn2wwwpg21ijk14c1blk4a42h0mothselh6sj2ld2w084chp2sspd2bgzngnpnxghqold3fey2nvxsvvnqxb414uvyqfrbuvzdqywl \
6gn2yybu0ky3z7ox2xf9nmuncds1mj1gi9hq0tiryqkjeudehuvvd1lizk5qvpjwnugf8cx7vxh32m1nr9uqfq5t6q1g5j7wdysr447pfamx1usbmduh58a7335khs \
2lobgkgyftfg1zmxpjm2chbg5sv0kwhq5o1f7oteo7iuj62dtbi8ty37oq4s9tak3b8sq6bddo3bbacx5setmlpx4uv85pbt1jwrk5v4h8wy4b07rdrswghntboari7yz \
5x1oeppebl5e4094kqd8njbq690iviun6l59itl7w3u6g5oli6s5c76c5oxy96jmyzftac5nevc4ecfleevk26ubook29efji9k6kefdc92odnsquzubajrnfxuws7wxdfzsw @8e,6 -1jxaad 0 \
-n290t @2z,1 dnv7n @2bb,5 @8e,2 -d762p 0 -11rfr 0 3fbs8n @2yf,3 @8a,2 naqx tro8w @8e,4 1c1521 @8e,5 @1fp,8 4tfacm5ldz57a3tpx 3iv7tu0y2tebkiuww @1fp,2 \
n6ixu1 @v6,9 5n b4 @8,4 2v 5k 3o 0 @iv,2 2 hrp9vp 0 @82,3 @v9,4 3blcj @hj,2 lczuqn @6,2 2t 0 6 9egz5 @8k,5 e2b2p @c,2 3ee2x @82,2 92qh @hg,2 6acv 4ng5w 1 \
7iw95 @i,2 6rt5 @8k,2 cr4b @2bh,2 19xn0v @ip,2 15caj 7fx28 2 @1i,3 @2bk,f @85,4 @fm,5 @hm,4 @24w,2 1e @i,2 gjdg5v 0 1 @48,3 1h 0 @2m7,4 @25h,f @25k,c \
@sl,z @3,f 6 1 gjdgxy @1vo,8 89oqgz @3c,a b @l,1 @yr,4 23 0 1 2kb6wx @l,2 ber2uz @c,2 1a @6,2 g 0 1 h @9,2 b 0 1 4 @c,2 @36,9 3 @i,2 @k7,4 @1l,5 @3,7 \
@i,2 @3f,15 3 @1ky,7 @110,2 7 @9,2 q 0 1 avmzy8 0 1 5nqgvt 0 1 14 0 1 5 @i,2 8 @i,2 @2en,6 @11u,1b @3,9 wafvn5 @9h,1 -5btqh @rz,1 sfn6j @9r,1 ptetj 0 \
a4sap 0 27xmd @a0,1 -7eqjh @c,1 q 9 sfn6j yub5ov i -16jmrilnf 2e127ttvk r 8xlcosjxt97x g07zr8so4zr4 10 -nvzmcx9ph 100hzgasib8g 19 \
6f5mzledp5ovw40gvi8vhgoq0tje8wi5 5tbax0x6lnnjmgdtr94uvqlf2oun8xdhq8 j 2nas3cchrytvmh e9jc4ofpsr98g s 11sx0z0pzev612sykj 5b3avatp227znecxs 11 \
-bb3xbo25tm6f65s7 5yz7q7oeothzltnk 1a -7j7wkr3ayq33zg1jyts7ejca66koq64dbgkulb ypglm8g4bhqfh83wcbf6gjrz3om6odhylynaps t 4j0h8hmga6x0y20e2nif7p05 \
8sl27f04xpz54h53ipwrrgu8 12 b90glxc5fz32494sdzwjq8x oqe8gcy4vub35u7l5edf304 1b olj05aeis6onwesj8dw911rz8dey0o0x52ofwxseo6yt \
8zfrvstq63wit3sa3k1y1d806eu69h4qpew1prtvlzo88 1k -11f57vd1rs3swt7gcdmo 3oxo6f22qciz9m6u6lxt 13 36x7lp6eboiwr8m5ungfiov14cm0tb5zwwbeww \
739o5ncupt5fk7b8wxal4jyfllvl86hl5m7wu1 1c 1yp17yg8pjtztwdclz2fk3vr2pnq17sp5e78hhe7f5b5iq0cna3u9584xa8 \
1ad31ln6r8jhupukmapbm45rktjuuf5k9byq09dhd4jvytxxb3t6sckykfm1 1l 1ci7s1xhcxcghit72qi9mjlt0fgjj08kfw71mo @6,1 23 -2vxleyjtdp7yhk8cqizgeax7rwgpauv0udrw1s 0 \
1d -90b0slubux7v83up89c13isr7ksi6h574jhz7uimqa5j021ctik6huwflks4syjmkwzrmh5 77l12i4528wbore8rxvux62yjvsdd9twecleqqlsyczd51ggqqc7ul6n1pfg1qkj9t7bu34 1m \
11oxsjhvposg6t3fx4ywtvn0aablklyhu9gu8lj0pb7nuob06 2hbr0gmcjq2l28f2b3gfi9fr9n59vbpj13vuyhbuyjux9746p 24 2bxoniwc7sksvf7baex0t0fhr29f5682x8qqv8dt7jv6pygcw \
0 1n 360v2u2ff3rzmmptmnke8tsg4dpv9c598enx3pissdjr9dzzan1qjz0lgaiticdqoh1r76nvzpp6dhqn8ooia44e8tg8dbeynye6jy9etxc \
8s38i4h47akmfdrxu3g8r41clw0nqzytguqr7c7fiikrhvkzmkvmoh764p1qczxhzsxcblvygvcop1wd0j4nrgxqevyhteiylsu2w2q9gwz 1w \
-6986jeuxuuma7mp2xfzpfxuchsvl4g3aiy8uhezrxx2ro64munlx1ir3tklw794t1wo77rgb20vvvjl3gad9h2f2y2yiel5zbvfb5eaascg 0 25 \
-1k5z9sr7gou8nnltves820ctgwoqc60cnt97zz83kah3sbkp2vttdlig4x1b48gy9js30rliwcuz3ndh1c7fgevwqy52dg2f4ykwhds00 0 1x \
-1w7iplrm5hdaxk1j9l3yy32p34yuxioazafaa1lzglj6j4robottm6lxg4hkwc2n1c0v3jbur3uii736yb612hmoc0znrmu8st5qtlkjwpekfduc1ik \
25i6grx45acdgllmiwa4zseocyluh0fk5z5hjogt7sa8jopnlhuyjt82injfouq2e0gioo6gwa20npbccb8epyn3k3ejvrqvj5qtytad9pz0h4g0vi3 26 \
qmp0xjaxeypppbjuht94alib2bnr6mguj9j1wisltwv0ziogodcd1juxsmrz294kqn0y402rx7bccbit9w895kzbqkl5onnu49bpdwoub22ypk93m8 \
pu25lb1drg4hj77iardnxgw4bja5o56pzptuk5lqlfeuk8jv5ybilqou7uh8a8oso5i8825mrco7wfs43qswnjp6p4uml8yidwxzlrgf8no5phcai1 27 \
-3ivdv8i0h2wl204wxdqq4tov0dx8aw1ry7sok3nyy14npcyir1onx8ooma0s37h3snefvld7j2dtt0qk50be7bkf3ocr2r3dj7nd3qf3yl3l16xftlumgtkd1c \
5yltb6esiadlhgv7j1oayf827b661w744wuuw1pa9tdksn384kq3xhc0xx6xd0k3xk5g7gqmth8gkxun8eke4kswth5637hmgr3km2mm2pfhmglxtn5mvxukk1 6yv14z @2b,1 5rzddexq3wn @21,1 \
@18,1 i7bkj8q6mdn7ccazjfgg @11,1 19tp91sk6cv2ywvcyecan4ku2ymsfzbv4rldc74 @u,1 2a7b1wh0ea6gdid8po0uofmct0ovs09ljg60qdowyav1fvskn4 @q,1 \
4mm2jnw4wvcd1bcj2jid7ipmvtcpdt0oewx792vwyti1kw1iiy9vhynztkz08rxsehqzvacqgfqg0w3sjusuiv46bmcy82tqau9nln560gzk @j,1 \
8c6rgj9htkwpy5i1qper8y7bijhdstewi2w7zygmfer8em1nniif2sodm85v2ziha9u93if48m7cljexwypz14usdior0cm84fythg4c7g62yyv3vs5lfk @f,1 \
gcuh5utr1wwhbq1ozlm1af79barinxah34937hk0ifvps91ukv0er4v9mke4gwlkhlr14ktxmnr54o87gptjrn9bhj48ncfpuaitp32n2s5kslyztrunno8kct07pc \
3cp08fpnv9ncsehxn0uz6mygnhl4p1sqe2o3u1jqv5rbdz40dxxr9jc9xhj4odvhstb5x0nlxy8guxxklc3tgwrf6n017ewkhjd9bapfwh3spotcysxur685hgzrvfcjn \
7jquoni3yqdhamfaxbuhjhhr9uh4zuwzahre9t6e7ohm9g4jg7inbvd8cq9grfu5tj7j8ft2wc6sxcw2w3tor0qd0cvhyhndlj61t11aznsmjso5lxbzjsitudkkz9flfzuo0 @fq,4 @1vr,4 -bkbef \
0 32wzbn 0 @xf,4 @1vr,4 6dm37 @g,1 6vgl31 @6,1 @xf,4 @g2,2 @xf,4 @g2,e 9dmuqqmkdtsbkvdjj 71qfno1w5msn51pts @g2,4 @fs,4 97 @fy,3 2p @2rj,3 @43o,4 1r 2 \
hu73f7 @1vr,5 6365d @1b5,2 9wt52f @og,5 262w9 @xu,5 b2oz @fq,2 apz9 @fq,2 3g6y9 @c,2 4bjph @ft,2 ozdr @c,2 5juzd @6,1 b 2do2kf @u,2 2dp04t @1b5,d 6 @vu,7 \
@w6,2 z @9,2 gjdgvz 0 @wr,4 @wi,h 14 @7z,a @3ry,5 7 @6,2 4j @6,2 gjdgr5 0 1 d @9,2 @3ek,3 @o,4 @3fn,j o @9,7 @3fk,5 3xwawg 0 1 6y2bp 0 @1l,4 @3fh,4 \
@3fe,g lhurvb @45,1 -2c1ftn 0 -93ild @n4,1 6xaft 0 gqy1p @8,1 b08af 0 -4wvwn 0 m 9 -i716q bxrf7v i -11p8htd1l 1mya35hj4 r 9btavjzwhmu9 lxpw6jdfva4g 10 \
58lnl2h659 ayuy39opxn28 j 1t8i0yyley28n 1oef5fg761ds s ak15o1cjrvxfvehn b8k6l1g6d7wqqrk 11 -8fur5b1dezeu9989 mh4d62wcqfthhj4 t 77565tmwz2tky0i0hoj7vkd \
eup32irn14ioody0d3qa7yw 12 1uqp69ow92wmbwf7t1oitnv 7fcjj9dtik9cc6z06jv53zg 1k -8run1epplq7qiemvpc0 13wxpq3z6sdi8gprca1z 13 \
1v4kt49sqhqe7uw18aad12s985i1cawl0a7p 6f3w4cz9p5s1mj3gjp5tklnyokegesh8n74t 1l cg87zjpt0xzvobnsihkw19it4ogzjbnhmo0 1a7z82lgc8ct4i7w3xtyppxlc42w2yhuj1fd 23 \
-i9y3rqzx7qq0vyat60a2eg0bdc00mhondhc 0 1d -axry2lhp8reya93n8s20qlrwbei2ohs1ecobhh5phpyj0rgg 51en0secvy2km95bl0yltziyzpf1isbw22qsrvhk1wla7em9 1m \
ig23ut1zl046xzlsz7srjil1imqoziwvzygw6q5d66rum80 k5mk35lfjsaah0lac3ufby3vyto635bk8az73hy87md4tmh 24 2x156d0m2t1pwocg9hahxz4443jo7iehqmb4nootg0oa6d8w \
1ogvo9gsancuvf1rv0bj9zubnwh0i9fyoowxlahuomv3egvf 1n 19eanh5o2fqv2tfses6uzm0pzyzmj56wm0mp9oxyyczajh5c7i800 \
385sg6k1hrv9wj0jl9xyje38303q7rfsf4gl0r6pbxwwjm9p5t2wh 1w -2f39cticwmx5bianq6n6bgh6a0m600k7ndz5nofomje6itrxwkf10 0 25 \
-z9av0lovia6g6mujmy8i26fu6dbrqi0gzazcolg16ldis8ps55l 0 1x -abvukimh99cizzou0wrbpkseehufqf67cxpi3ek9rj1htj4yw0ippf9jsl8x4 \
c8co79jbuqljj5a0eddcucuk5yiqbmw0awqmunb097ab0fropianboch6737d 26 c9repssunr93o6j360yavbz6l5bg7d087uwqa29zwheqx80vgrafxdf68jk00 0 27 \
-991id8cfh8ql6nnjedmrl8m9lh4fedslq1r7jchx72clirqbtc0jggxq5v0hs6zkcna0 gq8yx9qe15sov417xtvqv02p5ubh4zv61x6wcgs4g1p0w8nbbz4sks7knvc7ew9itlh7 @1s,1 @6q,1 \
ogn20odpb 2qpqitf6herk @15,1 3t0wwysde3bxdkhj0xds @11,1 b5803anyta04bfzgsacszcx594a2c3dkqk1s @x,1 idj96qphx0fopsv183ucbbiwugb10ob51e55g5pwqsukqrif4 @q,1 \
2bc4u52eefon05h91vrmf246ng3khtt974rahb4z5p2uf6wo80ark0 32361tdtyondvsbi3lcc7l7n1hmokwq02q6npntr2atkr3xx6dkntx34ajrsu9 \
866fdqysh9lsiu3m6hpq41qqe6cuedq8gkbenw086n45kmooo4tggddpe353xpts @f,1 1agsl35c764bnqr2spqn9kqznrwxk2jvvymffzt1nqb6u3458os4w6hne4zjfkqu76wce5p1c \
b8yq4greif3dsduhnkykxvujk8nrdacipz2okhiu8lsgm45li9s5ktpyaubsixnfkwd226thva7 \
pf4dahazrr3uivpduoy5i6odel96h4lq3j9ytf96nb0j01grymkedbs6k3romlmpq5e8slvisltwlxc 97 b4 0 @41f,5 -1vq229 @2r,1 7on5 xhms @qd,4 @31c,4 -4t3m1 @7j,1 81jlxt \
@e,1 2cjd 3fgg @9v,2 13vph1 @1u0,3 @25s,2 3lcln3 @6,1 -7pqvqd @w,1 -farf7 ilsnk @yf,8 8whl55gwomng7pt6x @4,1 @yf,2 o8vtld @i,1 @9p,4 @9z,4 1 2 @a,4 2v 0 \
3e 0 @oj,3 o5yknh 0 @pp,3 3 @55,4 @a5,2 2ni21x @1l4,4 6 3k09j @41l,5 5o0r7 @9z,2 kuvf3 0 1 7vcgf @9t,2 9y2ef @9,2 rbwv @a5,2 dnyb 9awbs 7 hgd1 @yl,2 \
mq39x @ah,2 19g4kx @az,3 @9,1 3 @q1,d @x9,5 @225,6 19 @c,2 gjdgqz 0 1 1m @f,2 c @f,5 @1g1,g @3,3 @3zi,v @3,3 g @2iv,2 6 @f,a @2ky,5 @313,9 f @2k7,2 81 \
@i,2 gjdgar @i,2 1l 0 @3h8,4 f @o,5 @4ew,7 @2ky,1s @1r1,7 @4hq,9 1 g3a6r 1 gjdgij @9,2 ak 0 1 g @i,2 h @29w,e 1 0 @pa,1f 5x7l1h @9q,1 -hltvz 0 1ntwv \
@8r,1 4p85 1hl0g 8mnrr @8y,1 ah2z3 @6,1 -4mxux 0 q 9 1ntwv 1s9wkm2 i -1f2lhh8lz 27co7o48w r 2hvr4n2mazn7 5wlju13qy874 10 b7uohxrsa7 3ovgw9ouce4g 19 \
11rygfg49o64tsxwg9c4bry3y7lgiv 358qip1gby18hy0xd4g2meinbg09cvls j 39hgh6vf60b3ax cmfiee3bvtdj4 s 7ntpoby6b793e2cov xti4y02cav47i60w 11 -1sqq4xbvenrzfnnil \
l4xu391gosg4ourk 1a -7nojw0c29xtk8q855hh300ahi6v5r0lfmxn 1myeusrxlzseyzraoqwpoqqvwp47wnzsy134 t e4ntt0uv3panaq2s5jxhxxp t8e018ef4pz397w8rczhutd 12 \
1bxamzq0h13bzhsl04llct9q 425y06603nlvga3h7ssxha2t 1b 298xdcj3mxti92azb2dbpr1sjtzlaa8wkxf1hbask5z 3gkiph2cq7rz6zltjdbx30rx1nl7vujyqz0tz5d6bcg8 1k \
-i239wnej5yvuyar73xmo 2faezqht328apajtjpc3d 13 44arhnc94rhgxqiiron7yaben17juk0137dk aowaks0opjxy18ogi3s4zhhzzkfy2flkoa1x 1c \
xg9jrqeyd7bi7ft214c0xbhkfovncx3tv4wogl0ccbhryvy7zege8 1n1myi5rxyf65iahl7hhdr5xa5nvh5p5q1jdhcrb7gh2mx009vtkb7l 1l 74qdzv11k1cwvuum3dg53qxq75wlwk0p728 \
pnr3s9n8wj29oktwenh4rkeedd29rfu6f2j 23 -up5jk98gou2vf5a34chcticmjf7uy15evi8 24z9bcsxqpl6t1qhp7yfeap77436tabij97l 1d \
-1swdt2m8z6x8nud2k2xyoihifvp7hw5fqrfh9y65np5ri95510ay2h7c57i0k96c2k 11p04aqfrglvn3qbzwicapz2c6ov4lzlgt83qaerpma4x1vq4tc31f519g8ghl0itn 1m \
1f0mpy0u6364zuv39lwjms5isn5own1s6r4s3v7xvbt9qc 1yrllilhifckascjclz60m0d9kyd1b9z0ner34m610j0mb 24 2o8o8udrys2tma9dtjfp5yypu436duts4aqozv590emhyw 0 1n \
5tsxv1w0tapmeqnkii40k91a5ewoixsh6p00rfabe7reovzzu8s66eofan00a17s2ef6ccwhmqylpqw06br84r23vngrx5m8740 \
eqqbyyjb642ncac5adrwjzln7swliz1lsemnik6vkfqqp594issxxlvypr5cdjv110wp9eme4hgc5h062w7k4pu8jrez7n509bb 1w \
-ax9x5nwh152upj1lgz47scba1svte7c8jqjwk08cy64zppldq5guow6km7er06vpa1nqk7ysy3sptaj2imru79j7p2j0791yneo 0 25 \
-6qk2ktjwf99u336qievqmey5vg7i33q0htx2wy8fweyzun5jucyw69qti8koh2erevu0cqzx6e1g2xbj4kzivvucjwqm2a7sw 0 1x \
-1p4kklxxih6fusa35lvwgz835gwrcl2c7wtrxhf6zbg6y0wfp764c6oe255fu95h9rrblwfa9sam88zfwkshkzjc7x4093v0nmc15ugx8166 \
20b6moe8cgqd53qxjjv8u7idae66m8s3rvnkqnoc5z6wrzq9aeayj4e57cz0e6sr00v7ao5z220b8r4crsbpcskreb03za8klno0u82bkx55 26 \
203gsru1m2vlnp9zbdj9ykuf0roi78wxi4xgljqwocn8hjnwmgh0yc1jdxrphihhwn17acmqw8914ybx4n00i7smyuf8cd27qtoxbu4w64lc 0 27 \
-10wkhou76jinmba5wwkz42j2mshcu87upxcp5f8pk3aphn460e4m7xmz7vq68kuduxr416y9kpl15a6lacsegxflbknga0cgk7p0z3c9jgxymyiwp34 \
1thwr3ndkq2s7jucgunltj5eml1m19my0e9jrxa1gz66ip5su1brs0ol4mejbl3c8nrbhwss37uhex51g0uoijd7byisfvqgc7y2izompojwbxwgwcx w4yab1 @2b,1 a837cdkp3t7 \
1n1zicb1hi9z4 @18,1 75qc91eijc28yza7j4hds @y,1 hjqx3k62uewm58oswi2kf1ko4dhz1984x2ps @u,1 3ysbajjdy4te1jcvpctnuge23otmp3lddyzc7f1xpf5bdhc @q,1 \
92yines18q1lafn74lkgjwe4n53nh8aicfswq88sjb5cb6ndmx82fy14fpo5v2233tmccbxf5okppj4axnfmp0it7zcgbts71ji8 @j,1 \
3408yg9y0omvi23ny06f8rgych11uloh2fu6shtawyhmva9pg69gpgrfqw3snrggtoxk70l9sjogbs8cmnwldddrh9jex1zbtevc8hx7qzbrq4g \
5ghq9ay4q68cmnj1ejytglg7vr4u3swu16snbru4exijk3hei3zbc21rdv7lyra0pz9yhqec9njg8rf4c2k1jm3lzvkdbn7d0nu7kz1w51noztpep2r \
f9drtr8sr18u290bgbv3nlbri4pwcsfaalna1z43ttuytfuq9f1neodixhy3johqpteyl0bur4h9qk54l296uegovmsjo8guya2sxjzl8c821s52mse13wg \
20ly1nik5u3ogfa7977bdp3hwp06bipou0fyin3vh18grvi6lyhx6ja6eklv5cr2eft5tlut44yi2kpzlomqdieuny2v7xve11j7dhyu9nbqloqkipoycc0b8z \
4lvfiobcp4k26zbue2mqpw1e1d9n7hj2a46ejaixsilsje0nhfsl0r2d6sgvbxcfhw4jypss66cd167yj2f9ymlup5f0tivhaok766s0bn6barovo1cfiazoeqe800 @f8,6 @30r,2 -2917nf @q,1 \
ddrel @cx,1 @f8,6 @de,2 -g9s0n 0 3lzswt 0 @f8,4 863mr @a,1 @f8,4 3b18d ilsnk @f8,4 @1mm,8 3fx1eb9quzuijll7 @1mm,3 br6jc1 @g,1 @ey,4 @f6,2 97 b4 1 @43o,3 \
@c,2 2v 5k 2v 2 1mmped @14f,2 @156,6 @f5,3 kqs2gz @156,5 11kz7d 0 @i,3 4 f8wq3 @c,2 sm2zj 0 1 3nrdr @en,2 67fn 4rgu8 1 w378d @c,2 g1lpd @9,1 7 d @f5,2 \
3mcoz @1dz,2 5npvp @4ht,2 @156,e @1v3,5 @9,3 @f8,5 @4eb,3 @1v0,3 dv @6,2 89oq7y @6,2 @fh,3 8 @6,2 @2uf,4 @1ek,5 @fb,18 j @17i,6 @aw,4 @3,5 @10i,4 @170,2 \
f @l,2 1e 0 1 udzaw 19sq85 1 5kbpub @9,2 1p 0 @3d5,s @c2,12 9 1 gjdgxn @1i,4 c 0 1 6xjkdv 0 1 1x5zat 3b2ozj @25x,5 @i,2 @3tv,z 611wun @a4,1 -2eylph @77,1 \
20lmn @mk,1 qhx1 9awbs 7esf 5yc1s a8st7 @8,1 -4ow3j @1iw,3 6llp 1hg0m9 i -3aw1i4d 6g95sow r 850gtfo7nv71 f05dz72tla80 10 -vujm3q4hkv a03lbgpvq6tc 19 \
qkq1hrjhprjtv09v65jlc7nbcd 3733wev32v8dw8xactnvyabkxexte680 j 1vm2d1arn8a9 9evthvpl83k s jp9pcy3mf7fohnvb 2fkjitev09hkp5vk 11 -1zzg6wxf19d7m7dl \
lw4vpcpr2de6agw 1a -1ddqkrpp3v73r8s513rhj98imafwiti1 inoxo2ubsmk27h26i5xsac4b9szgcbtfc3k t 5puxbes6fxpdy65wbn9he5 6w1xbkahd2j2g386sz6dko 12 \
9ygzbffz9x1zpc4jrb8257 myuf2jmxvkfk5mraol998w 1b qetshvrfokz6a3i0wvwgem8dv1z2dcjmidest",
  "1gun6heybkqh5cr8ssswdzfusvwqif4oapukrapjqo 1k -2f29gepp1n5k2uw3k c4bvre9am2yynwstx 13 7glrau8j991t7xzbuogbf2dzs2299ng5d9 \
pqml0ar8prprhgsc0f36qucf4xvpr65kf4 1c x3wiusi6gut334bp92r5e9zu4g7621zvq757n6noawdwlkg 8jjb3ob8vq5oiffl3t6up1qzj5xfm918wkcfc6e0h489rzxob9b1 1l \
5qpg252mhtctulqhy0z30gs8eot86ym4g sygemu3nazohf5dvigz3374z1246h2f9h 23 -a1080kamf1n1cdn142483apdd27r82fpc 0 1d \
-2hc8q7773rinq8eoh58odaftjkyaqasa1xs8tdagvby9xc0qmqw2nmmlue2vdsutodfbk 1bbhzkgdksu87n0uvk734muh0cii75edof5y9cykpnku9jd7ly73cpepi62lslja6ifw9 1m \
166hmb9iwtn3h2fkbcfcnufwak5rm37qhzv01z799fk29gr4e8 1powk7mlvmjtuz0nweqjbsbo08nmys88rhnox6a6677ibnwxw9 24 a7bwm638ncu309j8x0lepdbd29s58yimii3zbvg9n33xcsmbk \
6urm8uifii7bfw2nlmy5b5ao0ymjv4wz1ymrop4oosu1annrl 1n \
4zo9l9f3jr8dg1p6vig50t2al0g1iiqoxih1s0iyduz1w8wof439nkq9ukfttpot51cajos61azuu2r0jmrns5b3n0en2wbmzalgfls \
epdykvgeddugo33fg9e6m67ss6d3tbr8ievsmbv5wwbce0vz8shyh1g38ib40yn7z9xjrvaun8ni0oq10j414uht9cs1sn3so0o9ogt 1w \
-abexp1ez5wq7ctoirexl1drftnb5g1541g0ltkiod17r1ejv9i4jivg8zi1kf816m82hr9b7iu17fu6qt7e4t89b6vwx67knl4ketc0 0 25 \
-5lja33taph6v6z77wy0druoexyybwdde0m23sjtmtxfw7o6ahc54z6h2o8kx5vs892iqeshdcaqm2eb706mlmfgz128c44k46tq80 0 1x \
-1f489fkf9zwx42es7dcayamem6zecqtd0f4jrdf1a5dhu6o7ygosqe2e5xvo5pc5f8b3hvb0a0gdjak5le4pgjxnzp0ctmsv6jjdi9firxckkf04 \
1l4uit0n6vsrf2mayxx3g51pk7iyej7z49brj810teyre4aaz697b26uv4uj6e12rdez7apx2a66hjwkfbdjne498cexfgh1pvviqrst6hbpgu63 26 \
1p633svme59qyli9ry35x2dfo5ltz70zymsyflybzc71avz0wo7ly9l7sq0nl5ywf1619vpytgydfyjqt5z5lkois36kpnpwa1s3lmihw74mfe9s 0 27 \
-1o9s4w258gbkrxhulef12i1f8niahs9c7qz1n0lc67h4m5n6e8mec7rtwfltl1q49eh14cdrelgxfq5yprkd9vvymjssi28bh713gpbe3a8sntgceff28 \
2r5jrh6u6on3j0wx0qnv5ojab1pumpl0vw68hzs2e8is45exmnhfj4qarf12kiozhbhsazhm9uhataga6pxb9fu6q4mzcl3ayvr6u6e1vwsq1odeqntc5 39ku5r @b5,1 5amecb356t ojvq58b5vk0 \
2f9kr2unq0le4s5rl a2b8ufnlgagf8m9z4 @11,1 3zymtfg7hoienq9wip7kf0qs6ibik49jpc @u,1 3ic1rch1ggffm7eesqsrz84roqls0t7jqyojfx6l6t2uw80acxs @q,1 \
7x13v3793k8vw0mt0b84bze0x04wq19e8wzxzj454j6qlbbkm93gwl9agxe3gi9w03mqizt7tr0u3qhql8klfdxd7tljlrmdjtlxedc0 @j,1 \
33q1g6ea9qkmzko4avyk7afytifha0q9t1pbg5y81cdsog6si00gfioigsfmh3gdyw65oe380xaadcflc5kjp85bdiazcf3743uburtubo10a4spwcg \
1rcjmjzda9qr95l13h18wmobl23ikicfkdjzfhuxj3fzyngjhh04x80svilon3xyo2cd30o98ah1wpoeiaka714aaoyol1h40aadda2z7dycn2kkf17qr7 \
4rq3gt8f0kswa5ickvoaxqoesufo22sa76nem6th5663hzyf9nvwupyocph4ckme5sftsynmype85nd4jdqkgde50nzs5dofaatuksvi1ksfbfmr16pgx8ncao \
x6f0ebqy6aado51grk21qsk8hv4l45nhdg9f72wvqwoyxw8a7bj09slwegklgm2b4nmigdpmxi2ejbchlchqvqpgycheumo1ett18vsth6o0msmfbgs7zjw1muqf \
218n5pdvtl2xxe009qdyaaw6odbmqumiv1mb9j64l89a44wae7fww0jddiixqc3qgebbtuzll37kkgc6wv2akvq9kt58yvoka3zfd39bj2jpz4zrc6rokb5rv9ndsq3nk @12i,4 -emj849 @2x,1 \
-1djue9 0 mpd7r 0 33w7rz 0 @2yl,4 -jmarx @au,2 @e,1 yepgf @3b,1 @dn,2 @dl,2 @dp,2 @dn,2 @dl,2 @dp,2 @dn,e 36g7b5zit4cuiqvd @dn,5 @dd,4 97 @1r6,3 @12u,4 \
@t1,4 1i 2 oi81 lfls @d5,4 6n6r9 @dk,2 2xmdhz @1ik,4 6 2v2op @139,5 4b6yx @de,2 7mopl @fv,2 ec3 xhms 1 8nk1v @9,2 4t5in @9,2 o1rtl @2yl,2 17t9f5 @9,2 \
hirsr @1it,2 @de,b 7 @zi,4 @106,2 h 0 1 gjdgvb @9,2 7 @i,3 @119,a 18 @2vf,9 4 0 @45f,4 ft4vv2 0 1 q8l15 0 @16,4 @2my,6 @8z,e p @16,6 @r,3 fdkuza 0 1 \
15slxr 0 @2g2,4 @2ny,e pygnb ilsnk -aqiyf @jw,1 -24w6sr @3l,1 3ldkb @gy,1 cqwgv @4,1 7aw99 0 -1msbr @29h,3 @c,1 1f0in44 i -1fsigs3 29mffds r 2lwdm01c94ed \
5ux5tpol8mps 10 43vh6pvtgr nfonauqcyiv4 j 2qqf9rxq8m97 2btobzg988o s faw9xanngzvf6zf1 efv2de1y5gsplds 11 -58ol43hu69oukyj5 fr4fofbxzf1v6yo t \
oxvmwyka446o6e8m50vx3 1behohj17tbujtcu8ybia8 12 2chakgpgnjaly9mxwqvuh1 aj7xfw89qimseiupzmk29s 1k -jqns65sz7lpy10w0 2jpx3zuwp54hftp5d 13 \
2ixaytm2t0k9vpfgsat4m5erenshzwc3r aqe641uxq7ikuy6gkitgxln4tbsfgtsb4 1l 62k8i1outph81lf9nl62byjcolfvp340 o5dvr46lvywsxmwja6cb3lp1tziysv0p 23 \
-98z1usaylmpnbp6qq29mrgr35hlu79xc 0 1d -1dfnndcb3u8zcn4sbfmkp4fhnmzz7fiwbrh204nw1cgi562o kjt874147tu7jsyfnxzomnwmbnzf5fj892gtf6rnouyvl71 1m \
lnalgbd882ysvhmel7uqwvbukvrtd6trygwxrpgd6gu8kdc 0 24 159e9fi1h0t0f3eftgpf7m50eqbwu4nt3dy2e848etc50g00 0 1n \
56myzyd9um610nyl847c7qhxwpu1mg5nfqwjmx2lnto2di97yj40 cyn9ilnla6ueg12glr0jeb68zwxnvsgkmbd1dgouvzyg3tocmuvj 1w \
-9vp74lqcakyet5mr8mw2mbh1ubcrqjy9w5oa0saewl1n72kso05q 0 25 -48jfgndbf7ew0325krdwmo6klwgmjrky5a0eeaqu2be0ca4scn7 0 1x \
-7gkf8r350dylio2zcugbsa46p7k7384wqbns9z59ebhaz3163cq9xuuwahdds 914vzh159n8vu8w6ipr7mfxy4tn1o3b14yvel8pwwddeadhzx8blkmuk5utpv 26 \
9266hqjg21tz8uqdaelh2nhdf4dncxa3c2ztwkh4cz7le3mfu6b24l1r8dg9c 0 27 -d0dj0fnjp5tm4qz8atdq6evcxiu2uipi9ynquohl8ykfe5u31gh9a5q1dy91izb6ehk2 \
ocjzqkqz83m5uwsxe2a6cz4dkxxhbdhlbme97z5eeluzd34cmr53vnktqz7oond4zivx 2jtqct @98,1 ah7jhxj5j3 1avdalpgpx1q8 @15,1 8k2eqlntkkmci05xc @11,1 \
502k5f81i0q87otzzc71logig5jzxn0n4 @x,1 2mtodpt2cco5ijsrnin8w9ruhvav8jz4b1m2n4z4kj6zx0zcw @q,1 9fv4w4n1bsn1aewzt8nhu74e6ax13x1k9zvfe6frdcqywnxwkhdds \
r3enyf3fsxqniqojk59mvbtuegx509x3ewm7rq5qp446v4hzroyspwjohkh5l 1tnkmfa3egpeci5a1ksx5sl48iz9iurc5l2k4e74drexw3ir68p9d8d2nc8slcsg @f,1 \
1wm896iu8qyi0nkkj5x4oikzjn458a7zsyzhfm2zgsniu05ciwtujf9x8vuyyeexyj8lgb8xs 2au626c3m7gsig8n8804m7dy5w7v3d0sbncjgds6s14pbvmsdzevfwpwxnewxhd103kauif1zn0b \
54znmz4k2ybd1ymc2efko3tl7temt2rylqr14sselyy7wrlm3xx1x9opibxcivg597hhwl5vca8e7fuo @mv,4 @2vx,4 @53i,1 0 1b47ux @2p,1 @mv,4 @20i,4 -m4v bwo3k 1t1qjh @6o,1 \
@96,2 @1bw,2 1xtsap @3ns,5 27yxx7 @i,1 -7arubj 0 -6eu1wl @20i,9 93grcigdaxffrosj1 @123,3 p3yjh9 @123,3 @8y,2"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0408Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0408Rows : Rows :=
  SourceModel.build half0408Geometry HalfCapacityData.lines
def half0408 : Input :=
  mkInput 136 0 .bound
    (790343935938474565522222756990073921119592206516990834076341877012454180112672538669 /
      4208447483500530909791525300385872740188296707130326854795000000000000000000000000000)
    half0408Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0409Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0409Rows : Rows :=
  SourceModel.build half0409Geometry HalfCapacityData.lines
def half0409 : Input :=
  mkInput 136 1 .bound
    (8187872024123070642962259782799820735830421718448670293700130650561123253160947407 /
      44502018364101438815366493528203379509875297996691326196250000000000000000000000000)
    half0409Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0410Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0410Rows : Rows :=
  SourceModel.build half0410Geometry HalfCapacityData.lines
def half0410 : Input :=
  mkInput 136 2 .bound
    (32368346431164446563451651173205781687281395850062162727327976583348851317 /
      178008073812421902886309779885433077810367347607500000000000000000000000000)
    half0410Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0411Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0411Rows : Rows :=
  SourceModel.build half0411Geometry HalfCapacityData.lines
def half0411 : Input :=
  mkInput 137 0 .bound
    (95768456735189899902192073698681871 / 499999998500000000000000000000000000)
    half0411Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0412Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0412Rows : Rows :=
  SourceModel.build half0412Geometry HalfCapacityData.lines
def half0412 : Input :=
  mkInput 137 1 .bound
    (566925299584822534054067527473738673326160892122183488557037489716741948385199 /
      3146541006438383265182695073170958722112668910832563000000000000000000000000000)
    half0412Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0413Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0413Rows : Rows :=
  SourceModel.build half0413Geometry HalfCapacityData.lines
def half0413 : Input :=
  mkInput 137 2 .bound
    (23310471484524702752829381227486533763472568025808908731719005522711275739533 /
      131105875530477719525826608462518544347445240092507000000000000000000000000000)
    half0413Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0414Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0414Rows : Rows :=
  SourceModel.build half0414Geometry HalfCapacityData.lines
def half0414 : Input :=
  mkInput 138 0 .bound
    (657091180693329619059332299501687962550760620688417 / 3521126725352112771126760500000000000000000000000000)
    half0414Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0415Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0415Rows : Rows :=
  SourceModel.build half0415Geometry HalfCapacityData.lines
def half0415 : Input :=
  mkInput 138 1 .bound
    (45676389748234707922517522413580500384382227 / 249999998750000001500000000000000000000000000)
    half0415Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0416Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0416Rows : Rows :=
  SourceModel.build half0416Geometry HalfCapacityData.lines
def half0416 : Input :=
  mkInput 138 2 .bound
    (5047111669318966484873608150732847866214577716102389 / 27777777749999999888888889000000000000000000000000000)
    half0416Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0417Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0417Rows : Rows :=
  SourceModel.build half0417Geometry HalfCapacityData.lines
def half0417 : Input :=
  mkInput 139 0 .bound
    (1489654775194543711468060309900812167300647 / 7812499945312500093750000000000000000000000)
    half0417Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0418Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0418Rows : Rows :=
  SourceModel.build half0418Geometry HalfCapacityData.lines
def half0418 : Input :=
  mkInput 139 1 .bound
    (352395444774311352083660967399520499440172608822070297330630712381839 / 1966588117224460807893597756005706912153098750000000000000000000000000)
    half0418Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0419Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0419Rows : Rows :=
  SourceModel.build half0419Geometry HalfCapacityData.lines
def half0419 : Input :=
  mkInput 139 2 .bound
    (8493328348889796697018918094087713497200399437957707171041921936611734519787154799419 /
      47674863829264624853044994538654933003297202238141048156589000000000000000000000000000)
    half0419Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0420Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0420Rows : Rows :=
  SourceModel.build half0420Geometry HalfCapacityData.lines
def half0420 : Input :=
  mkInput 140 0 .bound
    (23733966355216916628685028427857987 / 124999999500000000000000000000000000)
    half0420Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0421Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0421Rows : Rows :=
  SourceModel.build half0421Geometry HalfCapacityData.lines
def half0421 : Input :=
  mkInput 140 1 .bound
    (16218620871096645082460479008820837589020953711150935787651150352873455549647141273 /
      89004037618243249718979769649733600586416893135122449202500000000000000000000000000)
    half0421Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0422Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0422Rows : Rows :=
  SourceModel.build half0422Geometry HalfCapacityData.lines
def half0422 : Input :=
  mkInput 140 2 .bound
    (1594900827842078027529517616765429903642142813491874830139331793511326397917173337 /
      8900403699521498817135776614938492762985992424874681150312500000000000000000000000)
    half0422Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0423Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0423Rows : Rows :=
  SourceModel.build half0423Geometry HalfCapacityData.lines
def half0423 : Input :=
  mkInput 141 0 .bound
    (23528006192194358190866271959735258770609811 / 124999999125000001500000000000000000000000000)
    half0423Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0408, half0408Geometry⟩,
  ⟨half0409, half0409Geometry⟩,
  ⟨half0410, half0410Geometry⟩,
  ⟨half0411, half0411Geometry⟩,
  ⟨half0412, half0412Geometry⟩,
  ⟨half0413, half0413Geometry⟩,
  ⟨half0414, half0414Geometry⟩,
  ⟨half0415, half0415Geometry⟩,
  ⟨half0416, half0416Geometry⟩,
  ⟨half0417, half0417Geometry⟩,
  ⟨half0418, half0418Geometry⟩,
  ⟨half0419, half0419Geometry⟩,
  ⟨half0420, half0420Geometry⟩,
  ⟨half0421, half0421Geometry⟩,
  ⟨half0422, half0422Geometry⟩,
  ⟨half0423, half0423Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0408_accepted : GramData.Row.Accepts ⟨half0408, half0408Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0408_check : half0408.check = true := half0408_accepted.1
theorem half0408_source_check : SourceModel.check half0408Geometry HalfCapacityData.lines half0408Rows = true := half0408_accepted.2.1
theorem half0408_box_check : SourceModel.checkBox half0408Geometry half0408 = true := half0408_accepted.2.2.1
theorem half0408_geometry_check : SourceModel.checkGeometry half0408Geometry = true := half0408_accepted.2.2.2.1
theorem half0408_role_check : RoleBinding.checkInput PartitionData.boxes half0408 = true := half0408_accepted.2.2.2.2
theorem half0408_source_rows : half0408Rows = SourceModel.build half0408Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0408_source_check

private theorem half0409_accepted : GramData.Row.Accepts ⟨half0409, half0409Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0409_check : half0409.check = true := half0409_accepted.1
theorem half0409_source_check : SourceModel.check half0409Geometry HalfCapacityData.lines half0409Rows = true := half0409_accepted.2.1
theorem half0409_box_check : SourceModel.checkBox half0409Geometry half0409 = true := half0409_accepted.2.2.1
theorem half0409_geometry_check : SourceModel.checkGeometry half0409Geometry = true := half0409_accepted.2.2.2.1
theorem half0409_role_check : RoleBinding.checkInput PartitionData.boxes half0409 = true := half0409_accepted.2.2.2.2
theorem half0409_source_rows : half0409Rows = SourceModel.build half0409Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0409_source_check

private theorem half0410_accepted : GramData.Row.Accepts ⟨half0410, half0410Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0410_check : half0410.check = true := half0410_accepted.1
theorem half0410_source_check : SourceModel.check half0410Geometry HalfCapacityData.lines half0410Rows = true := half0410_accepted.2.1
theorem half0410_box_check : SourceModel.checkBox half0410Geometry half0410 = true := half0410_accepted.2.2.1
theorem half0410_geometry_check : SourceModel.checkGeometry half0410Geometry = true := half0410_accepted.2.2.2.1
theorem half0410_role_check : RoleBinding.checkInput PartitionData.boxes half0410 = true := half0410_accepted.2.2.2.2
theorem half0410_source_rows : half0410Rows = SourceModel.build half0410Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0410_source_check

private theorem half0411_accepted : GramData.Row.Accepts ⟨half0411, half0411Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0411_check : half0411.check = true := half0411_accepted.1
theorem half0411_source_check : SourceModel.check half0411Geometry HalfCapacityData.lines half0411Rows = true := half0411_accepted.2.1
theorem half0411_box_check : SourceModel.checkBox half0411Geometry half0411 = true := half0411_accepted.2.2.1
theorem half0411_geometry_check : SourceModel.checkGeometry half0411Geometry = true := half0411_accepted.2.2.2.1
theorem half0411_role_check : RoleBinding.checkInput PartitionData.boxes half0411 = true := half0411_accepted.2.2.2.2
theorem half0411_source_rows : half0411Rows = SourceModel.build half0411Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0411_source_check

private theorem half0412_accepted : GramData.Row.Accepts ⟨half0412, half0412Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0412_check : half0412.check = true := half0412_accepted.1
theorem half0412_source_check : SourceModel.check half0412Geometry HalfCapacityData.lines half0412Rows = true := half0412_accepted.2.1
theorem half0412_box_check : SourceModel.checkBox half0412Geometry half0412 = true := half0412_accepted.2.2.1
theorem half0412_geometry_check : SourceModel.checkGeometry half0412Geometry = true := half0412_accepted.2.2.2.1
theorem half0412_role_check : RoleBinding.checkInput PartitionData.boxes half0412 = true := half0412_accepted.2.2.2.2
theorem half0412_source_rows : half0412Rows = SourceModel.build half0412Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0412_source_check

private theorem half0413_accepted : GramData.Row.Accepts ⟨half0413, half0413Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0413_check : half0413.check = true := half0413_accepted.1
theorem half0413_source_check : SourceModel.check half0413Geometry HalfCapacityData.lines half0413Rows = true := half0413_accepted.2.1
theorem half0413_box_check : SourceModel.checkBox half0413Geometry half0413 = true := half0413_accepted.2.2.1
theorem half0413_geometry_check : SourceModel.checkGeometry half0413Geometry = true := half0413_accepted.2.2.2.1
theorem half0413_role_check : RoleBinding.checkInput PartitionData.boxes half0413 = true := half0413_accepted.2.2.2.2
theorem half0413_source_rows : half0413Rows = SourceModel.build half0413Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0413_source_check

private theorem half0414_accepted : GramData.Row.Accepts ⟨half0414, half0414Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0414_check : half0414.check = true := half0414_accepted.1
theorem half0414_source_check : SourceModel.check half0414Geometry HalfCapacityData.lines half0414Rows = true := half0414_accepted.2.1
theorem half0414_box_check : SourceModel.checkBox half0414Geometry half0414 = true := half0414_accepted.2.2.1
theorem half0414_geometry_check : SourceModel.checkGeometry half0414Geometry = true := half0414_accepted.2.2.2.1
theorem half0414_role_check : RoleBinding.checkInput PartitionData.boxes half0414 = true := half0414_accepted.2.2.2.2
theorem half0414_source_rows : half0414Rows = SourceModel.build half0414Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0414_source_check

private theorem half0415_accepted : GramData.Row.Accepts ⟨half0415, half0415Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0415_check : half0415.check = true := half0415_accepted.1
theorem half0415_source_check : SourceModel.check half0415Geometry HalfCapacityData.lines half0415Rows = true := half0415_accepted.2.1
theorem half0415_box_check : SourceModel.checkBox half0415Geometry half0415 = true := half0415_accepted.2.2.1
theorem half0415_geometry_check : SourceModel.checkGeometry half0415Geometry = true := half0415_accepted.2.2.2.1
theorem half0415_role_check : RoleBinding.checkInput PartitionData.boxes half0415 = true := half0415_accepted.2.2.2.2
theorem half0415_source_rows : half0415Rows = SourceModel.build half0415Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0415_source_check

private theorem half0416_accepted : GramData.Row.Accepts ⟨half0416, half0416Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0416_check : half0416.check = true := half0416_accepted.1
theorem half0416_source_check : SourceModel.check half0416Geometry HalfCapacityData.lines half0416Rows = true := half0416_accepted.2.1
theorem half0416_box_check : SourceModel.checkBox half0416Geometry half0416 = true := half0416_accepted.2.2.1
theorem half0416_geometry_check : SourceModel.checkGeometry half0416Geometry = true := half0416_accepted.2.2.2.1
theorem half0416_role_check : RoleBinding.checkInput PartitionData.boxes half0416 = true := half0416_accepted.2.2.2.2
theorem half0416_source_rows : half0416Rows = SourceModel.build half0416Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0416_source_check

private theorem half0417_accepted : GramData.Row.Accepts ⟨half0417, half0417Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0417_check : half0417.check = true := half0417_accepted.1
theorem half0417_source_check : SourceModel.check half0417Geometry HalfCapacityData.lines half0417Rows = true := half0417_accepted.2.1
theorem half0417_box_check : SourceModel.checkBox half0417Geometry half0417 = true := half0417_accepted.2.2.1
theorem half0417_geometry_check : SourceModel.checkGeometry half0417Geometry = true := half0417_accepted.2.2.2.1
theorem half0417_role_check : RoleBinding.checkInput PartitionData.boxes half0417 = true := half0417_accepted.2.2.2.2
theorem half0417_source_rows : half0417Rows = SourceModel.build half0417Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0417_source_check

private theorem half0418_accepted : GramData.Row.Accepts ⟨half0418, half0418Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0418_check : half0418.check = true := half0418_accepted.1
theorem half0418_source_check : SourceModel.check half0418Geometry HalfCapacityData.lines half0418Rows = true := half0418_accepted.2.1
theorem half0418_box_check : SourceModel.checkBox half0418Geometry half0418 = true := half0418_accepted.2.2.1
theorem half0418_geometry_check : SourceModel.checkGeometry half0418Geometry = true := half0418_accepted.2.2.2.1
theorem half0418_role_check : RoleBinding.checkInput PartitionData.boxes half0418 = true := half0418_accepted.2.2.2.2
theorem half0418_source_rows : half0418Rows = SourceModel.build half0418Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0418_source_check

private theorem half0419_accepted : GramData.Row.Accepts ⟨half0419, half0419Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0419_check : half0419.check = true := half0419_accepted.1
theorem half0419_source_check : SourceModel.check half0419Geometry HalfCapacityData.lines half0419Rows = true := half0419_accepted.2.1
theorem half0419_box_check : SourceModel.checkBox half0419Geometry half0419 = true := half0419_accepted.2.2.1
theorem half0419_geometry_check : SourceModel.checkGeometry half0419Geometry = true := half0419_accepted.2.2.2.1
theorem half0419_role_check : RoleBinding.checkInput PartitionData.boxes half0419 = true := half0419_accepted.2.2.2.2
theorem half0419_source_rows : half0419Rows = SourceModel.build half0419Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0419_source_check

private theorem half0420_accepted : GramData.Row.Accepts ⟨half0420, half0420Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0420_check : half0420.check = true := half0420_accepted.1
theorem half0420_source_check : SourceModel.check half0420Geometry HalfCapacityData.lines half0420Rows = true := half0420_accepted.2.1
theorem half0420_box_check : SourceModel.checkBox half0420Geometry half0420 = true := half0420_accepted.2.2.1
theorem half0420_geometry_check : SourceModel.checkGeometry half0420Geometry = true := half0420_accepted.2.2.2.1
theorem half0420_role_check : RoleBinding.checkInput PartitionData.boxes half0420 = true := half0420_accepted.2.2.2.2
theorem half0420_source_rows : half0420Rows = SourceModel.build half0420Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0420_source_check

private theorem half0421_accepted : GramData.Row.Accepts ⟨half0421, half0421Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0421_check : half0421.check = true := half0421_accepted.1
theorem half0421_source_check : SourceModel.check half0421Geometry HalfCapacityData.lines half0421Rows = true := half0421_accepted.2.1
theorem half0421_box_check : SourceModel.checkBox half0421Geometry half0421 = true := half0421_accepted.2.2.1
theorem half0421_geometry_check : SourceModel.checkGeometry half0421Geometry = true := half0421_accepted.2.2.2.1
theorem half0421_role_check : RoleBinding.checkInput PartitionData.boxes half0421 = true := half0421_accepted.2.2.2.2
theorem half0421_source_rows : half0421Rows = SourceModel.build half0421Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0421_source_check

private theorem half0422_accepted : GramData.Row.Accepts ⟨half0422, half0422Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0422_check : half0422.check = true := half0422_accepted.1
theorem half0422_source_check : SourceModel.check half0422Geometry HalfCapacityData.lines half0422Rows = true := half0422_accepted.2.1
theorem half0422_box_check : SourceModel.checkBox half0422Geometry half0422 = true := half0422_accepted.2.2.1
theorem half0422_geometry_check : SourceModel.checkGeometry half0422Geometry = true := half0422_accepted.2.2.2.1
theorem half0422_role_check : RoleBinding.checkInput PartitionData.boxes half0422 = true := half0422_accepted.2.2.2.2
theorem half0422_source_rows : half0422Rows = SourceModel.build half0422Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0422_source_check

private theorem half0423_accepted : GramData.Row.Accepts ⟨half0423, half0423Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0423_check : half0423.check = true := half0423_accepted.1
theorem half0423_source_check : SourceModel.check half0423Geometry HalfCapacityData.lines half0423Rows = true := half0423_accepted.2.1
theorem half0423_box_check : SourceModel.checkBox half0423Geometry half0423 = true := half0423_accepted.2.2.1
theorem half0423_geometry_check : SourceModel.checkGeometry half0423Geometry = true := half0423_accepted.2.2.2.1
theorem half0423_role_check : RoleBinding.checkInput PartitionData.boxes half0423 = true := half0423_accepted.2.2.2.2
theorem half0423_source_rows : half0423Rows = SourceModel.build half0423Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0423_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0408_check, half0409_check, half0410_check, half0411_check, half0412_check, half0413_check, half0414_check, half0415_check, half0416_check,
    half0417_check, half0418_check, half0419_check, half0420_check, half0421_check, half0422_check, half0423_check]

end DiskCovering.N19.Hexagon.GramData.Block024
