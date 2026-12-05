module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block003
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4401, String.intercalate " " [
  "2s 1rqt5tt1xt5x 1 7dz92egx2tb1 1 154fclr2h9pi 3 1ej4yykb0bkan 3q miqb3ih1290m r ywppuqw6guoh 4b ex7wokh3xo2u r 3v9173nyxue4 8 gl1lhi8fcze1 1r \
3hapxd6x9blg e 6tk1ijhvo7xn 11 -qlaek2hbfw8a az 13pe0b0th40j 6tk1ijhvo7xm 1 0 3 1 0 0 0 1 1flpy0zxda3w 6autiaey3395 1 1 27n9j3mnu8s3 4mtklvy9pd1m 1 0 \
g6jnih6spr483n c4a5qky2mo0waou1la8 1rtk8rinsu3v 1 7dylb07ntvvu 1 1505g6ezgwin 3 1eoempqt0qb9v 3q mj3cbmn17ipl r z2fg0zjmxcee 4b exkxwon42xrt r \
3v5nni2033gw 8 gn1ixl70peot 1q 3gvob4pgvuq5 e 6tiz0osxq7wf 11 -qlaegfhqztom ay 13q5togbeec2 6tiz0osxq7we @18,8 1elipywg8p2e 6clsyigpv50c 1 1 27d1p29bhw3r \
4niz7m12e1ra 1 0 12r0pcviibnh21 o8kbh5w59c1sldo36kg 1rwaq5d0thyf 1 7dxxnpc10fo8 1 14vvuo7l5xrk 3 1etp0k20p788s 3s mjgcv4qhwvvy r z85sm9mdhclg 4d \
exxyg6qksay6 r 3v2ag5jetlwb 8 gp1g04kftcjp 1q 3ggqdc2fz10x e 6thwwgq79cbk 10 -qlaegi3mkrm4 b0 13qxcpjrwms1 6thwwgq79cbj @18,8 1dkq8riklig1 6ecow2b5ltlq 1 \
1 272tbglfaoox 4o8cuq702vjx 1 0 3ejw4ad3h7lw7l 1ch4mybsaio3l6rc6d4w 1s1pwpuv6q23 1 7dwmpcjbcxyu 1 14ndkkgfdcod 2 1f4byr84da2hq 2j mk6bvnhpu6wt n \
zjodcb8xyzef 3d eynxgphsplz1 n 3uvl28dnz3dk 6 gt190pvqlvn0 1g 3fn5dobkfwvm c 6tftse4tcdgz u -qlaegqczvzua 8z 13sfk65ig534 6tftse4tcdgy @18,8 1cjb4fiacyff \
6g3hbrgzsde4 1 1 26skdwvqjtoc 4oxpjgifjb6e 1 0 21rzbwczp7v16c1 dgradj9ux6ozvvldrncw 1s72qngsnjo7 1 7dvc77v3j5d3 1 14ewi8v75hwd 3 1ff1uhl7z6l9s 3v \
mkw84teb2q95 r zv9h203a4vnt 4h ezdtpvedy5bd r 3uox13t7xhsn 8 gx10h784qgea 1p 3etyo9quxhch e 6tds5nu5eomj 10 -qlaeh4omr09x b3 13twnadfmlvc 6tds5nu5eomi \
@18,8 1aeenjwph8n5 6jkrsuk5dm17 1 1 2680tfi3mpgq 4qcc2nipmu6l 1 0 1zfphoy6bw76dex 6qdn6rmxglchxxsovtog 1scd91nuuiiw 1 7du257446h3d 1 146gnns264hh 3 \
1fpuop0oyspg1 3w mlm1mdanq0rc r 106x4socn7kbj 4i f03n7faqlftk r 3uiacjhgsnds 8 h10qbezssvsl 1o 3e15z9z35zyh d 6tbrzmigc3oh 10 -qlaedxu97j30 aw \
13vcmn6g81cg 6tbrzmigc3og @18,8 186evhc9exlc 6n1ok6urnszl 1 1 25newgwmwarx 4rquuy77kl0s 1 0 11obu8a710pipmp @18,1 1shlh3z47ba9 1 7dssj4y61uxh 1 \
13y20jufe6x6 3 1g0qilpcjedhb 3y mmbscpncmr0t r 10indwmgtqgl2 4l f0tdxrnfi631 r 3ubp052zblfl 8 h50efppzimg3 1o 3d8r1e7lfr78 d 6t9t9ux3mohj 10 \
-qlaeex0lkywc ay 13wrink2txor 6t9t9ux3mohi @18,8 15utno6b1vue 6qi7s3jmvx89 1 1 252qjt755toq 4t59y2mhjdaz 1 0 17o3em4jcqhyrer @3o,1 1srv6hnfwivt 1 \
7dqamffupx9c 1 13hccibr7xvh 2 1gmr9hsqc9q4t 2p mnr1izifxypz n 116bsk4j2za4m 3k f28n41iitds7 n 3tymavcpas2u 7 hczl912c4g76 1f 3bp1dx2ick5u b 6t604psmt957 \
w -qlaegabk32z1 94 13zi2t2oiry6 6t604psmt956 @18,8 13ezpv043zlf 6tydmryqt5lj 1 1 24hzo5nmdtef 4ujldpt6lxis 1 0 buw3ttktdvv5 7r7xwuooq0z4tvqff28 \
1t1w3caeig45 1 7dnug3gd6cwp 1 130rh6z3qpco 2 1h94bs0y1hujq 2r mp5zndsxdzbz n 11uaychdknjah 3n f3nl8ft09ee7 n 3tlov21fussm 7 hkykarprc0z5 1e 3a6rqnip1ic2 \
a 6t2clx9g4m1z v -qlaeg7knfuan 8y 1424fnu4xtid 6t2clx9g4m1y @18,8 y2v86sqz4r2 70tlwqj7v8gl 1 1 23c9y9346bcr 4xbxh7el2yxo 1 0 5oh2hde3ryy1mx \
qxikr2jpuddzrr6rjaps 1tbog0frjcax 1 7dlfz4n1fth1 1 12kbdibqg59c 3 1hvtyix5bucpz 48 mqkmq7qvnurh r 12il50ix2rv75 4x f528b9qyj9tp r 3t8wmcvmvhdi 8 \
hsxawplon42p 1m 38pw86in35j9 b 6syuli63jcvr z -qlaeg1bsm3ks ar 144motwv7cqg 6syuli63jcvq @18,8 ru2u93hxgnl 77nepn5vhjxf 1 1 2268ymn8f87v 503view30q3o 1 0 \
fnlhoxnbrfl103 @18,1 1tukcvsbxspi 1 7dgs1aapm8li 1 11ntcfexsa1n 2 1j6bz92k3hcfy 2z mtcztc2yulv6 o 13w3p9s6b6yi1 3y f7ulee31q0xe o 3sjrgxfusf56 7 \
i8tzznwn2kbm 1e 35w4kju5dk7v a 6ssaouwsn5cj v -qlaeiteh6rat 9a 149b9l1ffj14 6ssaouwsn5ci @18,8 ju9nnf7685u 7eftbhrum2rk 1 1 20zvvlgdv7gp 52vftwou7i4f 1 0 \
oswzh361cf2q1v3 @18,1 1utqv8s5zj0q 1 7d7zeemkuedy 1 zwd1f4nf4rt 3 1lvuwohnpu63l 4v myu2cmlx7gms r 16r5urxwoys2v 5n fdbnxom02vp0 r 3r74onme1grx 8 \
j4jonu3p8849 1f 30na45mutjbr 9 6sgwp97by2gn z -qlaeg47zzb40 ao 14hf1lc011oo 6sgwp97by2gl @18,8 @4,4 1ym1vlm34vc9 58dgnz9d5803 1 0 2na4razrlwxbx \
7kocl43an60k6oirzsw 1vpr7qgwguoy 1 7czuzssc6fl7 1 y6x2vsmbn1r 3 1orvljjcd11ny 5d n46bee4jma9y s 19s2ixnkgftz5 6a finwzg4mhpc6 s 3pwlrwhd5o2r 7 \
k038be9pgv7f 1e 2vvy7vb2e9bu 8 6s7orwedeu43 x -qlaeh771qmkh ap 14ny64hn7s0y 6s7orwedeu42 @18,c 1tp6aq81tljc 5j9bwq6bgj7q 1 0 439ka6webc0fzr @eo,1 \
1wiwha8r8528 1 7csd5v61d4z8 1 wjevibgsy05 4 1rv0nbrqmj4lt 7w n9duc5ww07fb v 1czgq5blce2ti 8m fnvfx7wyvmhj v 3oo2lipbglgx 9 kvf3sxb4tzgj 1f 2rk0l0falrxy 8 \
6s0igb9u8yt6 12 -qlaegcto49wq cp 14t0hiqiw3sw 6s0igb9u8yt5 @18,c 1ojirwkgnoax 5u01wqgenyw0 1 0 9f6pw1lx3llqt9 @8k,1 1wwhkxqaygoe 1 7cou7qyl085f 1 \
vqd29aw0npx 3 1thhcv3lllbr0 68 nbxvcocsxii5 s 1enthxzxdk8fk 79 fqfgxqcvsxkd s 3o2imjy83bjh 8 laznvcrakx3z 18 2pj9705yax30 6 6rxnpdr9kt6c z -qlaelrq680dl \
as 14v0ub55v3t9 6rxnpdr9kt6a @18,c 1j2545n29yb8 64m35eo9z1jo 1 0 1kj29ngcv4p8zcwd @4w,1 1x9ginvcwcp7 1 7clgbq3q0orr 1 uxrmxcsoozb 3 1v60bctepms9b 6j \
negrir3ttm7f r 1ge2tz4q2mmwn 7k fsyd3t3wp19n r 3nhf2e93vacr 7 lqhowzhkoee2 15 2nlp5wls343r 6 6rv9zxcvgd75 v -qlaegcmi11t4 ak 14wp4kl6u6ug 6rv9zxcvgd73 \
@18,c 1g5rjusn7xdt 69vh3ynj5t1u 1 0 321470qbqd2d1 4uigp16fg9lyioc0mww 1xfq0flq9gjk 1 7cjt7wepdl4i 1 ujmy6xss01u 4 1w12vho0meeyp 8x nfpsi9sis51s v \
1h9yfsd0gtllu 9r fu7e3bslnk40 v 3n71a6c2217u 8 ly7ox39pvigt 1a 2mo2d0pkdway 6 6ru9ezt4ct7u 10 -qlaeh3f1zly2 ce 14xeu6pynp8f 6ru9ezt4ct7s @18,c \
1d4mx48uqzjb 6f3u7rvgabv5 1 0 111oqssxrvodkpr 3d6tldtgqao8yywcfwu8 1xlucxht82ty 1 7ci7b4jlvohm 1 u5m7xr2h3m2 3 1wwpidcm4wwsp 6w ngyjjaru9lmd r \
1i6coojlzq7a5 7z fvg54crx50ol r 3mwrezf3224d 8 m5wzbca1yj7a 13 2lr604sjvwz0 6 6rtcybabek9r x -qlaeef4m7ogk ay 14y1n96d314q 6rtcybabek9q @18,c \
1bjzoou5o15q 6hpnfxs5o5jy 1 0 gcjy4w2usd18kx @eo,1 1xoun4vdarqb 1 7chesmh3gqej 1 tynbmp9pbg4 4 1xcqj5ntmbjq4 9a nhktcn12b9kl v 1imqz1147433d a4 \
fw2exp156omt v 3mrnxj29z41u 8 m9rcllx4d51z 19 2lazif99cqdq 6 6rsy94hiv1c1 10 -qlaeg9vs5flh ci 14ybyxmtz6ek 6rsy94hiv1c0 @18,c 19xrdym9l7g0 6kb81cuq6hz8 1 \
0 11z191oa7b1xl9 @4w,1 1xrtooeql15c 1 7cgmkl6y5g3q 1 trpebntt5xf 4 1xsws1yabl2w8 9f ni70pis79gn0 v 1j3a4gynjovce aa fwomaksa4vp8 v 3mmleivgvop4 8 \
mdlj4ihpex8f 18 2kuzcv1d9dtz 6 6rskke68nhot 10 -qlaeg82tgd24 cl 14ylky3dddap 6rskke68nhor @18,c 193zurvv5q56 6llx5lin9qec 1 0 2qeq6yyflhvyf9 @18,1 \
1xuri402xmx1 1 7cfumx1kk3xz 1 tksfrrhuz5c 3 1y98bqbujuabf 75 nit5mgtum32x r 1jjy7n4bjwbrg 89 fxar7itxhi55 r 3mhjto82lm6o 7 mhfirkb2r2te 12 2kf5gbbfc2gt 5 \
6rs7vyaruej6 v -qlaeg46dyeo5 ak 14yuhf9j2zrk 6rs7vyaruej5 @18,c 189rj72thv4i 6mwk6lo10vrx 1 0 6b2j10ppvb5izx @18,1 1xxo3yrhr0o6 1 7cf2zij7oij9 1 \
tdwfraif5je 3 1ypp8u566n1fc 79 njf83we3he9c s 1k0rb5d1bgbab 8f fxwtoye6ctbk s 3mcj6pdv30au 8 ml9beer2wr6b 13 2jzhposq0809 5 6rrw7m320kzl y -qlaefxplbuy1 \
ay 14z2oic1aabn 6rrw7m320kzk @18,c 17f1f3rcbhyk 6o7555uad98y 1 0 c4lvm7wklxp6i1 @18,1 1xz3ypq2hni4 1 7cep9mt8bghw 1 tagsmxzww63 4 1yxzqrmlmwy22 9q \
njq8fxhdvpu1 w 1k97rct15hjs9 ao fy7u0zhgr4w9 w 3ma17udom4n5 8 mn651wagiwdz 19 2jrq4n9t29bs 6 6rrqqx8stgs1 11 -qlaefs7r5pth cv 14z6ikokul1f 6rrqqx8stgs0 \
@18,c 16jsew75oexr 6pho226ger6r 1 0 24mzy4lhqdnxjd @7c,1 1y0jit81f8cp 1 7cebm9r3y9rv 1 t71dyh3k5hp 4 1z6bmck8yzp98 9s nk186ltcjnb6 v 1khphxg4a50ch ao \
fyitrntff2de v 3m7jh9qgnv9z 8 mp2ww7m4w3y2 16 2jk0207zzu2x 6 6rrlj9m0kyw2 z -qlaem5e21k1z cq 14za6ag0062u 6rrlj9m0kyw0 @18,c 163ygaqk0668 6q4wr4lgf9wu 1 \
0 fd33cowqqoapwcr @7c,1 1y1ys6gaofup 1 7cdy1ga9exsv 1 t3m8177xjpz 3 1zeov3h4rmpop 7e nkc7avxj9u1e s 1kq8id0ntoecx 8l fytsvxxm593m s 3m51z76dbpwc 7 \
mqzmy9xxedvu 12 2jcbh8e5zc0m 5 6rrgkdyb5zjh w -qlaefbc3qkm7 at 14zdnu55m8nq 6rrgkdyb5zjg @18,c 15nzazocxkoq 6qs4y2ffgybf 1 0 zw6u42ldav0rx \
uapecgd6ko28qq33z7k 1y3dr0tlzx6s 1 7cdkj4ml9urx 1 t07ahw427mz 3 1zn3i6v2e4cn8 7f nkn5tx3zk1gj s 1kystud9dn3ru 8m fz4rez42fgir s 3m2kpclceke2 7 \
mswb62vugpqa 13 2j4oe4hmb25z 5 6rrbuhuibl36 w -qlaeey6oxyye au 14zgz2i1axz1 6rrbuhuibl35 @18,c 157ust4u60rt 6rfcmz32jj5s 1 0 2plmzwwqi67gvl \
1olesowqd5c4hhg67yf4 1y434i09a5po 1 7cddswij68c9 1 syhwwpl5bd8 3 1zrbcmggpil5v 7h nksmvciywsgj s 1l33h8afe5g3b 8o fza8gej1s7ir s 3m1c5j19u1on 8 \
mtuml5bav0aq 12 2j0vek69ibzz 5 6rr9kvtiknko y -qlaeepzhp475 b2 14zikccuakpa 6rr9kvtiknkn @18,c 14rkr9fyyok3 6s2jtxy7xesd 1 0 a3k9c1vcynsg43 \
5dwijtb562oecr1cpgjk 1y4sfcwgqcja 1 7cd73at4t5ms 1 swslfoqwofz 3 1zvjjpg080p91 7i nky3re546q3g r 1l7egfsm9b6ie 8m fzfpcg57255o r 3m03nrrrjwti 7 \
musxjkgfhzer 11 2ix2s9g2luqs 5 6rr7dho6hkjy v -qlaeegf3lpb9 ao 14zk423l69b4 6rr7dho6hkjw @18,c 14jdllpcyeun 6se58q9gdgen 1 0 1mrof58mpajab8j @7c,1 \
1y5hnlse3svo 1 7cd0ebghwjcn 1 sv3c2p9pk13 3 1zzs3hfmqf23w 7i nl3ki276c1xx r 1lbprigp2r1bm 8n fzl634797h05 r 3lyv82nh9e4r 8 mvr819uwmwy1 10 2itaj6ou08a4 5 \
6rr58baur859 x -qlaee5dxahb3 aw 14zlm7szyuj9 6rr58baur857 @18,c 14b4zi92zwdy 6spqj2dvh8am 1 0 6tskufe1gnmtnr 2oy99wnkl1c76diocq9s 1y66t8y483rj 1 \
7cctpyeqrbte 1 ste4tmxvz5g 3 2041001arl7qp 7j nl913cxk436n s 1lg1ehvixqq1p 8q fzqmoexmzi8v s 3lxmufj5sxmt 7 mwpi272umnqp 11 2ipinaak0cx8 5 6rr35clts78f w \
-qlaedslu6r2d av 14zn2tju4oa5 6rr35clts78d @18,c 142uw25d4fow 6t1boyqh0equ 1 0 7xau5ree00yv71 @18,1 1y6vwcd81f7y 1 7ccn275nl2hh 1 srozk7elp1v 4 \
208a9lc81a4a5 a2 nlehjnz4iaye v 1lkddq9uf3u4g ay fzw34pz7dq0m v 3lweir8qrvtp 8 mxnrls6e5n54 16 2ilr4kknbf7e 6 6rr14oahnxzm 10 -qlaek49svblt ct \
14zohtfwyu4w 6rr14oahnxzk @18,c 13ujabj8msku 6tcwqfq6vd3t 1 0 81fzjr6r6b64mtf @4w,1 1y7kwr745xhu 1 7ccgf30djvh9 1 spzwmsu6x5j 3 20cjvfk6bq8z3 7l \
nljxtvd55y8r s 1lopodae9xn3q 8t g01jexd81daz s 3lv69apf02sg 7 mym0pf7cgnhv 11 2ihzyu6a8y3z 5 6rqz61tws5i8 w -qlaecwq4rkg0 ax 14zpvdgrd37c 6rqz61tws5i7 \
@18,c 13m65bl8m143 6tohnhrx3g8x 1 0 5bnpwsjk289ze3 @zg,1 1y7xe2bp8ecg 1 7ccd3qkb0a8t 1 sp5ds6bblko 3 20eotm63wpfdk 7m nlmnxiyktvl7 r 1lqvync3hqjxw 8r \
g049ikynpanf r 3luk57hndj09 7 mz3525bnsu9n 10 2ig4iy19yhha 5 6rqy7okzkjgp w -qlaejeqvoprj aq 14zqjhm75g6w 6rqy7okzkjgo @18,c 13drg2i003ka 6u02g5ahvb08 1 \
0 gdb84sohmow376n @n8,1 1y89uo68dgos 1 7cc9sk7b1680 1 soavljenh2k 3 20gtunz1r0ek0 7m nlpdze02m2e1 r 1lt2bkuxnk4rx 8r g06zkg05hhg9 r 3lty1qclweah 8 \
mzk9b7mxfso8 10 2ie968r2rcpd 5 6rqx9rqahxe6 x -qlaehmn4b5kd ay 14zr7a94p6sh 6rqx9rqahxe4 @18,c 139ji11tge0d 6u5ustq851mf 1 0 vevo4iq5pg407r @9s,1 \
1y8mand035vh 1 7cc6hj8fg7fl 1 sngdwk05bud 4 20iyz147hj4x7 a6 nls400u5057i v 1lv8rm9xo4q2p b3 g09pl2u7vk9q v 3ltbyqorgv4j 8 n01dfvepslzw 15 2icdwt0obfcx 5 \
6rqwcfi86c6f z -qlaehs9fhtt4 cl 14zruoemsjf5 6rqwcfi86c6e @18,c 135b5jet2mw8 6ubn4eopj4jm 1 0 1y8uz6zarshpzin @eo,1 1y8ypzfsrpn2 1 7cc36ns2rdal 1 \
smlwqe9uitb 3 20l46mtas10j2 7n nlutzbom49i1 r 1lxfaoqss3mny 8s g0cfkdoozok9 r 3lspw9ce10bo 7 n0ihg9af6t9u 10 2iaiqm3h0gkm 5 6rqvfn3o4qrm v -qlaehyjm5jik \
ar 14zshon5qacm 6rqvfn3o4qrl @18,c 1312egt1glpk 6uhfew7saqnx 1 0 353mrxpw9k3pxr @og,1 1y9b4mqa30yr 1 7cbzvyadtq3g 1 slrg78xqrpy 3 20n9h6lnh5apg 7o \
nlxjwx28lee4 s 1lzlwhm7clb6m 8w g0f5hz2bgtgc s 3ls3udcbxt42 7 n0zlcufeu2td 11 2i8nnlvzondw 6 6rqujbozr3v1 w -qlaebckjygm7 b8 14zt4cy15lx9 6rqujbozr3uz \
@18,c 12wt8oe23vvc 6un7oadakyoe 1 0 ut9fe6ln5wc9e9 @7c,1 1y9niqeg2jn4 1 7cbwlde0bmz1 1 skwzyhn2ijf 4 20pevkpba7e47 a7 nm09txjaypk9 v 1m1slxnkduo3t b4 \
g0hvezjdu4mh v 3lrhstje5mnp 8 n1gp465b9qon 15 2i6snxwenirx 5 6rqtnppaw7ag z -qlaeid368a27 cl 14ztqjelfekx 6rqtnppaw7ae @18,c 12sjo18thrfv 6uszwl72erer 1 \
0 4vy7rdu6qajzbv 6252vah1bc0g5cf0sn4 1y9zw5cud9s4 1 7cbtayft3rnr 1 sk2kcphdtx3 3 20rkcxbpom1pa 7o nm2zp8map7d6 r 1m3ze4inn8xta 8t g0klaamdkmfe r \
3lqvrv1bksyg 7 n1xsrohowcu1 z 2i4xrg8j3inl 5 6rqsskopncvz v -qlaeillqatbo ar 14zucdy31kbc 6rqsskopncvy @18,c 12o9oedn580x 6uys3sqxp04u 1 0 \
61zybxjrvmv5w59 @ic,1 1yac8vmmjeff 1 7cbq0pfkt78z 1 sj85dwjz7kj 4 20tpx8kvxvgn1 a8 nm5piua5ehqv w 1m6692bet5v8e b8 g0nb3wa89wt3 w 3lq9rhtuym0s 8 \
n2ewbd5ftb81 16 2i32y4pkx6tn 5 6rqrxwmmyx3h 11 -qlaec0t4pdhs cr 14zuxwkx9atk 6rqrxwmmyx3g @18,c 12jz9mq5n3o1 6v4k9x2q8gvr 1 0 5aqj2w312xmutj \
12s3pk9ffm4vo5eo53b4 1yaol2dxhe41 1 7cbmqkzx0pvc 1 sidqpeui4er 3 20vvleyv3dyrp 7q nm8fbv8wv0y2 r 1m8d7o32atbwk 8v g0q0wx8zqg0a r 3lpnrgqs007g 7 \
n2vzprhdsf9z 10 2i1884sy5nqa 5 6rqr3xyftm1v v -qlaej4y0hhru as 14zvixea90ve 6rqr3xyftm1u @18,c 12fofl58k9h1 6vacey89purr 1 0 6q77ylylvs0jz9 @3o,1 \
1yauqulx59qm 1 7cbl3lil9y1p 1 shyjqip7tjr 3 20wyga5jq6tai 7p nm9s7bg8qd8p r 1m9gpnvcd62hi 8v g0rdsdgblsax r 3lpcrrlve91y 7 n34je2ei46sc 10 2i0aw9e93c5p 5 \
6rqqp1t5b7np v -qlaecfx71b9z as 14zvtdkb7g16 6rqqp1t5b7no @18,c 12bd64eydrna 6vg4iw9dpsba 1 0 3b61lbtdpupyy05 @h4,1 1yb0wkj6bnul 1 7cbjgmhqipuc 1 \
shjcnv21d34 3 20y1ckfcxlfaj 7q nmb536vi55x6 s 1mak917tyvdy7 8y g0sqo8vl0kze s 3lp1s0wtgrf3 8 n3d30bhnj6re 11 2hzdlancndzg 5 6rqqag80od85 x -qlaejg490bb9 \
b5 14zw3mbjl9hm 6rqqag80od83 @18,c 1297dk7sh3aa 6vj0kgmcdaha 1 0 3bghxwxwpelnh7d @fw,1 1yb721bdi6sx 1 7cbhtpqvqwfk 1 sh45ybzx6py 3 20z492kmso5we 7q \
nmchxz6hlzc3 s 1mbnsk76ndnmm 8y g0u3j16kheeb s 3loqskvggfeh 7 n3lmmgevqzyv 11 2hygb0zoru8u 5 6rqpvty0kdue w -qlaecr5wxic0 ay 14zwdvk5vk03 6rqpvty0kdud \
@18,c 1271h38iayh8 6vlwlr7votqg 1 0 1io9h82nanp1cbx @dg,1 1ybd7ft7x3qq 1 7cbg6tgezp98 1 sgoz50txve6 3 21076zxfqxrxp 7q nmdut6rb4ncr s 1mcrdgv2uirzq 8z \
g0vge8re02ez s 3loft39h41cv 7 n3u66jf7w1v1 11 2hxj1nxxv4q8 5 6rqphi86vc32 v -qlaejsdngnwo ay 14zwnxdzea38 6rqphi86vc30 @18,c 124vgossrr66 6vosms27ubsp 1 \
0 4lj306gb51or0q3 @c8,1 1ybjcmvwxezh 1 7cbejyzibwz5 1 sg9skm5uanq 4 211a5g0e0g4y4 ab nmf7nosxo03u v 1mduyu6wgnn0u b8 g0wt8qt0jf62 v 3lo4tt93hnsu 8 \
n42pq0rn0gj2 14 2hwlt1tmahmn 5 6rqp38mldaip z -qlaejyvfg54r cl 14zwxxq9bhrh 6rqp38mldaio @18,c 122pcc861dr0 6vronj5kzhab 1 0 12ox3qdt2srm2kzf @4w,1 \
1ybphmjo2qa6 1 7cbcx6c4b4ka 1 sfum9401a2e 3 212d4et9xqy3u 7q nmgkhhb6hm2x s 1meyko6gfqvlv 8y g0y62jb9d155 s 3lntuqu9pt3a 7 n4b98wdqi8ka 11 2hvol6m2ykdx 5 \
6rqop159azkx w -qlaedadltzsz ay 14zx7wkystfl 6rqop159azkw @18,c 120j40txgmj1 6vuko0i79pqa 1 0 1ac553xvwq70pxx @3o,1 1ybvmjxiysfg 1 7cbbae50xc5c 1 \
sffftt3btjf 3 213g4szm0yjlk 7r nmhxbp588oc4 s 1mg27w0cr2gjf 8z g0ziwr5b43ec s 3lnivmuba750 7 n4jsppzpdld5 11 2hure7xiy8wv 5 6rqob47xuifs w -qlaekd14gnk4 \
ay 14zxho0zuzrk 6rqob47xuifr @18,c 11ycrpx7ihxf 6vxgo84au7kd 1 0 2of0aqpvx5658oj @h4,1 1yc1r9wovidn 1 7cb9nnrenwfl 1 sf09nepadlf 3 214j5pxf8s5me 7r \
nmja57fpgget r 1mh5vkjh9umu4 8x g10vq9fsbvh1 r 3ln7wqfuke48 7 n4sc5xt6t15l z 2htu803yfztm 5 6rqnx9eocift v -qlaekkgen9xg at 14zxrdzlutbn 6rqnx9eocifs \
@18,c 11w6besxpjaw 6w0co603tw5s 1 0 b9aw4g3gdqiugj5 @c8,1 1yc7vshdizdv 1 7cb80z780kz3 1 sel3pwtuldv 4 215m75mj4kaks ac nmkmy06gxwld v 1mi9jpro5k1b8 b9 \
g128j26jtbnl v 3lmwy1mtck12 8 n50vljrq44mt 14 2hsx2j4qnkf5 5 6rqnjgpidgon 10 -qlaedwek2125 cn 14zy12grpmv6 6rqnjgpidgol @18,c 11tzr2ruj2em 6w38nu5udftf 1 \
0 1h23bbrtxjc589 je1us4ppt2fu2pc2jnk 1yce0730sy49 1 7cb6ebjmts65 1 se5xsu6gl4o 3 216p9pxnx5n5u 7s nmlzqunvdes3 r 1mjd8xwc0b0xi 8y g13lbwny8tub r \
3lmlzeagmzeo 7 n59ezl0sg529 10 2hrzxwq5811t 5 6rqn5vqz6k5m v -qlaee4ki3dfr at 14zyalie1ysd 6rqn5vqz6k5k @18,c 11rt2p4hcfh8 6w64n8lql9s5 1 0 \
xccev72xbanyxn @4w,1 1yck4g03ibc9 1 7cb4rp90zmgg 1 sdqs0fd3itn 3 217sd3yw6ssy1 7r nmncjd8qtjy1 s 1mkgyxv5tgnt3 8z g14y4f8toz09 s 3lmb0vh3cv36 7 \
n5hyciy2hfzr 10 2hr2u2zo2rr6 5 6rqmsfpnqh9h v -qlaeed0p2ybx ay 14zyk13mgqnn 6rqmsfpnqh9g @18,c 11pma956c5wt 6w90mdc0lk97 1 0 1ng6zt9nihhag0r @7c,1 \
1ycq8j8s2grq 1 7cb354bd7mmh 1 sdbmco8z0z6 3 218vhbrco9ktx 7s nmopbjxfw9gl s 1mlkppp9pq0no 91 g16awlxiroit s 3lm02h6kuinn 8 n5qhodhwvtw0 10 2hq5r1wh7jxb 5 \
6rqmf4ljloxu y -qlaeeluwemyh b7 14zytd8hb248 6rqmf4ljloxt @18,c 11nfdq42f5hf 6wbwl8cwi8eo 1 0 t6w1mqqrgmqcd f5cp686lac14dd1jzls 1ycwcgt8wrw7 1 \
7cb1ikqm7aig 1 scwgtkpa56q 3 219ymdc6860eu 7s nmq23eqb9go7 s 1mmoh9frxja2d 91 g17nogqe4vqf s 3llp47esfwmp 7 n5z0z4mo9ni8 11 2hp8otfqnhfz 5 6rqm1yemczzy v \
-qlaeev6whhkq az 14zz2lwyxrnu 6rqm1yemczzx @18,c 11l8d3b35q53 6wesjtomeydi 1 0 1r9ls0wsuik67p @h4,1 1yd2g8pmh18i 1 7cazw2ir74ze 1 schbf4q505c 3 \
21b1s8q51i5ao 7s nmreuxn9r72a r 1mns9l3fucgj7 8y g190fzncmm4i r 3lle625p10hm 7 n67k8sb9edue 10 2hobndkkawwo 5 6rqlox4sbwrb w -qlaef4whxt4b at \
14zzbr55zzc1 6rqlox4sbwr9 @18,c 11j18bzyoq9w 6whoi5bef5a9 1 0 8x0j267irmdk5r @7c,1 1yd8juy303lr 1 7cay9lnqychb 1 sc265c75weh 3 21c4yxycyzocp 7t \
nmsrm4omoh8v r 1mow2opcnwhsi 8y g1ad76opjwb3 r 3ll381f68wdl 7 n6g3hci2n0li 10 2hnemqa42qdq 5 6rqlc0s0t6qe v -qlaeff2seq5j as 14zzksx31jfg 6rqlc0s0t6qd \
@18,c 11gtzfg7mjic 6wkkg79glz95 1 0 r0tgqouy2lox5x @4w,1 1ydbllxvwhwi 1 7caxgdqk3b8u 1 sbulk6pxkbg 4 21coklrl2qpi8 ad nmtfzlqyo39e v 1mpfzizww4zrj bb \
g1b1knr1jibm v 3lkxr2quzzdq 8 n6kd37rxmrat 14 2hmy4pcdwch9 6 6rql5mg0kirj 10 -qlaefkbfr60p cy 14zzpaigh0rd 6rql5mg0kirh @18,c 11emmcx501xn 6wngdzj12dek 1 \
0 5n6nni8c57tydl @2g,1 1ydenbis0sle 1",
  "7cawn65kezzr 1 sbn1071r8nh 4 21d86h1tbhf8f ae nmu4czujm1rl v 1mpzwkagzd3z0 bb g1bpy1umhgtt v 3lksa575102d 8 n6omot5pn4f3 15 2hmhmvjj4u7c 6 6rqkz9c9x5h9 \
z -qlaefppzc5nt cy 14zztr8rg1dq 6rqkz9c9x5h8 @18,c 11diw96gg6v7 6wowcs175zxu 1 0 28z56w2i03ho1j @fw,1 1ydhozorwynp 1 7cavtywrtyq8 1 sbfghd6n9hx 4 \
21drsjt599ku8 ae nmusqazd4q32 v 1mqjtsl4dwllg bb g1cebczg055a v 3lkmt8s06u97 8 n6swa4n9qufs 14 2hm158vfsc8y 5 6rqksxgsengl z -qlaefv9wj2ta cn 14zzy740adlg \
6rqksxgsengk @18,c 11cf53nu5ls7 6wqcbi4buzvc 1 0 6n8ie3q4lbg009 @9s,1 1ydkqmfvlgbs 1 7cav0s06dyiy 1 sb7vzp5yh9a 4 21ebeu1kyfkyw af nmvh3j5aibmh v \
1mr3r7vv0ee2z bc g1d2ol5ddqop v 3lkhcdhhbfgn 8 n6x5v68mij40 14 2hlkntbz9txn 5 6rqkmmtioj6p z -qlaeg0whsg5k cn 15002m47ybbp 6rqkmmtioj6o @18,c 11bbcw9vtm90 \
6wrsa5sg5nt4 1 0 upaeb20dd1bur @ks,1 1ydns7s4irs7 1 7cau7lfrqvfp 1 sb0bj6xgc1i 3 21ev1brdsrvnc 7t nmw5gocilm8z r 1mrnou6y87sfm 8z g1dr1qclh1b7 r \
3lkbvjbin7pc 7 n71ffxxdum3b 10 2hl46kx2l2f5 5 6rqkgdehrvfk v -qlaeg6ow1f94 at 1500709dq3fa 6rqkgdehrvfi @18,c 11a7jmx6nvif 6wt88r1l29t4 1 0 86c94ubsr31j9 \
@fw,1 1ydqtroxx37v 1 7catef7phpw1 1 sasr3vy6lsr 4 21feo0utqb660 ae nmwttqga9kll v 1ms7mnelps1vn bc g1efesgd4znt v 3lk6eqb6ch5x 8 n75p0fvf3k1t 15 \
2hknpjlyjddz 6 6rqka56q6j8m 10 -qlaega8a4d5d cy 1500bdk6ins3 6rqka56q6j8k @18,c 1193pbibe8wo 6wuo79vrl3d5 1 0 n69kfnnvc2mnz @7c,1 1ydtva5s3mj6 1 \
7casl9c4x4z3 1 sal6ptmjqzf 3 21fyax8dcct4r 7t nmxi6pc2vfne r 1msrknf7x0o97 8z g1f3rrc5qupm r 3lk0xyhgof5m 7 n79yko8ahxcq z 2hk78pdx5zb3 4 6rqk3y5a6jp5 v \
-qlaeg984se78 aj 1500fq19zxby 6rqk3y5a6jp3 @18,c 117ztxxu8q9a 6ww45qb0qdes 1 0 df4b19hhud2o1 @7c,1 1ydwwr8sm8ce 1 7cars3shfj5b 1 sadmcun1q6a 4 \
21ghy19x6hvvu af nmy6jlh0m5am v 1mtbiumx2sh6c bc g1fs4nh3hkcu v 3ljvh7qj5gxm 8 n7e84me6c4ce 15 2hjqs2b67u1u 6 6rqjxsdnusl2 10 -qlaegcbifogt cy \
1500k1m7pv93 6rqjxsdnusl1 @18,c 116vxi4axc86 6wxk44bdicbh 1 0 70mln4fc8rf7zr @64,1 1ydzy6vk03e3 1 7caqyyledbxo 1 sa62152ovvx 4 21h1lcjs5y6u5 ag \
nmyuwebi0ia8 v 1mtvh8lr3p8pw bd g1gghgbkvxcg v 3ljq0i6rtkfl 8 n7ihob1q2y0k 14 2hjabmay1o49 5 6rqjrnru3h0q z -qlaeg9ljije3 cn 1500ocdthihz 6rqjrnru3h0p \
@18,c 115rzzy8o0nm 6wz02fwux7wl 1 0 246lg3m9ft04v @14c,1 1ye2zl4r59qb 1 7caq5tq5zgzm 1 s9yhqi9rfpz 3 21hl8vjch2fc1 7u nmzj94gyj2yg r 1muffttdtde78 90 \
g1h4u6h1ei0o r 3ljkjtpddqqa 7 n7mr7pfo5dhj z 2hitvdg1coq5 5 6rqjlkg6rogh v -qlaegbvt2onk at 1500sm90k4i2 6rqjlkg6rogf @18,c 114o1fc66ivd 6x0g0p3hz7fa 1 0 \
l7b7c0ehu1m73 @64,1 1ye60xy2qm2x 1 7capcp7eikjs 1 s9qxh4109w5 3 21i4wltnb8qiq 7u nn07lrepp76h r 1muzelulu5fxw 90 g1ht6teskm8p r 3ljf36eigp94 7 \
n7r0qu7hoc0l z 2hidfbnt2odq 5 6rqjfiavlkoe v -qlaeg9q2tpuz au 1500wvahy5o0 6rqjfiavlkoc 2 @18,b 113k1s6lobyr 6x1vyvvbohkp 1 0 12gqeapc74imrx @64,1 \
1ye929dk6aj2 1 7caojl0kgs9n 1 s9jd8tb3dr0 3 21iokjrvm71zw 7u nn0vybkz1fkz r 1mvjdl2tcz0sr 90 g1ihjdl1wun7 r 3lj9mk6jy1m4 7 n7va9osjgilr z 2hhwzh0cblog 5 \
6rqj9hf7u7vn v -qlaegbazlsn6 at 150113fy02bh 6rqj9hf7u7vl @2g,c 112g12e0uj1u 6x3bx08d18hu 1 0 1nkmrl2wmxdud7 @4w,1 1yec3jdceryr 1 7canqh65qta4 1 \
s9bt1qsd2e0 4 21j88p1z75tsm ag nn1kasko5itl v 1mw3cr5r9o6q5 be g1j5vukr0xvt v 3lj45z4v9g53 8 n7zjs9ppk1f8 14 2hhgjtfhrrsh 5 6rqj3hq3y65f 10 -qlaeg900es6g \
co 15015ariz46g 6rqj3hq3y65d @18,c 111bz9uwvphp 6x4rv26n1lrj 1 0 xyptuuw1qy41 @jk,1 1yef4rzwkars 1 7camxdninyz3 1 s948vqc7b6b 3 21jrx23zofqu1 7u \
nn28n6xj2fcq r 1mwnc4jq0afjq 90 g1ju88xlxuey r 3liypf50xsco 7 n83tak9xnz25 z 2hh04cztig10 5 6rqixjbl0usq v -qlaegcrsifgx au 15019h6f332a 6rqixjbl0usp \
@18,c 1107wehqfv3a 6x67t1q6pqeo 1 0 iti8xfk6dvuubb @3o,1 1yei5z6354p7 1 7cam4ahhif4p 1 s8woqzuro3k 4 21kblmdh2hshs ag nn2wzhy4fl57 v 1mx7bonxzsrbb bd \
g1kikjy7b07f v 3lit8wcq1cbc 8 n882sld69eow 15 2hgjp3lrx6vw 6 6rqirm2f6pul z -qlaeg9r71ndi cy 1501dmsa55fm 6rqirm2f6puk @18,c 10z3sg6xoa9v 6x7nqyv11qvy 1 0 \
4okdw68w6zs7x @fw,1 1yel74yn7cwc 1 7calb7nby3yj 1 s8p4ncilt78 3 21kvaec9zg66y 7u nn3lbq8eam24 s 1mxrbg0jnqm21 92 g1l6ws8h614c s 3linsen15ggv 7 \
n8ccac7kh9pz 10 2hg3a1c7thx0 5 6rqilq33vd0m w -qlaegb1d0wp0 az 1501hrhywgl0 6rqilq33vd0l @18,c 10xzneuy7g7z 6x93otl71r45 1 0 4c6wt8yctjvn7 @b0,1 \
1yeo89c5m1w2 1 7caki55fna2f 1 s8hkkvwjmlk 4 21lezdr6jq72d ah nn49nvgtg4y9 v 1mybbec5tfnqz be g1lv8xgwbk0h v 3liiby2j61hf 8 n8glrt7iywrw 14 2hfmv65h83xt 5 \
6rqifvb9oeas z -qlaegas0h773 cn 1501lvd5a2jm 6rqifvb9oear @18,c 10wvhae74wzp 6xajmlwppuft 1 0 5twuka7xvo7z @2es,1 1yer9cb69dyp 1 7cajp2znd03q 1 \
s8a0jkodmh1 4 21lyokprykdal ah nn4xzxrose71 v 1myvbjqfidqyn bf g1mjkzrrnt99 v 3licvim94itb 8 n8kv907gvob9 14 2hf6gi214sk3 6 6rqia1rrxvel z -qlaegb55e2ih \
cz 1501pyd7auiu 6rqia1rrxvek @18,c 10vra2p317lk 6xbzkbtm23nl 1 0 ecqr55s9yuut9 @2g,1 1yeuadvb2ape 1 7caiw162w7w1 1 s82gjfumb8u 3 21midz5imhxa7 7v \
nn5mbx1qdl3h r 1mzfbw4rkfbb8 92 g1n7wz1t905p r 3li7f4ax8puv 7 n8p4pxbdgxbj z 2heq211bqrrl 4 6rqi49fy5j5n w -qlaegagsk54s ak 1501u0im5yrm 6rqi49fy5j5m \
@18,c 10un1rnzxq2q 6xdfhzbx2l02 1 0 148kkfrqo599 1w635a0tnsi51o4ozy8 1yexbe18sml4 1 7cai2zojp6e0 1 s7uwkfqunyc 3 21n23l6vr02op 7v nn6antgcfvc3 s \
1mzzcfnpiqtec 94 g1nw8vgfbaeb s 3li1yr3bquvv 7 n8te6kcajs3p 10 2he9nr3zb5bi 5 6rqhyicvo6sm w -qlaegbguq4hp b1 1501y1sm9poy 6rqhyicvo6sk @18,c 10tisd7bclhx \
6xevfkfnrc5s 1 0 mnez80vzj3xnr @64,1 1yf0ccsa5wky 1 7cah9yj8kaox 1 s7ncmm5k1zl 3 21nltepaq0h7r 7v nn6yzmtqyorn s 1n0jd66m26lub 94 g1okkottu3tv s \
3lhwif0r1ofj 7 n8xnmxhcsjk9 10 2hdt9o93x9ja 5 6rqhsshdkn5u w -qlaegb7s8nnm b0 15022281qc8u 6rqhsshdkn5s @18,c 10sehv7e8lzc 6xgbd34v4e9c 1 0 ansqq3hz9f3dj \
@18,1 1yf3da4dk0q7 1 7caggxq5yx6e 1 s7fspz863j2 4 21o5jfogvmdm0 ah nn7nbd5g39oe v 1n13e3p67c9wt be g1p8wf5iyoqm v 3lhr243awze9 8 n91x30r147nq 14 \
2hdcvsgjb8mw 5 6rqhn3tbuj2c 10 -qlaeg9g7pmmu cn 150261szdcqa 6rqhn3tbuj2a @18,c 10ra69kl12nk 6xhrajfk5rva 1 0 1ak3p8xgdgrsj5 @9s,1 1yf6e62m7c0h 1 \
7cafnx91ikx3 1 s788uga4lhe 4 21op9obi18pjb ah nn8bn0o2h1qm v 1n1nf8elj6dtb be g1px82o5cgsu v 3lhllu91hu8d 8 n966itub30r8 14 2hcwi3rbbpv6 5 6rqhhgehm6zr z \
-qlaegaiz1hub cn 1502a0i6wuxi 6rqhhgehm6zq @18,c 10q5tk77lplc 6xj77xbrvh05 1 0 1r6q6y2ncy57b @2g,1 1yf9f0m778ud 1 7caeux42ydor 1 s70p03cyvn5 3 \
21p904h5sj01n 7w nn8zyl70x9zr s 1n27gk5kldxo4 95 g1qljn73sp1z s 3lhg5ljfq63c 8 n9afyczbvfef 10 2hcg4m4g6kbf 5 6rqhbu7i0mjt y -qlaegb3qpjtk b8 1502dycmn3cl \
6rqhbu7i0mjs @18,c 10p1fqzlajq5 6xkn58tj9h4m 1 0 12a5zutd7t4cr @8k,1 1yfcftqiiety 1 7cae1xbg7kpb 1 s6t56y152cj 3 21psqs1g4ka7m 7w nn9oa2l99y41 r \
1n2ri2u104qh3 93 g1r9v4lc5d69 r 3lhapdzm7hv3 7 n9epdmcb0xar z 2hbzrbj5kgj9 5 6rqh697bh64t v -qlaeg8m08wh4 av 1502hvd0x7km 6rqh697bh64s @18,c 10nx0tu0vspy \
6xm32hwvbr5a 1 0 zwgxbkzb064y7 @fw,1 1yffglhkmdhy 1 7cad8xum0mvh 1 s6llevaxkyp 4 21qchndilf34x ai nnaclhau0vkj w 1n3bjstbe623m bi g1ry6jawwamr w \
3lh597hz2esy 8 n9iyslcvsnx4 15 2hbje81h6nq9 5 6rqh0ph7rtrl 10 -qlaegb65v411 cu 1502lrh34ycm 6rqh0ph7rtrj @18,c 10msksmslqtl 6xnizolt29eu 1 0 y2ontafpxn423 \
@18,1 1yfihbtj171d 1 7cacfyq25bt3 1 s6e1nztv23h 4 21qw8q5ar9i1o ai nnb0wswr91fn v 1n3vlpr6iy4px bg g1smhuwu4ghv v 3lgzt25v2srz 8 n9n87ajrjfum 14 \
2hb31blaqdzf 5 6rqgv6y49et2 z -qlaegb6o8hfm cp 1502pmqywvbz 6rqgv6y49et1 @18,c 10lo3na64mo5 6xoywswdgxq3 1 0 7cs3c53a9nmvt @s4,1 1yfli0r9xgud 1 \
7cabmzxk2qxk 1 s66hy9ew1nr 3 21rg00in0ldyy 7v nnbp81m37a2m s 1n4fnttjupz1x 94 g1tat3m62p4u s 3lgucxxp1fdo 7 n9rhlpnxaubb 10 2hamom7gekpy 5 6rqgppnghcgg w \
-qlaegc7v8n9r b0 1502th5o3jwq 6rqgppnghcgf @18,c 10kjldoekj38 6xqetusljpbs 1 0 cz1lzjygxgp91f @7c,1 1yfoio9cwrty 1 7caau1hhthbf 1 s5yy9rqf5dt 3 \
21rzri809adrq 7w nncdj72z0o5p r 1n4zq4qqvv2jv 93 g1tz4931w37x r 3lgowuw4d9eq 7 n9vqzv43kgll z 2ha6c3u97aou 4 6rqgk9isyjs7 v -qlaeg89d590n ak 1502xaqw2dss \
6rqgk9isyjs6 @18,c 10jf1zpqh8tw 6xruquaiagww 1 0 442074ttje865 @og,1 1yfrjaeacrk8 1 7caa13d7c8mp 1 s5remcjufvi 3 21sjj7pucg6mi 7w nnd1u9vhvlq5 r \
1n5jsmzgbffyt 92 g1unfbvkr0sd r 3lgjgswmsztp 7 na00dq6wzl7w z 2h9pzska05ej 5 6rqgeuo8vs7i v -qlaeg9gv6dvw au 150313frkdea 6rqgeuo8vs7h @18,c 10iahhadu6av \
6xtanre4p4mc 1 0 2ajda4kebw6y9 @18,1 1yfujv4loiol 1 7ca985l2pc83 1 s5jv03k0o55 3 21t3b4ql077td 7w nndq59nrh66q r 1n63vc9yhde38 93 g1vbqbnucl8y r \
3lge0s1w39fr 8 na49rbb5vjut z 2h99nobtmbq2 5 6rqg9h1chbau x -qlaeg9t9bl8s b2 15034va06dd0 6rqg9h1chbat @18,c 10h5vuak278z 6xuqkm3hrk1a 1 0 13wxffqpqiyt9 \
@23s,1 1yfxkegeilsf 1 7ca8f852ztko 1 s5cbf0j99pl 3 21tn39avyt5qj 7w nneeg6gg7q1p s 1n6ny8mxb6q7t 95 g1w018gj353x s 3lg8ksbqj3sj 7 na8j4mfu4gr4 10 \
2h8tbr4vg361 5 6rqg44m8d349 v -qlaeg9mk44vm b1 15038m9io6lg 6rqg44m8d348 @18,c 10g192mfzkf3 6xw6heemhm6v 1 0 kj39zpsoktatr @7c,1 1yg0kuo9z8n8 1 \
7ca7mbhlkqn9 1 s54rzd93uzt 4 21u6va7f1deuc aj nnf2qmi6djes v 1n7810oxb4a3y bh g1woboi98yh0 v 3lg34wt4ihnd 8 nacsi4tmsu08 14 2h8czz58or9c 5 6rqfyqlxh7bj 10 \
-qlae9a34vcqp cp 1503ced543jl 6rqfyqlxh7bi @18,c 10ewl667vr69 6xxme4bjv5kh 1 0 qe4hhlxpaulmuh @c8,1 1yg3lcx23ark 1 7ca6te9cv5y8 1 s4x8cb2yvpb 3 \
21uqo5634g3h1 7x nnfr1r7c8er8 r 1n7s4mo6rgkmn 94 g1xcmt7f3ttg r 3lfxow87o65u 7 nah1uekixeba z 2h7wohvmosc1 5 6rqftjg6plru v -qlaeg9s2os8s av 1503g1nshbcp \
6rqftjg6plrt @18,c 10drw4u1fd33 6xz2aruaw03j 1 0 93svh41p42nqd @jk,1 1yg6ls1mdf8a 1 7ca60htpc1qx 1 s4poupgdvxa 3 21vagwf2mz0r6 7x nngfcf2xkmuv s \
1n8c84ajcj521 96 g1y0xh30g1x3 s 3lfs8zveyntf 7 nalb6vnib26e 10 2h7gd5sru75t 5 6rqfoaopadp3 w -qlaeg8s27q7q b1 1503jq2xrbxr 6rqfoaopadp2 @18,c 10cn5yi1pzhs \
6y0i7cywjz5n 1 0 9kgkr9nmloxh 3vlyyfccd0hkexv7pj4 1yg9m5rswtdg 1 7ca57lq5o3c5 1 s4i5e9mir4y 4 21vu9v8hlzn63 aj nnh3mzzh3xmm v 1n8wbt07kxr6c bh \
g1yp81zjzcou v 3lfmt4n28ic0 8 napkj2pnb3g2 14 2h7020r2a4lo 6 6rqfj352jxtv z -qlaeg7h9q4vw cz 1503ndnb9b5n 6rqfj352jxtu @18,c 10bien2da30s 6y1y3vpduvkm 1 0 \
1gps2b825jzs33 @4w,1 1ygcmi4gmhuf 1 7ca4epyhoeur 1 s4alyxhakl9 4 21we31rzmf55c ak nnhrxi3rmd3e v 1n9gfoyxxr4l2 bi g1zdik3uhs5m v 3lfhdahmg9qs 8 \
nattuzia6amq 14 2h6jr2rapx3k 6 6rqfdwunz2f5 10 -qlaeg9bc2z35 d0 1503r0bya7st 6rqfdwunz2f4 @18,c 10adm6f40v2j 6y3e0c1rshmc 1 0 20gx8clm2nb8f @1bo,1 \
1ygfmt2og8wr 1 7ca3luiy8470 1 s432krcw0yk 4 21wxwfvj7xcth aj nnig7x89j6xz v 1na0js0lj42x0 bg g201sz8cem07 v 3lfbxhgs7esn 8 nay36mapi009 14 2h63gbsd4j0g 6 \
6rqf8rrxv1ae 10 -qlaegageg5rj cz 1503um5xwlyb 6rqf8rrxv1ad @18,c 1098skgda59p 6y4twq03cl0x 1 0 20fa7silzkf3f @64,1 1ygin2m4u424 1 7ca2szfmfxnh 1 \
s3vj7s3ntwe 3 21xhq1h06ensu 7x nnj4i9a8p1n0 s 1nako230u5ad2 96 g20q3babkgp8 s 3lf6hpl58wrp 7 nb2chz66i268 10 2h5n5rtslz0f 5 6rqf3nwbvo1y w -qlaeg9ieymce \
b1 1503y75oebsp 6rqf3nwbvo1x @18,c 1083xt27s8w9 6y69t1kdiwyn 1 0 18dykpxehwyyv7 @dg,1 1yglnarvkcbd 1 7ca204o8b1oh 1 s3nzvx4a5gb 4 21y1jurbl8irt ak \
nnjssii1h0dz v 1nb4sjd8il7x6 bi g21edki4cfg7 v 3lf11ysu3i88 8 nb6lt1u44i3d 14 2h56vewl8d7x 5 6rqeyl9is67v 10 -qlaegap6kqto cp 15041r9z5841 6rqeyl9is67u \
@18,c 106z1w4pnu9e 6y7ppaqnb820 1 0 1r5jm8dd996k9 @204,1 1ygonhj9c2es 1 7ca17a8y2x5r 1 s3ggl82j768 3 21yldvm7we964 7x nnkh2oqaw4j8 r 1nbox7qwjv0j0 94 \
g222nqqdrjlg r 3levm951qm9c 7 nbav3uh29429 z 2h4ql8zxho3y 5 6rqetjuexbta w -qlaegbamn7us av 15045ajlypz3 6rqetjuexbt9 @18,c 105u4tjwfu1y 6y95lhixp8dp 1 0 \
sv2r0hrwzzzvh @8k,1 1ygrnmvsg4ae 1 7ca0eg5wj9zp 1 s38xbq87990 4 21z583yg5nd5l al nnl5crux2kby v 1nc9234q3apcg bi g22qxtuzxze6 v 3leq6kmp1wlz 8 \
nbf4ed802xtn 14 2h4aba35xm9h 5 6rqeojm5vfec z -qlaeg97htzdi cq 15048sz67o06 6rqeojm5vfea @11w,c 104p6l7t18ns 6yalhlx9ongm 1 0 dcpntsp64r1a9 @18,1 \
1ygunqukutbq 1 7c9zlmet2fxl 1 s31e3cuggos 3 21zp2jzc7t0xr 7x nnltms4q48gf s 1nct75q4rfecu 96 g23f7u4sznin s 3lekqx7slitg 7 nbjdolrqs5gz 10 2h3u1i7cwppe 5 \
6rqejkmjy2oo w -qlaeg8wlrpfv b0 1504cajeruk6 6rqejkmjy2on @2g,c 103k770fr1fm 6yc1dnxo969x 1 0 68slmiay19f0p @jk,1 1ygxntf843de 1 7c9ysszrkw9p 1 \
s2tuw4ywklf 3 2208x7m8rot79 7x nnmhwpgcim9t r 1nddcfgfo1u97 94 g243hrgfe1c1 r 3lefbax3crbc 7 nbnmyk8cqvlm y 2h3drxbyfvcb 5 6rqeemuw23b8 v -qlaeg8o2erix au \
1504fr8t921c 6rqeemuw23b7 @18,c 102f6mtsa1xs 6ydh9nk6eh8z 1 0 yr6rsjnur6er1 @9s,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k7 .ordinaryEdge ((StaircaseData.B12K7.ordinaryEdge.cells.drop 300).take 100) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block003
