module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block038
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨5751, String.intercalate " " [
  "g 3 5 kx m8 e p 97 b4 5v 5k 1n 2s 1e 2 e8fggj gjdgxs 1 1 5yc1s 3 1 @6,1 3 1m4l71 44ud8g @9,3 7 1 0 4 1ltrv 89oqgw 1 4c2cv 117lb4 1 6m8rx @6,2 eedej 0 \
1 e9071 0 1 si0q7 @r,1 7 41g99 3b2ozk 4 3aswt ntc74 1 3asrl 0 4 @x,2 1 1 0 @3,6 4 2 gjdgxp 1 gjdgvx 0 1 1k 0 1 3 @i,7 @3,3 17 1 gjdgxo @9,5 5ighn8 1 2 \
44ud8f 1 44s3cw 0 1 1ikv 2r88tm 1 b @i,3 @c,2 1 89oqgu 1 @r,7 @3,4 v 1 @1o,2 2 0 1 5 0 1 4p5w6e 0 1 bu7kqo 0 1 7 @1x,5 @i,3 @x,8 buu259 @38,1 -v918f 0 \
2j2dv bwo3k 1w84n9 @6,1 7hnl tro8w 26mtz @4,1 -3psd bwo3k o 9 1r8nmj e5c4xe i -69rp625d 8qelphz4 r buqmycdstcb t8xrt443tz4 19 \
gll7q3nkkbqqb5v7ktrmn6md6ik9 d32njdi1wkzjwlmc9k7ru8bsqw4cg j rs4e2w1j7ez7 f5rfenskccps s 3mldphdcho4ft560h 1yij9xsetegp13bsw 1a \
-mqycbeen4hs0kgvj3wtbn43uvle4okw29 1k86foikqch96mcy21gaeggo69hjevhl34 t rln3g526oorfpjjkq3qsj9 3z59gwm5nx6cpaokqdx65bkg 12 -4i9bb8j0xbrqz98wwe8 \
5ccehkozyf1zyl9cnqdt 1b 8iqg8xse7wr2egbenbb0c68cs73cjbytam3jxvt6k9 xksmtoybuu5wvvdnptapm16q6q7x066tk07pp8qvfk 1k -69dpxk91yedg51c24q9s \
g117gq2zv95zvrs1z75f 13 -17vpjagf1f17a1bbvrqi92vb0k595f4v0cu8 k7hweia15q9h3q8rzw8swfqt3tdt3slrooj7 1c \
1niijzqotd5flyxgq0yjeg7wcv7m2c2oo9crf6zi2r8tmjev2etlor0 2dbo28qcydihsrar32dxrzys0rhkcv17h49lqqa77mjnyutejlpkn0j 1l 7jg8l6qrv92dstfk8j7q1634p3sumkw8ow0 \
@6,1 23 -iz7yqjydt97jssri29p74gzajfhr92of6rk0 0 1d -44a4f0owiipridec98vkjwcu6ax2rjk8sd8n87pqjuymfoni6ko7o6cbzl8in1 \
1n8wznx05xduq0ccmojjr46og6atkptdq8fdxt4khio6vjv8lq01hv2bv46seuw 1m -we56wt99qv6rfq4j4t3t0srekw9azaaw87hrasxs 58jtt8mapq3l399taip6iqs94idh4oeu0ktfkhgjj 24 \
-1514dlokiknnvvkp5t7na3ir2877ckkz185v4t8g0 0 1n 48schszd6z14qygwznb3g660izh2vlrxwagz4ywo4ftk0eer6086chwhxv00urvobad65otf9pbop8yugt1bjwhkn84jk \
98fvnn2u36h9aarforopcvz00c4ekndpxcbruw9i4tvwn1yocjwsb64dipt5e4n80qxzioa91pkd5i2bwkq2g3qtfsoaz 1w \
-73d6qygbbyctzlr0z2qoo2pvhcsvj59a76g0d7z8guj1dqcuuo7ndq9alggyk0azi4xksxgam4wiqv3ydvi47rhhx2vb4 0 25 \
-30nzh5ntgc46da1m4e8jb20q4o98urg0aylfl4piwfn15tyj3q7jft4mhxl85yu12hrtwyg4rrhlqbdage4ubirr40 0 1x \
-1pxcsfof2w300chyuhpaw8epvkbrmftpyxsche6whvas75ppz18txdhnhac05yct31a889fhsso3dox6itilznbntm1snbgyp5mxl \
2blrgmb7966biqwvid5g5pry5kg8xqxbc6xtlznthbugz9iu8njkdbarx4gea69irxmgbbex6qtv3lux906uny6j86ovopxghs17v 26 \
blnb5e7pqac4f8w7zc8tqolxgiw1126xfxtedyhlataz7abup7a0affm9qqqr9e6f55e5dl0vhlrzkp5kyadcjeujn8aeboqeio0 \
gpyaiv1g8fnwjs6avfhmqr6tww1scl29mzkblj5w9khsni61qb42nuydtovnmupcsbov2a6my5z0pyzg78kj6u3ufqkqjl3ar7fz 27 \
-1f3x1uhg5u5gula81xwalqpkwmsphhxscmj9uan8bgejrtm8u0zr7amjcsw6whduwmejcv7e7l2mqwtuptdmw0q6xb4hgt6aqaakpi1u8lc0 \
31zusjnxtm917679qxyzc2naxx6qup01yz6q9woqmhcia5xiburi854jzthm4ylul2y7q86dc7620ap32zi3pp3hnvjh36b1h2v50k07yzh5 72o2gp @5w,1 h1zctzrmvwb 6hzi6gwwunsw @18,1 \
1hqkbi3g25ckay7ubfchs @11,1 9bnz2ojchxdlpclhrc8icb3vhymnl795rer5s @u,1 9a7h2b0zhem2hxjt9a8skuxxiy5s289l89rwdoqscg @q,1 \
42neae73b8s6x9wia8rg6zo76d9tch61tluxb85rt3sl22ii6simiyyugimszexnl6969v6rgokmtheqy2p5appar7203k @g,1 \
l1pwfkv3d7evjdcuz130f23bkg87sviaifquu34w1d8vk2xhbydqishp1vcjd7iu7ge8je4yhzgtdngrwdgu76aixacq26k29biaa5mo @f,1 \
8tldswnzof25et0g51tfyb3fda6uhok9vc4bhijvh24ufn1f377xd704z18l2p4lemg2ps9juad9omvocgn7q89sod9v6bbvorlc988rpjopnbpc \
9bq6m29tzqkbfdva7gpjfuo58l7yfem96v6a25s18udbn2qci8v4zgheb3ar3wlpqgrxoafupxz481e0jwk5mbpsry91vnxyse93pnehv78xq84ork7 \
n7p4hczh451vhky16n048ignpmgsr62hcyglazfmi4j6x7jvx4o89s5zw2ryz2g3tnn8xffyay7ifs0lfsgjpqonpn46sacflpnsdhhg75e3shl203vci68 3 5 0 1 -g80e8h @2r,1 -9cka5x 0 \
-7dn04b 0 mg0f @73,1 97 b4 0 1 -d55op7 @c,1 -2v5bhl @10,1 -gc1s7 0 fct2b ntc74 9 p c5i9 dpts 0 1 2cjd 3fgg ycp uv4 78kflv @i,1 -2onjcj @72,1 -1ks1iv 0 \
-1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg 1nqqp9skleylonhf xzdowe22byizqbk 8yteys382copkef \
ws0qnhxv8lgsll8 dqmfkx @y,1 @8s,4 @4,2 3 5 15 2s kx m8 @8,2 b p 2e 0 3 @12,1 2 noibf @8k,2 1f @q,1 4 sjnej @9,2 bm8qt @95,2 bspil @8k,2 @8b,2 4 1qrh3 \
@9n,2 csq0z @92,2 3b3b9 @6,2 1wl27 @i,2 m37fp @6,2 m36pr 0 b 23t0f evu4g 1 2c88dx @a8,3 @l,2 bspft @13,2 @98,b 9 @7k,3 @9,3 2 @7b,5 7 0 1 o 0 1 5ielac 0 \
1 b0yvkr 0 1 r 0 1 a @88,5 @7z,6 @82,b @3,c h 1 gjdgxq i @i,d 89oqgv @6,4 3 @l,1 @1l,4 9 @3,3 @f,2 t 0 1 bdrc7n @f,2 2kt29r @9,2 1z @6,2 n 0 1 6 @9,2 7 \
@u,5 2 @9,2 @13,3 @1c,6 @3,4 @c,3 @1x,7 6 @cq,c 1j @c,2 89oqfb @ch,2 b 0 1 7 @ct,9 @r,3 @cw,a @3,3 1e8t9v @85,1 -2bpomf @5v,1 -3abcz 22f6m8 593gz @6,1 \
8ehf @4,1 t07 @7c,1 -73tnp @68,1 k 9 -d59fw 9bgatz i -565nzq3 56d20ng r 3ekze3l158z 12ixzfthn43k j 9v2ojnv 790jnjsk s -d8ogwhibmn3 1hyirdpllubgg t \
4xk5d342a36q5xm27l bxiso830ucls5uw0rk 12 -7ir9laighditc 80kmgvywl59nuz 1k -2v3lfb6y36zihs 0 13 vw5ydd809qs3m055jgyulxtcssg 5gojo8w9k46jqpqss3gsxy6dyr3z1 \
1l mnk7uzv1uimvpriycws31eb0nwxc 0 23 -25q074inn8qfmm3192veryk66pcsg 0 1d -36asjhy3ylhwir2wolaeh4soxqal01jgp 74vqe3qxbc1qrqphk0aqyia1y52lo98b1 1m \
-1auylk7smxbbk0swgxxmp1zperinx1uw4 0 24 w5rhu77lnprs1irj7d5nqnqpzsmbq4e8 len76b8ry058b84go0w8viu5uf7t0rox3 1n -5nlp28a22vvzth8iyx13g8t62kw6igld8c \
84sqtzqn0cvsodhrs2fbrtv53wx6qtrlpbv 1w -1idkw2zruc9tptttvmko0e8z92y8lid6jmb8ss 39hjcdz2s3t3n3vl2r6tghb5nnonacopj9h13v 25 \
-1joo76az45ruhtqkgfgneh7neof7s5r081hyhr 0 1x -cwrtgqdad0px4wulwbl6jyot6sbotra7ygoz3oijgeqe3 eihkot70qqoqaz9l2uzt5s5o9vgmp4ucgvrr01uw4zyas 26 \
3sjf4d7w6smpphwu8mmo9kmuirog1g5mbcypt5zuxtzrn 3mme67ar6oo6kqte9pqyag1f2gv5oa7l47xxr0gq18zkp 27 -1izlsizxz5xzrwvs1znwqqdpmslq7wsbi4a2w113n79wf44usolty84 \
31exeojc6e7xwt6jdyr1irray3fk2m2w56g4xdkvetcv2tcttwbg5dp 1v39d7 @1x,1 d1ts6e1 251vyvmza874 @18,1 1um69sxdsarh6v4 @14,1 zeq9jghuo3u2xvwpgs1pajy051dkw @r,1 \
2icrakb0e4a4je26an1tp423ly09o4tnn5s @n,1 3a0clirnigqmoqtb4hf3kkon6k1gm83aagj20hs @g,1 fg4wrthhkobkhphj7bavvn3v8b6ldljqkuq1eynudccxog \
d4o62y00rmjwqji5zuls67lh1uo0bafdkxm6vvaywbmg6ehz9mz233 vuu984ncb1punzng51cxyktzyk2z4x2er1ya2ad6n5on32q4w3rk96iosg \
af98sb9dloma8466f3stp0zy3jd6mujmhu580daqbus3fvpi95ht69jroq7b5p n3a4m3yf0iv7nz7p9dfrfppah5a84tpgvn12wmc61qef3juyyw2hpvxssp2ap6g8ao @be,4 -cq2p5n @2n,1 \
3ni417 0 1irzbl 0 844hzv 0 kx m8 0 1 -1obmif @y,1 7bzj29 @e,1 3qnzxd @2t,1 inwa9l @4,1 @bk,2 9 p gaer 16v7k @bu,2 @8,2 48b2i3 @9u,1 -5zkxnx @g,1 -3gsjsn \
0 -4ai79u0w9 b7qqfsvih ad0cdd51s 0 yanqxw8ilmahq7 1adahect2w3o8zk 2uvz8topjsuvh6l 6fugezs1egid8xs acbugpayuww41fb 55h5xlf8bkeozy8 v7gc7v6kn0i3kh @7,1 \
x9mwrv @u,1 @bg,4 @bq,4 e p @a,4 @ks,4 wh13t tro8w 1 @ks,3 es7ed @ks,2 1k02vh @1t,1 @9,3 @ks,4 2b95f @az,2 9m3cr @c,2 c4jb3 @b8,2 seo19 0 1 9u9mt @bq,2 \
13d2a5 @c8,2 2gcib @5d,1 4 15zvsd @l,2 2c0gg5 @9,1 @ks,c 5 @6k,4 @6w,2 a8ropv @6,2 35aw3n @6z,2 @78,4 @7q,2 @72,b 13 1 gjdgxn @a8,5 0 @82,4 28m3hu 3b2ozj \
1 5cazf9 @f,2 e @o,3 @9,2 3 @9,2 @c2,e s @8q,3 57 0 1 1dm4dx 1dm4et @92,8 @1x,4 3a1sp9 @3k,1 -1d5ajb @31,1 w762r @36,1 evpa3 @3h,1 m22l @3d,1 oo1n @8,1 \
-exai9 0 o 9 w762r iq8r2z i -739vowz 8bnw1bk r fqfzamfsfyj 1py5e03049og 19 a6wrje6n23byms1253lpypdcaugrf bcouvd2t48a29sluljk2aww6azlmxs j 4eonp8gz098j \
2kh25xbmn9gw s 41yonxd8ns58hg66h 1lcmd7agtd16sj4lc 1a -4s5ac4j3fn2a24jp3s0azwfddu5suysx1qp aictpe1p1b07hdrbx8vvrtwknt0o4pkfz1c t 1kmpcj1u0hxwjwra2aua \
f9n0du49mzfw34hfluk3f 12 -xkqm05nq998sl43k lvs6aepmjiwi7mv7t 1b vepohboxxzxub38fqlo6sky39utrl180he7bvntp 2hj7g3ko3fecwc8elc7t1duu7c56x4mszo3vdkz6u 1k \
-1tupjxsr1swkxie80 4dk19a54iazaubrud 13 -28ceasbs3h465bgufggfrg40g0x6crgg 6zds0utlba4df1mlstrj2u04gmmeyarsx 1c \
rsiqvrlmhumop87qpvuxb93qx07u9d115zwe5n47n01v8aozyghs 1pf8vpwq2bz0iq9t56vrhh3teayyfnge3xz1omvdsi49he11fmcwr 1l 5hm6dnwte5h8nt7w6dqfnb1hycl3u2o \
2bslca9v3rdgh0jj9lx6cy01hjjgzfl9n 23 -50ig9e0btmqdkg4ticauj7h09l1mjx7nk @9,1 1d -5b5s53the0oiji3rwulxktqaoxlaz8as34z50t58ehxnqatvdyzd9q0uzahe \
kegtylx0lhcrzhwqqz9ytd023dtk6to2n0ehaebflub04l57ud830j1e95ex 1m -2uxw8ugjouwkgl1t0s9rdjau2ethk8zyt7280 dymp6h60721yvjhchpcmqs3nc7teiqyr4zqkp 24 \
-o8cabttd18iqqxbqg4x3yugixvgc6lof8ykg 0 1n 9nz1kqlonxn2e5bsanzwxyn444ofibhrzdtx21s2ilnrptttqjkxspdc6m9qf3v3w9ewwg4zv54ac4z5rkf64d1c0 \
mn7etuddk1hnxl4xnd6ar232ln8jurn86ne06lem1g6rxt5c4sc3wa612vhyvxszwgwi25pauhxk2jdb2z8o9y3hj 1w \
-2et3bl69zmnfrc0vwtlzzdoemwpj2wrmjdsy43w8mtg5bx86esgbi8cq0ibpz297ujsn1mipnhelwc3ptle06cqo0 \
38ghjowrnfn3f30pdmgbtkvannw2u3y6b8hfgdcdfmvtpeg6vjh5p6lfkzcup4tuucp7q0tbu2k80d1wfuqybpfxd 25 \
-71ot07vz1h166yjpaq0sbra5bzpmrm8t5qm9sd0js6emvxt45p89ger6l9obhzlz4dxqafpe2ug7xkrdhl4ao0 @6,1 1x \
-6ekxad39fungjunq0bzh8e1btxsy861a55by3mjwlael1ta0b2imitg03fcqfbyodd4g3i2qwwbytvjynyaqmect0956olciho \
8ud2fm04samg4j186e53mky1pd4m3eepu0cyconpk83jhn7neshrm6pjsaq4jl1kc7okkbhcyftvd9ry9pyiae5o4r415kv1q7 26 \
618zjv4h5achr75kbsz27afd7mhrcra5u1ga8mwbrmp1otbjcsu80uwiv506j5aecllbbkjgvitpz27g00zbcioos2jh5xlhc0 0 27 \
-op5bd6bqgw511q02wdkd13slzanb49qgojrrmil7l1tf9lmxbg744yrfehhwnnmahh2t7ex0tsqysth7ggor1bmrnnxq2yutb1m04qo0 \
1jim2enqomrxt8e5ib0yp8we5rh81fdw4zznxdoh9k69is1jq45x3xmrpobra51ggvl94nx9gm622vtmbfb30akwtwx3ey8cpiorzg1q5 @1y,1 @25,1 hc75lzxhv0x 8lqqy0f0lce8 \
2mj7yda9wkzkwlgpf dle3nv0ioyexyo0sg @y,1 1izophg0tb3frsc4n64ubbmpbg1chwb7r4 @u,1 n3hcvuo01n6p5i1bhiemkqct41gueducyr4k5c @n,1 \
1ejcwvju00bjkpipsb1chh2nazkhel33x2w15v1n8vlzylsxnas5xhu243utpvmdt93pamfqs8nllu0tx1bgxn0wlc @j,1 \
bgl1zzz0rzems52hhdtj2wzz2j6o2ucm6zbekbgna9t61nuhoxv4xdr6pfkvchcbq869xsnhlwl46c5n2wumd2a5uv1dpmavn6l0jk \
4mju77z81wbtfp6gix2w3qp6hafo4a5oezyzs51fsoiskc4n6chrbswb50z9uf4demrrdzrsdui68nguy9x90vqqhqra8up24k2byc56f \
dfr5w20a18tvm8062j58v260gicrjs7muja46ldou8nuwq94n4szase1qxntl36roaoiwckloj1w7ojgj24u6jykrg7lvxtwmhig8xnisb6kg \
55gbw7gcg8v5irsyzwh8jmiu5qyzo1uu5mpepm3dqxmqlnlkawlyutmp41kfjvrweuh6uxxe4i4iky8sv7ykp3vsc172t35yetkulua7k6k5vz7 \
d6il8fid4rvc2qq9wxuf21iotymh7vxcf3nc9kfrpndzudx2bkufy5v3j5vy6tr7nh1qlstgfttpheg5psld0c813o21do69p45mdvt031j05lg07uo @92,6 -7bzj29 0 -3tz2x ilsnk 2mdog5 \
@7w,3 @92,4 -3ni417 @8,1 5qsvd @bx,1 d65gpv @92,5 0 1 @92,4 1yxuiv @92,5 @ks,8 1rzqctnfuzq0jgt 128awiftbmgcd74 @ks,2 dz78ir @g,1 @8s,4 3 5 @4,2 @tu,4 \
@c,2 1n 2s 1x 2 6mlop 7fx28 @92,4 20o3n @4v,1 3 7mjk0b @8n,2 7 @1s,1 @kp,4 @u6,2 1 4b611 @la,2 dkq6x @6,2 sgs45 0 1 1bbrb @tl,2 wv5bz @92,2 jknm9 0 4 \
2a6u95 0 1 1ukr de94 2 3 @2b,1 @kp,c 3 1 gjdgxm 1 1 2d1x9y 1 gjdgwj @6,2 j 0 @hs,4 1 89oqgt 1 @i,4 @82,a 12 1 gjdgxr @9,4 @8n,4 5ighn9 1 7 @c,2 g 0 1 \
dw58bn 0 1 akwy4 1u5hvr 1 g @f,2 4 @o,5 4 @l,2 @lm,q @3,3 m @29,6 2 @2i,2 n @9,2 89oqfj @6,2 13 @6,2 9 @f,5 3 @o,3 @33,g @3,3 2wo5ir @4h,1 -8bcyr 0 e6yop \
@5o,1 ddj4r @ed,2 @51,1 0 1 -aosr ilsnk o 9 1kruqs dwvgc5 i -2x4hyoj 3v4qjde r 7n5ijahs761 ieokyodhon4 19 2do3814qsy4kllmzm24vkyieurb4k9 \
1vgtpa54sb4gweec01wbrig23xggagw j 870uogfd5jaj 4k8h4s1vozk8 s v27xknjq6giyyi9vz f38b3lwbqjhc6dr0g 1a -809ytwc0oec0tk41rxeyks17o33tpr3ciq9 \
jwrkpoirq1i0uz41lei69s7xud4086nqjnk t 1550rcairo693wqrkhnf ki79fteb4d60hv5d4u4at4w 12 -19mcrbsisxvm8 676it1hj79ph7e9047 1b \
3dt9stlj748zw0wqqa747cluv41tpj9oxg1g8tp89 dj0d8o4zirxn4pc8i99k3ew7zrggmxp0s7vz9uz3k 1k -2fe67esu4ts1n3h9fk @6,1 13 2mhuwlzvflodtjturptvz7patc \
1u2aoy1ejjx29j016fzw76esiqtxrkuxxbn 1c 45o5qvjhyxg0u67fyhsujj9v24s3qqriv21uobscjsw6imipue60 7jecdx480l3gsgrjlf0142nxfxwhjk4in4e5k0b26zpfhouczfbb 1l \
510rfuvy5ccuhp1st9k9ufw1bk8xudc @6,1 23 -1jfhm0wn1orfjm8e3n37gz0lyki8u540kjk 0 1d -c0eorjv3ewnjng0kryjaptzk7ymyq0a5ox0f2z4zbey984d1nnmcj21da7 \
19dt6sdx6eym5tdntskr4ozvw50jvf9bstelrelrsjnikmr3o16p1f0yb3r4 1m -pvapukrej0e227a5c6a0ditkmfaj8arcj4 576iaoflp8xh6wfztydz3iclrkh9bv0xbpmz 24 \
337gl3u7f6ftjd6iv89c6svrg7o4ruo 0 1n 2ccwbw5otscamf5416zd1n3atydzap8i6lyih5mmjc4r8qb14rp9pz97wnrvy85amsxehg667scrsus1f22xt23nk \
4wvyqcyoy42fd8oohoerot111tyjr682vtask2vvwpe4vqw95h5yiqcpyof0g2ypp6jhj7th1jvwb28lavous7wvd 1w \
-3v7pi1s1cbb0p1gd7sb94tf528m1m0k8ccl8bvp8s2lyef2c2n4x54ee7xtltafrdb2hrhp6b06u783c71ei3eosg 0 25 \
-1gi6eox4u7wrtfzzgmjt7pd4uxarpbdnp3f9qya0dqmtmqk64du94omwvq93hs51xc5hcfi93027l748zo701s 0 1x \
-1glyr53vnunxd6bzkoms3i0euvt18i2hxspergqz5f0xjbt06jhuii36taxvozmghujiyo4me44a1cgc68aaudm10rpsnbrv \
20wj1d2pocc9xful2s9qst929b5bk3sf7ccntyw9ttawuju2grvm4dwjkdoxbrbe2lj2px718wk3m1rs2idb035v2jsjcnos 26 \
2f6n94mab4df94yfipq6hj54vm3k7mha3lpputmqd7grnozrrzo93n81st8oy1yhtj33xzhgz32jikz8nd4i8n59s27c4cg \
3n85guqhf0m3gzq950hjfv1wv5nz7e0rd7tzp57ow2cfxe3q1e6i7w86f31nzkdaxh5janr28tszavzlq49jsyhr4l8616n 27 \
-59piuvsfdmaj8dtu15x1z0w0srqaou6apsljpo4tjm46g814f4il3y1p6s0ygzw43lqvr9tjxvulat8wa4dox2nw5y3mfjumfhqvpc0 \
bwhhueptlbe3vnbodxbu5twdhi953snmkqjyodkiowchusbzgws7czrek7qojv2lbys84ef5as7ycnm4hdw7s94or95g93n4643sp2b @1y,1 @27,1 43t87wg3bot 1livtid65ri8 @18,1 \
kyhjf0ewav22wv3im8 @11,1 lmyjx0ne9eqamacqqt55hovnyjr3s0kxlog @u,1 uckon5u66nhrggaffs202w7f75gh6i1fpc2bet4w @q,1 \
28voqrv5s3mkhto7cdj7sscomuddazxfl4jsw84krnw09wfhr6eqmy8nhcydtdzsos73eirbp9015z2d2pek9fe48w @g,1 \
4sse1dqxye0ev31ds6yafwib1o1pmeezjmqg8dpa62g130z0vbqavym7obppmtxrqug7i2nzmy0pgx7w1at2k1dknr4e5tbon0g @f,1 \
zweixejxow1gw63b1chqaobrpi2fmu5bqvil8ojpilh5qmutvn4uhycz6bo9qwcozy94z16lweio14ttut8zqykcmywfnyfwe86u73ff9c0 \
10f532i1g7ivbxxoo89bu78b5luz37xy7tfs12do0leu8cjdq9v9insrygpjedafqreedqhsp9ltwy3901whzl9o980jauecf9f2hyubdzmdcj \
2l0g4r1fw6787yud0axvb7uj9w4fxu4x5sqsbddtfdqwznjlgdcpwk9dfytiuotdh9fm581wvz1mm6ahhap1wyz5s91tx1zf1zbran9tlwj6d2df5s @vf,4 -78iruj @9b,1 -8c9wm3 @o,1 \
-7j837 ilsnk 27067 0 @az,4 -bjz5zh @a,1 -2iokbx @e,1 -1c12z 1njchs 18o4az 0 9 p @ah,2 0 @vf,3 @ap,2 @an,e 1wmpxrcf8t7yidf @an,5 @ad,4 @ap,4 j 1e @vn,4 15 \
2s 2q @vf,4 1opfb1 @ip,2 2t @ip,2 de7r 9awbs 2 5wzy3 @53,2 2gmgd 0 @aq,4 5ok3 @21,1 1 9a39 9awbs 1 21x1z @aq,2 2kdll @r,2 1yukb @c,2 sc81 ntc74 b 2cdhs5 \
@c,2 2cdk89 @6b,5 2gmft @10,1 @aq,c c @ro,a @s6,5 2 0 @sr,4 7 @c,2 19 @6,2 2gv 0 1 89op5u @9,2 r 0 @tx,5 @f,2 3 @c,2 @wi,4 @tc,m @3,i 5 @13,2 j @x,j \
@v6,5 @vc,3 5 @6,2 4 @vr,3 0 @m4,4 1a 0 1 6bgkpv @f,2 a7wvy5 0 1 1f @i,2 x @9,2 h 0 1 5 @wi,e @18z,4 @9,1 @w3,8 @mg,3 @mm,3 @ms,2 d @18t,2 89oqen @c,2 v \
@l,2 5 @6,2 5 @p1,6 @w9,j @3,6 96k2z @6t,1 -2boit9 @74,1 -3t2mr @4,1 3c8e7 0 vovd @7j,1 fyg9 @8,1 -75kzb @wf,3 -245gn sya9k i -3x338kt 4guh134 r \
7esk8c439v 1lghykcazuo j b07kju1 50r1qfq0 s -1n95uf11s3z 4zcvpie59zpc t 11nqcoo9ilrai4chdl 2squv6jz5inqcv8oow 12 -1pdxv4tzyt96g0 126vacrjfhd8spz 1k \
-fz8xscsqmxfk00 0 13 32huwbyj69n03rx2hs08mfh2n0yyo w4fws1cxtl6voyp22kcqc6ol9oex3h 1l 2g3etrlv5265fqaa65ejpgur8ytxc0 0 23 -dhjeeghp7bu258llj61cnilta5adj4 \
0 1d -63pnb6rei08m1untwfsyiwwavatcw8cljsq ebh7iuh9s09p12r62r2cxo0hc2umpi4uiwn 1m -2wtii0brr4qvzz3mnu9ldky16znpo2bhmo0 0 24 \
ck35chepm3x8qgssmizbfcgtay1p6k00sg 0 1n -564jd4dhto5gipm0qk4zmdxy080jvi0k9vgg00 53rl96r5v9rf2ndek1c55q16hk1jcssousqapa5 1w \
-10qqphm4izykwylonkojyavg34f1gswo27qvedgf 29o9g302lwc6p6dygwleajkivswolosr1oror8i8 25 -2dvwjf42chcxdtaahvb7qpbgeeuszrvgoi6eu71 @6,1 1x \
-2krjdt9f20cv2tuh9nqpaqqk0bd8febzo3j5daigy2cb0hrnp 2n1wpeopxohtyk1n1p1eyks0b0xmnn4ru75uqdv2svi6po8f2 26 1fvahdhmrmrecwtlb0h1rzl02zwca6bvaldh1lz8zdetqhhc0 \
1biycpccyu8wza0tiuiphae05igtbtkdx3kxd6xjefr3cu47j 27 -9w8jl58e382ql6sy0yz0vhkn2y2568cjnxzcooktaufpjo2f9f2f19qo \
ibvdy7rr333aspfdhovocf8i26gtbrmf65xhcgvytradtszv7lqk5f25 wkkjr @ba,1 4iocczr qlmzc3139j4 @18,1 g0n05zbhc5sdfk0 @14,1 6k8ogv5fz1xygbusgs3lcnugoesusjk \
16yfmkjftc0t3389i8972t01g08jw4iejkpx 5buenw2rm25oemzze92kmxzwtzf8n7met48ow @k,1 7eep3hgfw31mpetemer31190bklpscrd3s9fu8ts @g,1 \
9p1je1o03degfu07oml435opa67dawjlyvizu8v0vcetvurlds @f,1 144c42brbuu0eudlw4mmp28wmsfj88izcwpu5btos07qctiz2goklmi72dyww \
kr0j514ck9msxjughfvje5htdn1s3i593ckwxjvkuidof9rlr9fo5yphs9nl3bb 1af4rk7pw9wr2t7u3b3pzmbr6sbit2anord0anpbnhor6u0jgvptw8j18hst5f3y7yf4 @ce,4 -bjz5zj @2f,1 \
1buozn @o,1 gp4wh @2p,1 3ezpv 7fx28 5v 5k 0 1 -wjton @fz,1 9d99fv @e,1 nbujt @lc,1 58r31x @g,1 @nd,4 6f8bhj @a,1 @183,2 @8,2 lnjhpl @6,1 -63feep @39,1 \
-5zhh8b @4,1 -2ecyfcfd3l a9xpcp1edt 9zpqgl124g 0 4vqpfj183cr6ln1 6sq0oubyy5hwy68 en84al3oa29jsx3 xzm3g7nuqrhkqv4 22sdnschs20l0kbj 0 4qb06mazm3kcuow @7,1 \
zgmxdp @e,1 @cg,4 @cq,4 1n 2s @a,4 v 1e 13 2 4mv7kr @bw,2 @nd,3 17iaab @wf,2 6slgqp 0 @9,3 @wf,4 8quhn @c5,2 1bly0h 0 1 e75ff 0 1 8u0nd @wc,2 19oohh @c,2 \
19opfp 0 7 13t8gb 0 4 1416xt @13,2 282gm7 @wf,f @1fj,5 co66af 0 1 3v7an2 0 @1ha,9 15 @7b,6 1r7iq5 @7n,2 265qkv @88,2 @wx,b z @19,3 gjdgxk 0 @mp,9 4qrasb \
@25,1 -brxax 0 cfoz7 @2l,1 bfrun @56,1 41nx 7fx28 9q3t @a,1 -40au7 @8,1 o 9 cfoz7 5ushq4 i -2oyath0r 3m495w8w r lj7exajssm3 25gvtxx6rlkw 19 \
eu76mp6gj93lnun00xjk1ci50kqiqlmth 4p0ygesiacv25aykxewftwauoru0dfpf5s j 2d637o6u7kstt 2rhh8r7ba9wgw s 31elzytsiquapz0mr 1n8biv64b4bu5cfsw 1a \
-3w62i8rcdelltdttt4kbalfb3j4yylzwjtz7m7 7lo71bu9tcd4z3ms0g91ryh2ielbkljc06wni8 t 1clsy1hdw58traqi0g83bgr gcp8aqy45718lmxb4imb4q0w 12",
  "-fc6ldhd7egoicfbsr9c 5hrapyrurb0cviyjyrmj 1b 36liqscl10oo5fncuk198i15xl4i12o72sefo4akjqbucb 74w4vw8lf7i99if09m79ig20owquz52ga7pov0k6dx1wpk 1k \
-297qr69xrvjojclmjw8w @6,1 13 -2er4revjxu18ymy3buf3hbwaixit399gqhog b4yom7qthnftp46mjxy89mgzgug61pq41snmh 1c \
3qxbqmc2nj4xk8inp0rov4et8bmnp24ys9kavzcys11zbqb0q69aeho7glc 7ry8au2jxj84yfz09fqn2yvuuq29o97bmrot0slbbgb12iekl4ck9c07zeh 1l \
i880kssomyqc72qsmxsabqt9oupnu8bxts0 @6,1 23 -gu3dkyrdgd9cix4wsr816ax4swkc07fkekn4 nl3kd5t9ibiorrx3agu4sun9gm4l9zf281e1 1d \
-8caorpuy5oy3otrhghgjhonwwnzhnmand6kwibvj0jjwgyf5j2wavx0kiwvr942hez wp3ua0v482de6ctwhmw49ugw3c4ya9ai0v6sdfs67qah7o6dxzlxsl62dqoqgdt2cz 1m \
-5vhafx0xl52i1lv3jywkq43a9zeb7mvqpufecdhxc rytw3jxzxx2r6peiwfxd2fu10e3ypvxxw7i5wbtq7 24 -44qexhjohqoghd21vw2x7ge7yj1eug9vfnyqb3kzk \
5frt8ovlzlfjaaxtob3hjh2u72qrr17ll9gj5aas3d 1n bwwkt1lwond6rg0bczllskwgb2jg02zya5ko3ut3m6an50oiapoob27kq7pyutfh9m51ycbhwjp1xjoxuj5wyhv8t7mtlhlnii9s \
tneesrm1g1nyqprsdg2vgghoci4pz6rs09pmf2ns3cwhb8jhmnsgb16d2ch02ammn6ooxnp3hzm4cedg384loxu7o95y5e8qtnif 1w \
-ksnfltq2867v70lmxn8entvc83x3keyazue6km9pxnv8uk0vk8h28eo61asjlq4kkwk96jwkl61pu1s1yxajtwt0sffk4z8buku8 0 25 \
-1aukhxau9wtkpuj70ouqn3vdncews2wyrzokaownr8y8lvijp8fl6k9oczj68k05c952wgyofc13g5x7ihx22kvj4ltcn0mhvk \
925eisfqfwibm5vho3wvm11eftjfxr2hk2ytult9l0xxaflydx9ozdcxzpt70p8wx31jma8o2hvrbse3wzhemmc8cestfnco726ml 1x \
-22a6jxd3glf9e35podsivq2n5gunogl67y42v2jlpue8vdc7qzxpiv881etuihkzvd7xi6e8e1nnx5524dt1cp51ov2yj8yab1sy3asjrap5 \
33xoi9hsupm8kgxamqzv6kpwom0ihxc8ywazuop45atcajk3cg02o97rqggstzn43y1midv9ezddazvu4h5t2ge3pu0fh2n2jnkp55i2cr6j 26 \
1kefer5mkiac0rmath8k8px3n96zugl55q4wcvlcd54sv5zm52xobov37hi7m02jbm56yk44iu68rns3g1hq53amsmw63xlb51adw9zu2pkw 0 27 \
-1numkjyol914dr2h6x7k3zppnmatb16sp7t36m4eyud8lnx45xqqtf23c8sqtphsrzy2u7v4bcfgfncxznkk52mymvxvxf6hmlcw2aur1jfbis205xc \
406adobx1yw3xjp6l9jlpi00bf9avunw8hsb5c104cu4r3snwni09pp4ud1b273otc7gcdojf1hqagwxyakq7adltnhit21qz4p7xfy03wqkmtanymn 23vuv 2z60w 4h5zuqseokd 1cf1w7p8q8zk \
@18,1 s7meze0qh58jymdh9zb4 @11,1 24owqfuys906pz3hti8fnjs33195aq3h9qz7r4 @r,1 5477a1omh1ohr335q52oowwcbkv5fcpzr2o0mh92j28 @k,1 \
2z2cc3iu7h2iyhe643k67rk75r9sl99h192cj73h1lpiodkbpt0y7o3nlrcy0qtgxpsblsrniedt76l2qai4a4bo2i3x7ksczc60hs @j,1 \
699lut4b25rzsznq9gx20qnis6r79gmn0gq63jyc2587u2bxwtaxnd8lf24ed27kdq0wzp7x1pa75eszdbawn544kat6daynzw0zalkd2jlpuzuo @f,1 \
bt7t92vmfpi9twjof1m3dox58q5br2e8zi35dl1szw1rxrvki4x7g06ggqgvdh21pnwkiad9m3o4k2oxz7oybetkhiq0yrsn8mw0rnwo5rg7ovjxn7wl79c \
brcv59qe6qdkp231kefp552gfg8d62vrsmremem50esyfbsgx3c8p22d2858mr9f0ht3rics285yhfjs0ogbtw84kd2hjetiyy6i0ruj4v3j7kf82gisdy0i923 \
wjft102hliwffrsca3nszzsed43xor35qh7caky3zo0w3ukewsie2x6any632li4wnzsfz0si4gn2ncy6jcl3wyrnjpbqn9ns7rosqa8guryeesx5cge6jhdr4rwyrk @85,6 -9d99fv 0 -1idr5 \
5yc1s 8zcrp @6z,3 @85,4 -1buozn @33,1 3upown @a,1 1pc1ft @6,1 @vi,6 @85,4 24al33 @g,1 @85,4 -olzgd0fwq0h u2wv2677m41 haoi130sjk0 0 3eiofvvojfkcpdt8b \
3gdcl6p43u73cl30g a7k1bnn1map245fox h9uqxxhkj6zgqxf28 8d53rpnqccy7fzv5 4z3dt2g05j04tn5s ldsbl5m67wowt1s4 @7,1 1ruo13 @91,1 @1g8,6 @14e,4 @1gk,4 v 1e q 2 \
7zc60n @85,5 ik3l @vi,2 lrh7p @85,8 4pj @v6,2 ik44v @7z,2 7n2cz @o,2 w4kkr @82,2 318ll @ks,2 5gmn 2z60w 7 rjqtr @7z,2 15s5st @f,2 2blg9p @85,d 4 pkjzv \
@tx,2 14kxvw 0 1e 5n9993 @10,2 1d0iyl @1o,1 1 @rh,2 15 2 @u0,2 @7d,1 0 an7pjx @8,1 -kslvd 0 180stx @16,1 z3axx 0 3udz @8,1 s55 @6,1 -61cat @4,1 o 9 @c,1 \
cys15j i -3ilhzg4t 402fgtf4 r 1iv7x0hdn 5k3dhcuzk 19 b5n62t4vvghotcjemaswlezqgklwhocvr 575alj9n2f08rgl1pl1oakz11cnj6pqi68 j 2qew4rjybdprf 268hrpds3wdxs s \
3p4hflt09lwu4s1pn 2fc4k6z8stb6fzn9c 1a -1bpqo73ivbeqnybvaq6luiwox1b269f317q4r9 3i5tnyt0wpa56hcht4cydvhhbfnz92qiruqkxs t 699mi7v520r4xcnaqdqdh \
1cv4q9jd9gjdtofm07yi0f8g 12 -n7escnq4s9ono8728 wtv6fyrxbzb5bz3i8n1 1b bek4kyfwx5dow1an63w4dnaoo1n8qyqianco2z1o5zcv9 \
16n9se5oyz023amy7gvdxckawhvl40xrny52nqkp5yw7hk 1k -cg4wbx0fg5oq3gain0g @6,1 13 -84ennv0xndxcvqr72sug0c8krj6czd3i80 5nj7alacw08a6xrb9xdk7ieiome7vy8prjft \
1c 2myps4bppg9dp9m4q7zaoxn5gvce9yo4gv7zggi2oyajexuym67e9duwc0 3y3ti4ittq93nmdpd6a5qscnycik2jm4hw6dtv497moc96mg9wuvkxhdvt 1l \
1deb9dkvvi2efi5uh9009kgoq5bhvguqyo @6,1 23 -591ri1ibxgzy9ls3fk3e6g2x6dycxe6p7gg0 0 1d -8snkty4v13e98orbsksmn524lgbgkar6fqrof28lk01q0jx3afci1g926qqyk6x91 \
1rpx6i0xlj664djnnxbyh1e97ayu06vem810io87y9akcox7mqf6fo055oydjo0g9s 1m -alctp1ffdhq4ipc8eeg0ptpivzldz3eec3wjr4 1r2f335bm5aobqhvoum60g38ctz9fyd7f7vofg5 24 \
-ajxlhyv5tdx16axdi041fvfacznk9zpzc6a2o0 0 1n 1kbksysfctpecf5rtbzvjequ67vxdudfgvifvlkln2udew2hxfri7iv8i3z46p6xggv8axwq8p1qz9jsktlu2q60gzjxlmicum8 \
3aeqcbns8rnxero9my02fib95d4flq8qrnsgvgkyg5c2sqnmxfsoob9gol7fv95e6rot262oac81b42d0myy5pzxzssgzjubml1 1w \
-2j71ytgmujntcv0w0pltxyutmiaptugx4stlsl16p1si59bqmxhhwk8lk4yc3m9nghk07zx8ntkux2h6vz2ghopow510i0r30g0 0 25 \
-nps3aa2t43z9niq1f5yh6o0x3npmqzai6hiij7dkwp1vnrvnlfeqvftcr9yy870n1hio2hgyt8pwnb6owbf6k4rynzdv7cw 0 1x \
-2aktak8tswmnoi2wnhiqt2hiad1mlw3y2fq1zjmafu9r6jhau45ix1g6v5am0c0ca26e3az1wmt0r9ltungd9tvny6zeljanvufaanx8h \
3av1r2gqhi4brh45fos36uak0sdlsaoby97me0bj3yfkpbbe10i52709kv27s3elmld5lhrnd2ytl541f6sulv9mv3r3g236btx48cb71 26 \
1y13a9hdhb5fco8jezhtphdbomwj2w8trr0u7k8o8zyi4j8rpgaahhafmuwy1m0kwb1mkhywo6o5x6luq2n6tak8ncmbu6kpkd7jf5qf4 0 27 \
-3nl7zj4ix3t673liiwgthn34yt8g5v61v7xwlnf0ngjbfxoq8hk6zj5ym5da78qzm5gunidi0egww8ld78lpgaf4wi5o4d6kq9uwlqufn27e2ku8 \
8iir1al2o010dpoy6rh0xahkr5bt9nlu637i3o5dq2hcfj7ul06nur3sbliq748iy0ggvmryce8zjv29elhmou3f8n1rfx4ft4xte71z8xn0ayx7 @1y,1 @23,1 l4gbfupy683 5yfnyt7a6eps \
@18,1 2ru3xgy5y0acc5l50tts @11,1 2dxrgnfmlxb2y57opbuiv57x8b4dz92jozmdc c9gxlm19b12qa5h5tyb634mmhtuu3okfyj5r04z ndimtapawi19qa6vdnmsng297gqm4zcz5nbpzfmgw \
@q,1 1ay18uh6cse7tgknzfqbcyn29qljshj3twcsoyccgdmtp4kuvohebirwwl6dzgb8em6rxmyqcuktxgmktm65r4muayn7w0ake2gw @j,1 \
5jwxwbqzwgqjujax1ge0oat1jumhwlefvjjyuwl9llrslotpscn38rvbtcsxdjyy3fg78axw0u1w3ix2ovjk6kpo0m31i9uo3zxnaphu2t4ow @f,1 \
p327ek8evjqhx63h5kv6btkadobqalram3xlorbqop3tvt80vniwpufc8q54ub62nj1vw6h4bv24s58ob1c80j5md3n3e6o9vzkw56p3sixhwnfoupds \
8byrqjr6drjfq8b0bphargt3et4obt2sl0sn540yih8j6au2uo0bcv45q7hrwdqfzqby8zm5b63ml5a3oly1d2z10dk0r1cq0dm0m1uyad9qmpxgxguuz67 \
lk9mdl3g1wkld8ahqysunf9xlw2pjrai3i49y2nq2kyjzfxian5aje1d99e9sh11aawcrdj06aio67fry7n0xir6u0adp7j9l55hm89nkuube8z3kkufxp3n9c0 @rx,4 -7d63ph @2r,1 -bxz6x9 \
@o,1 -2a0cql @4p,1 -1a1atb @4,1 @7e,4 -4zkkcx @c,1 -44hqh 9awbs 4i5pp @a,1 32mwpt @e,1 @rx,8 @74,2 @72,e 5p3s8pbw74uxzz1h 317bxj1utpmwsm0w @72,4 @6s,4 fv \
@rz,3 15 @72,5 b p 29 0 1 @11b,2 1m6cx9 @6b,2 @1nc,3 2uqrh @5h,1 2 1r7kh @12b,2 iv89 @f,1 @rx,4 kbo9 @72,2 11hzsf @5z,2 3dkrf 0 1 1sobt @9,2 6jgkd @6w,2 \
1b3av @x,1 b 18dah3 @6,2 18cww7 @6w,5 5b1 15v1h @rx,c 7 @ed,7 @n3,2 d @9,2 gjdgv1 0 1 1j 0 @n0,4 @1vz,h @3,3 q @82,2 j @n6,d @ae,3 @6,3 @2o,2 3 @9,2 \
@14z,2 1 7 @vc,2 qlj75 @3r,2 2acj7l @9,2 9 0 1 7 @r,3 @9e,3 @i,2 @u,4 @1ql,5 @16,4 @9,3 @1r,c 0 c @ql,a @i4,3 @ia,2 5 @6,2 2h @i,2 5ighln @6,2 7 @3i,2 3 \
@6,2 @qo,q 8etl4z @22,1 -2g9gzd 0 -dc4lx @2c,1 275t 16v7k 1eykj @4,1 ne1l 0 -5rqft @c,1 k 9 @c,1 avk635 i -1jcjsmkd 1cc9n1y8 r z46thv0ev g6t8k75me8 j \
55099zi7 3qdu6m3y8 s -eh0x2yi1 3lm4i1np69s t 15ow2ml6tw8j4vudgqb 4nw388t2f68mqffagb2 12 -2rgsk4too7gagw 2y5u2f7r2lznqz7 1k -ha5awt3vss5il1c \
1e4r756ns8du7qmb 13 -54023m8089m0ysoczkwsx87t401kw ajpfzntxtbw86q9metoyiabg86wokx 1l qlmu7bte86dbami4f9zxot6g7yi9s 3ikhbvxz9ryqq8r7gxwbi3fteqaw6z 23 \
-1humxgcz90z06zsjkueywtzydktpts 0 1d -5yd9fl5oqjljnp5wl2dfarkbyq0sana689 gmpwl1lgz6xi7fjyyoawhkjeyljkfud9wg 1m -i61liyv5o0xpxjjmecmdo9rn4n7g1hao \
3qpmmqgj4bgje9sskegupjx62dui3kbzj 24 -5f43sp2q59ns2gl7e4n1015ipt64419c 0 1n -f71ajowvhkxk7ik0yxtv0nc7ioy8borkfnnk0 m3mr7utu7iz5xirvx0yoom524wiepnjrv1lejh \
1w -tvmnjcowxq9m665t7l3cdsxqyykru4k5hssk0w 1uaw9nkhimkxhskbnr2w21uf6epj84ynbl4s7mf 25 -a9aej9j84lgmmpat372qwa8s9i1imrxr5mze88 @6,1 1x \
-hu9m3yi6s3atbpniydmqq2u6yauy5p85cq3kugib05o5yoki k94dcbzfgl0qo6sef9cbqjcow2njnqe4rwhqoyj83xz0vkyz 26 2quru3s6bi8i09u6mlaezwqsa4hgphp5ktpaf1vm89o6kg00 \
2w5rmbzx2dae3geccgrh3sh8p5isithg3zhyo4xlq9zuzda5 27 -4f8psbeqyo5estfb473evng5i6e7is6ii0wyuiman1hv6lwglyib3eo \
9cqt7one3ebqqw5790w67whetptmmk1eeycrxoydpn5i7seyv7fghzv 26b8f1 @4k,1 7k4mf6z 18yx7s3vm7i8 @15,1 7mdnkfd1k1jmns3k @14,1 3xq8n18swpxnl7t2ao3kq8m3iudrpq8 \
@u,1 9t8ax48xfopdszbpdhee3eldt70uk4khfo @n,1 1wrfjngpyfafjn08oqns8o21cg38ugecuc7u5dz4 @j,1 2byf463gij585g8w5engrldncgaizki8y7fda8jw0sobu6sveo @f,1 \
n2xf74vivi1cv0gmjln9764l6wdk564nfg6djm8capsg6a2nnxe7rwfrklc gz76eqgsin5fnt2cwj4q1wwwplz1s06ir98ahvr4epu7ou5k4h7ubloautl0z \
13z46macaal8wimkhxsgekhq7idrn3jd2x3wlfiji1z9bklpwjinzg9fvt6o4ls1eo fv m8 0 @1yn,3 2iokbx @2j,1 -8g2jt @q,1 3nt9q3 @122,3 0 @138,3 9cka5x 0 5b7p7l 0 \
94njvx @c,1 6zkp @1dp,3 gj9c1 @69,1 @bb,4 fbgpsx @1yn,3 -88wiwb @4,1 @1mx,8 23xt2kc60vmh7td 113fl4a8v42xssg @1mx,2 wgdfed @ch,3 @bb,6 @27p,8 1a 2 5wle09 \
@27g,4 6 16zxwp @27m,8 3jcp3 @72,2 f160f @c,2 30i6t 0 1 1be73 @1nl,2 rmkc5 @c,2 rmkib 0 7 gr73z 0 4 lmrfn @i,2 haz3b @27s,2 @ia,c @6h,3 32jb4n 0 1 dgu5sv \
@c,3 @pr,7 18 @r,7 @7b,2 @1ut,3 p @85,2 gjdgsh @l,2 4 @bh,3 @8n,6 @7q,7 w @1zw,6 6 0 1 2prnfh 0 1 dtlthl 0 @aq,4 @29d,b 3bnrzt @2q,1 -1gaprj @34,1 6yykj \
@55,1 d2nr7 @6,1 4h3l1 @6,1 fdyf @4,1 -5r1un @k1,3 yusun j0txpl i -1vf46wur 1ygevir4 r nvygldnrjz 359b66skxhc 19 nscc834lmdxhr0xo7g5vwz24aa9p3 \
uqyfgzg93x3bvru6js4hq4qyfd44xs j 25jobddy2fklf 123vwdb0oybcg s 1myayj3lcgrrz3095 sczcllkx0ziij6rk 1a -6tpenrjmci9lieokhptwpilrncjpwyfgpxr \
gmq5ob1tbaxt9hp8r1loltxpgl7rjikux34 t 1nefpfq0l4j6r3owm2bijb 7gr3zuopotf8byns58az1kw 12 -1tsiaphwivlrfn21vi8 1qp0ctl60zh9fjk566o7 1b \
7c8vbsfnd7opv13mte2e93aqyv844z9hhrccomnuor rd0mqgdxvqdgmtpc9csj19tc2b4ybvcjw67j7unyb4 1k -ok191oce7slpkox02dc @6,1 13 \
-14727kil5bhw6dpcth7bd9r10t4k4vgn0u8 jhefri50crmssy33w71b7qwrxva51l4khwp 1c 1id0yiejgyqiphijcntiz5b7wrvjy5bxhzsg9xr7k7jxos7pzvd6vc \
2a9hfd3gxsutyuxn1vsa15ej5m9oflktpkv4yhy960xnlstc08tme1 1l 717t13bahoun7v0gc9ttul09bdioqvfl6o @6,1 23 -hnyho6o5dad04wklkc37j0v0yyk8ov8zz0g 0 1d \
-80n6dquriupmozpyrqmhjf8kr5ae51yq9pkpktrbebgwzqfrlsld3msubjoiqx 2c60cqp6h5uaxj3x7lu9096j9bt21fw0oxiabmblnp2ev8qb0vbhjwrfinmytgw 1m \
-xqka6rpo8cb5ou2wimvac2rbvr9qwdbatyr6rk0 5cus5lxm09au5qpyhvolq9b0h7ms58w0j1qnefkb 24 -119oji7h8uyeq9cpsqn5ibd3teu24zxlzcc5dr7k 0 1n \
6lnlugg5k65vnq7atvthbc3h526dc2oeo4ckc35q0rkg3j2je6ezwaf65n4gh6vy5y0g43zbjh65c3610c3v1keaz6yo \
ef1iuhj5oy7kkxwkxdpf69i2zzvf7mqj70eb06qbvxjkvzg7d98itnqobu5l9dsrqdfpvm2kq796gyix3yv41nrytfnz 1w \
-b20jycbk40uuuup67z4jvcg3auv9ye5y1q9mfrtp4y8ms3d8as81s1t6265bc7m0yo0lrhg3bwjreeksoweq3e97bj0g 0 25 \
-5soahxearhonwyawvdfvkh20nktcq1wgalkg4rjb8tjihlx0crvtgsj2awomv1hy6mhln2rhn4inv4yhi20iymlfk 0 1x \
-32k5fzzd3li0aybhtkixh6trr558dtx9esabs7kcwj93lrsad0livcspx1upvh4csafg0av2qvp39nqoi9rp3axq032jucvkqpa \
43sro4h0obsd0bvvfksrx4fl0z013spkt3273j27tllf6quamlv2c2uqmcc9qbbmg48tkgch9eg4231zzfmgzg6qj9fv1c795oz 26 \
2xapa5u2kgjbmlcgyt9u56ao6owqckqzdsiecft0o2ppa41ymzva7sj21e6jn5fwqruwq7cuf0jtmifg3pj11ujxacp881q91xc 0 27 \
-2i858g7asrbscmrmg81iwa8wheyard5bfhu0k7qhyevr97ibz8707a3wt2uiovzfmrpnkldbl299zh6eqmxtsriyfgesabw70cb4z4dfk0 \
5ecyndjd2zmey49el4ucpahm1gz4nuyyxincgypvlekrkohtjz8843fff1ad61pd86nsy2rnq8x0ask80ju9elyzp500oaq7uorbe7jvs5 @1y,1 @23,1 h5cjyscwtub 8qlv16ve505c @18,1 \
6r59vtru5bv57c277gu8 @11,1 8r3nzidf02edk194gt4fafoj7jqa8ce5301s @u,1 8y7w2rsi97e6pk80oko0ii686f4n1pkmd70kax0cg \
1794kjglh2umpqtpqs549isi8zzm9mw7ll16x0k6znsmqnycm3rpkgz80zigrs5eb74b5mu7q6lrjevkrbwlc4zbwgazx \
ktzkwduenu2h12hiso8yccvxpjghj473alc20tdml6fikfevtpybq3czl4j5hujotko0nakbydrhw5gtmdhhhnl802jnk @j,1 \
4kb5rqwp456up43b3ludy7l8oa28x3dzaaan5i66oe269i2sgxsg8qes7horvwa4q3l6f65i1h6mntcntdn06rzsncgxtshgesycem8 @f,1 \
flgcp1zce48w8ouzrw9h6jyexalqxhwo3sl67u48di7ex54e1c7th9t4hlivmez685j1d2ei15okdx4imuzjxfiab8cfdchw5w140m57dww4qo \
85vxepj384sohxcdi2fb3hmym6lgwejj17jch9rlwe75wcl4mece0ft6ovs3xli19tzu7fr6540cvmuyplukk43kc0e0kvkifnaj800g3rfpv5aw5 \
kibtj1zk6x3wvxbmqdgg7uvl9z3enelkwaucbknnkrhth3edwy4hkian6crnquw14fskxynqljvmd14wt5vb50xltame7nz7id7rmgotw9horm4k711j4 @8q,6 @27d,2 -t1sep @e3,1 2bx0n \
@8q,7 @1by,2 11qp1 @4,1 b2cecz 0 @8q,4 0 @k1,5 1pb183 @6o,1 @8q,4 @1by,8 7crdzraznygjsex 48x7m1r9ahtdgsg @1by,2 6sd9zd @28j,3 @r5,4 fv m8 e p @8,4 1n 2s \
18 2 3q6qbl @r3,5 7pjwx @q,1 3 90o1zt @88,2 l @1c,1 @jy,4 8qfc1 @9,2 14ol27 0 1 bhy2n 0 1 1tuvx @kg,2 ji95h @u,2 9r4jp @kj,2 pyac7 @qx,2 26zerz 0 1 jqtv3 \
@1mi,3 @1bv,d 6 @7e,3 3 0 1 3ved3t 0 1 cnz3tj 0 @17v,5 @o,7 15 @1vk,3 @c,3 9 0 1 gjdgwk 0 1 i 0 @1m0,7 @1i,8 @2gc,4 5 0 1 gjdgxd @o,5 @i,5 9ldt27 @2n,1 \
-1ngkd tro8w 2mj4zt @4,1 6khm9 @5l,1 5h61 9awbs 7cap @8q,1 -ddgdh @8k,3 @c,1 nkqfoc i -pzkxirf 17nqad28 r 1rhnoocy0p75 3lyu5zn5cxz4 19 \
3tyupa8q1ushb6sn1ac64b6zbcx349 247rweyaz2wc8g4idppdjm85gk93f28 j azxggmy3w7xo9 88161tk516kl4 s 1j2wskq7tmo9gm8eqx oh90hk75xmmr88yrk 1a \
-79p5838ysu8t4blzns5u50ya9cz9hoq3xc6r ecs97v6xm0izi9ehz32dlxcagjxjjazv2h34 t hk2ve53dsj1du71h13412r 1c6h7ez24gk4i41fkzmhx43k 12 -1jln7ikq3ulr36lasxs \
f68hff8594eqpvlnbkx 1b 5tdlal2ket1ntjc27caxlcx2seq4seqokteok27n9 dtig59373xmiburhbd49agcyaprkpukis8ntzsksg 1k -6gbil7lcqhcbih22q6g @6,1 13 \
-1uag5w9rfo6y9t75wkzl5fjv6obyei8pj01s 1w5n7xkkgyyy6ikwp9khao8cfsh0hqmhv7hgz 1c 3ybark1m8di7ds5tsqyafj0gxsme07dzzwjh6t4layj7p8cpuxvuuo0 \
7zrvoa1upsg0zawmd3jqq94vb5zcxct87qyw38yyuhmjadcdv6p24jn 1l e2eb1h7xpzyzwjal7a425d4mhesuojrbwg0 @6,1 23 -1dpe85i6epbmrrxw9bul41yb26asd7ifzls00 0 1d \
-ki72otu06jt3gtxmyn23gy8garrccw92mqfqpuzp9af4f5nymgtd6lik4woqyfo 30kizc7ka7s2qnzzo34tq77jixh7r6b7ij2rwio3xbahchkd8o2sj1qz646w3lrb 1m \
-nggivl7982vfg9p3j9gi01wx5f921ceutndstvz0g 32kc83pz17rpq0tzqemdq5gtdljtn475l4a4jg70zb 24 -81eeaj5qui0saezt4wthep99mzsyhkewpybo7pc00 0 1n \
bnk6ek0oozhshvtryernx9yjicaub1pqszkcy8us2dpqvu1hg4ms96yzud2h6z22wz1jbxv0679x1p616482n9l7etmark \
to17j900ewkjjot25epuomlohkk1j3v69ceigoe2dk1ory46n01dbukmgs3585w5kcrc2ctrcu7dqwgho0xmcogd67dnrp 1w \
-l4znzpnp17atvlrhetblv8kklej63qq0zv3tquq78cst91vp3w6pz9v0m4ckbch5z2z7qdkvsy4zppw6b0faveell7fx1c 0 25 \
-7mp3lag2kokckprzbdq3xczdfcmk873uxr44lzucg3tjw6hqfih9i5jk7d27e57d9r2acxbxtlr360jydmt3wndfksg 0 1x \
-2xbspgdobaxaag1wc70cm1hnl74qh77m972g5xo7eqhzyz8pom8uehpbmrtpq1jg5v7kq88p79wg2fm22ppv078fopn08gke5tkrjz \
41cl0hf49f8z1x3f8v6lwn0pmjxcw7kofjxvqgfus1t0rtruu970uhxdpuzbxt1u4cgnnxi8sldjvzjtjajo3si8469k53edvtqulx 26 \
2k4l05iphr1zjx80bcrfru3ivskr3yh8w5hkhreo6qhpxbg5asszkafb3x8mh8hyz0inbah7xivvbf7os6uon34225qloc959n9jb4 0 27 \
-17wgipyxk6a0qqjkk0znbclxuesy9is0lu978lpytc6yw7yhlvml538ux0fw3u1fet77hiqk74hf0gc9g4yywgvixie4vuatmgtzv32tv8fy8 \
2o81n8jcypdstkh2a6of4n9drr6cyg2mg3qrd41oe9je2f2jarnycv1xh30p7lkke47qsa46o4341uzu83r8kf1h4loo5vg7jxo2kgeqmpkzj 16fpzf @25,1 1haag61gqupb lnt0zxuw5nuo \
@18,1 2mfvvvr1f46ncltp8j5s @11,1 fow18k0kywgxtv6zadknk7l6ex0cf6oyzwlj4 @u,1 2lxkenuou2xjpqhn2kda9cirmt3y69y8zpcrmyi23uo @q,1 \
bxz0wo6agb48eh3s44d4c33w78bkyvaewjcwa5x4ef3d01h9mjn9ulb1dod9h7i0ok6ayagvm02lwvmluou864i2lcnbabk @j,1 \
69ef2dg0u1vch5tqb3as0pgr73b5kwnw6ey4o537zbllh5uxnjwvku0enlx58yog6isyj55gnoq2qtlmgu1hn98z2f0jkf6s53t6lebt34 @f,1 \
7o2ogjclr2u1fka0832qo5jimiitgw0lon7p4qkn8kdmrngs3pilztdfbhqdgia7u4h8ddt07vkvxnsiuglcxvxzucannhj83ju3nofok2skr73pc \
7t2qmjhquvcjoppilwuql9wz8bvda8cj9xguiukrql4ijcm5ev2hruyhtqvfpef28ff45tpgyk4pmbn48dqmd79xaswbcutq8093o75w406s1yq27erv \
kb2710bj532mq7387x6mttgmrfda302bkf7w0tl0ihyurug5qnv0iip6pxjygioomfr316j6pe270uwlq9he9xw7m8eon4bwsc71zs2sz4i4gbdszb38mfwg @1v5,8 -2ulqad 0 1749kr 0 @zn,4 \
-mfagd @69,1 -267t69 @68,1 ct7dl @3b,1 glsc5 ntc74 @8e,2 @8m,2 0 @zn,5 @8k,e 1htonmebdpzej8zx @2fx,3 @8k,2 @zn,8 15 2s fv m8 @sl,4 3e 0 15 @1i,1 2 649935 \
@of,2 4h @7q,2 mvy0v 0 2 dt0ld @82,2 1brgv @1ki,5 bbv @1vq,2 1tdbs5 @8q,2 3wian 0 1 7aczj 0 1 3coyb @h7,2 6pe0h @o,1 b o2m4l @6,2 2oakab @i,2 1p 0 1 \
1brfh @1c,2 @1v8,d @ze,2 4 0 @1u2,4 g3a6g g3a6r 1 8w @c,2 8 @1u2,2 a @6,2 2 @6,2 @1u2,3 @1ut,3 @108,3 @1u8,t @3,f i 3 gjdgxt b @o,i @1u,6 3 @9w,5 @1xz,4 \
2d1x9z 1 9 @13,1 1 2 @6,2 n @6,2 6 @c,3 1i4hwj 1 2 2ujw1 1 gjdfvz @c,2 cc 0 1 6 vc2sb 1 4 19sq85 1 u @c,2 k 0 @x,4 1 @r,2 8 @c,2 @1c,3 6 @6,2 5 @1r,5 \
@3,3 3 @3,5 @dt,4 @2o,h 5 0 1 8 0 1 f 0 1 v 0 1 e @1i,2 3w6 @1i,2 gjdcpv 0 1 b @1x,2 @2u,3 2 @2u,3 @6,2 a @26,8 @23,c @1r,6 @3,9 @69,t 3231gd @92,1 \
-2nz17b @91,1 -q7twt 0 zcc89 0 5kkv @aa,1 9jkf @8,1 -62xjh 0 k 9 @c,1 tt98nk i -4yma40ij 3oi12gow r 7o47idc9bb 4xhw5ix61vk j jjobz6ip ke9ner8m8 s \
-vok2boj8rbl 3sm3ipqzwut8g t 4i7yxnj8rr1hkmn045b rplpdd0vermtskje728 12 -hjc98kjdas241s 3d0j7f4yahfrix21 1k -155gi27223hil0cg 0 13 \
-1kqca4l0r6rf68yvahbed8xzo6qx34",
  "en7rp9k34pja2ghr13psgm2i0ecwd45 1l 3cabol9c48tq9v1ptzd5acop1vks3cw 0 23 -cz3315oy0tfqy7zt25zr7iyt4q5atc v0ggb5f09z0lbk3ph5r33eyxwlxo2d 1d \
-54cr56zskzphy96f7f9yn394iv4qvs5nfo8 cpb7qkto5eqpuqrvjq335e53a3ucb153h0j 1m -1ozps921k65xawf1rt50zund7uuvf7bnu9s 0 24 -fcwlt01mj9d1amx01yoxc91puol2w5tn9c \
0 1n -lbscio4rzzmjscjm7x3hbj32ugh499nq72of0g 2nhnl6uzea8jb0atfu322yty45f1ewo555q1hgzf 1w -2kksld9usx98d94cc5aszq2eo627nqwyowjkttr1 \
5azb6dpyskh2m0lmvo645xnw8au2ttcaabg2yxyu 25 -v4s1ob8w5sqjbebwyoujwbpfej4e83orcbdp65b 1rnrq4knlitovc77mk21dz7yqrm0xxs3fftcznbm 1x \
-j8sp64h7dm7op8hsotazbda3wq82chwiabustt8hvu83t69mr nq3ikp1h9rm2hqowqy6tovvxcmi7si4un1f4d2jnae5jra5ij 26 lezdmw5t5tuexz9va9uwgzn0454ig9qg7ai6ba3gihhrzh1c0 \
0 27 -4rz353mkgxgnnbotblzvvukm2evd0nrv7p6f7bbafvr7ut4jci2xmb6ux bljss5e06nqxthdhu4elwijlkbal8w4f1bzrbot3vthx9atp97xgfnq4z 1v2tsh @do,1 4l7kkf4n \
re3emp49mfb4 @18,1 aesq1v37bdgy14ow @14,1 57567qqjzbvu7tu1hls6xafyjrn8f5z4 @x,1 3d3lccusjz5hq8g8tsggu7agwvogi5trbx3wg @q,1 \
2x1jqk2l9r1d9mj19u4bwoy3gvbn5xtk7pohgp2ww @j,1 28lyrruhkzlpzzl9ef199jdcnnvtsb5naombcfn6xvsebdjgqo0 @f,1 \
u1i79qpyulzqns91udj2ez0stb30n4w3sx2w5tqill528uqbwgqem3d4kf9xc 11uog5jxwwf0clf4c9ory7w99v8jl47sei27yvmgbtxv3ru80347iqj0l8uaeuawn \
2g4ckd1hmtozwg1zd3760gvyu5hsbx76ox1zv59o8ypwzpfuzjzlaaglpwq6tyx3wbrwg @2un,6 @w0,2 -1ptwox @4,1 25mjs7 @2v,1 @nm,4 @w0,4 mv243 @12,1 9rkkjx @g,1 @17b,4 \
u1umn @8,1 @eu,2 @es,2 8c8l7z @c,1 -5sf2x5 0 @2ix,a az824fjawif8kbt @2ix,3 455tp3 @o,1 @eg,4 @29v,6 @a,4 1n 2s 2g 0 @12t,2 2 aevdqd @eq,2 @1z8,2 3 1 0 3 \
1idckt @w6,7 @344,3 2 elobj @13t,2 gh5yl @eb,2 x9r3v 0 1 3gb5x @14e,2 6wmjf @ny,2 8adb 7fx28 4 1f2xjv @fk,2 2u4mjz @13w,4 3 @eq,b 2 @mp,3 efonac 0 1 \
23otmr 0 @321,i @3,c z @2a4,9 @my,4 @1fy,2 w @f,2 cdx1c1 0 1 1dth5y @fn,2 1 @g8,2 g @g8,3 @b2,5 @r,4 @g5,1a h @1q6,6 6 0 1 m 0 1 gjdfdg 0 1 1hd 0 1 w 0 \
@2m3,4 @i,3 @c2,6 @bt,12 @3,3 dbsrcn @65,1 -1n0qut @64,1 19fw2x @4,1 2nj7tl @2be,3 0 0 -78vw3 @1c1,2 9 f5aoz 9tx4lo i -8g065wcn 7a5veps0 r u7eiebcxln \
4vlg5mkcjk0 19 1cadvznk4ao3k410qrop95liv7nz 2bhpgb2ocsantrrucc2jne8pzklxc j 6rv1jwm0qt16d 2rx4zr3vy19hc s 3x3e1tw26vhfgo35 1uxck8bl8gecogao 1a \
-btrwm3h3a0bwjnwh0x92kajki5m23uma5 vtlae1rr4sk8t2l6c3kpajkq474x8li9s t 1sv5njzod4qwf2m0hp55 14kyb7kwypd5hv34ron237xk 1b \
ip6rc6k74f6yj84ti18pclahzh4oc7lhej7s7ped 2w741f55zyqlgwp1w35wpwx7ysuwxwi7v7y7dwgq5 1k -1411b46owsz36m54wiyo 312570v551tdznfdrdf5 1c \
1jfyvg6oj3y0qgawpkckw59f5m86e9w6f5ejssgdms7ypo4b6epa8 2cwcw3gw975of3btts425slwo9vqak7n16ltrx0fb9afi5cy60pxb 1l 2dy7yjdu8ddj3zg3jih5ejs6uf4selfk \
knz8bt8cyjgu4ioxcnvii2vdya89lf438ln 23 -j8c26ftv3ecn2m1qcwdl2xfay1cjv9i7cao 0 1n \
3m76iawh1xjostzsaq0tic7ytjkj6b58n0073uta3pulhtoo47f0gudw2sf70russzj96kgh9kx1nwo8q4ruo \
7awrb2tpw3l0a29ima7ia6to8bivvr0s20fdpo8zhdt2ga74wqxa5t9z4s3ipk7mk6kvvbvlf4h4giq0n2n4v 1w \
-5qmovyv9umqspcxq1c85ycd1mke3c026j46pf4tfyejai20jn3kq634iuauvyxfqpmtuiuadg9sfevadd4d1c 0 25 \
-2czvxy48nin26inp6u2wraewiw5nsh1044s5tr6p2tnp9qm8exq0lbvqq5uayjtj79680svqzcnyt7kzk0 0 1x \
-12o5kex0860d75y4xld5kk7l4447wo5eskbifqgzxbd1a3afy7j1bx1q56w2nxq20zfhdp6botpz89v0oi9fkx6pu5kzl \
1iaocrnnakm9ateh8jc4rgbo2g0sdvxfi38cdwj2axt0jkbf15c49gzx63bydqripqh11izincvqjc9ctlbt545ahsddm 26 \
jgrqwmq3h596co66w69skwozc9vzsibbrup5nwds0m9bcokts4astl7rzhlfklxlwx1cjntmswmrntnh9ovaz6pt02yo \
r5c6dttnab4nep8m9o2dq5u180e6xypr1m66y9j5gwi9s5piko24qhyl1nz6vdrcv8iirhrbofv9o4oesnwkk2n8w6ot 27 \
-1q5bxwouvrj4spww8txphkamebiqi790lmc07w1dtwlxqs3pu7x19jdeelqxrgdgqvpsqjvj6vy5wkdumifzftmhcwl8mvhuo000 \
3rn4x9oci9t6lfxqh8cii0dltsespwyevls1shdmzoqjg8vg7we5njstkon9jxu4t93bu6cw99dkt8ci6u02jcxw2ud1qmyit3u1 1h3639 tro8w 3qw4xv71q5b 1i72biiq3da8 @w,1 \
5o0gfkw98vb6nlxtrh1c @s,1 7m2cdh95p3wiu9gbmnppqphvz9rflj5gh9ts @84,2 @q,1 \
2upleea2i01wmqyppobpr64lrpmd6omz86me4h54au172nxos134obp3xf0n0lhdxx029xr7ox9fahiyicfv9c @g,1 \
rqqed1f333qcfspamsuib1bm4tl94x194mrkwdthr0dycqk14gayunucezq92u67vcq9izbukzpd7pag7klpk3kb44u65rls @f,1 \
bgiproblw2tlw1citx8u87o4fz1g2hnbtmsucgfa9wdyr4usotzqs9r4jszgg7xkpv5370zt1gq95rx6iof69v3y3ffoub3yufpn0g00 \
2tsu06kwpd0dp8ugnho12of9htt756gy9z3mqf1aq2sgkbzu6v40uymqj5mviarmywcgvng4rd6nwt2b0ioae8isyd5jtek44hxfk6a3v25 \
75my1z7hfc3djfxa8vglt08huasqykjwmgp1orhxc3gid1ztnoatsfj9kcaf56l3wtz3mm6lp6h8fogc9xlyj014cbtie7197kszd95459muav4 @36g,8 -83t50v 0 cvvfh @bt,7 @z3,2 -1b2rfb \
@4,1 6637uh @bt,5 0 1 @bt,4 zhlxd @a3,1 @bt,1 @2b1,b 1r42yp6urj5m1riv @qj,3 ryifxh @w,1 @bj,4 @2uq,6 @181,4 1n 2s 1j 2 8f7o3z @3fi,5 nhyir @16,1 3 6k0eqn \
0 1 g6kpj @c,1 6 2qpz5 0 @f,3 4 279in @c2,2 17qfhz @o,2 cqmhh 0 1 37szx @bq,2 1nlnpx @9,2 1nloqb 0 7 rzqip 0 4 28uqy7 0 1 832px @f,1 2 g6kmr @36g,d 5 \
@yi,6 d 0 1 gjdgtp 0 1 2v 0 1 c @82,5 @7t,h y @9,6 @o,3 i 0 1 2dherx 0 1 e5w24h 0 @d5,4 6 @98,8 @19,e s 466oyq @an,2 cd6ryu @o,d ar0g4v @38,1 -10dwb ilsnk \
k7t0f @fh,1 rgbl7 @4k,1 11975 @5u,1 -14qxx @a,1 -teuwh 0 q 9 k7t0f 575a18 i -4w67fb33 80t19fwg r 1m1hsvpidfg7 2zgtu8yef3ls 10 -43xb705umj bxvbcztloef4 19 \
ck7o8sof3t81jt0jb3a8qe6abj51c9 7032jc6pmnfxhutbrb67zel4p8zery8 j qpvjpqjtbttj jqhgurc2srbk s 3tfj23md6rmkya6gb 1fen7uswvppn36wzk 11 -1a5opgishksyno83 \
154ikon4pddb9r4sg 1a -8z3wfyvpbpgaelycwhe83nwmyi4relhxxwx h85c6lc0sgai4dxlvol1y3636xx9bkkv75s t -120txvvjp8oha8lzcbrh4l5 1sd22wwr4dkv6ioc3o2wdfvk 12 \
-ggqfgume75tgt8290nf9ypn 75g8bnn0hibgq2pceoblhri8 1b ggo2ccm2elhh9k47eiaco8jiirxl29sp0anhei3box 11qrvn38yr41sp60llwccrt9x33kht5aim6m5glq1b4 1k \
-ihzopvpquv61h40w70g 178pg76yjpsuag52dnoh 13 glx9v6zxs3xswo7eby04srna60h3e0s1issj eliveznscjbj6i8b2rxmhkt4wl5l2cijxgf9g 1c \
507m9a57s7ppp9td9wc5d72xycd5gjif9fhutkhe4wntcm1f00bojq0 feq0b53f7fmktzqeqaq2gpbv53utic61wx01gc9rh6y5y5kk7pdnl6p 1l -mx8dyumyvvxgd7sov1alc6vc8dhez7lqlfk \
3ndpuqwy34tvsmk2rozeme7a85ae9l4mzd3td 23 -26z6xxrevzca3pumjs1uukxz40bkqob55i7ls 0 1d -lsbty561531inu536om941i3k2twgz2o5ix3htriqbwnea53n7o0p6atxmslr7awr2p \
1c8qcwdnh55cdt1k2xlv862phbx8mecpe57qdzlrhz0he0zxepn0qllrfhu7op711z17 1m -cm7su4od4web4i6f0fnrjelkze75eyohogmcfyphcbqoskmo \
2a9klv5gnyt4u2ng2jmglcj7rdur6cs4c9sd6d482zwjcrczz 24 cslu5iz0p2f1qf1gqw8fmjs2ans1hva7zoe0kn07p7m5731s 0 1n \
1lf0d7ajllnoyxl83c4yg7mbbxfrfcexpnvpneiiybxs49ongl97dkx1z5emy7kvd5d96yn96lg3nphi8wb46gd8dhndm8srz01s \
40zdzlo0ossttkgf6dtymp75msomsww0a70pyhsfiwsvkoqecmcpm4gr3itsi3n0sw319q3n4iwf8wyndqke9lw9m32xx754hyid 1w \
-5rfavyiwldt16vgynd245plus5qsqhtrwge4f8stgvw1jb3t3biiue5rqmcdsetyphvi55n6p7kbzi36lnuqsewnuoknpvj3bxbls \
85zrd6xpeaeggyhary1r813if85y8mowko8gmy2nhcik0y5j3lbrxv1yy56espdoml25kpxdw6bqx2u9euvcxhefhs8ysbhe4ez8d 25 \
-1q6zeaz24qqzff5n4joyn7dneg5wnptcjb3d3cxd8owe7mdl9y3jwhyz5zrixzj5dd7sug7vpd7txcnnzips2cz3kqobg7k8ow 0 1x \
-d604zi0c8wk630rwu9ldso81couiwu9uegr76vb9wloyvitccrf8qpbmj1nr6am42sghbr1j9j4k74dfd04jbckgqg3dwz10ur0hhol1a9v \
itwt3j681zk16oo7n6tb6c8j4vkhi0z16hfvd0q02ich6utwrarhpxj8nuzqkd35ugpt3gojb61wdevx1yl5k32w7eakyns3ucd7itlcrei 26 \
5ss1mk7bvls5acmt6mjeqzwwbg6c1fmoszo8yv3f1owfwuieay74hxnmler4dn4fdjavvk7pvmdbbam5p4rv4eiyxuhy7dssc1q8wihzvvs \
9eyejrl40zs0lcc3tlenl649kfs8r0hil8pxoid01968lfeydndquyrmbxhva6jkx8cwjqc9nl0y6pfyizaks1jg3p5ahbw1x66lresodp9 27 \
-16h9pydfkzt0wyxqavecsd6mx3pg2s39v6wo6hji0wf16bt6r86mpe9hd3ay8xmvi1wrwx3xw132pukigu51jx61xz9b9tr2s5pqafuoq8v8w9ka7dcg \
2pq9z591m27ey6u8vjgxs84jivv2rn5ef2bgulvo0k8sbntx5sfkx8r6hmrfark40a7h1olnbdna38lpug7vz6b4k0ohgipea0pffco5v62ec7vovpc5 1asbib @5w,1 cflsz7v0bmz 4ry4jlj1gykg \
@18,1 6zugeo2t9gih0iqab4zk @11,1 eo8kui6axpfzskdl7ul7dk4yhm7ixg140zn5s @u,1 237ppe5cqqcof1ar91qkxwl5musqeotnmelu4erjigw7kllb0g \
ohza3kt46v7devfwbu59o3aj9ohupw2pq0pdwu7yg1jo2uglarzbtl5wufj8e451vr6gq5s5oiz8r8is8km2sg7ahcqwcyg6d8xp3 \
8vx66gqiyihtw4mbjuf79jgfb8yn89zrfg10bxcwte0fbu22myqa9unvecbzwssbcs77awxm5j5dii73nj9fvb8097oq96kgq0r668 @g,1 \
far8etzo6shd4b12wkfv9204porhi3nmmdhch4uzbsarxa0rrixhkow84m3jt0flj4s0s64qlq9njt9d0vd63q8e4vm9dwzjsr0ppjw3an2hbls @f,1 \
823z193othyj4pypbtk0fg50e9s24y2ghh0xfgg9cyo5o2o82fg3618esboc11299a0k295cyt761g350qtt6deqrqcx724cicp9hx5f2zkrf0o3xtiubcw0 \
7w29brr0cll3r6t8b5m1z0ey3psqf8zzwgdywxwm99po4dybbrg6etyk2taonxq854i4j0hdzkyibzm7kigbladnc3wf2adac4lx35pob9b48l0mexk99sbt213 \
kmi7x71o9hpz3htahppp9gc7ohx61kvfcn83jh2icm81rt717l47i80ddz4qcjfdnqbe2ozwuka5kfws1wbtsm4vzoppvotn5w7qq9hag07azda7p6xdeu7hrwbxfy8 @106,4 -az3um7 @2x,1 \
-1tks3 4rgu8 -1zx8ep @4,1 5ljjz tro8w @106,4 @2vb,4 vgsjr @7m,1 d8o82n @2vb,7 @9l,2 @9p,2 @9n,e 1irviph0vukl3vc9 @9n,5 @9d,4 @lg,4 j 1e @190,4 15 2s 2a 0 \
@1p6,2 2 80i9un @8t,2 d @33j,2 2cah1 0 2 h7gqn @9,2 3049h @106,5 159ud @9,2 ywmyt 0 1 ajuj @lj,2 16w0f @9w,2 b1ea1 @c,2 33rn 4ng5w b 17wxtv @ld,2 17wukt 0 \
1 @1po,3 3046p @9n,d 7 @2rt,7 @2s8,3 0 1 v @c,2 gjdgv7 0 @3dx,4 @2vw,3 @2sn,k p @j7,2 m @92,c @wf,f k 0 1 2p 0 1 690byu 0 1 aad4sm 0 1 11 0 @2j3,4 9 @an,5 \
@jy,h d @1u,c @1r,6 b 0 1 1b 0 1 gjdgqp 0 1 3s @20,5 8 @1i,e @ky,h 2k7jqj @5h,1 -17o8e5 @5s,1 -ikd2j @4,1 2nk0j @68,1 nl3j @6,1 1xa9 @4,1 -b2hj tro8w k 9 \
@c,1 a02usi i -3j41u745 334vq4o0 r 182vyl8dd h5f495xc0 j zk3cdwvd h91d6sk4w s -1cjv43k86qut cu6qxut2zbt34 t 6h0sm4q5c89bjdvvlmuj 139sz2zvats38mybj7c3k 12 \
-bavu2x11u1p8w lddwps299fkmyn 1k -8d35xpbk05q72w 0 13 -2cvpwpy0m93zcpy90clzrenr76l2m03k bli5z96g9s8hfv8w6w3bneh5c53x6eykh 1l \
1s2m2evzsfelt27t9kl271pro4e6p8v0g 0 23 -5bf5h4d18lc65tofhe4suq5l0ohtvw45c 0 1d -danugjt6iwhr1p5gnlb6bx8uvohseppfqosk5 \
x7s6lakshlv2sjs1f4720cekfe8whx0gsw84f 1m -5kiu16u3yzlzscokrs5uicwmjjsdgufj4x88w 0 24 -dibiqpsxbpojsywn6k24di3pig6n7b9zt728 \
b2le73ixhvacxilch1eco44ut4qytz05lmqph 1n -19z97e6kfohwponqpz8o545xuclje9o1f9ixxi9z4 1wpg7nt8h9uboqhe7il9cpkyhn3kuom2x6sxz0z4gh 1w \
-4eagqbs1md3a8vlltwk27nqvfp5i8ywlpxlwhnevd0 9jj92b26ed7mfoez1kyarjwsg7hw9f2ely0pv4vmad 25 -4jp0farhj720v19vkgdpwz6hkbnd89qab22g9x4der 0 1x \
-24syi4t381bstie7izgrhdll39n1w4z79w99dds3prr0x11ap3hs 2dkmffwb4k8yxld6wuw0skj1h1datkkoxnbss5upvdftrxh2vaa3 26 \
654r7ef4fykmhboof0r3fj7tkidby13vokkbhwnrmojhkwyeh34 6kyyf2hgysdri9blwu5lkyp1b6k7t9wdny4zeao56kloavrwv93 27 \
-gu6fgeu2la4rvnb6cx6ulwndm4uv1zn925w6l9yep6c6m3srq8tehitb9fw 121vqrvqxgjmy9czx79dwdnhqwd41hm929n08ed3sfprtb7s0b1bt3jjdgvn 501fe9 @1z,1 1jw5v7lz \
96u3uqkb85c0 @18,1 3ynezc6b54j76kg @14,1 546id54qi6t8dh6err47rnouj2we0r4f0g @x,1 5bsrgtnh8bahphtnx9go0d8wbcp6abvw26fk7i8 @q,1 \
31v7nck9kqrbxha6sqtwlbfjy1zmfqdcv1t4hymkt1c @j,1 ei046h8e9mzq6bohjju1w33vh8rop3gf5qgj7fq8uab6jwq4p9a0w @f,1 \
2iapnats738j0zp3n3vktv8yt2iiljk3nxjkcjngmidn0vgc9qsiobzor46wmy2o 1otuwnpdwd2fo8javwd8w3472spi7ojmb11x4hunhg3z0pnn0lg3uhc20o1yaa9v5kr \
40juy76uo662ajeadap7gp162dh42iul7gqpq6w532evba8rebb03aa7sgd2ng8jgeh2fb4 @245,6 44hqh 9awbs -oaor7 @q,1 11m99t @2l,1 @245,6 bxz6x9 @a,1 8k8vwt 0 lxizuz \
@2w2,5 @2jc,2 @1k4,4 @2jc,e aupdlaxeg9je1af7 4py2h92b9ptfvqbk @2jc,4 @b4,4 @2b7,72 @2qe,85"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0632Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0632Rows : Rows :=
  SourceModel.build half0632Geometry HalfCapacityData.lines
def half0632 : Input :=
  mkInput 210 2 .bound
    (17502850421902516181687620138450055899237116318313329760740880875140483 / 113411416584275908969373519376782908339765287531250000000000000000000000)
    half0632Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0633Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0633Rows : Rows :=
  SourceModel.build half0633Geometry HalfCapacityData.lines
def half0633 : Input :=
  mkInput 211 0 .bound
    (3296001951359064074108922346375542719199732816232247 / 15624999859375000406249999625000000000000000000000000)
    half0633Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0634Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0634Rows : Rows :=
  SourceModel.build half0634Geometry HalfCapacityData.lines
def half0634 : Input :=
  mkInput 211 1 .bound
    (402579082819566624141396132782194444888567079580963367151699257064578513 / 2721873992578873802888476797383397867090611501250000000000000000000000000)
    half0634Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0635Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0635Rows : Rows :=
  SourceModel.build half0635Geometry HalfCapacityData.lines
def half0635 : Input :=
  mkInput 211 2 .bound
    (12092752193361313340484151289942122906312595701053015754522371773169569 / 81737957898577231199210821699349861482235238750000000000000000000000000)
    half0635Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0636Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0636Rows : Rows :=
  SourceModel.build half0636Geometry HalfCapacityData.lines
def half0636 : Input :=
  mkInput 212 0 .bound
    (280889102143887603724394396702514666705029 / 1249999992500000010000000000000000000000000)
    half0636Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0637Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0637Rows : Rows :=
  SourceModel.build half0637Geometry HalfCapacityData.lines
def half0637 : Input :=
  mkInput 212 1 .bound
    (20904579607907414851464314733818646666395843663130114586995800755107645147607 /
      151196605941563764826550524751742882797221810518344150000000000000000000000000)
    half0637Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0638Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0638Rows : Rows :=
  SourceModel.build half0638Geometry HalfCapacityData.lines
def half0638 : Input :=
  mkInput 212 2 .bound
    (4350210112011949520737337350762823487269685530721915632977115941879 / 30731017652183618904843762768920871476654062500000000000000000000000)
    half0638Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0639Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0639Rows : Rows :=
  SourceModel.build half0639Geometry HalfCapacityData.lines
def half0639 : Input :=
  mkInput 213 0 .bound
    (1360662950346426225617413483459049 / 6249999975000000000000000000000000)
    half0639Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0640Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0640Rows : Rows :=
  SourceModel.build half0640Geometry HalfCapacityData.lines
def half0640 : Input :=
  mkInput 213 1 .bound
    (2106128661580650881924237626140308677824530717038995401089982562041273519 / 13609369990113109076324822325213949000771834503750000000000000000000000000)
    half0640Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0641Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0641Rows : Rows :=
  SourceModel.build half0641Geometry HalfCapacityData.lines
def half0641 : Input :=
  mkInput 213 2 .bound
    (3311234097319502969156738064271113831627942501117852423918396780420226351 / 21774991962405982450838772913098831451918669007500000000000000000000000000)
    half0641Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0642Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0642Rows : Rows :=
  SourceModel.build half0642Geometry HalfCapacityData.lines
def half0642 : Input :=
  mkInput 214 0 .bound
    (29026685561045881010054165427547318480007 / 144300144300144300000000000000000000000000)
    half0642Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0643Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0643Rows : Rows :=
  SourceModel.build half0643Geometry HalfCapacityData.lines
def half0643 : Input :=
  mkInput 214 1 .bound
    (71110409426045334458569607290863027045962216057858053808080304489385050094617 /
      530192158281738263657969088440712406594103665828617750000000000000000000000000)
    half0643Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0644Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0644Rows : Rows :=
  SourceModel.build half0644Geometry HalfCapacityData.lines
def half0644 : Input :=
  mkInput 214 2 .bound
    (362725408095972307436243438090296373983203455102491887841089326373390187 / 2721873995300747806354846614137353931489833625937500000000000000000000000)
    half0644Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0645Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0645Rows : Rows :=
  SourceModel.build half0645Geometry HalfCapacityData.lines
def half0645 : Input :=
  mkInput 215 0 .bound
    (5617034617650991647368756445377841143460883 / 24999999775000000450000000000000000000000000)
    half0645Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0646Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0646Rows : Rows :=
  SourceModel.build half0646Geometry HalfCapacityData.lines
def half0646 : Input :=
  mkInput 215 1 .bound
    (4350210112011949520737337350762823487269685530721915632977115941879 / 30731017652183618904843762768920871476654062500000000000000000000000)
    half0646Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0647Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0647Rows : Rows :=
  SourceModel.build half0647Geometry HalfCapacityData.lines
def half0647 : Input :=
  mkInput 215 2 .bound
    (20904579607907414851464314733818646666395843663130114586995800755107645147607 /
      151196605941563764826550524751742882797221810518344150000000000000000000000000)
    half0647Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0632, half0632Geometry⟩,
  ⟨half0633, half0633Geometry⟩,
  ⟨half0634, half0634Geometry⟩,
  ⟨half0635, half0635Geometry⟩,
  ⟨half0636, half0636Geometry⟩,
  ⟨half0637, half0637Geometry⟩,
  ⟨half0638, half0638Geometry⟩,
  ⟨half0639, half0639Geometry⟩,
  ⟨half0640, half0640Geometry⟩,
  ⟨half0641, half0641Geometry⟩,
  ⟨half0642, half0642Geometry⟩,
  ⟨half0643, half0643Geometry⟩,
  ⟨half0644, half0644Geometry⟩,
  ⟨half0645, half0645Geometry⟩,
  ⟨half0646, half0646Geometry⟩,
  ⟨half0647, half0647Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0632_accepted : GramData.Row.Accepts ⟨half0632, half0632Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0632_check : half0632.check = true := half0632_accepted.1
theorem half0632_source_check : SourceModel.check half0632Geometry HalfCapacityData.lines half0632Rows = true := half0632_accepted.2.1
theorem half0632_box_check : SourceModel.checkBox half0632Geometry half0632 = true := half0632_accepted.2.2.1
theorem half0632_geometry_check : SourceModel.checkGeometry half0632Geometry = true := half0632_accepted.2.2.2.1
theorem half0632_role_check : RoleBinding.checkInput PartitionData.boxes half0632 = true := half0632_accepted.2.2.2.2
theorem half0632_source_rows : half0632Rows = SourceModel.build half0632Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0632_source_check

private theorem half0633_accepted : GramData.Row.Accepts ⟨half0633, half0633Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0633_check : half0633.check = true := half0633_accepted.1
theorem half0633_source_check : SourceModel.check half0633Geometry HalfCapacityData.lines half0633Rows = true := half0633_accepted.2.1
theorem half0633_box_check : SourceModel.checkBox half0633Geometry half0633 = true := half0633_accepted.2.2.1
theorem half0633_geometry_check : SourceModel.checkGeometry half0633Geometry = true := half0633_accepted.2.2.2.1
theorem half0633_role_check : RoleBinding.checkInput PartitionData.boxes half0633 = true := half0633_accepted.2.2.2.2
theorem half0633_source_rows : half0633Rows = SourceModel.build half0633Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0633_source_check

private theorem half0634_accepted : GramData.Row.Accepts ⟨half0634, half0634Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0634_check : half0634.check = true := half0634_accepted.1
theorem half0634_source_check : SourceModel.check half0634Geometry HalfCapacityData.lines half0634Rows = true := half0634_accepted.2.1
theorem half0634_box_check : SourceModel.checkBox half0634Geometry half0634 = true := half0634_accepted.2.2.1
theorem half0634_geometry_check : SourceModel.checkGeometry half0634Geometry = true := half0634_accepted.2.2.2.1
theorem half0634_role_check : RoleBinding.checkInput PartitionData.boxes half0634 = true := half0634_accepted.2.2.2.2
theorem half0634_source_rows : half0634Rows = SourceModel.build half0634Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0634_source_check

private theorem half0635_accepted : GramData.Row.Accepts ⟨half0635, half0635Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0635_check : half0635.check = true := half0635_accepted.1
theorem half0635_source_check : SourceModel.check half0635Geometry HalfCapacityData.lines half0635Rows = true := half0635_accepted.2.1
theorem half0635_box_check : SourceModel.checkBox half0635Geometry half0635 = true := half0635_accepted.2.2.1
theorem half0635_geometry_check : SourceModel.checkGeometry half0635Geometry = true := half0635_accepted.2.2.2.1
theorem half0635_role_check : RoleBinding.checkInput PartitionData.boxes half0635 = true := half0635_accepted.2.2.2.2
theorem half0635_source_rows : half0635Rows = SourceModel.build half0635Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0635_source_check

private theorem half0636_accepted : GramData.Row.Accepts ⟨half0636, half0636Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0636_check : half0636.check = true := half0636_accepted.1
theorem half0636_source_check : SourceModel.check half0636Geometry HalfCapacityData.lines half0636Rows = true := half0636_accepted.2.1
theorem half0636_box_check : SourceModel.checkBox half0636Geometry half0636 = true := half0636_accepted.2.2.1
theorem half0636_geometry_check : SourceModel.checkGeometry half0636Geometry = true := half0636_accepted.2.2.2.1
theorem half0636_role_check : RoleBinding.checkInput PartitionData.boxes half0636 = true := half0636_accepted.2.2.2.2
theorem half0636_source_rows : half0636Rows = SourceModel.build half0636Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0636_source_check

private theorem half0637_accepted : GramData.Row.Accepts ⟨half0637, half0637Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0637_check : half0637.check = true := half0637_accepted.1
theorem half0637_source_check : SourceModel.check half0637Geometry HalfCapacityData.lines half0637Rows = true := half0637_accepted.2.1
theorem half0637_box_check : SourceModel.checkBox half0637Geometry half0637 = true := half0637_accepted.2.2.1
theorem half0637_geometry_check : SourceModel.checkGeometry half0637Geometry = true := half0637_accepted.2.2.2.1
theorem half0637_role_check : RoleBinding.checkInput PartitionData.boxes half0637 = true := half0637_accepted.2.2.2.2
theorem half0637_source_rows : half0637Rows = SourceModel.build half0637Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0637_source_check

private theorem half0638_accepted : GramData.Row.Accepts ⟨half0638, half0638Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0638_check : half0638.check = true := half0638_accepted.1
theorem half0638_source_check : SourceModel.check half0638Geometry HalfCapacityData.lines half0638Rows = true := half0638_accepted.2.1
theorem half0638_box_check : SourceModel.checkBox half0638Geometry half0638 = true := half0638_accepted.2.2.1
theorem half0638_geometry_check : SourceModel.checkGeometry half0638Geometry = true := half0638_accepted.2.2.2.1
theorem half0638_role_check : RoleBinding.checkInput PartitionData.boxes half0638 = true := half0638_accepted.2.2.2.2
theorem half0638_source_rows : half0638Rows = SourceModel.build half0638Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0638_source_check

private theorem half0639_accepted : GramData.Row.Accepts ⟨half0639, half0639Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0639_check : half0639.check = true := half0639_accepted.1
theorem half0639_source_check : SourceModel.check half0639Geometry HalfCapacityData.lines half0639Rows = true := half0639_accepted.2.1
theorem half0639_box_check : SourceModel.checkBox half0639Geometry half0639 = true := half0639_accepted.2.2.1
theorem half0639_geometry_check : SourceModel.checkGeometry half0639Geometry = true := half0639_accepted.2.2.2.1
theorem half0639_role_check : RoleBinding.checkInput PartitionData.boxes half0639 = true := half0639_accepted.2.2.2.2
theorem half0639_source_rows : half0639Rows = SourceModel.build half0639Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0639_source_check

private theorem half0640_accepted : GramData.Row.Accepts ⟨half0640, half0640Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0640_check : half0640.check = true := half0640_accepted.1
theorem half0640_source_check : SourceModel.check half0640Geometry HalfCapacityData.lines half0640Rows = true := half0640_accepted.2.1
theorem half0640_box_check : SourceModel.checkBox half0640Geometry half0640 = true := half0640_accepted.2.2.1
theorem half0640_geometry_check : SourceModel.checkGeometry half0640Geometry = true := half0640_accepted.2.2.2.1
theorem half0640_role_check : RoleBinding.checkInput PartitionData.boxes half0640 = true := half0640_accepted.2.2.2.2
theorem half0640_source_rows : half0640Rows = SourceModel.build half0640Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0640_source_check

private theorem half0641_accepted : GramData.Row.Accepts ⟨half0641, half0641Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0641_check : half0641.check = true := half0641_accepted.1
theorem half0641_source_check : SourceModel.check half0641Geometry HalfCapacityData.lines half0641Rows = true := half0641_accepted.2.1
theorem half0641_box_check : SourceModel.checkBox half0641Geometry half0641 = true := half0641_accepted.2.2.1
theorem half0641_geometry_check : SourceModel.checkGeometry half0641Geometry = true := half0641_accepted.2.2.2.1
theorem half0641_role_check : RoleBinding.checkInput PartitionData.boxes half0641 = true := half0641_accepted.2.2.2.2
theorem half0641_source_rows : half0641Rows = SourceModel.build half0641Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0641_source_check

private theorem half0642_accepted : GramData.Row.Accepts ⟨half0642, half0642Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0642_check : half0642.check = true := half0642_accepted.1
theorem half0642_source_check : SourceModel.check half0642Geometry HalfCapacityData.lines half0642Rows = true := half0642_accepted.2.1
theorem half0642_box_check : SourceModel.checkBox half0642Geometry half0642 = true := half0642_accepted.2.2.1
theorem half0642_geometry_check : SourceModel.checkGeometry half0642Geometry = true := half0642_accepted.2.2.2.1
theorem half0642_role_check : RoleBinding.checkInput PartitionData.boxes half0642 = true := half0642_accepted.2.2.2.2
theorem half0642_source_rows : half0642Rows = SourceModel.build half0642Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0642_source_check

private theorem half0643_accepted : GramData.Row.Accepts ⟨half0643, half0643Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0643_check : half0643.check = true := half0643_accepted.1
theorem half0643_source_check : SourceModel.check half0643Geometry HalfCapacityData.lines half0643Rows = true := half0643_accepted.2.1
theorem half0643_box_check : SourceModel.checkBox half0643Geometry half0643 = true := half0643_accepted.2.2.1
theorem half0643_geometry_check : SourceModel.checkGeometry half0643Geometry = true := half0643_accepted.2.2.2.1
theorem half0643_role_check : RoleBinding.checkInput PartitionData.boxes half0643 = true := half0643_accepted.2.2.2.2
theorem half0643_source_rows : half0643Rows = SourceModel.build half0643Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0643_source_check

private theorem half0644_accepted : GramData.Row.Accepts ⟨half0644, half0644Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0644_check : half0644.check = true := half0644_accepted.1
theorem half0644_source_check : SourceModel.check half0644Geometry HalfCapacityData.lines half0644Rows = true := half0644_accepted.2.1
theorem half0644_box_check : SourceModel.checkBox half0644Geometry half0644 = true := half0644_accepted.2.2.1
theorem half0644_geometry_check : SourceModel.checkGeometry half0644Geometry = true := half0644_accepted.2.2.2.1
theorem half0644_role_check : RoleBinding.checkInput PartitionData.boxes half0644 = true := half0644_accepted.2.2.2.2
theorem half0644_source_rows : half0644Rows = SourceModel.build half0644Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0644_source_check

private theorem half0645_accepted : GramData.Row.Accepts ⟨half0645, half0645Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0645_check : half0645.check = true := half0645_accepted.1
theorem half0645_source_check : SourceModel.check half0645Geometry HalfCapacityData.lines half0645Rows = true := half0645_accepted.2.1
theorem half0645_box_check : SourceModel.checkBox half0645Geometry half0645 = true := half0645_accepted.2.2.1
theorem half0645_geometry_check : SourceModel.checkGeometry half0645Geometry = true := half0645_accepted.2.2.2.1
theorem half0645_role_check : RoleBinding.checkInput PartitionData.boxes half0645 = true := half0645_accepted.2.2.2.2
theorem half0645_source_rows : half0645Rows = SourceModel.build half0645Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0645_source_check

private theorem half0646_accepted : GramData.Row.Accepts ⟨half0646, half0646Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0646_check : half0646.check = true := half0646_accepted.1
theorem half0646_source_check : SourceModel.check half0646Geometry HalfCapacityData.lines half0646Rows = true := half0646_accepted.2.1
theorem half0646_box_check : SourceModel.checkBox half0646Geometry half0646 = true := half0646_accepted.2.2.1
theorem half0646_geometry_check : SourceModel.checkGeometry half0646Geometry = true := half0646_accepted.2.2.2.1
theorem half0646_role_check : RoleBinding.checkInput PartitionData.boxes half0646 = true := half0646_accepted.2.2.2.2
theorem half0646_source_rows : half0646Rows = SourceModel.build half0646Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0646_source_check

private theorem half0647_accepted : GramData.Row.Accepts ⟨half0647, half0647Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0647_check : half0647.check = true := half0647_accepted.1
theorem half0647_source_check : SourceModel.check half0647Geometry HalfCapacityData.lines half0647Rows = true := half0647_accepted.2.1
theorem half0647_box_check : SourceModel.checkBox half0647Geometry half0647 = true := half0647_accepted.2.2.1
theorem half0647_geometry_check : SourceModel.checkGeometry half0647Geometry = true := half0647_accepted.2.2.2.1
theorem half0647_role_check : RoleBinding.checkInput PartitionData.boxes half0647 = true := half0647_accepted.2.2.2.2
theorem half0647_source_rows : half0647Rows = SourceModel.build half0647Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0647_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0632_check, half0633_check, half0634_check, half0635_check, half0636_check, half0637_check, half0638_check, half0639_check, half0640_check,
    half0641_check, half0642_check, half0643_check, half0644_check, half0645_check, half0646_check, half0647_check]

end DiskCovering.N19.Hexagon.GramData.Block038
