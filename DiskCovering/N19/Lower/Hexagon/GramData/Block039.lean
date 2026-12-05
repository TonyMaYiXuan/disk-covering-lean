module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block039
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨898, "3 3 5 3 0 j 1e 97 b4 97 0 b p 1n 0 1 89oqgw 2 42m559 0 1 2t gjdgxs 4 4m59t 44ud8g 2 2j1f1 1njchs 1 e7859 @9,1 7 1 5yc1s 4 1 @6,1 1 8p92t @f,1 1 \
mfxj 0 1 4zhsj @9,2 9y7xl @x,1 1 2hjzz 22f6m8 b 3hrqb ntc74 1 2fc8nv @c,2 1 0 1 e782h 0 2 @x,2 @9,4 @3,5 9 1 gjdgxp 1 3 0 1 h 0 1 gjdgwp 0 1 9 0 @c,4 \
@r,8 t 1 gjdgxr q @c,8 1 2 @6,3 5ighn9 1 7 @i,1 1 8 @6,2 cb4wan @6,2 488kkn 0 1 q @i,3 1u5hvr 1 4 @c,2 @o,3 2 @6,3 @1l,a @2f,5 gjdgxo 1 1 5ighn8 1 5 0 1 \
89oqgd 89oqgu 1 3 @9,2 @l,4 @i,3 @r,4 2mkmmp @3q,1 -17gq5v @41,1 -hac1x @4,1 18r05 117lb4 @4j,2 0 1 -470l 4ng5w k 9 -5rg0n 3d9x9k i -1slh7lyn 1k59ef9c r \
gtnc3blial 5kkfuex61vk j 5jc8qds7 2wy3xqwmg s -1bsytfhfic3 68xss9argpog t vqmd8judflrbyhv1ur 4dqbbv4cqrejctukxe4 12 -1cl4hmgfq2o 39qu7mjvd6qoibaj 1k \
-1az3oenoh2j9slxc 0 13 1ssy2to6wfrjm39r0ib4lmsqo0 kspf2jfu3blseq9qumfrbjif68vrlep 1l 1qnk2bjlfw075osyh5eogufdyx6j9c0 0 23 \
-8ngiwjff0v31f1yy4yf3oxoelk2mn0g 0 1d -kspf2jfu3blseq9qumfrbjif68vrlep 1mxc0p6tx9ubnyrtr0dtw1agtofyocag6 1m -1fvub5buryjudm68o5wh65kx76zonsw \
9tk0474zjn1xzsmyi2azc7qsy2ns21qp 24 ag1gynrn31esa0ali77qs90qp8lj40 0 1n -8nb1uvz4nrb29p1g0zev0xhj75y3ytc gbluy1236wys2eq8hhv861r3ki2y6x626j9wb 1w \
-85sv76iqz6j3jgakrchnpd3cic5vmpzzq2x76 0 25 -85sv5jjoa8ihnklqux05wl4hf0epax3tm5g30 0 1x -ip4tpga9wr324n94z64jmlgjjg10vv7rd5u20hdpvtxmu1w \
lupzrcwxxvtzdn5gt3v1j1ak40ik1x6y3yffiz8ubzzogc3 26 7a5xyl6q1qqm5asacw1xnhohq241jqsdi4g575940odw8w0 7a8nx4azbalzsjptlpacicfipc66on2bdbh56bqy3zzw5g1 27 \
-9yqph0j9sgpy7wqqfchcq3mvwovhbihkifq72ne1ks11wg7tk7bb90 l9ipojrlx385ns1w6we995k11pvyzwqzog6blklkdxm0dtonrsehy5 19h7z3 @6b,1 iw25crh 33fcswafd1j4 @18,1 \
mbjbovo5g80eze2o @14,1 43y2jp3ow72wgrydidnji385k1kr8mps tgo0cleymx5tzdwvi6wy0n8eu7zc6583 4rz44rlrqdt0cib2jsclol0cgyvxmigg0bm68 @q,1 \
r2izf0b98eu9wp0e91vn2s5v1csf1ez5puhm2o @j,1 3g0d3vc05dvn8x7jxn7kfks00bwqqt8pv9pogt676pki21tkw @f,1 \
1jcdqq96qiutf5xf8tawql17n6wg2cej9suk8nrw2d8tzd8o51zhfyzj400 1yzl88j3aw2wawm1v7tpubqfr6zcgcj1su69ug6a6ufmqor74g9se4c7ryzjgn \
4hk26lzb28fi0kmpl147nh94orucgzt6ijs3xs61w5l4r1rnb4lf0tis8vpplff4lc 3 5 0 1 -cq2p5n @2h,1 3ni417 0 -3b2pp 0 3zive1 @2t,1 97 b4 0 1 -wjton @6x,1 9d99fv \
@e,1 2akpb 3pyj4 obu4gv @4,1 9 p 9 0 1w7q2j @1a,1 2cjd 3fgg 2cjd 0 bv5onp @o,1 -iyaw9 tro8w -v8y99 3b2ozk -7dr4xqu5l p3stis7qh nzugr2a9s 0 \
1xuwxd8ifq4rwcj 2vssvn8egrczgjk 5tkqs3pjb6ebp1l ef00e860bssxaps rrnyv366yzt74hx bj77ikxlv1fxu68 24rus7pcdquxl7y @7,1 10ck90b @u,1 @97,4 @9h,4 e p @a,4 v \
1e 13 2 2sj0e1 @y,1 1 @85,2 6 2cl1nr @8q,2 255dx @1h,1 @9b,3 5 1r1iij @8q,2 5ynz5 @c,2 zuhj @8z,2 yv7x3 @9,2 13883 ilsnk 7 fsyst @a5,2 14xntl @f,2 14xt4z \
0 2 jacb @5i,1 @98,c 4 @98,3 6ms2wm 0 1 9wle0z @8e,6 0 1b 1 gjdgxn @9,4 7 0 1 34qgi6 0 1 den0eu @9,5 @9q,b v @19,3 6 0 1 gjdgxb 0 @85,4 @i,5 44lhup @2b,1 \
-dcp9z @31,1 z4mcx @2i,1 6n0mn @4y,1 0 1 0 0 -f1mo1 @8,1 j 9 z4mcx l24mp4 i -18ahj6hv 1asqafsw r 1aw4e0rh59b9 4u513rb3083k 19 \
8mewad5k6st3p3uurrg9g27lrc43el 5o8lkcobzf7mdqb79jxn5nfkxtl0ni8 j 349k5mbxa9usz 1zw81hi5fhink s gmizqlte4vku2a6gr 7fj0b2w9lv88lxe68 1a \
-ncv66owcamm6fv3z7h92zhn6sbc29wgzm3v 18to1vbvtkfmphohcyurogay2qr0xwcmx5vk t gtc1gw3l2wspx3zzrkn 837y61gdjpywc42vt7dssps 1b \
a4l1ujj3jp7fzpwndvmvbe8vibbxsi6tg7p38ocm8z 16p071uvt62nr7xzt9ub5faagadlsbms2zba5dvfaw0 1k -3vw0lpi0tukmsck8xa8 9s6hi5svkbbehh1d8qr 1c \
dix494f667gp0u1n1s4cbteebbxe4g0h3vwn84708nql94y6wwjr4 y25o5e15hjsegmyktqqy36xwdbpks7d9ghho69w1zcf0sjtbc7ws9 1l f132o3i6t51cd460rjxxvjy24cenz7k \
82ek6dgfkiv3hj8ez89tyzvv9vi72k7gz49 23 -5q3v61whqq75xy6s2rvfigtb6f4pz7sepds 0 1n \
16zuuenwnlzvv8hpe04xfflchyolmp99b254py7icfgg00wfxx9yj68mbi15q0e2tlm0vlp7zgd1ovmpzmokxs \
2hqzccqcbgllz9qnam0aa4ymvi16441813bksdzw01eu9mzlej95w2uro2wt06qvpv5f2sb0pv68e0duorepdn 1w \
-11rxmjq2kzanakml8k6i6xxqd2qf5a4dc3fhg8froh6rjegss3d8mbh879wlqrrs78i9srtn8e7qajlcq01dc74 \
1bd8nipwi1relm52alm5fcma2mim864n8kr3yzdxw0qtz34sao5u3xi8lpjbb3k6qnfuygxtdngafe7b72gre75 25 \
-380h709jd5b6g5nn5bilz7vrhy68j9695e63coelnpd26503uzmqnbliv597qtc07hj6mdrt4igl930c24n4 \
bub5voh4ifunej9knejcu5kinmnk1j5t56rzquhh06phrs72o1gizdk5fdttrw1onuyqm8gcev2lujtsrm6ujs9 1x \
-177dov3elmpbmb9zilnbup0o76urcumed9wqwos5ota3viq1x8y7p5gj9acktci7y6xyanejs1n19r6i8m5tnpm0qdk0d2 \
1qumkcfqwphvq25jzhvfx0fmuu8apzwtahi0ixyeqy7k6elrvt4jm9cp82y2238j17462hbkf3oxvhapigj8ahb1qtd8fl 26 \
cp5xeuvhh7mljb0nizop350092nwcgqkd1clmshdtl4b9q6vy0dg1mzf502rc2e114e20a10kp7agqd0d2afeupubk740 \
ky7is58ywhykopuntyhb057ma2rknyxrhu06bbgwzeiq4v9alpijf48eozcop2ucede0trut18bahrki5ierhrokxset7 27 \
-p5mfx7z0dg6iz5rhu71hseeb6pfn8l0jfxziou2eg2j01ng52llgbvgy17127z7u54lndmbp7islmyc31bjx0zft5xl2wezowl6v4 \
1pqmjkmjvn4fs07sk5yewj5hgzd75z7yuu3ca24sjky6gnxc3ksxwzilwxtxmlnexll3qp346dh6b32wlmobfmt88g3ya89apx1np3 2mrku5 @1y,1 6gxudge62nn 3vb8308v7dog @w,1 \
10p4japuwbzjsqi8nm68 @s,1 1waed7my8iuovi779sgmkckergdbc1cm4sn4 @4a,2 @n,1 \
p3h58jltdtjh9jfwq8fcvahvpp6o0ruq1hi2kc1cg0jkg5o3igp5yfhf4o6mfug0wo2gmmhyzwz1i5qf2js8wsg @j,1 \
2mpdf81fcekwvkavso7bk14f3ci1ss5cx0dv26182oyl3zgdsq3evlj689alwf0jvfsw5dk7ornmzhodbs511in86ytgmd5534 \
kkviivimjph9c2lipzgyudttnsedzqnma143cpliize5jz416xnazu7az9z7j7sz7718wd1e4hq3p0yv7k3t7lqqtdbfer3kn0jwd \
1r06akxh19nya0psc0dlenswa4k1xx1rsm1jf8aj5dmvhvyli9dnhw94d03ph8xw2xe7tk32h3i00wbywc1lhpktgnq9udpljw8l6aeyyo \
3okcyhm3zlej7hr1tq0i3d74lcq6iqzxtzuclq0eutgra7tlmia9gf22bxzy1gkt62j562rbylgajm8zssbmbarzjfa0qj2dh44d59nphu5b21 \
9rsuqpp84prpk2bsojaf00534891hpxvyhza3x6l2m0gyev2lx01bx9s9c382mbhe2u15wp6oe7n8nzyy54et2p2bfpsri66iz0qmp1jxtjh1wv400 @7q,6 -9d99fv 0 -8daird 0 1go21j 0 \
@7q,6 -3ni417 @e,1 h953t @12,1 w2mdx tro8w @7q,4 0 1 @7q,4 5bam73 @7q,5 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw \
ol0jzmgefg3lg6x 16h844hkkwy5qnwg 1yu5xipbak8tdyz5 xzdowe22byizqbk 8yteys382copkef ws0qnhxv8lgsll8 tsn3dv @7q,7v"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0648Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0648Rows : Rows :=
  SourceModel.build half0648Geometry HalfCapacityData.lines
def half0648 : Input :=
  mkInput 216 0 .bound
    (577540073190835992881823466163754401444955875995859 / 2777777755555555608333333300000000000000000000000000)
    half0648Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0649Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0649Rows : Rows :=
  SourceModel.build half0649Geometry HalfCapacityData.lines
def half0649 : Input :=
  mkInput 216 1 .bound
    (3211250319984963843788709105765524548151733839692429701876300939597174981 / 21774991962405982450838772913098831451918669007500000000000000000000000000)
    half0649Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0650Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0650Rows : Rows :=
  SourceModel.build half0650Geometry HalfCapacityData.lines
def half0650 : Input :=
  mkInput 216 2 .bound
    (3211250319984963843788709105765524548151733839692429701876300939597174981 / 21774991962405982450838772913098831451918669007500000000000000000000000000)
    half0650Rows (decoded.getD 2 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0648, half0648Geometry⟩,
  ⟨half0649, half0649Geometry⟩,
  ⟨half0650, half0650Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0648_accepted : GramData.Row.Accepts ⟨half0648, half0648Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0648_check : half0648.check = true := half0648_accepted.1
theorem half0648_source_check : SourceModel.check half0648Geometry HalfCapacityData.lines half0648Rows = true := half0648_accepted.2.1
theorem half0648_box_check : SourceModel.checkBox half0648Geometry half0648 = true := half0648_accepted.2.2.1
theorem half0648_geometry_check : SourceModel.checkGeometry half0648Geometry = true := half0648_accepted.2.2.2.1
theorem half0648_role_check : RoleBinding.checkInput PartitionData.boxes half0648 = true := half0648_accepted.2.2.2.2
theorem half0648_source_rows : half0648Rows = SourceModel.build half0648Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0648_source_check

private theorem half0649_accepted : GramData.Row.Accepts ⟨half0649, half0649Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0649_check : half0649.check = true := half0649_accepted.1
theorem half0649_source_check : SourceModel.check half0649Geometry HalfCapacityData.lines half0649Rows = true := half0649_accepted.2.1
theorem half0649_box_check : SourceModel.checkBox half0649Geometry half0649 = true := half0649_accepted.2.2.1
theorem half0649_geometry_check : SourceModel.checkGeometry half0649Geometry = true := half0649_accepted.2.2.2.1
theorem half0649_role_check : RoleBinding.checkInput PartitionData.boxes half0649 = true := half0649_accepted.2.2.2.2
theorem half0649_source_rows : half0649Rows = SourceModel.build half0649Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0649_source_check

private theorem half0650_accepted : GramData.Row.Accepts ⟨half0650, half0650Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0650_check : half0650.check = true := half0650_accepted.1
theorem half0650_source_check : SourceModel.check half0650Geometry HalfCapacityData.lines half0650Rows = true := half0650_accepted.2.1
theorem half0650_box_check : SourceModel.checkBox half0650Geometry half0650 = true := half0650_accepted.2.2.1
theorem half0650_geometry_check : SourceModel.checkGeometry half0650Geometry = true := half0650_accepted.2.2.2.1
theorem half0650_role_check : RoleBinding.checkInput PartitionData.boxes half0650 = true := half0650_accepted.2.2.2.2
theorem half0650_source_rows : half0650Rows = SourceModel.build half0650Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0650_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0648_check, half0649_check, half0650_check]

end DiskCovering.N19.Hexagon.GramData.Block039
