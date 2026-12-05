module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (12 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B13K5.MarkedEndpoint.Block000
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨463, "c nllpo60arv9 1 7khoe8rinbxt 1 203dmn3l4kx1 1 stnh4ctjowb8 g k2jiwp9xpex8 j 6kixkkua3f6y l @4,2 2vj975xw54b1 4 9kk10l69juye 6y 6144zcndjput 4f \
7irm9hj7ghzc n -a4oj87ec67lj 9h ccbwtx27sd2 7irm9hj7ghzb 1 1 1j7y09p2499o 4i2wjitaapqr 1 1 0 0 2xzp9e6xx35nn7l 3qnkvrcql7uxyurxtohkw qfu5k8stxxo 1 \
7k8aap8wb71s 1 1z3nhk8ykyms 2 t84v0n0iq6sy v k56h4hxb27rx m 7ho0a3fbcsre s @4,2 2v5p6bu6as3y 4 atmpdi8t8o76 74 5bzxh6yx4hz2 3j 7i41i7d96s8g o \
-a4oj7p4ig795 91 dqmbtpew3mo 7i41i7d96s8f 1 1 1iejdxcz1c1t 4g08fl50r5v6 @10,4 97k3r0u2j00syn 6qdn6rmxglchxxsovtog syf8toslnt5 1 7jz2caammtca 1 \
1y4486lb7wut 1 tmy3ku6l80sp g k7tcoheg47m0 j 8ckrvc25m1xx n @4,2 2us92cvc29v8 4 byogg2sgy3na 5j 4tp56m6ogglw 29 7hhjk13l3h9w m -a4oj7o6oyeu4 6o \
eya24b7rbc8 7hhjk13l3h9v 1 1 1hm2daqsso5j 4dzg95gz90j0 1 1 1 6vifmsu5o15d -79els451k0sx 1 0 2fqqq6qlw66mnh 1olesowqd5c4hhg67yf4 xaz9f0u3ji6 1 \
7jh4n45p9w18 1 1w5meu54am51 1 uhlno02f59i6 h kd2usugtr6xg j 9y82m0y6nymz r @4,2 2u1ojduv6xkt 4 e0iqwjzgdgwh 4p 449xqd49kp1k 1f 7gblgwifbp8p m \
-a4oj7kmhf3az 5g gzhgy88ivyk 7gblgwifbp8o 1 1 1g3qecoewdz5 4a39n4g6hsj3 1 1 1 6a3g4gvhhjoa -6hxv2v5ujjkt 1 0 1yw0ckbpjwvhb3 12s3pk9ffm4vo5eo53b4 \
1108kuhi4y2r 1 7izuufv8vk38 1 1u7w88uyq7u7 2 vdpekr3fi685 z kibzh4qugkb3 m bgm7gz1gqc6q 11 @4,2 2tbjhug1jwq8 4 futan6hnt1he 4r 3n201j5dfq95 14 \
7f9fnshwmjmp o -a4oj8dz3dc0h 5b in9fm74ni7m 7f9fnshwmjmo 1 1 1eols634ktxo 46dttma3m6t9 1 1 1 5k4o4hy1j0ul -51z1662k5iks 1 0 yeq0zqqdf6566p \
gty3yx3bnhd8uuhq7k74 148r9qvls2lz 1 7ij8gux824m4 1 1saxltjkvtaa 2 wbcxzvgumrju 11 knkp7xecr90r m cxcoq9hdzuic 15 @4,2 2sltrqe35ezu 4 hjvupvok6ndb 48 \
3ae0e9orvken t 7ear2segf2d7 n -a4oj78ipkcnn 4p k1d663wmau3 7ear2segf2d6 1 1 1dcdusnj07u9 42unop0ojuta 1 1 1 514ev5n7wxaa -3pfepjq80dzt 1 0 \
2st6mgpay191rhb xnw7xu6nayqhpozgf4e8 174f52pfl0ca 1 7i3902epas3v 1 1qeqczyrzbe9 2 xao9shqvf95p 14 kssyuwelro2w m edeep8m3odg2 19 @4,2 2rwj5kqk0t2x 4 \
j52hbz8qi5kj 3u 30kbf90p015u n 7df9sqaw0zp2 o -a4oj76w3ysqu 4e l81t7kyhjai 7df9sqaw0zp1 1 1 1c2tbe3t8sz0 3zhboycxwi2e 1 1 1 4l79dq28jctb -2fs8qgxlrumu 1 \
0 9vua646owjj6ox 3d6tldtgqao8yywcfwu8 19prhex57cwn 1 7hnvx5au369l 1 1oja7w9jwdwh 1 ybrtq95f0axc l ky0rhhdkq9q6 j ftfbvp6wfud1 12 @4,2 2r7nepxtq80b 4 \
kn7hptqd24ld 31 2snm4ywkr4da f 7cmqw44js02p l -a4oj8mgt9usk 3g m8sw9kubaaa 7cmqw44js02o 1 1 1avo05zuqjy9 3w9fp7a42cl1 1 1 1 470tx6wffpk7 -18memj6pewni 1 \
0 g2ovypmzpyphyz 47hizq9twvcb7pmfjw1s 1c2k1stlsvn8 1 7h94oskvyghw 1 1moktsxqv21d 2 zesjj828nooc 19 l382fvxqcrh4 n h9xk30he20fs 1j @4,2 2qj69jpfm22m 4 \
m2v94t2vvzfu 3d 2m43xdqsu4pv g 7bwyarwqi4gj o -a4oj7xqiuhzd 43 n4o4fv7w3l8 7bwyarwqi4gi 1 1 19qqpxhnmeh3 3t6msxr5o2tv 1 1 1 3twfvhgfm6tr -3lk31e7jhbw 1 0 \
8qyubgum9ssj29 @8l,1 1e83lswgek3p 1 7guyreylwmty 1 1kulr7uhsi1y 2 10jvxjrz6gwv9 1c l8evbdj2nxcy m irbwzb8lenpe 1n @4,2 2pv3fifel0sn 3 ngg2svcretc9 2z \
2gl6t9csfo81 c 7b9oqbqtf89v k -a4oj76qozcih 3k nwfaq58stac 7b9oqbqtf89u 1 1 18nv2vl7ysxx 3q8l7jzyl8qb 1 1 1 3hegf2hf90vu zkgy16ud1ht 1 0 1312u5mdfk0qw09 \
@5f,1 1i16fpr2od3c 1 7g4cmycu75gg 1 1h8sjklhwfvj 2 131042z1jlhtg 1i liqy9aa5bw0q n lu7znroo3q9s 1x @4,2 2ok3fao7zm34 4 q2ftt6hjk3rz 2o 27prho4okp97 9 \
7a60u245qtwg n -a4oj8t08p885 3k p5tx0uz76v9 7a60u245qtwf 1 1 16nml7wiemzg 3kpllutlxx5e 1 1 1 3571w5wuxhks 2144rwkb5r2b 1 0 nzjy3pnbqosiqx @39,1 \
1o4fhghuif4j 1 7etk9ua9w76i 1 1a9901crrtnn 3 18x8g3g4h6261 2y m397f3ozzlyu q spn6fnoarxfp 3b @4,2 2m2ghfwdag6p 4 uu8d7bx1yc47 29 1vdpi11ju9jt 6 \
78lzas8b51jw n -a4oj7xkyu52d 3w qugcj149s3g 78lzas8b51jv 1 1 135r85c6s18f 3ax1kl1j3k28 1 1 1 2gg1we92lzsh 403le7g0vww9 1 0 6t2eq2g9tyx2zr @39,1"⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b13k5 .markedEndpoint ((StaircaseData.B13K5.markedEndpoint.cells.drop 0)) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B13K5.MarkedEndpoint.Block000
