module

public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge
public import DiskCovering.Energy.Graph.ClosedTurnGaps
public import DiskCovering.N29.Lower.B16.K11.PriceForms
public import DiskCovering.N29.Lower.B16.K11.ShiftFaces
public import DiskCovering.N29.Lower.B16.Winding
public import DiskCovering.N29.Lower.B16.OwnerMomentData
public import DiskCovering.N29.Lower.Classification.OriginalFaceArea
public import DiskCovering.N29.Root.Input
public import DiskCovering.N29.Lower.B16.K11.AnchorWindowCensus
public import DiskCovering.N29.Lower.Residual.OrderedPathCaps

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot sqNorm vadd vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section
theorem rates (w : S→Nat) (t : Tag) : 0<scale w t:=by
  cases t with
  | leg=>norm_num [scale]
  | inner=>norm_num [scale,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  | outer=>norm_num [scale,outerCap,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  | outside=>
    dsimp only [scale];have h:=min_le_right (requested w) (137/5-11*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap)
    unfold outerCap floor;norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at h ⊢
  | mean=>norm_num [scale]
  | side j b=>cases b <;> norm_num [scale]
  | affine=>norm_num [scale]
  | central p=>
    change (0:ℚ)<(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.den p:ℚ)
    exact_mod_cast DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.read_ok.2 p

theorem polygon_value {m : Nat} [NeZero m] (z : Node→Point) (x : Fin m→Node) :
    value z (poly x)=∑ i,cross (z (x i)) (z (x (i+1)))/2:=by
  simp only [poly,value_all,value_weight,value_one,det,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  apply Finset.sum_congr rfl;intro i _;ring

variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S→Nat} {b : Bool} {a : S}
theorem row_cap (Z : Placed W w b a) (fees : Charges w Z.z r) (areas : AreaWallet w Z.z r) (t : Tag) :
    value Z.z (row w t)≤(scale w t:ℝ)*r^2:=by
  have shell : value Z.z (poly inn)=shellArea Z.z:=polygon_value _ _
  have owners : value Z.z (poly own)=ownerArea Z.z:=polygon_value _ _
  have leg (j : O) : value Z.z (sq (anchor j) (apex w j))=span w Z.z j:=by simp [sq,span,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value]
  have side (j : O) : value Z.z (sq (own j) (own (j+1)))=edgeSq Z.z j:=by simp [sq,edgeSq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value]
  cases t with
  | leg e=>simpa [row,scale,sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value] using Z.rods e
  | inner=>simpa only [row,scale,shell,Rat.cast_mul,Rat.cast_ofNat] using areas.central
  | outer=>simpa only [row,scale,outerCap,owners,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using areas.whole
  | outside=>
    have less : floor w≤137/5-11*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:=min_le_right _ _
    have diff : (51*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-27/100-137/5)≤((outerCap-floor w:ℚ):ℝ):=by
      have l:=(Rat.cast_le (K:=ℝ)).mpr less
      push_cast at l;unfold outerCap;push_cast;linarith only [l]
    simpa only [row,scale,value_append,value_weight,shell,owners,Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg]
      using areas.outside.trans (mul_le_mul_of_nonneg_right diff (sq_nonneg r))
  | mean=>simpa only [row,scale,value_all,leg,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using fees.average.le
  | side j flag=>
    cases flag
    · simp only [row,scale,tariff,Bool.false_eq_true,ite_false,value_append,value_weight,side,leg,
        Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
      exact fees.localSide j (2/5) (by norm_num)
    · simp only [row,scale,tariff,ite_true,value_append,value_weight,side,leg,
        Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
      exact fees.localSide j (13/20) (by norm_num)
  | affine j=>
    have fee:=fees.localAffine j
    simp only [row,scale,across,sq,pair,xy,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one]
    dsimp [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.affine,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,sqNorm,sqDist,vadd,vsub,dot] at fee ⊢
    linarith only [fee]
  | central p=>simpa only [row,scale,centralForm,value_all,value_append,value_weight,value_one,det,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.raw,Function.comp_apply,
      Rat.cast_intCast,Rat.cast_natCast,Rat.cast_neg,neg_mul,sub_eq_add_neg] using fees.central p

theorem original_budget {i : Id} (ok : (polynomial i).isSome=true) (Z : Placed W (g i) b a)
    (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r) : value Z.z (form i)≤r^2 :=by
  have unit (t : Slot) : value Z.z (normalized (g i) t)≤r^2:=by
    rw [normalized,value_weight,Rat.cast_div,Rat.cast_one,one_div_mul_eq_div]
    apply (div_le_iff₀ (show (0:ℝ)<(scale (g i) (tag t):ℝ) by exact_mod_cast rates _ _)).mpr
    simpa only [mul_comm (r^2)] using row_cap Z fees areas (tag t)
  have sum : value Z.z (wallet i)≤(mass i:ℝ)*r^2:=by
    simp only [wallet,value_all,value_weight,Rat.cast_natCast,mass,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (unit t) (Nat.cast_nonneg _))
  rw [form,value_weight,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,one_div_mul_eq_div]
  apply (div_le_iff₀ (show (0:ℝ)<(mass i:ℝ) by exact_mod_cast valid_fees i ok)).mpr
  simpa only [mul_comm (r^2)] using sum
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted

def sources0 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "9p5k08 9p5k0s 9p5k2w 9p5k30 9p5k3g 9p5k3k t2ux0s 9p5m10 9p5tnc 5x71zag 9p5tqo t2v6a4 cxh4ss cxh4vk 38mi24 mmbulw zjgyo0 pumaeg zjgyp8 1pdqtck zjh0wk mmc4no 28rgdl0 28rgfig cxigjo 38nsak mmihsk mmihvw 2ox1xf0 1cgsk2s 1cgsk3c 1cgsk5k 1cgsk6o mmiru8 1cgskm4 bhgvyrc mmits4 mmittw mmituw 2bzx3k4 3rogpac 28rn4mw 5qqpwf8 5qqqn48 2vdngno 2ox39n4 1cgtwe4 cxpfvw 44lmx04 5dtm29c 22b3r0w 198jq8c 2igivjs 44lmxgs 5qqqzms 7w9kkkk 12rzjp8 8z0zbyk a1se2yo 7w9lpj4 9ovagvw bhgz8fg 5qqw00o 44ls7z4"⟩
def sources1 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "2ox8mmw 4ug22mc 5qqxc8s 44ltk78 4ug3eug armuiv0 5dtud94 3es0wrs 6hstmw 160xamk 28sbzp8 6tiush0 39jxus 6huff0 6tiv24w fsj9kx4 1fptmos o9l3e6 o9l3eq o9l3gu 17nag06 o9l3ha o9l3he bcg8ym bcg91y 1chq1pg o9ld46 1vvfg90 bcgip2 17narle bcgipy zkl7qo bcgj2y bcgj3a bcgj5q pvqjyw uq62xq 28skm9s uq659q uq65cm 1nmv2i 1chrdxk o9mpc6 17nc1vy o9mpcq 199h5yc 199h614 2oy0t7g o9mrdq pvrw98 1pewemo 39sdhw 57dzdcs 57dzdcw xyhpl6 2lpqv94 9ow6mp0 1fq200s 4vxqrq 4vxr6a k3l4yc4 bcng3je gids0oo 5dukw44"⟩
def sources2 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "2lprxcw 5dukw70 9ow7oho 1618c00 ektfmm 14f38fm 2lps730 14f3hzi 14f3i2i 14f3i32 aeqht6g 5dul890 9bz3bto 50xglgg lj9pzxk arnqoa8 161dmvo 1chy328 1chy32s o9tegu o9teva 2oy7ibw 2oy7if4 o9tgfi o9tgt6 o9tgyy 84ectu bcokzy 1chyepo 1chyeqc 2oy7s30 1chyeqs 47v1lm0 o9tqgm o9tqju mnomxs 1avtcx6 22c89s0 bcow32 116yovy mnoops bcoy0u a1tic44 arnsa50 50xlwew dn0vh0s xyoocy arnsc30 uqeiai cyuys0 5durl8s 5durlbg 5duruvw 5duruys 14fa6q2 12t52rg 2oy94p0 1z3zbzc aeqokb8 5qrx1a0 bhi3fhc 50xnakc 50xnakg 897vdsw"⟩
def sources3 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "50xnanw hy2jnn4 5qrx480 arntyf0 bhi3soc aeqpuj4 gie14m8 897wq10 5dutj60 897wq3s aeqq6kg a1tla7o 5dux7sc 2oyeh3s 2oyeh4c 5dux7v4 57ecros 2oyeh7o 199uvuw 44my30o 57ed1pw arnyz9o 1o14oe 6iggtc 1o164q arnz17o 9owlce0 199w7zo 1z4613c 3espmlo k3ljfng 2oyfvr4 2c1b90w ktftkek 5duzync 5duzyns lja4f8k 8983f5o 5dv08b0 5dv08dc 5dv08r8 inx1jy4 fsjymq4 lja50j8 9ra8f8 2oyyaus t4zl1c 9ra8j4 9ra8ks wd9t7w 9ra8to 9ra8vw 3apsqk g7upgo g7upmc 9raafw 1m7jnsc g7uqzo g7uqzs jg4zhc 5u0w8x4 9rag50 wda2ro wda2rs"⟩
def sources4 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "5qsmhq4 22d5deo 1civks4 oaqw42 mols5c oaqwhy oaqwi2 oaqwk6 oaqwle 2faabp0 bdm21y 3etet5k oaqyta bdm4du bdm4dy wdgq1o 1civw9k 1civw9o 1civwdg 2lqv20g 4hkttsw a1uftd0 aroptps 2oz6lu0 2oz6lu4 2ttlxzi oaskba hu84i6 4b4azhc 4b4azhg 1otbna arorhz8 giexvpk bhj21s4 arosi5g 50ym4fc 898u7ns 898u7qk arosi8s arosu7c arowiuc 2ozdayo 19atplw mou52o 2vfxrls aroy73s 50ystjw arozjbw arp0vk0 5dw4f1c 899rpdc 2p0asoo 1ck1fpo aohkt1c 22ebacw 2fbg6qc 2fbg6t4 17t3oq2 ofec7a 11cj8k6 ofec9e m06o73 ofec9i cbbzxv"⟩
def sources5 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "ofec9y cbc0br ofecnu 5urlof bi9hv6 5urlrr cbc28n cbc28r bi9ip2 5urnzn 2ty81wm 17t40ba 19f94f4 ofeop6 irwtzr irwtzv artd9vo 2vre2ac 3f9xk48 8zjkk8w 3f43z9o k3y5kwc 2vfztb4 io9lzj0 1prnjc0 a26cey8 a2557oo io8mtmo 4hqu5ow 1g2t2bc fswbhus fswgur8 iod3b0w ft14kkc ft1v3fc ioeyaag 4hpr1ik 4hqv89w 4hulgg8 io7iatg 4hwmv74 1fw4qp8 1w82k80 mugsw4 io8mtnc ioaj550 1g8st0o 1g2ztvg 1pstc00 1fqacxk 1w8180w 1w87x5g 1w81810 1prn7dg a23zcqo 5urzof 61ssqb 60vapn n0a58o 60uz4z lizgfu 3ynmvso 1t4rxbk 51eux7k"⟩
def sources6 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "7wtacbo 6u0rgho 51f38nk 9chn8xs 8zeqpno 8zdt80w a2ay7so 9cghpyc 8zjj75c 993van a2c3sbo 8zexgbs a272vz8 a265ecg a26hgdg a21glyg a26ahlo 6tvwzjs a21gads h6yy9p 5r48ul0 9cghny4 a2788sw 5r00gs4 8zdsvzk a25d95g 9cc2i0c 29a0jvo 5r939fw 6u0r2g4 19mgc4g 1013lq8 2itbmi0 7jvqdfo iai75m n4vv3s 2j0239k 19s19ts a279unk 51f3868 a2788s8 3lfu4dg a263m40 c84s ci6g cjjc cjjw cjmo cjms cjx8 ck0o ck10 clk0 clk4 dttw dvrg dvu8 dvy4 j7ag j8r8 j94g j97w jb5c jkcg"⟩
def sources7 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "kjfo klj8 ksog m8rk rlog sms0 18dg0 19rlo 19rm8 1bdgw 1f2l0 1gqrw 1gzyg 1h0f8 1i2lg 1i2lk 1i2m0 1i2zw 1i3ds 1i4jk 1icn4 1icpg 1icqo 1id3w 1id4g 1ie6k 1ie6o 1ie6s 1iekk 1ienc 1ienw 1ieo4 1ieyc 1ieyk 1if14 1if20 1if44 1igi0 1jf80 1jqss 1jqvk 1jqw4 1jrao 1k2v8 1k2y0 1nhtw 1nryc 1orq4 1orqk 1orr8 1os1s 1os78 1osiw 1ou4s 1ou5c 1p1d8 1p1ds 1p1go 1p1r8 1p1tw 1p1v0 1p1xw 1p250 1p25o"⟩
def sources8 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "1p28g 1p3ao 1p3ok 1p3oo 1p3pc 1p3ps 1p3s4 1p3sg 1p3vc 1p4k8 1p5mk 1p5pc 1p5pw 1p63w 1pb10 1pbi8 1pdf8 1pdfs 1pdt4 1pdvw 1pfco 1q4fc 1q4qk 1q4ts 1q5w8 1q6cw 1q6dc 1q6r8 1qbqs 1qegk 1qeh4 1qeh8 1qfxw 1qg08 1qg0k 1qg3g 1qgb4 1qgdw 1qgeg 1qggo 1qhxk 1qibg 1qic0 1qiec 1qnn0 1qnp8 1qo48 1qo7o 1qp6o 1qpl4 1qpns 1qq3w 1qqhw 1qrnk 1qs2k 1qsfc 1qzlo 1rs60 1rzv4 1s1w0 1s29w 1s2c4 1vql8 1vr1w"⟩
def sources9 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "1vsio 1vsts 1vswk 1vsx4 1vszc 1vtb0 1wth8 1x3l4 1x51w 1x5lc 1xesg 1xf5s 1xf8k 1xf94 1xfmg 1xgpc 1xh38 1xh3s 1xh60 1yreg 1yrh8 1z2zo 2f8o8 2fkm4 2ftyw 2fu9c 2fu9g 2fuqk 2fvtg 2fw7c 2g3x4 2gwgw 2h644 2h6ks 2m9cs 2m9g8 2m9u0 2mbos 2mc60 2mj04 2mj18 2mj40 2mjko 2mjyk 2mkxg 2mkxw 2mlsk 2mnc8 2muz8 2mvd4 2mwzg 2mx00 2nlw4 2nnic 2nv88 2nvc4 2nw64 2nxyg 2o5c0 2o5qg 2o9lc 2ohe0 2pa64 2pjfg"⟩
def sources10 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "2ta2k 2tafw 2tag0 2ukd8 2ukug 2umo4 2uwbc 2w1as 2w8jw 3se1c 79pfw 79pio 79z5w 79z74 79z9w 79zjw 7bbe0 cadc cag4 chp8 ck40 e5z8 ixkg ixn8 izhw izko j98g kbq0 kj1w kld4 kuxo 1gf78 1gfa0 1gh4o 1gh7g 1gogk 1gqe0 1gqu0 1gqu4 1gquo 1gr5s 1gr98 1gsbg 1gse8 1gt6o 1h2g0 1h2tw 1hrfc 1i33g 1icr4 1icr8 1icu0 1id1s 1id7w 1ie78 1iea8 1iez8 1if4s 1iglk 1ih2o 1imrs 1iosg 1iqpw 1n4bs"⟩
def sources11 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨64, "1nfks 1nfto 1nfx4 1nfyk 1nfyo 1ngac 1nhg0 1nhis 1nrxs 1nryg 1og5g 1oto4 1p1u0 1p3b8 1p3e4 1p3us 1p43o 1p46c 1p48k 1pbhs 1pbic 1q4ck 1q4g4 1q6dg 1qeds 1qg2w 1qgak 1qgbs 1qgdc 1qgh8 1qhy4 1qi1g 1qnqk 1qo3s 1qo4c 1qpn8 1qpz0 1qq14 1qq1o 1qzsc 1rsmo 1rsq0 1rung 1vqig 1vqwc 1vqz4 1vqzk 1vra8 1xh6k 2fk88 2fk8s 2fuc8 2fvu0 2mbaw 2mbs4 2mjgo 2mjgs 2mky0 2ml0w 2ml1g 2mlhk 2mlps 2mncs 2mt50"⟩
def sources12 : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨22, "2mvio 2nloc 2nm1o 2nm2o 2nvs8 2nxkk 2o5c4 2o5fg 2o5tc 2o77s 2tax4 2ukqk 2ul54 2umo0 2ump4 2un30 2uwb8 2uwcc 79nig 79pj8 79pzw 7a1yg"⟩

def sources : Array Int :=
  (sources0.decode.getD #[]) ++ (sources1.decode.getD #[]) ++ (sources2.decode.getD #[]) ++ (sources3.decode.getD #[]) ++ (sources4.decode.getD #[]) ++ (sources5.decode.getD #[]) ++ (sources6.decode.getD #[]) ++ (sources7.decode.getD #[]) ++ (sources8.decode.getD #[]) ++ (sources9.decode.getD #[]) ++ (sources10.decode.getD #[]) ++ (sources11.decode.getD #[]) ++ (sources12.decode.getD #[])
attribute [irreducible] sources

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price
open Geometry.Basic (cross)

open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Fin.NatCast
open scoped BigOperators
open DiskCovering.Energy.Schur.Exact.HermitianSchur

abbrev V := Fin 92
abbrev Row := Fin 268
abbrev E := Terms 92

/-- The optional virtual Y/Z pair for interface j uses slots 43+2j and 44+2j.
All sources therefore share one layout, including sources with adjacent moves. -/
structure Source where
  reference : Nat
  movable : Nat
  weak : Bool
  fees : Array Int
  deriving Inhabited

def sourceAt (data : Array Int) (i : Nat) : Source :=
  let k := 271*i
  ⟨(data.getD k 0).toNat, (data.getD (k+1) 0).toNat, data.getD (k+2) 0 == 1,
    data.extract (k+3) (k+271)⟩

def word (s : Source) := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.word 11 s.reference
def cut (s : Source) (j : S) : Fin 16 := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (word s) j.val + word s j : Nat)
def flag (s : Source) (j : S) := s.movable.testBit j.val

def hand (i : Fin 16) : V := ⟨i.val,by omega⟩
def ownV (i : Fin 16) : V := ⟨16+i.val,by omega⟩
def shellV (j : S) : V := ⟨32+j.val,by omega⟩
def yV (j : S) : V := ⟨43+2*j.val,by omega⟩
def zV (j : S) : V := ⟨44+2*j.val,by omega⟩
def faceV (f : Fin 27) : V := ⟨65+f.val,by omega⟩

def apexV (s : Source) (i : Fin 16) : V :=
  match (List.finRange 11).find? (fun j => flag s j && decide (cut s j = i)) with
  | some j => zV j
  | none => shellV (support (word s) i)

def cornersV (s : Source) (f : Fin 27) : V × V × V :=
  if h : f.val < 16 then
    let i : Fin 16 := ⟨f.val,h⟩
    (ownV i,ownV (i+1),apexV s i)
  else
    let j : S := ⟨f.val-16,by omega⟩
    (shellV j,if flag s j then yV j else ownV (cut s j),shellV (j+1))

def scale (q : ℚ) (ts : E) : E := ts.map (fun t => (q*t.1,t.2))
def all {n : Nat} (f : Fin n → E) : E := (List.ofFn f).flatten
def norm (i : V) : E := [(1,.norm i)]
def rod (i j : V) : E := [(1,.rod i j)]
def crossTerm (i j : V) : E := [(1,.cross i j)]
def dotTerm (i j : V) : E := [(1/2,.norm i),(1/2,.norm j),(-1/2,.rod i j)]
def product (imag : Bool) (i j k l : V) : E :=
  let t := if imag then crossTerm else dotTerm
  t i k ++ scale (-1) (t i l) ++ scale (-1) (t j k) ++ t j l
def polygon {n : Nat} [NeZero n] (f : Fin n → V) : E :=
  all (fun i => scale (1/2) (crossTerm (f i) (f (i+1))))
def triangle (t : V × V × V) : E :=
  scale (1/2) (crossTerm t.1 t.2.1 ++ crossTerm t.2.1 t.2.2 ++ crossTerm t.2.2 t.1)
def net (s : Source) : E :=
  polygon ownV ++ scale (-1) (all (fun i : Fin 16 => triangle (ownV i,ownV (i+1),apexV s i)))

def leg (s : Source) (k : Nat) : E :=
  if k < 32 then
    let i : Fin 16 := (k/2 : Nat)
    rod (hand i) (ownV (if k%2=0 then i else i+1))
  else
    let f : Fin 27 := ((k-32)/3 : Nat)
    let t := cornersV s f
    rod (faceV f) (if (k-32)%3=0 then t.1 else if (k-32)%3=1 then t.2.1 else t.2.2)

def identityRow (s : Source) (k : Nat) : E :=
  let j : S := (k/8 : Nat)
  let lhs := if k/4%2=1 then (zV j,shellV (j+1)) else (yV j,ownV (cut s j))
  let rhs := if k/2%2=1 then (zV j,shellV j) else (yV j,ownV (cut s j+1))
  product (k%2==1) lhs.1 lhs.2 rhs.1 rhs.2
def affine (s : Source) (i : Fin 16) : E :=
  let a := hand i
  let b := ownV i
  let c := apexV s i
  let d := ownV (i+1)
  rod a b ++ rod c d ++ scale 2 (product false a b c d) ++ scale (49/10) (rod a b)
def winding : E := all fun i : Fin 16 =>
  scale DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal (norm (hand i)) ++
  scale (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart) (dotTerm (hand i) (hand (i+2))) ++
  scale (-2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart) (crossTerm (hand i) (hand (i+2)))

def terms (s : Source) (t : Row) : E :=
  let k := t.val
  if k<113 then leg s k else if k<129 then norm (hand (k-113 : Nat))
  else if k<217 then identityRow s (k-129)
  else if k=217 then polygon ownV else if k=218 then polygon shellV
  else if k=219 then net s else if k=220 then scale (-1) (net s)
  else if k<237 then scale (-1) (norm (ownV (k-221 : Nat)))
  else if k<248 then scale (-1) (norm (shellV (k-237 : Nat)))
  else if k=248 then scale (-1) (all (fun i => norm (ownV i)))
  else if k<265 then affine s (k-249 : Nat)
  else if k=265 then all (fun i => rod (hand i) (apexV s i))
  else if k=266 then scale (-1) (polygon shellV) else winding

def bound (s : Source) (t : Row) : ℚ :=
  let k := t.val
  let u := Root.cap
  let a := DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  if k<113 then u^2 else if k<129 then 1 else if k<217 then 0
  else if k=217 then 40*a*u^2 else if k=218 then 13*a*u^2
  else if k=219 then 24*a*u^2 else if k=220 then -(137/5)*u^2
  else if k<237 then -(1-u)^2 else if k<248 then -(1-3*u)^2
  else if k=248 then -248/DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q^2
  else if k<265 then (59/10)*u^2 else if k=265 then 16*(if s.weak then 9 else 647/125)*u^2
  else if k=266 then if s.weak then 0 else -(227/20)*u^2 else 0

def coin (s : Source) (t : Row) := s.fees.getD t.val 0
def total (s : Source) := all (fun t : Row => scale (coin s t : ℚ) (terms s t))
def bill (s : Source) : ℚ := ∑ t : Row, (coin s t : ℚ) * bound s t
def check (s : Source) : Bool :=
  decide (s.fees.size = 268 ∧ (∀ t : Row, (t.val < 113 ∨ 217 ≤ t.val) → 0 ≤ coin s t) ∧ bill s < 0)
    && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (total s)

noncomputable section
theorem eval_append (z : V → Point) (x y : E) :
    eval z (x ++ y) = eval z x + eval z y := by
  induction x with
  | nil => simp [eval]
  | cons t ts ih => simp [eval, ih, add_assoc]

theorem eval_scale (q : ℚ) (z : V → Point) (ts : E) :
    eval z (scale q ts) = (q : ℝ) * eval z ts := by
  induction ts with
  | nil => simp [eval, scale]
  | cons t ts ih =>
    change ((q*t.1 : ℚ) : ℝ) * t.2.eval z + eval z (scale q ts) = _
    rw [ih, Rat.cast_mul]
    simp only [eval]
    ring

theorem eval_all {n : Nat} (z : V → Point) (f : Fin n → E) :
    eval z (all f) = ∑ i, eval z (f i) := by
  have fold (l : List E) : eval z l.flatten = (l.map (eval z)).sum := by
    induction l with
    | nil => simp [eval]
    | cons t ts ih => simp [eval_append, ih]
  simp only [all, fold, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

def Fits (s : Source) (z : V → Point) : Prop := ∀ t : Row,
  if t.val < 113 ∨ 217 ≤ t.val then eval z (terms s t) ≤ (bound s t : ℝ)
  else eval z (terms s t) = (bound s t : ℝ)

theorem account (s : Source) (z : V → Point)
    (sign : ∀ t : Row,(t.val < 113 ∨ 217 ≤ t.val) → 0 ≤ coin s t) (allPaid : Fits s z) :
    eval z (total s) ≤ (bill s:ℝ) := by
  have each (t : Row) : (coin s t : ℝ)*eval z (terms s t) ≤ (coin s t : ℝ)*(bound s t : ℝ) := by
    have h := allPaid t
    by_cases side : t.val < 113 ∨ 217 ≤ t.val
    · simp only [ite_eq_left side] at h
      exact mul_le_mul_of_nonneg_left h (by exact_mod_cast sign t side)
    · simp only [ite_eq_right side] at h
      rw [h]
  have cost := Finset.sum_le_sum (s := Finset.univ) (fun t _ => each t)
  have billReal : (bill s : ℝ) = ∑ t : Row, (coin s t : ℝ) * (bound s t : ℝ) := by
    simp only [bill, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  simpa only [total,eval_all,eval_scale,Rat.cast_intCast,billReal] using cost

/-- Every placement has an overdrawn row of the original priced system. The
first 113 rods and rows 217 onward are inequalities. Signed unit and
interface identities use their stated equality. -/
theorem unpaid (s : Source) (ok : check s = true) (z : V → Point) :
    ∃ t : Row, ¬ (if t.val < 113 ∨ 217 ≤ t.val then eval z (terms s t) ≤ (bound s t : ℝ)
      else eval z (terms s t) = (bound s t : ℝ)) := by
  rw [check, Bool.and_eq_true_iff] at ok
  obtain ⟨_, sign, strict⟩ := of_decide_eq_true ok.1
  have psd := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ ok.2 z
  rw [total, eval_all] at psd
  simp only [eval_scale, Rat.cast_intCast] at psd
  by_contra hn
  have allPaid (t : Row) : (if t.val < 113 ∨ 217 ≤ t.val then eval z (terms s t) ≤ (bound s t : ℝ)
      else eval z (terms s t) = (bound s t : ℝ)) := by
    by_contra bad
    exact hn ⟨t, bad⟩
  have each (t : Row) : (coin s t : ℝ)*eval z (terms s t) ≤ (coin s t : ℝ)*(bound s t : ℝ) := by
    have h := allPaid t
    by_cases side : t.val < 113 ∨ 217 ≤ t.val
    · simp only [ite_eq_left side] at h
      exact mul_le_mul_of_nonneg_left h (by exact_mod_cast sign t side)
    · simp only [ite_eq_right side] at h
      rw [h]
  have cost := Finset.sum_le_sum (s := Finset.univ) (fun t _ => each t)
  have billReal : (bill s : ℝ) = ∑ t : Row, (coin s t : ℝ) * (bound s t : ℝ) := by
    simp only [bill, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  have neg : (bill s : ℝ) < 0 := by exact_mod_cast strict
  linarith only [psd, cost, billReal, neg]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)
open DiskCovering.N29.Lower.Classification (arcTurnCap)
open Geometry.Basic (cross dot length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)

open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped Classical

noncomputable section

structure Circle (q : Fin 16 → Point) (gap : Fin 16 → ℝ) where
  turn : Fin 16 → ℝ
  points : ∀ j, q j = boundaryPoint (turn j)
  forward : ∀ i j, i ≤ j → 0 ≤ turn j - turn i ∧ turn j - turn i ≤ 1
  edge : ∀ j, turn (j + 1) - turn j + (if j + 1 = 0 then 1 else 0) = gap j / (2 * Real.pi)

theorem frame {q : Fin 16 → Point} {gap : Fin 16 → ℝ} (C : Circle q gap) (i j : Fin 16) :
    (dot (q i) (q j), cross (q i) (q j)) = boundaryPoint (C.turn j - C.turn i) := by
  simp only [C.points]
  apply Prod.ext <;> dsimp [cross, dot, boundaryPoint] <;>
    rw [show 2 * Real.pi * (C.turn j - C.turn i) =
      2 * Real.pi * C.turn j - 2 * Real.pi * C.turn i by ring] <;>
    simp only [Real.cos_sub, Real.sin_sub] <;> ring

def SeamRods (z : Node → Point) (r : ℝ) : Prop :=
  ∀ j : Fin 16, sqDist (z (own j)) (z (anchor j)) ≤ r ^ 2 ∧
    sqDist (z (own (j + 1))) (z (anchor j)) ≤ r ^ 2

def FaceRods (z : Node → Point) (w : S → Nat) (r : ℝ) : Prop :=
  ∀ t : Fin 27, let f := (table w).get t
    ∀ x ∈ ({f.1, f.2.1, f.2.2} : Finset Site), sqDist (z (center x)) (z (face t)) ≤ r ^ 2

theorem seam_length {z : Node → Point} {r : ℝ} (seams : SeamRods z r) (hr : 0 ≤ r)
    (i : Fin 16) (x : Site) (hit : x ∈ endsAt i) :
    length (vsub (z (anchor i)) (z (center x))) ≤ r := by
  rw [length_vsub_swap]
  apply length_le_of_sq_le hr
  rcases Finset.mem_insert.mp hit with h | h
  · subst x
    exact (seams i).1
  · have hx := Finset.mem_singleton.mp h
    subst x
    exact (seams i).2

private theorem reach_rod_gen {z : Node → Point} {F : Finset (Finset Site)} {r : ℝ}
    (seams : SeamRods z r)
    (hstep : ∀ f ∈ F, ∀ x ∈ f, ∀ y ∈ f,
      length (vsub (z (center y)) (z (center x))) ≤ 2 * r)
    (hr : 0 ≤ r) (i : Fin 16) (k : Nat) (x : Site)
    (hit : x ∈ reach F i k) :
    length (vsub (z (anchor i)) (z (center x))) ≤ (2 * (k : ℝ) + 1) * r := by
  induction k generalizing x with
  | zero => simpa using seam_length seams hr i x hit
  | succ k ih =>
    rw [reach, enlarge] at hit
    rcases Finset.mem_union.mp hit with old | new
    · have h := ih x old
      push_cast
      linarith only [h, hr]
    simp only [Finset.mem_biUnion] at new
    obtain ⟨f, hf, inc⟩ := new
    by_cases dis : Disjoint (reach F i k) f
    · simp [dis] at inc
    have fx : x ∈ f := by simpa only [ite_eq_right dis] using inc
    obtain ⟨y, hy, yf⟩ := Finset.not_disjoint_iff.mp dis
    have h := ih y hy
    have step := hstep f hf x fx y yf
    have path := length_vsub_triangle (z (anchor i)) (z (center y)) (z (center x))
    push_cast
    linarith only [h, step, path]

theorem reach_rod {z : Node → Point} {w : S → Nat} {r : ℝ} (seams : SeamRods z r)
    (rods : FaceRods z w r) (hr : 0 ≤ r) (i : Fin 16) (k : Nat) (x : Site)
    (hit : x ∈ reach (faces w) i k) :
    length (vsub (z (anchor i)) (z (center x))) ≤ (2 * (k : ℝ) + 1) * r := by
  refine reach_rod_gen seams ?_ hr i k x hit
  intro f hf x fx y yf
  simp only [faces, Finset.mem_image] at hf
  refine hf.elim (fun t htf => ?_)
  have htf_eq := htf.2
  subst htf_eq
  have left := length_le_of_sq_le (p := vsub (z (center y)) (z (face t))) hr (rods t y yf)
  have right := length_le_of_sq_le (p := vsub (z (center x)) (z (face t))) hr (rods t x fx)
  rw [length_vsub_swap] at right
  have edge := length_vsub_triangle (z (center y)) (z (face t)) (z (center x))
  linarith only [left, right, edge]

def delta {q : Fin 16 → Point} {gap : Fin 16 → ℝ} (C : Circle q gap) (i : Fin 16) :=
  (scale : ℝ) * C.turn i

open Residual.Receiver.BridgeLeaf.Twelve.Irregular

private theorem path_prices (h : Fin 4) : 0 ≤ Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound h ∧ Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound h ≤ 1 / 2 ∧
    (boundInt h : ℚ) = (scale : ℚ) * Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound h := by
  fin_cases h <;> norm_num [Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound, boundInt, scale, DiskCovering.N29.Lower.Classification.SeventeenTen.FanLength.ZeroSource.Window.boundInt]

theorem two_sides {z : Node → Point} {w : S → Nat} {r : ℝ} {gap : Fin 16 → ℝ}
    (C : Circle (z ∘ anchor) gap) (seams : SeamRods z r) (rods : FaceRods z w r)
    (hr : 0 ≤ r) (cap : r ≤ (Root.cap : ℝ)) {i j : Fin 16} (ord : i ≤ j) :
    delta C j - delta C i ≤ (get (short w) i j : ℝ) ∨
    (scale : ℝ) - (get (short w) i j : ℝ) ≤ delta C j - delta C i := by
  have turn := C.forward i j ord
  let sets := Array.ofFn (fun k : Fin 4 => reach (faces w) i k.val)
  simp only [short_entry]
  change _ ≤ (radius (firstIntersection sets j) : ℝ) ∨ _
  cases eq : firstIntersection sets j with
  | none =>
    left
    change (scale : ℝ) * C.turn j - (scale : ℝ) * C.turn i ≤ (scale : ℝ)
    norm_num [scale]
    linarith only [turn.2]
  | some k =>
    have hit : ¬ Disjoint (sets.getD k.val ∅) (endsAt j) := by
      apply of_decide_eq_true
      exact List.find?_some (p := fun h : Fin 4 => decide (¬ Disjoint (sets.getD h.val ∅) (endsAt j))) eq
    obtain ⟨x, left, right⟩ := Finset.not_disjoint_iff.mp hit
    have fromI := reach_rod seams rods hr i k.val x (by simpa [sets, Array.getD, k.isLt] using left)
    have toJ := seam_length seams hr j x right
    rw [length_vsub_swap] at toJ
    have walk := length_vsub_triangle (z (anchor i)) (z (center x)) (z (anchor j))
    have rod : length (vsub (boundaryPoint (C.turn i)) (boundaryPoint (C.turn j))) ≤
        (Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.scale k : ℝ) * r := by
      rw [← C.points, ← C.points]
      dsimp only [Function.comp_apply, Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.scale]
      push_cast
      linarith only [walk, toJ, fromI]
    have lo : (0 : ℝ) ≤ (Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound k : ℝ) := by exact_mod_cast (path_prices k).1
    have hi : (Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound k : ℝ) ≤ (1 : ℝ) / 2 := by
      have h : (Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound k : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr (path_prices k).2.1
      norm_num at h ⊢
      exact h
    have price : (boundInt k : ℝ) = (scale : ℝ) * (Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound k : ℝ) := by
      exact_mod_cast (path_prices k).2.2
    change _ ≤ (boundInt k : ℝ) ∨ (scale : ℝ) - (boundInt k : ℝ) ≤ _
    rw [price]
    by_cases branch : C.turn j - C.turn i < 1 - (Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound k : ℝ)
    · have cut := Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length _ _ _ _ _ _ lo hi cap turn.1 turn.2 branch rod
        (Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.margin k)
      left
      unfold delta
      norm_num [scale]
      linarith only [cut]
    · right
      unfold delta
      norm_num [scale]
      linarith only [le_of_not_gt branch]

def Bounds {q : Fin 16 → Point} {gap : Fin 16 → ℝ} (C : Circle q gap) (m : T) :=
  ∀ i j, delta C j - delta C i ≤ (get m i j : ℝ)

private theorem edge_bound {q : Fin 16 → Point} {gap : Fin 16 → ℝ} (C : Circle q gap)
    (gaps : ∀ i, 0 ≤ gap i ∧ gap i ≤ 2 * Real.pi * (arcTurnCap : ℝ))
    (i : Fin 16) :
    delta C (i + 1) - delta C i ≤ ((71150021 - wrap i (i + 1) : Int) : ℝ) ∧
    delta C i - delta C (i + 1) ≤ (wrap i (i + 1) : ℝ) := by
  have pos : 0 < 2 * Real.pi := by positivity
  have lo := div_nonneg (gaps i).1 pos.le
  have hi : gap i / (2 * Real.pi) ≤ (arcTurnCap : ℝ) := (div_le_iff₀ pos).mpr
    (by simpa only [mul_comm] using (gaps i).2)
  have step := C.edge i
  have wraps : ∀ j : Fin 16, (j + 1).val < j.val ↔ j + 1 = 0 := by decide
  by_cases last : i + 1 = 0
  · simp only [wrap, ite_eq_left ((wraps i).mpr last), ite_eq_left last, delta] at step ⊢
    norm_num [arcTurnCap, scale] at hi ⊢
    constructor <;> linarith only [lo, hi, step]
  · simp only [wrap, ite_eq_right (mt (wraps i).mp last), ite_eq_right last, add_zero, delta] at step ⊢
    norm_num [arcTurnCap, scale] at hi ⊢
    constructor <;> linarith only [lo, hi, step]

private theorem initial_bound {q : Fin 16 → Point} {gap : Fin 16 → ℝ} (C : Circle q gap)
    (gaps : ∀ i, 0 ≤ gap i ∧ gap i ≤ 2 * Real.pi * (arcTurnCap : ℝ)) :
    Bounds C initial := by
  intro i j
  simp only [initial, get, box, DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
  split_ifs with eq front rear
  · simp [eq]
  · subst j
    exact (edge_bound C gaps i).1
  · subst i
    exact (edge_bound C gaps j).2
  · have top := C.forward 0 j (Fin.zero_le _)
    have bot := C.forward 0 i (Fin.zero_le _)
    norm_num [delta, scale]
    linarith only [top.2, bot.1]

private theorem narrow_bound {q : Fin 16 → Point} {gap : Fin 16 → ℝ} (C : Circle q gap) (s m : T)
    (cut : ∀ i j, i ≤ j →
      delta C j - delta C i ≤ (get s i j : ℝ) ∨
      (scale : ℝ) - (get s i j : ℝ) ≤ delta C j - delta C i) (prev : Bounds C m) :
    Bounds C (narrow s m) := by
  intro i j
  simp only [narrow, get, box, DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
  by_cases front : i < j
  · simp only [ite_eq_left front]
    split
    next tight =>
      have hi : (get m i j : ℝ) < (scale : ℝ) - (get s i j : ℝ) := by exact_mod_cast tight.2
      rcases cut i j front.le with h | h
      · exact h
      · linarith only [prev i j, hi, h]
    next => exact prev i j
  · simp only [ite_eq_right front]
    by_cases back : j < i
    · simp only [ite_eq_left back]
      split
      next tight =>
        have lo : (get s j i : ℝ) < -(get m i j : ℝ) := by exact_mod_cast tight.1
        rcases cut j i back.le with h | h
        · linarith only [prev i j, lo, h]
        · rw [Int.cast_sub]
          linarith only [h]
      next => exact prev i j
    · simpa only [ite_eq_right back] using prev i j

private theorem close_bound {q : Fin 16 → Point} {gap : Fin 16 → ℝ} (C : Circle q gap)
    {m : T} (ok : Bounds C m) : Bounds C (close m) := by
  let angle (i : Nat) := delta C (Fin.ofNat 16 i)
  have base (i j : Fin 16) : angle j.val - angle i.val ≤ (get m i j : ℝ) := by
    simpa only [angle, Fin.ofNat_val_eq_self] using ok i j
  intro i j
  have h := DiskCovering.Exact.Root.IntegerDifferenceClosure.closeFrom_sound (B := 16) (2 * scale) m angle base i j
  simpa only [angle, Fin.ofNat_val_eq_self, get, close] using h

private theorem pass_bound {q : Fin 16 → Point} {gap : Fin 16 → ℝ} (C : Circle q gap)
    (gaps : ∀ i, 0 ≤ gap i ∧ gap i ≤ 2 * Real.pi * (arcTurnCap : ℝ))
    (s : T) (cut : ∀ i j, i ≤ j → delta C j - delta C i ≤ (get s i j : ℝ) ∨
      (scale : ℝ) - (get s i j : ℝ) ≤ delta C j - delta C i) (k : Nat) :
    Bounds C (pass s k) := by
  induction k with
  | zero => exact close_bound C (initial_bound C gaps)
  | succ k ih =>
    simp only [pass]
    split
    · exact ih
    · exact close_bound C (narrow_bound C s _ cut ih)

theorem window {z : Node → Point} {w : S → Nat} {r : ℝ} {gap : Fin 16 → ℝ}
    (C : Circle (z ∘ anchor) gap) (seams : SeamRods z r) (rods : FaceRods z w r)
    (gaps : ∀ i, 0 ≤ gap i ∧ gap i ≤ 2 * Real.pi * (arcTurnCap : ℝ))
    (hr : 0 ≤ r) (cap : r ≤ (Root.cap : ℝ)) (k : Nat) (i j : Fin 16) :
    let m := pass (short w) k
    (lower m i j : ℝ) ≤ C.turn j - C.turn i ∧ C.turn j - C.turn i ≤ (upper m i j : ℝ) := by
  have h := pass_bound C gaps (short w) (fun _ _ ord => two_sides C seams rods hr cap ord) k
  dsimp only [lower, upper]
  push_cast
  have pos : 0 < (10 : ℝ) ^ 9 := by positivity
  constructor
  · apply (div_le_iff₀ pos).mpr
    have l := h j i
    norm_num [delta, scale] at l
    linarith only [l]
  · apply (le_div_iff₀ pos).mpr
    have u := h i j
    norm_num [delta, scale] at u
    linarith only [u]

private theorem signed {z : Node → Point} {gap : Fin 16 → ℝ}
    (C : Circle (z ∘ anchor) gap) (m : T) (u j : Fin 16)
    (audited : tableOK m u j = true)
    (win : (lower m u j : ℝ) ≤ C.turn j - C.turn u ∧ C.turn j - C.turn u ≤ (upper m u j : ℝ)) :
    let p := phase m u j;
    -(p.cosine : ℝ) * dot (z (anchor u)) (z (anchor j)) -
      (p.sine : ℝ) * cross (z (anchor u)) (z (anchor j)) ≤ (p.intercept : ℝ) := by
  let p := phase m u j
  change (addressOK m u j && DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported p) = true at audited
  rw [Bool.and_eq_true_iff] at audited
  have nested := audited.1
  simp only [addressOK, decide_eq_true_eq] at nested
  have lo : (p.lo : ℝ) ≤ (lower m u j : ℝ) := by exact_mod_cast nested.2.1
  have hi : (upper m u j : ℝ) ≤ (p.hi : ℝ) := by exact_mod_cast nested.2.2
  have h := DiskCovering.N29.Lower.Exact.CirclePhaseSupport.support p audited.2 (lo.trans win.1) (win.2.trans hi)
  exact (congrArg (fun x : Point => -(p.cosine : ℝ) * x.1 - (p.sine : ℝ) * x.2) (frame C u j)).trans_le h

/-- The prices in the original phase table bound every real anchor pair with
the certified seam and face rods on the same original face atlas. -/
theorem window_prices {i : Id} {z : Node → Point} {r : ℝ} {gap : Fin 16 → ℝ}
    (C : Circle (z ∘ anchor) gap) (seams : SeamRods z r) (rods : FaceRods z (g i) r)
    (gaps : ∀ j, 0 ≤ gap j ∧ gap j ≤ 2 * Real.pi * (arcTurnCap : ℝ))
    (hr : 0 ≤ r) (cap : r ≤ (Root.cap : ℝ)) (live : (anchored i).isSome = true)
    (u j : Fin 16) (fwd : u < j) :
    let p := phase (matrixAt (g i)) u j;
    -(p.cosine : ℝ) * dot (z (anchor u)) (z (anchor j)) -
      (p.sine : ℝ) * cross (z (anchor u)) (z (anchor j)) ≤ (p.intercept : ℝ) := by
  have mem : (u, j) ∈ pairs := by simp [pairs, fwd]
  have audited := List.all_eq_true.mp (all_windows i live) (u, j) mem
  exact signed C (matrixAt (g i)) u j audited (window C seams rods gaps hr cap rounds u j)

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Comparison
open Geometry.Basic (cross sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)

open DiskCovering.Energy.Schur.Exact.HermitianSchur

abbrev E := Terms 70
abbrev Entry := ℚ × Atom 70

def mapEntry (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.V → Node) (reverse : Bool) : ℚ × Atom 92 → Entry
  | (q,.norm a) => (q,.norm (f a))
  | (q,.rod a b) => (q,.rod (f a) (f b))
  | (q,.cross a b) => (if reverse then -q else q,.cross (f a) (f b))

def canon : Entry → Entry
  | (q,.rod a b) => if a = b then (0,.norm a) else if a < b then (q,.rod a b) else (q,.rod b a)
  | (q,.cross a b) => if a = b then (0,.norm a) else if a < b then (q,.cross a b) else (-q,.cross b a)
  | (q,.norm a) => (q,.norm a)

def collect (t : Entry) : E → E
  | [] => [t]
  | (c,k)::ts => if t.2 = k then (t.1+c,k)::ts else (c,k)::collect t ts

def reduce : E → E
  | [] => []
  | t::ts => let h := canon t; if h.1 = 0 then reduce ts else collect h (reduce ts)

def minus (x : E) : E := x.map (fun t => (-t.1,t.2))
def exactMatch (x y : E) : Bool := (reduce (x ++ minus y)).all (fun t => decide (t.1 = 0))

noncomputable section

theorem canon_val (z : Node → Point) (t : Entry) :
    ((canon t).1 : ℝ)*(canon t).2.eval z = (t.1 : ℝ)*t.2.eval z := by
  rcases t with ⟨q,k⟩
  cases k with
  | norm a => rfl
  | rod a b =>
    by_cases h : a = b
    · subst b; simp [canon, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, sqDist]
    · by_cases ord : a < b
      · simp [canon,h,ord]
      · simp [canon,h,ord,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,sqDist_swap (z b) (z a)]
  | cross a b =>
    by_cases h : a = b
    · subst b; simp [canon,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,cross,mul_comm]
    · by_cases ord : a < b
      · simp [canon,h,ord]
      · simp [canon,h,ord,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,cross]; ring

theorem collect_val (z : Node → Point) (t : Entry) (ts : E) :
    eval z (collect t ts) = (t.1 : ℝ)*t.2.eval z + eval z ts := by
  induction ts with
  | nil => simp [collect,eval]
  | cons v tail ih =>
    rcases v with ⟨c,k⟩
    by_cases eq : t.2 = k
    · simp [collect,eq,eval,Rat.cast_add]; ring
    · simp [collect,eq,eval,ih]; ring

theorem reduce_val (z : Node → Point) (ts : E) : eval z (reduce ts) = eval z ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have one := canon_val z t
    by_cases zero : (canon t).1 = 0
    · have vanishes : (t.1 : ℝ)*t.2.eval z = 0 := by simpa [zero] using one.symm
      simp [reduce,zero,eval,vanishes,ih]
    · simp only [reduce,ite_eq_right zero,collect_val,ih,canon_val,eval]

theorem exactMatch_sound (z : Node → Point) (x y : E) (h : exactMatch x y = true) :
    eval z x = eval z y := by
  have zero (ts : E) (ok : ts.all (fun t => decide (t.1 = 0)) = true) : eval z ts = 0 := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
      simp [eval,ok.1,ih ok.2]
  have add (a b : E) : eval z (a++b) = eval z a + eval z b := by
    induction a with
    | nil => simp [eval]
    | cons t ts ih => simp [eval,ih,add_assoc]
  have neg (a : E) : eval z (minus a) = -eval z a := by
    induction a with
    | nil => simp [minus,eval]
    | cons t ts ih =>
      change ((-t.1 : ℚ) : ℝ)*t.2.eval z + eval z (minus ts) = _
      rw [ih,Rat.cast_neg]
      simp only [eval]
      ring
  have z0 := zero _ h
  rw [reduce_val,add,neg] at z0
  linarith only [z0]

theorem mapped (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.V → Node) (b : Bool) (z : Node → Point) (ts : Terms 92) :
    eval z (ts.map (mapEntry f b)) = eval ((Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b) ∘ z ∘ f) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨q,k⟩
    cases k <;> cases b <;>
      simp [eval,mapEntry,ih,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Function.comp_def,sqNorm,sqDist,cross] <;> ring_nf
    simp

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Comparison
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.Energy.Graph.Exact.ClosedTurnGaps Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
theorem circle {q : O→Point} {g : O→ℝ} (ord : K9.Classification.SixteenNinePlain.Ordered q g) : Nonempty (Circle q g):=by
  obtain ⟨base,ph⟩:=K9.Classification.SixteenNinePlain.ordered_phases ord
  let p:=prefixSum g
  let v:=fun j : O=>(base+p j.val)/(2*Real.pi)
  have pos : 0<2*Real.pi:=by positivity
  have endAt : p 16=2*Real.pi:=(prefix_all g).trans ord.degree_one
  have monotone : Monotone p:=by
    intro a b h
    apply Finset.sum_le_sum;intro i _
    split_ifs <;> first | rfl | exact (ord.nonnegative i) | omega
  have point (i : O) : q i=boundaryPoint (v i):=by
    rw [ph];dsimp only [v,p,boundaryPoint]
    rw [show 2*Real.pi*((base+prefixSum g i.val)/(2*Real.pi))=base+prefixSum g i.val by field_simp]
  refine ⟨⟨v,point,?_,?_⟩⟩
  · intro i j leq
    have bot:=monotone (Nat.zero_le i.val)
    have top:=monotone (show j.val≤16 by omega)
    have ord':=monotone (show i.val≤j.val from leq)
    rw [endAt] at top;change prefixSum g 0≤_ at bot;rw [prefix_zero] at bot
    dsimp only [v];rw [←sub_div];constructor
    · exact div_nonneg (by linarith only [ord']) pos.le
    · apply (div_le_iff₀ pos).mpr;linarith only [bot,top]
  · intro j
    have wrap : ∀ j : O,((j+1=0 ∧ j.val+1=16) ∨ (j+1≠0 ∧ (j+1).val=j.val+1)):=by decide
    have step : p (j.val+1)-p j.val=g j:=prefix_step g j
    rcases wrap j with ⟨last,eq⟩|⟨notlast,eq⟩
    · rw [eq,endAt] at step
      simp only [v,last,ite_true,Fin.val_zero,show p 0=0 from prefix_zero g,add_zero]
      field_simp [pos.ne'];linarith only [step]
    · simp only [v,ite_eq_right notlast,add_zero,eq,←sub_div];congr 1;linarith only [step]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length vsub)

open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide

variable {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card = 16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S → Nat} {b : Bool} {a : S}

theorem tips (Z : Placed W w b a) (hr : 0 ≤ r) (i : O) (x : Site) (hit : x ∈ endsAt i) :
    length (vsub (Z.z (anchor i)) (Z.z (center x))) ≤ r :=
  seam_length Z.seams hr i x hit

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
