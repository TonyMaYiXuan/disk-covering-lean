module

public import DiskCovering.N24.Lower.B14.LeafCoreFrame
meta import DiskCovering.N24.Lower.B14.LeafCoreFrame

@[expose] public section

namespace DiskCovering.N24.B14.LeafCoreFrame
open CompactData

def frameCode : Payload := ⟨577, "g0 b54 0 b55 g b56 w b57 1c b58 1s b59 28 b5a 2o b5b 34 b8g 4q b8h 4a b8i 3m b8j 42 b8k 4i b8l 4y b8m 5e b8n 56 beo 5s bep 68 beq 6o ber 71 bes 6l bet 65 beu 74 bev 7h br4 7k br5 80 br6 7u br7 8g br8 7o br9 84 bra 7y brb 8k bvs 16 bvt q bvu a bvv 3e bvw 2y bvx 2i bvy 22 bvz 1m c94 3k c95 40 c96 4g c97 4w c98 5c c99 54 c9a 4o c9b 48 cg0 6y cg1 6i cg2 62 cg3 79 cg4 7e cg5 5x cg6 6d cg7 6t hgw 1n hgx 17 hgy r hgz b hh0 3f hh1 2z hh2 2j hh3 23 ma8 35 ma9 1 maa h mab x mac 1d mad 1t mae 29 maf 2p mgw 57 mgx 4r mgy 4b mgz 3n mh0 43 mh1 4j mh2 4z mh3 5f mtc 7i mtd 5t mte 69 mtf 6p mtg 72 mth 6m mti 66 mtj 75 mxk 49 mxl 3l mxm 41 mxn 4h mxo 4x mxp 5d mxq 55 mxr 4p nbc 6u nbd 6z nbe 6j nbf 63 nbg 7a nbh 7f nbi 5y nbj 6e ni8 8l ni9 7l nia 81 nib 7v nic 8h nid 7p nie 85 nif 7z yxs 24 yxt 1o yxu 18 yxv s yxw c yxx 3g yxy 30 yxz 2k 18kg 2q 18kh 36 18ki 2 18kj i 18kk y 18kl 1e 18km 1u 18kn 2a 18xs 5g 18xt 58 18xu 4s 18xv 4c 18xw 3o 18xx 44 18xy 4k 18xz 50 1920 6f 1921 6v 1922 70 1923 6k 1924 64 1925 7b 1926 7g 1927 5z 19fs 7s 19ft 8m 19fu 7m 19fv 82 19fw 7w 19fx 8i 19fy 7q 19fz 86 19mo 76 19mp 7j 19mq 5u 19mr 6a 19ms 6q 19mt 73 19mu 6n 19mv 67 1xvk 2l 1xvl 25 1xvm 1p 1xvn 19 1xvo t 1xvp d 1xvq 3h 1xvr 31 2h4w 2b 2h4x 2r 2h4y 37 2h4z 3 2h50 j 2h51 z 2h52 1f 2h53 1v 2haw 87 2hax 7t 2hay 8n 2haz 7n 2hb0 83 2hb1 7x 2hb2 8j 2hb3 7r 2hoo 60 2hop 77 2hoq 7c 2hor 5v 2hos 6b 2hot 6r 2hou 6w 2hov 6g 2hvk 51 2hvl 5h 2hvm 59 2hvn 4t 2hvo 4d 2hvp 3p 2hvq 45 2hvr 4l 2z2g 12 2z2h 1i 2z2i 1y 2z2j 2e 2z2k 2u 2z2l 3a 2z2m 6 2z2n m 3vr4 32 3vr5 2m 3vr6 26 3vr7 1q 3vr8 1a 3vr9 u 3vra e 3vrb 3i 4ah4 8 4ah5 3c 4ah6 2w 4ah7 2g 4ah8 20 4ah9 1k 4aha 14 4ahb o 4xso 6h 4xsp 61 4xsq 78 4xsr 7d 4xss 5w 4xst 6c 4xsu 6s 4xsv 6x 4y6g 4m 4y6h 52 4y6i 5i 4y6j 5a 4y6k 4u 4y6l 4e 4y6m 3q 4y6n 46 4y9s 1w 4y9t 2c 4y9u 2s 4y9v 38 4y9w 4 4y9x k 4y9y 10 4y9z 1g 5ru8 n 5ru9 13 5rua 1j 5rub 1z 5ruc 2f 5rud 2v 5rue 3b 5ruf 7 5s7k p 5s7l 9 5s7m 3d 5s7n 2x 5s7o 2h 5s7p 21 5s7q 1l 5s7r 15 5se8 47 5se9 4n 5sea 53 5seb 5j 5sec 5b 5sed 4v 5see 4f 5sef 3r 73sw 1h 73sx 1x 73sy 2d 73sz 2t 73t0 39 73t1 5 73t2 l 73t3 11 7ri8 3j 7ri9 33 7ria 2n 7rib 27 7ric 1r 7rid 1b 7rie v 7rif f"⟩
def entries : Array ℕ := (parse frameCode (readArray readNat)).getD #[]
theorem valid_entries : (parse frameCode (readArray readNat)).isSome=true := by native_decide

def lookupFrom (entries : Array ℕ) (k : ℕ) : Option Frame := Id.run do
  for i in [:entries.size/2] do
    if entries[2*i]?=some k then
      let v := entries[2*i+1]?.getD 320
      if h : v/16<20 then return some ⟨⟨v/16,h⟩,decide (v/8%2=1),⟨v%8,by omega⟩⟩
  return none

def lookup (k : ℕ) : Option Frame := lookupFrom entries k

@[noinline] private def checkCoverage (table : Array ℕ) : Bool :=
  coverage (lookupFrom table)

theorem covered : coverage lookup=true := by
  change checkCoverage entries = true
  native_decide
attribute [irreducible] frameCode entries lookup

end DiskCovering.N24.B14.LeafCoreFrame
