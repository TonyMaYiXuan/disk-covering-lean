module

public import DiskCovering.N28.Lower.B17.OneEar.Evidence
public import DiskCovering.N28.Lower.B17.K10.Origin
meta import DiskCovering.N28.Lower.B17.OneEar.Evidence
meta import DiskCovering.N28.Lower.B17.K10.Origin

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Checks.TenOrigin.Core.Block002
open DiskCovering.N28.Lower.B17.OneEar.Core.Evidence Exact.Certificate.CompactData

def payload : Payload:=⟨373, "1a 1p 0 7h0wa4gy65qpc6pfe 0 6 0 0 2hkxid 1p 1 7h0wa4gy65qpc6pmi 0 7 0 0 2lfscz 1q 2 11txsf956ythy4hm 0 0 0 0 1jdjgr 1q 3 11txsf956ythy4oq 0 1 0 0 1ly3lu 1q 4 11txsf956ythy52y 0 3 @g,4 5 11txsf956ythy5a2 0 4 0 0 x8ugy 1q 6 7h0wa4h0xjlrmwcog 0 6 1 0 0 1h7t74 1q 7 7h0wa4h0xjlrmwcoh 0 6 1 1 0 2hbyzw 1q 8 7h0wa4h0xjlrmwcoi 0 6 1 2 0 2hbyzw 1q 9 7h0wa4h0xjlrmwcoj 0 6 1 3 0 2c7eu3 1q a 11txsf956ythy62i 0 8 0 0 x8ugy o b ahw0weyf6f3nefpw9nj9 0 a 0 0 1o5751 p c ahw0weyf6f3nsgtt3p7p @8,4 1m349s q d ahw0weyf6f6f6bjdxld1 @g,4 1pq24y r e ahw0weyf6f6fkcnarn1h @o,5 1r f 11txsyvvpcpmiqey @30,4 18s3fb 1r g 11txsyvvpcpmiqm2 @30,4 zuwtb 1r h 11txsyvvpcpmir0a @30,4 zuwtb 1r i 11txsyvvpcpmirei 0 5 @o,4 j 11txsyvvpcpmirlm @4c,4 zuwtb 1r k 11txsyvvpcpmirzu @28,4 zuwtb s l 1h52ebofxpjj6f1xu1x @28,4 1biwsy t m 1h52ebofxpjx7iyrvqd @2g,4 19ipop u n 1h52ebsbje29yvkhr39 @2o,4 1ak1k6 v o 1h52ebsbje2nzzhbsrp @2w,4 18yg8e w p ahw17b57h054pmcadu1x @34,4 1ppg6j x q ahw17b57h0553ng77vqd @34,4 1ppaxz y r ahw17b57h07whi5s1rvp @34,4 1nu1bd z s ahw17b57h07wvj9ovtk5 @34,4 1nu6w1 0 t ahx439nlstzqfi7xk50l @1s,4 2eyh3c 1 u ahx439nlstzqtjbue6p1 @1s,4 2uyej3 2 v ahx439nlsu2i7e1f82ud @1s,4 2evjge 3 w ahx439nlsu2ilf5c24it @g,5 4 x ahx439nltdp8prxjsorp @1s,4 2fq03n 5 y ahx439nltdp93t1gmqg5 @o,5 6 z ahx439nltds0hnr1gmlh @g,5 7 10 ahx439nltds0vouyao9x @1k,5 10 11 7mhrgs8oyw9zwab8l @1s,4 14s8ot 8 12 1i7yc359kdro9xh2vz9 @1s,4 2hns2d 9 13 1i7yc359kds2b1dwxnp @1s,4 2hn348 a 14 1i7yc359kgjg5qyqtt1 @1s,4 2hgpxc b 15 1i7yc359kgju6uvkvhh @o,5 c 16 1i83s6jeuwibv8o4z8l @1s,4 2ho7fc d 17 1i83s6jeuwipwckz0x1 @1s,4 2hku44 e 18 1i83s6jeuza3r25sx2d @8,5 f 19 1i83s6jeuzahs62myqt @o,5"⟩
def items:=readItems payload
private def bankBlock := (K10.TenOrigin.blocks.get ⟨2,by decide⟩).2
private theorem authentic : items.all (atBlock bankBlock)=true:=by native_decide
theorem valid : ∀s∈items,TrueRow s:=fun s h=>trueRow bankBlock s (List.all_eq_true.mp authentic s h)
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.OneEar.Checks.TenOrigin.Core.Block002
