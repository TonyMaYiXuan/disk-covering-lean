module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.CentralData.Codec
public import DiskCovering.N19.Lower.Hexagon.CentralRangeChecker.Check
public import DiskCovering.N19.Lower.Hexagon.CentralTrigData
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.CentralData.Codec
meta import DiskCovering.N19.Lower.Hexagon.CentralRangeChecker.Check
meta import DiskCovering.N19.Lower.Hexagon.CentralTrigData

@[expose] public section

/-! Deterministic central-range partition subtree with 156 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block002
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), 0, (267857142857 / 500000000000)], ![(1207 / 1600), (1 / 4), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨546, "q 1 1 8 2 1i553lft 2jvmu3nk 0 2f 3k 1 1 g 0 3jh 4xs 1 1 w 2 76epz5rz cre66i9s 1 3 w 2 7v0p0sm3 @6,1 2 1x7stch5 36ujjmkg 2 40l3e3nt 6dp3394w 1 3 \
g 0 367 @o,2 7 w 1 5 w 2 3oa3va8r @f,1 0 79l 9vk 1 f 1s 1 b 1s 0 6wb @9,2 d 1s 2 y821pkh 1lf9rta8 2 7rxy539b @16,2 3z1py8zf @o,1 2 1mg6qdqh @1x,2 ept jr4 \
0 1 2 3 -93f3l 2b -97msx g 3 4 -aw181 i 5 -ed1rl y 6 -eegbm n -ed3jl 12 4 7 -axfsh -1q 6 -ayuci n -axhkh 12 7 6 -efuw2 -h -eei41 1k 6 -eio0y -i -efwoh 1l \
2 3 -90qq9 -58 8 -94yf5 r -93n0x h 3 8 4 -ary9t k -ed6ip 1s 4 -as1g1 -10 5 @3,1 29 -cknkh 1l 8 4 -aw5z5 -2z 7 @f,1 2e 9 -eel2x 1j -ed83l 17 4 7 @i,1 -3w \
-atg0h 1n 7 a -cknk9 1o -ckp5d 16 a -ed9op t @5,1 1e 1 2 b c -5s0tt -ar -9bui9 w c -5w8j5 5 d -9d92p 1b -9enn5 15 b 4 e 6 -b08wy -1e -ayw4x 1j 6 -b321u \
-g -b0apd 1m e 6 -ek2le -u f -eipt5 2a -ehcmp 14 6 -elh5u -22 f -ek4dl 2i -eir75 1i 4 d 6 -b4gma -55 -b33u9 29 6 -b79r6 -o f -b4ieh 2g -b3581 1j d 6 g \
-cvo6a -2y -eoaaq 1o f -eliy1 1g g -csy7l 1o -ek5rl 2d 6 g -cyhb6 -59 h @f,1 1t -epov6 16 f g -cvpyh k -emxih 2a g -cucs1 -c -emywh 2f 2 b 8 c -5nxvl -f6 \
-97rk1 1m c -5mmhd -v -96g5t 23 8 c -5s5kx -w -9bz9d 2e c -5qu6p -13 d -97uq9 33 a -999ah 2c -97wb5 1f b 8 4 e -axkjl -65 9 -ayz3t 1m -axm4h 17 e 9 \
-efznd m g -cnf41 1f -eemo1 2d 9 g -cq6nt -1n -ehe7t 2f g -cotoh -q -eg18h 2j 4 e a -auukp -7p -auw5t 16 a -axnpl y -awaq9 1e e a g -cm24p t @4y,1 2l g \
@4z,1 -y -edb9t 2o a g -cngp5 -1p i -eeo95 2o @2,1 1e g -cnia9 -2c i @f,1 2s -eepu9 1g 8 4 d 9 -b0do9 -ba -b0f9d 1g 9 -b36t5 v j -997pd 1s -b1ttt 2f d 9 \
g -crl89 -23 k -eiss9 2g @2,1 1e g -crmtd -20 k -ehfsx 2m -eiudd 1e 9 g -cued5 -36 h -ek7cp 2k l -ellx1 1e -ek855 12 g h @l,1 -31 -ct1dt 1g h m -eiud9 17 \
-eiv5t 11 m -ek8xp f @5,1 12 4 d a j -96g5l -b7 -az2a1 2h j -96hqp -u -axpap 2l a j @4a,1 -1g -b0guh 2l j @4d,1 -v h @c,1 2o -az3v5 1j d a g k -cov9l -3l \
-cq9u1 1g k -eg2tl 19 n -ehhdx 1g -eg3m1 10 g k @37,1 -3c -cowup 1i k o -eepu5 1c -eeqmp y o -eg4el j @5,1 z a g h @u,1 -47 n -croed 1h -cqamh 10 h @x,2 \
9 -ehi6h 11 n -eivyd h p @6,2 @2,1 1f g h o -cowul -4r -coxn5 z o -cqbf1 k @5,2 h @16,2 c -eg575 z o p -ehiz1 k @2,1 1f p @9,1 -f @2,1 1g"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block002
