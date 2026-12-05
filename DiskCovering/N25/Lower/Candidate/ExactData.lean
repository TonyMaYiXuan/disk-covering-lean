module

public import DiskCovering.N25.Upper.QuadraticPair
public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

/-! Exact candidate data, decoded in Lean. The full mathematical check also
checks all expected sizes; a failed decode cannot pass that check. -/
namespace DiskCovering.N25.Candidate.Data

private def readRat : CompactData.Reader ℚ := fun c => do
  let (n, c) ← CompactData.readInt c
  let (d, c) ← CompactData.readNat c
  if d = 0 then none else some ((n : ℚ) / (d : ℚ), c)

private def readPair : CompactData.Reader QuadraticPair.Data := fun c => do
  let (a, c) ← readRat c
  let (b, c) ← readRat c
  return ((a, b), c)

private def readData (p : CompactData.Payload) : Array QuadraticPair.Data :=
  (CompactData.parse p (CompactData.readArray readPair)).getD #[]

private def weightWordsPayload : CompactData.Payload := ⟨513, "3k 1 o -1 1c -1 1c 1 1c @8,1k @1o,1o @1w,4 1 g -1 o @4,4 -1 c 1 g @c,d @2o,b @8,8 @1c,9g"⟩
@[no_expose] def weightWords : Array QuadraticPair.Data := readData weightWordsPayload

private def responseWordsPayload : CompactData.Payload := ⟨4673, "wg 1 1 0 @2,1t @1w,qk bvb95kh 12ovf29c ctf0ft 6g58idk 5upqiv1 12ovf29c -hxqez7 6g58idk -46n8yaz 12ovf29c lqjzyr 6g58idk -11yh2pj 12ovf29c 6kn17b 6g58idk 41of0h5 12ovf29c -fcqfz9 6g58idk -1k0jigb 12ovf29c 812z7b 6g58idk 340o731 12ovf29c -btwk6v 6g58idk 19bw6lt 12ovf29c -41blnv @4,5 @c,4 @k,4 @s,4 @10,4 @18,4 @1g,4 @1o,4 lvxf9pb 12ovf29c -8hzs2g 2f1yow3 @4,4 -e5qmx15 12ovf29c oownya 2f1yow3 -xn5xpt 12ovf29c 47ow9b 4u3xds6 6pbfhsn 12ovf29c -kd4otb 4u3xds6 -lt28e1 12ovf29c 2l8bl1 4u3xds6 2soa0rj 12ovf29c -8a6a4p 4u3xds6 -3tnkfyh 12ovf29c 6czla4 2f1yow3 7hd09yn 12ovf29c -bmplm4 @4,5 @c,4 @k,4 @s,4 @10,4 @18,4 @1g,4 @20,8 @3s,1k @20,8 @3s,1k @5s,g @7k,1c @5s,g @7k,1c @9k,o @bc,14 @9k,o @bc,14 @dc,w @bc,w @dc,w @f4,w @dc,w @f4,w @dc,w @f4,w @dc,w @f4,w @dc,w @bc,w @dc,w @bc,w @dc,w @bc,w 1uao1xn 6g58idk -1r9uuq7 jcfpj4o @4,4 -6ywt7r 1m1b4le espts8 2f1yow3 2u3fd7 1m1b4le 1vum8h 9o7urkc lx6afz 6g58idk -nkfx1v jcfpj4o -4kp0kh 6g58idk px8xi5 jcfpj4o 6df2rj 1m1b4le -jg1fsd 9o7urkc -28lowz 1m1b4le 87bbi7 4u3xds6 wfgxdn 6g58idk -1j5kewv jcfpj4o @4,4 @c,4 @k,4 @s,4 @10,4 @18,4 @1g,8 @1o,4 @20,1k @28,g @40,1c @48,o @60,14 @68,w @80,w @68,w @80,w @68,w @60,w @68,w @60,w 1 g 0 1 @4,1o 4bv5rsv 9o7urkc -1z70aih jcfpj4o cbjirr t0nkap -dnvv4w 2f1yow3 -7kjga1z jcfpj4o 34wuyqv 9o7urkc -wyey3r 6g58idk 2cqjbod jcfpj4o q0j2v1 2f1yow3 -3qxpxdn jcfpj4o -1aqd3x 382m96s 74mc81 9o7urkc kpp8ov jcfpj4o -37rs5h 9o7urkc 2inlp7 6g58idk 26del1 jcfpj4o rga441 9o7urkc -vdwizt jcfpj4o 9aw3c5 1m1b4le -8xhau5 2f1yow3 -27bgs0z jcfpj4o vuuj81 9o7urkc g1crl1 6g58idk -peyx0n jcfpj4o 1ehpsz 4u3xds6 5de8id jcfpj4o -8jws1z 382m96s p7j72p 9o7urkc 2qzzb0j jcfpj4o -phbgmn 9o7urkc eeektj 6g58idk 1ikofy1 @1o,5 @1w,4 @c,4 @k,4 @s,4 @10,4 @18,4 @1g,4 @1o,4 @1w,4 @24,4 @2c,4 @2k,4 @2s,4 @30,4 @38,4 -497voy5 12ovf29c ll39fb 2f1yow3 4ew2abn 12ovf29c -23kyvh 2f1yow3 564hsxz 12ovf29c -ie563n 9o7urkc 2q2dakv 12ovf29c -9kv961 9o7urkc 27gwu1j 12ovf29c -7c6xcp 9o7urkc -1aa3vk1 12ovf29c dgtlip 9o7urkc 7tmn28b 12ovf29c -b6ex4n 2f1yow3 2jr7tij 12ovf29c -2uhxna @4,5 @c,4 @k,4 @s,4 @10,4 @18,4 @1g,4 @1o,4 4lxjpcb cwah0r4 -m2mhhh 382m96s b2svhj cwah0r4 3f0zp5 1m1b4le @4,4 @c,4 -2w54ly1 cwah0r4 ojnwvr 382m96s -z9wyhh cwah0r4 2mllpm t0nkap 2zg25sj cwah0r4 -7i5g1b 1m1b4le -2n8j9s1 cwah0r4 kfcvdx 382m96s 45iqfkj cwah0r4 -mweas7 382m96s wto6e7 cwah0r4 -l1djj t0nkap @4,4 @c,4 @k,4 @s,4 @10,4 @18,4 @5k,8 @7c,1k @5k,8 @7c,1k @5k,8 @7c,1k @5k,8 @7c,1k @cw,g @eo,1c @cw,g @eo,1c @cw,g @eo,1c @cw,g @eo,1c @k8,o @m0,14 @k8,o @m0,14 @k8,o @m0,14 @k8,o @m0,14 @rk,w @tc,w @rk,w @tc,w @rk,w @m0,w @rk,w @tc,w @rk,w @tc,w @rk,w @tc,w @rk,w @tc,w @rk,w @tc,w @rk,w @tc,w @rk,w @tc,w @rk,w @tc,w @rk,w @m0,w @rk,w @tc,w @rk,w @tc,w @rk,w @m0,w @rk,w @m0,w"⟩
@[no_expose] def responseWords : Array QuadraticPair.Data := readData responseWordsPayload

private def contactWordsPayload : CompactData.Payload := ⟨585, "42 1 1 0 @2,5 2 3 1 6 2 3 -1 6 0 1 1 2 @4,4 1 3 @m,6 @u,4 @10,4 -2 @w,5 1 6 0 1 -1 @w,5 @i,5 3 0 1 -1 @1s,7 -2 3 -1 6 @10,4 @w,6 -1 2 -1 @1s,5 -2 @1y,5 @10,4 @2k,4 @10,4 @2o,6 @1w,4 2 3 @10,4 1 3 @2,4 -1 3 4 3 -1 3 @i,4 @36,7 @q,5 -2 3 1 1 -1 @w,5 @c,5 @10,5 0 1 @10,6 2 3 @3e,4 @1m,4 @2,4 1 3 -4 @10,7 @36,7 @14,7 -1 @y,9 @32,4 @10,4 @2g,6 @5s,5 @14,5 @6s,4 1 @6w,6 6 -1 3 1 2 -1 @7c,7 1 3 @6g,5 @5w,5 @k,4 0 1 @k,6 @18,4 @k,7 @6g,4 6 @72,6 @8a,6 1 1 -2 @5k,4 @1k,5 1 @1k,7 @6e,4 @5g,4 @74,6 5 6 -2 @6e,9 @6y,4 @9k,5 @2w,5 -1 1 2 @70,7 -1 6 @1w,4 @44,4 @1w,4 @7w,4 @7s,6 -5 @48,7 -2 3 @1w,6 @88,8 @ag,5 2 @a2,4 @1w,4 -4 @48,7 -1 @60,7 @bq,4 @9s,4 @cg,6 @1w,4 @86,8 @8q,4 @bc,5 @5k,5 @58,4 @by,6 1 6 @1w,4 @7c,4 @1w,4 @ao,4 @9k,6 @58,4 @84,4 @4o,4 @e4,6 @a0,6 @fs,5 2"⟩
@[no_expose] def contactWords : Array QuadraticPair.Data := readData contactWordsPayload

end DiskCovering.N25.Candidate.Data
