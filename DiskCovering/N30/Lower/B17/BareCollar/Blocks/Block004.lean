module

public import DiskCovering.N30.Lower.B17.BareCollar.Physical
meta import DiskCovering.N30.Lower.B17.BareCollar.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar.Blocks.Block004
open Geometry.Basic (length)

def ids : List Nat := [200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213]
def payload : Exact.Certificate.CompactStream.Payload := ⟨743, r"00C1&2L/V@4,O3og/P?Dg#ckkbB]1Xtk9p3$-@D_UM*5x2xX?0-mle9,6/@(u&n4[54UY6Avhnei-r8*7%:rmLZARAq:2CzBu/0K!_3lb]sZhEz6dAg4/e/0?M1kj8g;hY]B*-EiaN:6PY8@v]:poe(0Bf[x)pVcDgXj/NT2_ZMCt$.s9WL!,Qxhd0?)G50dH@J7vGe[NU3)Kr3e9Y&/(ixAO(5;b-JTLPs%ueY.NL9x8Spj6wiwi00M8xpaA45sAlpA/hYO=km64)PP3:)nwXeDKrTOl00cKx&-X(:XAlo1:PO,E0q^lw23eaRIms(&auompC[3:IuVr#H?)x2zWz(98S8faT)lE5jhb:qI6h)u@0pz*:0@@@=Y,v_F?r-]&1YAH03x*:I?c;RvHhcpAATADNKo-^x!,xgkkOq+aaE_rJ0[9vR0S!EZUGa,R+ISOAVcIm$*TLG]5yt3fPZprqK3.!#04[Xq00c6c&-X(:jQ^iOnsEVA5Rc(sf1(,vkT:;faJTR,-;Mv;h5oOP@$#0NxRuhao#_c1ZQ$s%r?)mO4J[gwFZ+;-5c@N_0*JH#06::O#05$-0d(HyXP:)x;a&3&LkI%i?56=H0K40ipnF!-l]U_^a)7%BaR6J=1a2S~NPcm^B]+hPi82DQ!zz-H6#xM;L]I:7Uhyv1(]t5Y%--msktHn;GP*QK0y*g#KmbjS6aXBBoj;Og/bS)DP:-x0K%664Rl:1^04A~h01iT+MM+qSR?qChQShlRLRzsSYchsWODZXK0&B9A0OTqF02)Z3f&xV9oC58.F0Kt&3iUUD2n1X_APbn9xs;;pnGGvIy(K?k0T&Pg96&nan-eJeC%vTWRdr6#Z]]aU-0uTvKmiSUbO0!eSC88v2*1I+uhBXHDD6UU+87_T:@rxA/MLQpLs&Qh3L;+^R=@^x=NN;8n1BK/u3#:10?)ttPvt(;?k9H41:8UueE]o,Y15yiF.DWr8B:z5Oz*.49ECst/7AId6A]9w+*O-SfjNYw1oZ,SlpW~GNNA[hkPDyRKmiPUbO0!eqd)[+:6_1R)oO@sQQImmL-Rqs048Q701iT+w1NnVQcOuHQBJAZA0VQ~RboX2FX?I[IwfNhJwOG=MW6tN1iAneDp8-UF2@(HAk_7oSCj(nMZ?HFy2RjsZ&daGTCfYUfV%lbu[*Ryy-yh)0e27u96(0mMI7hqUq&6jNl8;f1_(~deE@*@v-Yv.7eE4tZNkLewvP7gX[r0k45G$C+U:PBDO-qO00A]bPylijbpQ.]s&N4#PDvzRU9zIPypriPMGXTbynO+65oiD*EG~cr[k_RHJ7_F&=JYcsAQjdlu9&6Eqfv;]r~nD6B7g&s6Q_=bl~M/?r5m?lxPZ9!3zE,J1,%sjf&q6BWCH2dE;^]WUlfbrOZ)/oMZ?HF5DvJ2"⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem accepted : accepts payload ids=true := by native_decide
attribute [irreducible] payload

def block : Checked := checked payload ids accepted
theorem id_map : block.val.map DiskCovering.N30.Lower.B17.BareCollar.Row.id=ids := checked_ids payload ids accepted
theorem size_eq : block.val.length=14 := by
  have idsCount : ids.length = 14 := rfl
  simpa only [List.length_map, idsCount] using congrArg List.length id_map

end DiskCovering.N30.Lower.B17.BareCollar.Blocks.Block004
