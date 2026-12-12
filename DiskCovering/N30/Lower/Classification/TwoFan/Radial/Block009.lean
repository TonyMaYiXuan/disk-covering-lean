module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block009
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid readChart)

def payload : Exact.Certificate.CompactStream.Payload := ⟨826, r"0RdA(2:/GV784Q;6I31/W&lM*$14V4lCAAWy17,s+T~XT:z#cg]&n.^VRk@T76+?5G-ppbfeN?8w+ilkW9y(c1_)E]GPfh_:gDeFOPOksE(fMhx^d]M?W006H_Dn-97ov)L)%AbU/#5G]1]@3Jl-YCZhp&*M?;tURfJNoPujA=?=q!b!~d.EPcXIYkLATY!^]B%%]7P!WtVROb6bTUt#9oPh2^h8R=(E1JT!x(L(vY%ZaXmc7nS4:j4qX2B9_.Oj-o[X&IQrcfs*9bzd:]XZr)tDNdaVY-UlMC20Ew?2K9sv;N*.ds.=mLa$PArB[)6dDVK?4J+-MzsjiECd)G*^sH;V$ZS~:B-=xopAIqP5t!4AVsKW6LcO.xm,,XWKmLlq7e*m.s:y?+(&]25g9U7.;Ja_!7Z~F1J8NciXCxndnmJlC+kZ)rtGC]r!h_^aOn[3mFKgSL5C.6iYosmq-&UQmH18aUb&JC?ksE^D.a100SO?G/2bv7K[jEG~y$_%C3@7MF0h%g[Ydu-cksqK;$GrI&$0M6@W$ivK6xWIp/P4n=;0XIy5,EsFaV^B-WG!4ziBLVrjFAnuAV7=chX:f$kHKoDxg,7Ozv4Hu;g$BV1$[u:3,v!66RF8t-[cn*n./4i5U$6)3di#Jk3D;X406x9oe*n4brb56Ty!qO;y[&yYu;hkuO(M*?dxk;cR_)ZrY;]:b3_(QO]z[k$]gMCD9WvpD%+/5uCME=Fl2Ktr9A!aBF/:Ka76Y(?tytQ+]]$4k2^aQuOvg-.@eL%_S2r+px-2B@NgQeF*KSOFDigfJ9R9J4X4TCNc_tC6#4.giAoJD[V]-]@Fo#2wTER7Rv!2ysq#Y!Wayv8L::60.T=:Nlc,GCWBnOAtytxC]#!sq=FeDPW?]cUhLOe;f!*X2GJkGxmWwE62J%]$Be-PG(FUiuu0t%K&m!z2%q6~6Su3G=(+$)3DO4Xre8]R[Pff9lf8[m+2bk)sgC8LFR$)Qt!;q&mtF*D*@T^-(;t/t-9^HNfT2[)k,P67[&3C1bDS1A-3[jxVa#BHdG-~ya)4ofh34abni,)iRxk*ean5d=AEX)^2_8a!cc?WnlgSKG~8+!8]B6oAGNCx9kWA%j]GtE=?qNy]mnf:w,7%,ax?O/ROx2Y0+:Lp66iO3m:RTryz!#TxL?jF6z9pD?SIAwx#4QZYbUXjF~O6Ri@c$I*.$)zY0C?.*SKSz@lUe]YIh%HoUg19avwpc/YcB(I!/B0(#/(+^NhMnX(oU/VKp5Y^&yeLR.C1tY#Ci]V+XGEmg9YV9MAFp;f!(6L67H9LfF4CzVjVdcmhBh6kDqJ#[Zk?C1h$R=gUV/?EpwX8fnh.x:]0vJXW-FgNR.tUKc0wiRrwR60O[NIYg5U_1K0CR2(3lxF!8(V:nn$?$te)kL-(vrPa.o=pzWHLqYeg=xc3&b?bzQ@,W-*RK7ztkH!SdCQFuFZhq7$Mg7O7uAgV9rsFOO)Vq9xRctM%CesB9bIif%$5]j%_LCGbLh]o[butg;ZY#V~;G&w!TJ9,Z:HwXv&ky.K:Ox1?@W;A-CIIzS.3$FXd$0RYM++tDuTD,WWMOB$?2CAnRyA(8Sn~,@VU)cCM%J*HB;!,I9Zo$NrR[VKFMW20Rvnkj1OK?g!;kv_NLG0!SHs24.F3O/NbZFq(?3VKL@NR:@~qpNk;Zz8Qs4T+qS3Ai*FFBiDyj]y7#(-&S~=Z@h=qdsj/-.C,v)u*nbM.NoGFvP~F$#2z0JM1s_a5g,jj*z),/jbsSi12$tYwM-vB7..X9tYrAsgCm3F%@1qkhxpypYU,7a4F(oJi6Fo^Yyrr9hcg%s![EUu?xC[&gb=?p7[7$oRL#ZthSR)be5iTDkuS;vvV4Iv2O[mAO8Y6c0?(vUwRmWTO&Jv7s!TeF8zB,a:J+QL?kJK2&,+)gXpM0ZBsB#Kzqz~iaMGko0M:"⟩
attribute [irreducible] payload
def cells : Array Int := payload.decode.getD #[]
attribute [irreducible] cells
def row : Chart := readChart 3 9 cells

theorem angular_valid : AngularValid row := by native_decide
theorem price_valid : PriceValid row := by native_decide

end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block009
