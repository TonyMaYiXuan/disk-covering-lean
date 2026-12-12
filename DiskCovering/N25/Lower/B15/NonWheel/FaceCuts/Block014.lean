module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block014

open _root_.DiskCovering

private def payload : Exact.Certificate.CompactStream.Payload := ⟨1841, r"00C1&0RRrM1q1?EBt!_ZG5~mk59a[7-l01q=yC6hVw*l,j+4]QZfqyd25HC!5D9+#4,J4-7(B+#vk)$PfDQV009L^$oIr)*laoC+vqa8_7qHng3=~R9iW$,ebm%I@U625E#0oEvAn?z(,jLsB3VQ)whSUz;6^B.~5TKtR0oo1,;a@n6fRl(1D;.QQ*=Jxm-fz3])PRC-+U=W*fOj+o9jgOv01m8xbs&qXNQ/$~b7mk:f*e9G&kg6=OcSQyjo:qGo*_sfNC,h&Aq@zJ5Gj5r?$YksWH)r5C+cyZ@7Fv/RGwf!1pH(J)M5wmLeRj2yn1k-z#Xd(paZp_4%9-qSu9!*VMV~N+OX5qqU%=zeBcLbAUm&x;z#tc8F.tH7%U+P?PthH3v(O_D[7q$z&lX=JA~QhehXG$J49WA0lmH$+SmfN&Ork(+VTmi397&WtH5@K2WwC!kW-HL+]cBSAb$[bJFWrTz#XhWzTOV.Y[_L2B7*e^7l^.K$bweYykTJg1GVsxNC@371POqaIfW/-U.DO0Mgoe#0*s(b7D543?dJ[qDmxg3W1xZj.n4uO"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit.RowEntry := DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec.decodeRows payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block014
