module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block018
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0^8S*009Ak5)lvxFcK0H0009L0]]R3ptO.vjV~Kb(O$H5]L4WQIkT+HYczn)vg1t3C+N!(8H^@fM91l_3_rhT#J-glGJ6i3kg$Xdn*r#,uei(q?)S9+;F,DBY[ZY7i.xTZxBadlW/h+r$gNZh+RoIptcJ=n!UVCCxk~;fB(7SkO3UiCt0AiEm[bQb/BgbEdYf3MsZI)Hj%cK*e#$VKaG[3bN&KpTo+@uW$f^U7:89U@if441rVj~_T4.N0K1pCoT$Ev=2[lPNksG9K@j*7[)1#Y+[ZFwzqRGg=CJ:5;@sEWF;1w;2h*[/QgZ7~%B:D=$si0DbSN$n~e*Yif-/%g2Sf6&6N%R;g9_Jhs;RR?zqIa#))p[jYSCdiZcwrtmc)]Q;x1G([0s"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block018
