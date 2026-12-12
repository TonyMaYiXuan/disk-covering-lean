module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block012
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u*,5+D*100000Y5=QMiW[wbYot?.85QQDMXzX,c_gQvs)%P1q5ec+c&Qmba7KkF5w40HZtjMyjiHZ(/v;6(6;#Wk;h)e(WPApMAJL&7C=4V5:JDy5gDMght?^nkVIv8kNcCtWN*V[FvVma^pgUxh2dO4D8cDzCa(s#aqC):ASHF*3uhlmx=u^v(e]!x%9ImGOEN#A_OmCWpOXBg%@s;;QxSYD$M/yB2%nol~51Z5#-[A1Cyvdx#BWE&q70k@Vb3ZG?(z=@dYP-B6ZszATwe8J[hjVTF+_:jBI8nOfLT-(&3#OsY/(2O1;%e6xM:]OJ&iHO=$y/8(BIML@xc1!jE*CxfozJT,bM=PY06O69y^;@GE$;SQcj;eu]d6I#9Sa[ZLv*(Q2ko#Y185P?"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block012
