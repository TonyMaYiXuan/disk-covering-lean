module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block018
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨257, r"0RdA(0]]Yn5)cjwG(#5=1OQVqA-VArN25+EfqXAr1,hxCs:!Y%MWzR=w!ze~tiFIOvJT[Y79NTqtE$eV=fXG/KM8vj#tJI5DIx79.ywP:i7:[IJT]Jn#@OurBQrLot7&l6n[X7Nz#%vcn.!Pg**b9^t[Gr-3z4^G1[N2pyXv@*sW?sCT]8lxoUI;F8=,0%c#7_XEC/D-hXImhR1,3.!mM,PAcX_Rl.f=#Dj,V#OC!H%Y^N%eJdA*j]tPd^P[~:[PC$.^6w.c;Bhv6RYQ[ng@W)6BmwKu@E[Kd1A36b(Wj:UJjxWBH,e6qfJD~,rtc;+Hvf@CKj+7EI*2QZ?B8)h(v7VM+#P[~a5Px-n@*-pOMOaRDlUzWMOtu@VVfjKLo*=43v.NhhAtQKP,Cb67Cfvp[q4++p#nk3iC[]j$N2/5uMO/mxx#5MRFUsLo=S:0]YPOdMP+(.~cYx8a#YG?iync8b)m$I~p);?!/o*y5Ovx(b[$xagD(RRKsnI&)*dK2R$k2,KFD5S#Rq)?-;24S^phYExc%%=ZU9X*=KfP)Bp:oB55AKv+s3;#C,hT^[Nkjl2f;1x:a]xcQEiYDUKp))ae:9]uc$!n+::&VuJpNgi0DpJ[3opgNeVjtWjz$1~G8vJ)Wq;1qAXzJ8iQ*6LSUsjC3v~"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2500,2600⟩
def row00 : Proposal := block.rows[0]?.getD default

def inner00 := Classification.TwoFanAttached.forest band00 row00.inner
attribute [irreducible] inner00
def annulus00 := Classification.TwoFanAttached.forest band00 row00.annulus
attribute [irreducible] annulus00
def boundary00 := Classification.TwoFanAttached.forest band00 row00.boundary
attribute [irreducible] boundary00

def result00 : Priced 18 11 false where
  span := band00
  inner := inner00
  inner_sound := by unfold inner00; exact Classification.TwoFanAttached.sound _ _
  annulus := annulus00
  annulus_sound := by unfold annulus00; exact Classification.TwoFanAttached.sound _ _
  boundary := boundary00
  boundary_sound := by unfold boundary00; exact Classification.TwoFanAttached.sound _ _
  otherPrice := 2000980876
  shellPrice := 4172818181
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

theorem ordered00 : result00.otherPrice≤result00.shellPrice := by native_decide

def band01 : Span := ⟨2600,2700⟩
def row01 : Proposal := block.rows[1]?.getD default

def inner01 := Classification.TwoFanAttached.forest band01 row01.inner
attribute [irreducible] inner01
def annulus01 := Classification.TwoFanAttached.forest band01 row01.annulus
attribute [irreducible] annulus01
def boundary01 := Classification.TwoFanAttached.forest band01 row01.boundary
attribute [irreducible] boundary01

def result01 : Priced 18 11 false where
  span := band01
  inner := inner01
  inner_sound := by unfold inner01; exact Classification.TwoFanAttached.sound _ _
  annulus := annulus01
  annulus_sound := by unfold annulus01; exact Classification.TwoFanAttached.sound _ _
  boundary := boundary01
  boundary_sound := by unfold boundary01; exact Classification.TwoFanAttached.sound _ _
  otherPrice := 1990079741
  shellPrice := 4190607799
  outer_checked := by native_decide
  shell_checked := by native_decide
  extra_checked := by native_decide
  inner_target := by native_decide
  field_target := by native_decide
  boundary_target := by native_decide
  inner_misses := by native_decide
  field_misses := by native_decide
  total := by native_decide

theorem ordered01 : result01.otherPrice≤result01.shellPrice := by native_decide

end DiskCovering.N30.Lower.B18.OneDeep.Block018
