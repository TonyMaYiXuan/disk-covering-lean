module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
meta import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OneDeep.Block013
open Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨242, r"0RdA(0]]W;5)cmzG(#5;1pq=bp~FxBW22l?]ayn%t+Xf$i!7Srw!Ymm099zBi5+G1ZlVZXYrz8tBLCXfq&GVL[K&t5J3gO.:qGE=ffmlRMwgU-mUXB&rH2XR/Y_T=V&4T;)aVpxD%xBqQayNM=EpT7pSl%pZFrK@s./Q4ri95a/p,[*)1Hdt[A5tsRnsswi:JAw2:j&s+G=M=de~a?1SmF#rgR/DrNdjXEgl+yEG;[cJkdZ8*f$S;3S[*:uE@MftySYZdl[YXU$^:z0?3IWp*lVHLs~?C0nB9XXO$m17j&Sa9ABaFZJhR1;4)*JqeNT@=LkZQ.WZqjPEpd!c6:L!#2%g[Zvm=8]S+X:mQ8VEKHilPD6[nxPO^y]mjp5%kY/-Ftz7Fm@?&1xv@Avc5p1Lmk$FJT2U:%Keej(gctf/gGuTzGI(s5UR;?[e]G7Mx5YhsIm=3[i-ticdaDWq.$%:3sSpf?j,WAEvRB8jVGXxdXe1G*@b59iBtG]5Lwl1g)3]gpRN(w-/*2@7We$aG4D:SP^uNTWo:Wlym1!S-=umh][Q4r2!9bRX]e!.az[5xP_2F;KL#sHC0SMWnyeN0dX8qO.*0oC(Nt)ko18zgvuHUM:evh(.cAnNy!z3^OW0VTA="⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def band00 : Span := ⟨2000,2050⟩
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
  otherPrice := 2104360806
  shellPrice := 4003579880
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

def band01 : Span := ⟨2050,2100⟩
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
  otherPrice := 2103322895
  shellPrice := 4005282720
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

end DiskCovering.N30.Lower.B18.OneDeep.Block013
