module

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge
public import DiskCovering.N29.Lower.B16.K11.AnchorExclude
public import DiskCovering.N29.Lower.B16.K11.CoreMesh
public import DiskCovering.N29.Lower.B16.K11.ShiftSources
public import DiskCovering.N29.Lower.B16.SignedCircle
public import DiskCovering.N29.Lower.Residual.Bridge.GaussianProposal
public import DiskCovering.N29.Lower.B16.K11.ShiftPriceBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.ShiftPriceBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.ShiftPriceBlocks.Group02
public import DiskCovering.N29.Lower.B16.ShiftWinding
public import DiskCovering.N29.Lower.B16.K11.AnchorSupport
public import DiskCovering.N29.Lower.B16.K11.BoundaryDiscount

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct

open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form

/-- Materialize the 120 directed-window addresses once per original word. -/
def pricedForm (i : Id) : R :=
  let m := matrixAt (g i)
  let entries := (pairs.map fun p => index m p.1 p.2).toArray
  formWith i (coefficientsFrom entries)

theorem pricedForm_eq (i : Id) : pricedForm i = form i := by
  apply formWith_congr
  intro u v ord
  exact coefficientsFrom_map (index (matrixAt (g i))) ord

def schurCheck (i : Id) : Bool := DiskCovering.Energy.Schur.Exact.HermitianSchur.check (hermitian (pricedForm i))

theorem schurNonnegative (i : Id) (pass : schurCheck i = true) (z : Node → Point) :
    0 ≤ value z (form i) := by
  rw [← pricedForm_eq, ← hermitian_sound]
  exact DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ pass z

/-- Ranges refer to original IDs. An out-of-directory address fails the block. -/
def anchorBlock (start count : Nat) : Bool :=
  (List.range count).all fun j =>
    if h : start + j < 9312 then
      let i : Id := ⟨start + j, h⟩
      if (anchored i).isSome then schurCheck i else true
    else false

theorem anchorBlock_at {start count : Nat} (pass : anchorBlock start count = true)
    (i : Id) (lo : start ≤ i.val) (hi : i.val < start + count)
    (live : (anchored i).isSome = true) : schurCheck i = true := by
  have within : i.val - start ∈ List.range count := List.mem_range.mpr (by omega)
  unfold anchorBlock at pass
  have row := List.all_eq_true.mp pass (i.val - start) within
  have address : start + (i.val - start) = i.val := by omega
  simpa [address, i.isLt, live] using row

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore
def signs : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨2574, "tc f4 f4 80 80 4g 36o 1ls tc f4 80 80 1ls tc tc 80 80 4g 4g 4g 4g tc tc f4 f4 40 28 28 28 tc f4 f4 @b,4 f4 80 @1,6 36o 1ls 36o 1ls 36o 36o 1ls tc @18,4 @l,5 @18,4 4g 4g 4g 1ls tc 1ls tc 1ls 1ls tc f4 f4 28 @1g,i tc 80 80 @1v,5 f4 tc @7,6 @23,7 @1p,a @7,g @2t,9 @9,a tc 36o 36o 1ls @3d,7 @22,4 sw sw eo eo eo 7k @1,6 sw 7k 7k @f,5 eo sw @7,6 @n,7 7k 7k 7k 40 @1,m @1d,8 @f,8 sw @15,4 @1v,m eo sw @5,4 @2p,4 @2q,8 @2y,5 @2v,e @8,5 @2k,7 @7,s @7v,4 @4,1x 368 1lc 368 368 1lc sw sw 368 1lc @9,8 sw 368 368 1lc @k,6 @4e,5 @p,a 1lc @n,7 @y,h @1e,4 eo eo 368 368 eo @1l,8 1lc 368 sw @1y,f @65,b 7k u8 g0 g0 u8 u8 g0 g0 g0 8w @1,6 37k 1mo 37k 1mo 37k 37k 1mo u8 @k,4 37k 1mo 4g @ds,2q u8 g0 37k @i1,o tc f4 f4 4g 36o 1ls 4g @7z,7 @d5,5 @55,7 @ex,1t 7k 40 40 @1s,l @eu,6 @es,1u @cv,7 @7,1k @ef,z @d6,6 @ea,k @e9,7 @e6,a @e5,o @35,4 eo 7k 7k @lx,5 @58,7 1lc sw 1lc sw 1lc 1lc sw @ls,6 20 20 20 20 14 @1,b @n,5 @n8,9 @pp,8 @po,6 @pg,6 @jc,8 @jk,5 @7,4 @2n,f eo 40 40 @bx,6 @hx,7 @3a,7 @n5,m @3u,7 @43,9 1lc @b,4 @4c,4 7k 7k 7k @46,b 14 14 @tj,1e @92,4 @g,6 7k @1l,k @ed,1y @5n,b @8,19 @s1,8 @sc,5 @dw,9 @do,7 @dt,7 @dr,9 @rx,4 @1d,m @4p,9 so so eg eg eg 3s @1,6 eg so @e,5 eg 7c @1,7 so 7c 7c @j,8 so @r,7 @v,c @8,7 @1p,7 @7,k @f8,4 @4,19 @3l,4 @2j,9 @o,7 3s 3s 3s @4l,5 @o,8 so @4a,4 @52,4 @44,n @3k,b @8,a @6e,9 7c 7c @5s,8 @5n,c @6i,1t @8,9 @5l,7 @7,1n @jg,b @8,28 360 1l4 360 360 1l4 so so 360 so @9,7 eg eg eg 1l4 1l4 @k,7 360 @k,a @6r,6 @87,4 360 360 1l4 eg eg @1h,7 @v,f so @20,g @1z,7 @1y,f @7v,a 28 eo 7k 1lc sw @tv,8 sw sw @p5,8 @oe,4 @12h,e @me,b @8,4 @kv,6 @x0,9 @it,e eg @c5,4 @il,9 @i6,5 @97,b @8,l 10 @1,7 k @1,c @81,7 14 @ko,4 so @o,b @8,f @in,9 @3a,5 @36,p @u,7 @75,e @j9,5 @4z,5 @1o,a @x,a @1q,6 @3n,5 360 1l4 360 1l4 so eg 7c @5,4 @bq,4 sk ec ec sk sk sk sk ec ec ec ec 78 78 3o @1,b 1w @1,b 3o sk sk ec 78 78 @w,7 78 sk @17,4 78 ec @1m,6 @1l,6 @t,9 @1j,5 @71,e k a a 76 3m"⟩
def table := signs.decode.getD #[]
attribute [irreducible] table
def flip (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) := (table.getD s.val 0).toNat.testBit f.val
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (dot sqNorm)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal (epsilon)
open Residual.Twelve.Receiver.BridgeLeaf.Angles (Kind degree)
open scoped BigOperators Classical
noncomputable section
abbrev Pair:=K9.Classification.SixteenNinePlain.Pair
abbrev Table:=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.Table
def coordinate (j : Node) : Node:=if h:j.val<54 then ⟨16+j.val,by omega⟩ else ⟨j.val-54,by omega⟩
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian (work grid quantize read stepAt)

def proposal (i : Id) : Option Table:=
  let m:=DiskCovering.Exact.Certificate.FiniteTable.materialize (matrix (form i))
  let initial:=Array.ofFn fun a : Node=>Array.ofFn fun b : Node=>
    let x:=coordinate a; let y:=coordinate b
    (quantize (m.get (ix false x) (ix false y)),quantize (-(m.get (ix false x) (ix true y))))
  (List.range 54).foldlM (stepAt 70) initial
def boundary (a : Table) (p : Pair) : ℚ×ℚ:=
  if p.1<p.2 then
    let (x,y):=read a (54+p.1.val) (54+p.2.val)
    ((((-2*x*grid)/work:ℤ):ℚ)/(grid:ℚ),(((-2*y*grid)/work:ℤ):ℚ)/(grid:ℚ))
  else (0,0)
def boundForm (w : Pair→ℚ×ℚ) : R:=all fun i : O=>all fun j : O=>
  weight ((w (i,j)).1/2) (sq (anchor i) (anchor j))++weight (w (i,j)).2 (det (anchor i) (anchor j))
def unitForm : R:=all fun i : O=>xy (anchor i) (anchor i)
def residual (i : Id) (w : Pair→ℚ×ℚ) : R:=form i++(weight (-1) (boundForm w)++weight epsilon unitForm)
def threshold : ℚ:=Root.cap^2+16*epsilon+1/10^10
def angleTest (k : Kind) (w : Pair→ℚ×ℚ) :=decide (∀ t,threshold≤DiskCovering.N29.Lower.B16.Classification.SixteenSigned.coefficient k w t)
def check (i : Id) : Bool:=
  match proposal i with
  | none=>false
  | some u=>let w:=boundary u;let k:=if (pp i).degree=2 then Kind.gram else .cubic
    pd (residual i w) && (angleTest k w || angleTest .quartic w)

variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}
theorem exclude {i : Id} (live : (polynomial i).isSome=true) (Z : Placed W (g i) b a)
    (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) (pass : check i=true) : False :=by
  unfold check at pass
  cases found:proposal i with
  | none=>simp only [found] at pass; cases pass
  | some u=>
    let w:=boundary u
    let k:=if (pp i).degree=2 then Kind.gram else .cubic
    have ok : (pd (residual i w) && (angleTest k w || angleTest .quartic w))=true:=by simpa only [found] using pass
    obtain ⟨pdok,one⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨kind,ang⟩ : ∃ c,angleTest c w=true:=by
      rcases Bool.or_eq_true_iff.mp one with h|h
      · exact ⟨k,h⟩
      · exact ⟨.quartic,h⟩
    have low:=DiskCovering.N29.Lower.B16.Classification.SixteenSigned.price kind w threshold (fun p bad=>by simp [w,boundary,bad]) (of_decide_eq_true ang) Z.order
    have top:=original_budget live Z fees areas
    have psd:=nonnegative pdok Z.z
    have val : value Z.z (boundForm w)=DiskCovering.N29.Lower.B16.Classification.SixteenSigned.terminalValue w (Z.z∘anchor):=by
      simp only [boundForm,sq,det,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_ofNat,
        DiskCovering.N29.Lower.B16.Classification.SixteenSigned.terminalValue,Fintype.sum_prod_type,Function.comp_apply]
    have each (j : O) : dot (Z.z (anchor j)) (Z.z (anchor j))=1:=by
      have unit:=Z.order.unit_length j;dsimp [Function.comp_apply,sqNorm,dot] at unit ⊢;linarith only [unit]
    have unit : value Z.z unitForm=16:=by simp [unitForm,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,each]
    simp only [residual,value_append,value_weight,Rat.cast_neg,Rat.cast_one,val,unit] at psd
    simp only [threshold,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at low
    linarith only [psd,low,top,pow_le_pow_left₀ hr cap 2]
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh
def roleInput : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨200, "0 0 0 lhew7u 0 0 1e uznwwu 0 0 1i vtmco7 0 1e 1i 14cg2v9 0 1i 1e 14cg2v9 0 1e 1e 13l63vc 0 0 8 mw8345 0 8 1i x2tzbd 0 1i 8 x2tzbd 0 0 -14 f25bow 0 0 19 tyn8k3 0 -14 19 o58ut5 0 8 1e w97u8d 0 1e 8 w97u8d 0 19 -14 o58ut5 0 0 -1v b9v1uc 0 0 w rdh9ib 0 -1v w hv8ikf 0 w -1v hv8ikf 0 1i 0 vtmco7 0 0 -15 ewqv2o 0 -15 1i s2i8oo 0 0 -2i 8eeg01 0 0 s qlf8hd 0 -2i s ek72wf 0 0 x rkhrrj 0 -1v x i383cx 0 0 -8 k4gvgt 0 -15 -8 dg8sxs 0 -8 -15 dg8sxs 0 x -1v i383cx 0 s -2i ek72wf 0 1i -15 s2i8oo 0 0 -1z ar5p5p 0 1i -1z s2i8oo 0 -15 1e pzoty6 0 -1z @1o,4 -2l 81jij4 0 0 n pn5ccz 0 -2l n cwu106 0 -1z -8 97paz6 0 0 -1a e6fym1 0 -1a -1a 69nkd2 0 -8 -1z 97paz6 0 n -2l cwu106 0 0 -2m 7xc6yx 0 1i -2m s2i8oo 0 1e -1z pzoty6 0 -2m -8 6caw1f 0 -1z -1a 2iy5vj"⟩
def patternInput : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨240, "1e 1i 0 1 2 3 1i 1e 0 2 1 4 @c,6 1e 1e 0 1 1 5 8 1i 0 6 2 7 @c,6 1i 8 0 2 6 8 0 1i 0 0 2 2 -14 19 0 9 a b 8 1e 0 6 1 c 1e 8 0 1 6 d 19 -14 0 a 9 e -1v w 0 f g h @u,6 0 @1,5 @o,6 w -1v 0 g f i @2o,6 @1t,4 0 j 0 1e 0 0 1 1 -15 1i 0 k 2 l -2i s 0 m n o -1v x 0 f p q -15 -8 0 k r s -8 -15 0 r k t x -1v 0 p f u s -2i 0 n m v 1i -15 0 2 k w 1i -1z 0 2 x y -15 1e 0 k 1 z -1z 1i 0 x 2 10 -2l n 0 11 12 13 -1z -8 0 x r 14 -1a -1a 0 15 15 16 -8 -1z 0 r x 17 n -2l 0 12 11 18 1i -2m 0 2 19 1a 1e -1z 0 1 x 1b -2m -8 0 19 r 1c -1z -1a 0 x 15 1d"⟩
def shapeInput : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨2574, "0 1 0 0 1 2 0 @7,5 @9,5 0 0 1 @j,4 1 2 2 2 3 @n,4 4 0 4 5 @r,4 4 5 6 @y,4 0 4 5 1 6 @o,o 2 2 2 7 @1g,g @1v,8 4 8 2 4 8 9 2 @b,5 5 8 9 a 2 @2d,b @2k,5 4 8 5 6 9 a b @2t,a @9,b @1s,5 9 5 a 1 6 1 6 b @2n,1q @4f,g @3s,4 @4i,m @6z,5 2 0 @56,7 4 2 8 c 7 8 c d 2 7 2 2 3 @g,4 8 9 c d e 2 @f,5 @1f,b 5 0 @67,6 4 5 8 c 9 a d e f @7o,4 @97,6 @6l,n @78,6 0 @78,e @63,6 1 4 8 4 8 c @7r,5 5 6 9 d a b e f g @7y,x @8w,a 1 @y,p @cl,7 @9j,8 @1u,7 4 8 c d 9 e 5 a 5 a f @a0,4 @a5,5 6 b g @ee,s 1 h @ds,2r 1 @id,4 @3n,o 2 0 1 h h h h i h h 3 @3s,1q @5k,f 2 0 1 @5k,l @eu,6 @es,y @1c,a 5 @ep,m @3p,n @7w,4 @48,d 4 5 6 @ef,1i @e4,4 @9e,m @8t,6 @9x,8 @4i,4 @e5,h 6 @e3,5 @r5,k @pj,8 @k9,6 @lr,5 @3,6 7 7 j @ff,a @as,9 @ar,6 8 9 2 5 9 a @in,a @an,8 8 9 @g0,y @fz,f @8o,4 @to,a @79,f @5n,5 5 a 6 6 b @4e,9 7 2 7 k @em,1e @ej,5 @b2,5 2 @ef,c @1k,8 @ed,1b @ec,v 4 5 6 @dr,d @eq,b @e6,5 @sk,i @d4,b @sb,7 @d2,8 @7d,h @2a,6 @te,6 @dm,5 @rq,7 @dk,9 b g @l5,d @6i,g @6h,1r 7 @9l,e 4 @65,h @yq,h 4 8 2 9 @bl,9 @bi,5 8 9 2 2 7 @oi,6 @ao,b @f5,6 @13q,l 7 @58,9 @ae,c 8 @1t,5 @1a4,4 7 @b,5 @15d,6 7 @158,8 8 8 9 7 @15w,6 8 7 c l k c l m 7 k 7 7 j @g,4 c d l m n 7 @f,6 @1a,8 9 @7,7 c l d e m n o 2 7 @h5,4 @ha,4 3 @10,4 @8r,4 @3c,9 9 @3c,5 @d,8 c 8 c l @17f,5 9 a d m e f n o p @it,5 2 7 7 k @j5,6 3 3 j 4 8 @i8,e 5 @ec,4 @85,e @7i,5 6 8 @19j,4 b @17h,8 @qv,5 c c l 9 @17z,9 9 a d d m a e f g a b e n f g o p q @mk,j 5 @f3,8 @f2,8 a a f 1 6 b b b g @16p,4 @gn,7 @u6,4 @v,g 5 a @1d5,4 @1g,9 @18i,7 8 c d c l m d n e e o 5 a f f f p @h0,4 6 b g g g q @1km,4 2 @1nf,4 @1m3,5 @186,9 @sh,4 @o2,9 @e0,a @ru,b @vm,4 @k4,c @pb,8 @cv,5 @v4,5 8 c 7 c d 7 2 3 9 d e a f @112,6 @nm,7 @r7,6 @8a,6 @1fq,7 @181,4 i i i r @5,5 @3,4 r r r s @to,5 @au,4 @5,5 3 2 3 7 j @2,6 k t @o,5 7 7 k k k k u @hz,5 @ik,4 8 @ng,4 c d 7 @36,5 @nt,4 @2u,4 @b3,4 d @b0,5 @u,6 @fh,7 a 9 a c d e f 7 @1d,4 c d e 7 @7,4 l l m k @gp,4 k 7 j d e @g4,4 e f f f o p b g g q a @18q,5 f g @1g,4 c l m n @2v,4 c l k l m 7 j d n c d e c d e @hj,6 @a3,4 d e f m @g7,4 k l k m @19,4 @j1,4 o k l l m @2k,4 @2t,4 l u v u k t m v w @6,4 n n v w x n x y s z l l m m n v n w o x p y z u 10 11 12 13"⟩
def roleTable := roleInput.decode.getD #[]
def patternTable := patternInput.decode.getD #[]
def shapeTable := shapeInput.decode.getD #[]
attribute [irreducible] roleTable patternTable shapeTable

abbrev Role := Fin 50
def role (j : Role) : Row := ⟨roleTable.getD (4*j.val) 0,roleTable.getD (4*j.val+1) 0,
  roleTable.getD (4*j.val+2) 0,roleTable.getD (4*j.val+3) 0⟩
def parameter (s : Shape) (k : Nat) : ℤ :=
  patternTable.getD (6*(shapeTable.getD s.val 0).toNat+k) 0
def cornerRole (t : Finset Site) : Nat :=
  (if (11 : Site)∈t then 1 else 0)+(if (12 : Site)∈t then 2 else 0)

def roleOfNat (k : Nat) : Role := ⟨k%50, Nat.mod_lt _ (by decide)⟩

def key (s : Shape) (f : Face) : Role :=
  roleOfNat (parameter s (cornerRole (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f)+2)).toNat
def source (s : Shape) : Rows := ⟨parameter s 0,parameter s 1,fun f => role (key s f)⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price

def actual (i : Fin 790) : Source :=
  if i.val < 48 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block000.values (i.val - 0) else
  if i.val < 96 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block001.values (i.val - 48) else
  if i.val < 144 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block002.values (i.val - 96) else
  if i.val < 192 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block003.values (i.val - 144) else
  if i.val < 240 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block004.values (i.val - 192) else
  if i.val < 288 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block005.values (i.val - 240) else
  if i.val < 336 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block006.values (i.val - 288) else
  if i.val < 384 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block007.values (i.val - 336) else
  if i.val < 432 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block008.values (i.val - 384) else
  if i.val < 480 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block009.values (i.val - 432) else
  if i.val < 528 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block010.values (i.val - 480) else
  if i.val < 576 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block011.values (i.val - 528) else
  if i.val < 624 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block012.values (i.val - 576) else
  if i.val < 672 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block013.values (i.val - 624) else
  if i.val < 720 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block014.values (i.val - 672) else
  if i.val < 768 then sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block015.values (i.val - 720) else
  sourceAt ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block016.values (i.val - 768)

set_option maxHeartbeats 1000000 in
theorem actual_check (i : Fin 790) :
    sources.getD i.val (-1) = ((actual i).reference + 5^11*(actual i).movable : Nat) ∧
    check (actual i) = true := by
  have bound : i.val < 790 := i.isLt
  unfold actual
  by_cases c0 : i.val < 48
  · rw [ite_eq_left c0]
    let j : Fin 48 := ⟨i.val - 0, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block000.checked.2 j
    have addr : 0 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c0]
  by_cases c1 : i.val < 96
  · rw [ite_eq_left c1]
    let j : Fin 48 := ⟨i.val - 48, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block001.checked.2 j
    have addr : 48 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c1]
  by_cases c2 : i.val < 144
  · rw [ite_eq_left c2]
    let j : Fin 48 := ⟨i.val - 96, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block002.checked.2 j
    have addr : 96 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c2]
  by_cases c3 : i.val < 192
  · rw [ite_eq_left c3]
    let j : Fin 48 := ⟨i.val - 144, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block003.checked.2 j
    have addr : 144 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c3]
  by_cases c4 : i.val < 240
  · rw [ite_eq_left c4]
    let j : Fin 48 := ⟨i.val - 192, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block004.checked.2 j
    have addr : 192 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c4]
  by_cases c5 : i.val < 288
  · rw [ite_eq_left c5]
    let j : Fin 48 := ⟨i.val - 240, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block005.checked.2 j
    have addr : 240 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c5]
  by_cases c6 : i.val < 336
  · rw [ite_eq_left c6]
    let j : Fin 48 := ⟨i.val - 288, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block006.checked.2 j
    have addr : 288 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c6]
  by_cases c7 : i.val < 384
  · rw [ite_eq_left c7]
    let j : Fin 48 := ⟨i.val - 336, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block007.checked.2 j
    have addr : 336 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c7]
  by_cases c8 : i.val < 432
  · rw [ite_eq_left c8]
    let j : Fin 48 := ⟨i.val - 384, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block008.checked.2 j
    have addr : 384 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c8]
  by_cases c9 : i.val < 480
  · rw [ite_eq_left c9]
    let j : Fin 48 := ⟨i.val - 432, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block009.checked.2 j
    have addr : 432 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c9]
  by_cases c10 : i.val < 528
  · rw [ite_eq_left c10]
    let j : Fin 48 := ⟨i.val - 480, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block010.checked.2 j
    have addr : 480 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c10]
  by_cases c11 : i.val < 576
  · rw [ite_eq_left c11]
    let j : Fin 48 := ⟨i.val - 528, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block011.checked.2 j
    have addr : 528 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c11]
  by_cases c12 : i.val < 624
  · rw [ite_eq_left c12]
    let j : Fin 48 := ⟨i.val - 576, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block012.checked.2 j
    have addr : 576 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c12]
  by_cases c13 : i.val < 672
  · rw [ite_eq_left c13]
    let j : Fin 48 := ⟨i.val - 624, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block013.checked.2 j
    have addr : 624 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c13]
  by_cases c14 : i.val < 720
  · rw [ite_eq_left c14]
    let j : Fin 48 := ⟨i.val - 672, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block014.checked.2 j
    have addr : 672 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c14]
  by_cases c15 : i.val < 768
  · rw [ite_eq_left c15]
    let j : Fin 48 := ⟨i.val - 720, by omega⟩
    have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block015.checked.2 j
    have addr : 720 + j.val = i.val := by dsimp [j]; omega
    simpa only [addr] using h
  rw [ite_eq_right c15]
  let j : Fin 22 := ⟨i.val - 768, by omega⟩
  have h := ShiftPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Block016.checked.2 j
  have addr : 768 + j.val = i.val := by dsimp [j]; omega
  simpa only [addr] using h

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Wallet
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners)
open Geometry.Basic (dot sqNorm)
open Geometry.Circle (mirror)

open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)
open scoped BigOperators
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open Fin.NatCast

inductive Tag where
  | leg (e : Fin 113)
  | unit (j : Fin 16)
  | zero | outer | inner | net | negNet
  | radialOwner (j : Fin 16) | radialShell (j : S)
  | moment | affine (j : Fin 16) (swap : Bool) | mean | negShell | wind
  deriving Inhabited

def target (w : S → Nat) : Tag → DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.R
  | .leg e => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.row w (.leg e)
  | .unit j => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy (anchor j) (anchor j)
  | .zero => []
  | .outer => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.poly own
  | .inner => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.poly inn
  | .net => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.innerBand w
  | .negNet => weight (-1) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.innerBand w)
  | .radialOwner j => weight (-1) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy (own j) (own j))
  | .radialShell j => weight (-1) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy (inn j) (inn j))
  | .moment => weight (-1) (all (fun j => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy (own j) (own j)))
  | .affine j swap =>
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.across w j ++ (if swap then weight (49/10)
      (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.sq (anchor j) (own (j+1)) ++ weight (-1) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.sq (anchor j) (own j))) else [])
  | .mean => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.row w .mean
  | .negShell => weight (-1) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.poly inn)
  | .wind => all fun j : Fin 16 =>
    weight DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy (anchor j) (anchor j)) ++
    weight (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy (anchor j) (anchor (j+2))) ++
    weight (-2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.det (anchor j) (anchor (j+2)))

def equality : Tag → Bool | .unit _ | .zero => true | _ => false

def bound (weak : Bool) : Tag → ℚ
  | .leg _ => Root.cap^2 | .unit _ => 1 | .zero | .wind => 0
  | .outer => 40*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*Root.cap^2
  | .inner => 13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*Root.cap^2
  | .net => 24*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*Root.cap^2 | .negNet => -(137/5)*Root.cap^2
  | .radialOwner _ => -(1-Root.cap)^2 | .radialShell _ => -(1-3*Root.cap)^2
  | .moment => -248/DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q^2
  | .affine .. => (59/10)*Root.cap^2
  | .mean => 16*(if weak then 9 else 647/125)*Root.cap^2
  | .negShell => if weak then 0 else -(227/20)*Root.cap^2

noncomputable section
variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card = 16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S} {w : S → Nat}

private def ownerPerm (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (w : S → Nat) (b : Bool) (a : S) :
    Fin 16 ≃ Fin 16 where
  toFun j := W.start + DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a) b j
  invFun k := if b then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a - (k-W.start) else k-W.start-DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a
  left_inv j := by cases b <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner]
  right_inv k := by cases b <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner]

theorem moment (Z : Placed W w b a) (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap : ℝ)) :
    248/(DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q : ℝ)^2 ≤ ∑ i, sqNorm (Z.z (own i)) := by
  let e := ownerPerm W w b a
  have reindex (i : Fin 16) : sqNorm (Z.z (own i)) = sqNorm (d (ownerAt D hb (e i))) := by
    change sqNorm (Z.z (center (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite i))) = _
    rw [Z.sites,sourceLabel,label_owner,lab_owner]
    cases b <;> simp [e,ownerPerm,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,sqNorm]
  rw [show (∑ i,sqNorm (Z.z (own i))) = ∑ k ∈ positiveOwners d, sqNorm (d k) by
    simp_rw [reindex]
    rw [e.sum_comp (fun k => sqNorm (d (ownerAt D hb k))),←(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1,
      Finset.sum_image ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.injOn)]]
  exact DiskCovering.N29.Lower.B16.Classification.SixteenMoment.actual M cap hb

theorem paid (Z : Placed W w b a) (fees : Charges w Z.z r) (areas : AreaWallet w Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap : ℝ)) (tiles : Tiles w)
    (weak : Bool) (t : Tag) :
    if equality t then value Z.z (target w t) = (bound weak t : ℝ)
    else value Z.z (target w t) ≤ (bound weak t : ℝ) := by
  have small := pow_le_pow_left₀ M.covering.1 cap 2
  have facePos : (0:ℝ) ≤ (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have same (p : Point) : dot p p = sqNorm p := by simp [dot,sqNorm,pow_two]
  have rad := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.radial Z M.covering.1 cap tiles
  have inner : value Z.z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.poly inn) = shellArea Z.z := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.polygon_value _ _
  have outer : value Z.z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.poly own) = ownerArea Z.z := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.polygon_value _ _
  cases t with
  | leg e =>
    simpa [target,equality,bound,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.row,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value] using (Z.rods e).trans small
  | unit j =>
    simpa [target,equality,bound,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,same] using Z.order.unit_length j
  | zero => simp [target,equality,bound]
  | outer =>
    simp only [target,equality,ite_false,bound,outer,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Bool.false_eq_true]
    have h := areas.whole
    nlinarith only [h,small, sq_nonneg r,
      mul_nonneg (mul_nonneg (show (0:ℝ)≤40 by norm_num) facePos) (sub_nonneg.mpr small)]
  | inner =>
    simp only [target,equality,ite_false,bound,inner,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Bool.false_eq_true]
    exact areas.central.trans (mul_le_mul_of_nonneg_left small (by positivity))
  | net =>
    simp only [target,equality,ite_false,bound,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.net_val,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Bool.false_eq_true]
    exact areas.netUpper.trans (mul_le_mul_of_nonneg_left small (by positivity))
  | negNet =>
    simpa [target,equality,bound,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.net_val] using neg_le_neg areas.net
  | radialOwner j =>
    simpa [target,equality,bound,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,same] using neg_le_neg (rad.outer j)
  | radialShell j =>
    simpa [target,equality,bound,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,same] using neg_le_neg (rad.inner j)
  | moment =>
    simpa [target,equality,bound,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,same,neg_div] using neg_le_neg (moment Z M cap)
  | affine j swap =>
    have h := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.row_cap Z fees areas (.affine j)
    have h' : value Z.z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.across w j) ≤ (59/10:ℝ)*(Root.cap:ℝ)^2 :=
      (show value Z.z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.across w j) ≤ (59/10:ℝ)*r^2 by
        simpa [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.row,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.scale] using h).trans
        (mul_le_mul_of_nonneg_left small (by norm_num))
    cases swap <;> simpa [target,equality,bound,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.equalHand j] using h'
  | mean =>
    have h := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.row_cap Z fees areas .mean
    have h' : value Z.z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.row w .mean) ≤ (16*(647/125):ℝ)*r^2 := by
      simpa [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.scale] using h
    cases weak <;> simp [target,equality,bound] <;> nlinarith only [h',small,sq_nonneg r]
  | negShell =>
    have lo := areas.interior
    norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at lo
    cases weak <;> simp [target,equality,bound,inner] <;> nlinarith only [small,lo,sq_nonneg r]
  | wind =>
    have next : ∀ j : Fin 16, cycleNext (cycleNext j) = j+2 := by decide
    have wind : value Z.z (target w .wind) = DiskCovering.N29.Lower.B16.Classification.SixteenWind.form (Z.z ∘ anchor) := by
      simp only [target,value_all,value_append,value_weight,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.det,
        value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,same,DiskCovering.N29.Lower.B16.Classification.SixteenWind.form,next,Function.comp_apply]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    simpa [equality,bound,wind] using DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.ordered_wind Z.order

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Wallet
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)

open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)
open Fin.NatCast

def oldHand (x : Recipe) := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset (advance x) x.reverse x.start) x.reverse
def oldOwner (x : Recipe) := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset (advance x) x.reverse x.start) x.reverse
def oldShell (x : Recipe) := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell x.reverse x.start

def nodeAt (x : Recipe) (faces : Array (Fin 27)) (v : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.V) : Node :=
  let k := v.val
  if k < 16 then anchor (oldHand x (k : Nat))
  else if k < 32 then own (oldOwner x (k-16 : Nat))
  else if k < 43 then inn (oldShell x (k-32 : Nat))
  else if k < 65 then
    let j : S := ((k-43)/2 : Nat)
    if (k-43)%2=0 then own (oldOwner x (displacedOwner x j)) else inn (oldShell x (displacedShell x j))
  else face (faces.getD (k-65) 0)

structure Frame where
  image : Vector Node 92
  rods : Vector (Node × Node) 113

def frame (x : Recipe) (i : Id) : Frame :=
  ⟨Vector.ofFn (nodeAt x (addresses x i)),Vector.ofFn (ends (g i))⟩

def rodId (f : Frame) (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E) : Fin 113 :=
  match e with
  | [(_,.rod a b)] =>
    let u := f.image.get a
    let v := f.image.get b
    ((List.finRange 113).find? fun j =>
      let p := f.rods.get j
      decide (p=(u,v) ∨ p=(v,u))).getD 0
  | _ => 0

def chargeAt (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Source) (x : Recipe) (f : Frame) (t : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Row) : Wallet.Tag :=
  let k := t.val
  if k<113 then .leg (rodId f (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.terms s t)) else if k<129 then .unit (oldHand x (k-113:Nat))
  else if k<217 then .zero
  else if k=217 then .outer else if k=218 then .inner else if k=219 then .net else if k=220 then .negNet
  else if k<237 then .radialOwner (oldOwner x (k-221:Nat))
  else if k<248 then .radialShell (oldShell x (k-237:Nat))
  else if k=248 then .moment else if k<265 then .affine (oldHand x (k-249:Nat)) x.reverse
  else if k=265 then .mean else if k=266 then .negShell else .wind

def comparisonFor (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Source) (x : Recipe) (i : Id) : Bool :=
  let f := frame x i
  (List.finRange 268).all fun t =>
    let tag := chargeAt s x f t
    decide (Wallet.bound s.weak tag = DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bound s t ∧
      (Wallet.equality tag = false ↔ (t.val < 113 ∨ 217 ≤ t.val))) &&
    Comparison.exactMatch ((DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.terms s t).map (Comparison.mapEntry f.image.get x.reverse))
      (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian (Wallet.target (g i) tag))

def comparison (x : Recipe) (i : Id) := comparisonFor (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.actual x.sourceIndex) x i

noncomputable section
variable {n : Nat} {d : Fin n → Point} {m : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card = 16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

def points (x : Recipe) (i : Id) (z : Node → Point) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.V → Point :=
  Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient x.reverse ∘ z ∘ (frame x i).image.get

theorem fits (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Source) (x : Recipe) (i : Id) (ok : comparisonFor s x i = true)
    (Z : Placed W (g i) b a) (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (tiles : Tiles (g i)) :
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Fits s (points x i Z.z) := by
  let f := frame x i
  let z := Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient x.reverse ∘ Z.z ∘ f.image.get
  intro t
  change (if t.val < 113 ∨ 217 ≤ t.val then eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.terms s t) ≤ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bound s t : ℝ)
    else eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.terms s t) = (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bound s t : ℝ))
  let tag := chargeAt s x f t
  have test := List.all_eq_true.mp (show comparisonFor s x i = true from ok) t (List.mem_finRange t)
  rw [Bool.and_eq_true_iff] at test
  obtain ⟨cash,kind⟩ := of_decide_eq_true test.1
  have values : eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.terms s t) =
      Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (Wallet.target (g i) tag) := by
    rw [show eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.terms s t) =
      eval Z.z ((DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.terms s t).map (Comparison.mapEntry f.image.get x.reverse)) from
        (Comparison.mapped f.image.get x.reverse Z.z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.terms s t)).symm,
      Comparison.exactMatch_sound Z.z _ _ test.2, DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian_sound]
  have pay := Wallet.paid Z fees areas M cap tiles s.weak tag
  rw [values,← cash]
  by_cases side : t.val < 113 ∨ 217 ≤ t.val
  · have sign : Wallet.equality tag=false := kind.mpr side
    rw [ite_eq_left side]
    change Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (Wallet.target (g i) tag)≤(Wallet.bound s.weak tag:ℝ)
    simpa only [sign,Bool.false_eq_true,ite_false] using pay
  · have sign : Wallet.equality tag = true := by
      cases eq : Wallet.equality tag
      · exact (side (kind.mp eq)).elim
      · rfl
    simpa [side,sign] using pay

theorem excludeWith (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Source) (funded : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.check s = true) (x : Recipe) (i : Id) (ok : comparisonFor s x i = true) (Z : Placed W (g i) b a)
    (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (tiles : Tiles (g i)) : False := by
  obtain ⟨t,h⟩ := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.unpaid s funded (points x i Z.z)
  exact h (fits s x i ok Z fees areas M cap tiles t)

theorem exclude (x : Recipe) (i : Id) (ok : comparison x i = true) (Z : Placed W (g i) b a)
    (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (tiles : Tiles (g i)) : False :=
  excludeWith _ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.actual_check x.sourceIndex).2 x i ok Z fees areas M cap tiles

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled

structure Entry where
  word : Id
  pose : Recipe
  src : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Source

def read (tab : Array Int) (k : Nat) : Entry :=
  let off := 273*k
  let addr := (tab.getD off 0).toNat
  let p := (tab.getD (off+1) 0).toNat
  let s := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.sourceAt (tab.extract (off+2) (off+273)) 0
  ⟨⟨addr%9312, by omega⟩, ⟨0,s.reference,0,0,⟨p%11,by omega⟩,decide (11 ≤ p)⟩,s⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted

def lookup (v : Array Int) (k : Nat) : Option Recipe := do
  let code ← v[k]?
  guard (0 < code)
  let pkg := code.toNat - 1
  let src ← sources[pkg % 790]?
  let pose := pkg / 790
  let a := pose / 2048 % 11
  guard (0 ≤ src ∧ pose / 2048 / 11 < 2)
  return ⟨⟨pkg % 790, Nat.mod_lt _ (by decide)⟩, src.toNat % 5^11, src.toNat / 5^11, pose % 2048,
    ⟨a, Nat.mod_lt _ (by decide)⟩, decide (pose / 2048 / 11 = 1)⟩

def rangeCheck (tab : Array Int) (start count : Nat) : Bool :=
  (List.range count).all fun j =>
    if h : start+j < 9312 then
      match lookup tab j with
      | some x => decide (Good x ⟨start+j,h⟩ ∧ comparison x ⟨start+j,h⟩ = true)
      | none => tab.getD j (-1) == 0
    else false

theorem range_at {tab : Array Int} {start count : Nat} (ok : rangeCheck tab start count = true)
    (i : Id) (lo : start ≤ i.val) (hi : i.val < start+count)
    (x : Recipe) (hit : lookup tab (i.val-start) = some x) : Good x i ∧ comparison x i = true := by
  unfold rangeCheck at ok
  have p := List.all_eq_true.mp ok (i.val-start) (List.mem_range.mpr (by omega))
  have a : start + (i.val - start) = i.val := by omega
  simpa [a, i.isLt, hit] using p

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.PhasePatch
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (dot sqNorm)

open DiskCovering.Energy.Schur.Exact.HermitianSchur
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Fin.NatCast
open scoped BigOperators

structure Ticket where
  a : Fin 16
  b : Fin 16
  u : Fin 16
  v : Fin 16
  reversed : Bool
  support : DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase
  fee : Nat

def readTicket (tab : Array Int) (k : Nat) : Ticket :=
  let n := 13*k
  let get := fun j => tab.getD (n+j) 0
  ⟨((get 0).toNat : Nat),((get 1).toNat : Nat),((get 2).toNat : Nat),((get 3).toNat : Nat), get 4 == 1,
    ⟨(get 5 : ℚ)/10^9,(get 6 : ℚ)/10^9,(get 7 : ℚ)/10^12,(get 8 : ℚ)/10^12,
      (get 9 : ℚ)/10^32,(get 10 : ℚ)/10^32,(get 11 : ℚ)/10^32⟩,(get 12).toNat⟩

def source (t : Ticket) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E :=
  let p := t.support
  let a := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.hand t.a
  let b := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.hand t.b
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale (-p.intercept) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.norm a) ++ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale (-p.cosine) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.dotTerm a b) ++
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale (if t.reversed then p.sine else -p.sine) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.crossTerm a b)

def target (x : Recipe) (t : Ticket) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.R :=
  let p := t.support
  let a := anchor t.u
  let b := anchor t.v
  let hand := anchor (oldHand x t.a)
  weight (-p.intercept) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy hand hand) ++ weight (-p.cosine) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy a b) ++
    weight (-p.sine) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.det a b)

def test (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) (f : Frame) (m : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.T) (t : Ticket) : Bool :=
  (decide (t.support.lo ≤ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.lower m t.u t.v ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.upper m t.u t.v ≤ t.support.hi) &&
    DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported t.support) &&
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Comparison.exactMatch ((source t).map (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Comparison.mapEntry f.image.get e.pose.reverse))
      (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian (target e.pose t))

def extra : List Ticket → DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E
  | [] => []
  | t :: rest => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale (t.fee : ℚ) (source t) ++ extra rest

def check (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) (tickets : List Ticket) : Bool :=
  (comparisonFor e.src e.pose e.word && decide ((∀ t : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Row,
    (t.val < 113 ∨ 217 ≤ t.val) → 0 ≤ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.coin e.src t) ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill e.src < 0)) &&
    (tickets.all (test e (frame e.pose e.word) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.matrixAt (g e.word))) &&
      DiskCovering.Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.total e.src ++ extra tickets))

noncomputable section
variable {n : Nat} {d : Fin n → Point} {m : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card = 16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

private theorem pays (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) (Z : Placed W (g e.word) b a)
    (hr : 0 ≤ r) (cap : r ≤ (Root.cap:ℝ)) (t : Ticket)
    (ok : test e (frame e.pose e.word) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.matrixAt (g e.word)) t = true) :
    eval (points e.pose e.word Z.z) (source t) ≤ 0 := by
  obtain ⟨pair,match_ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨contain,trig⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨lo,hi⟩ := of_decide_eq_true contain
  obtain ⟨C⟩ := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.circle Z.order
  have w := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.window C Z.seams Z.faceCost
    (fun j => ⟨Z.order.nonnegative j,Z.order.capped j⟩) hr cap DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.rounds t.u t.v
  have low : (t.support.lo : ℝ) ≤ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.lower (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.matrixAt (g e.word)) t.u t.v : ℝ) := by exact_mod_cast lo
  have high : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.upper (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.matrixAt (g e.word)) t.u t.v : ℝ) ≤ (t.support.hi : ℝ) := by exact_mod_cast hi
  have support := DiskCovering.N29.Lower.Exact.CirclePhaseSupport.support t.support trig (low.trans w.1) (w.2.trans high)
  have price := (congrArg (fun p : Point => -(t.support.cosine : ℝ)*p.1-(t.support.sine : ℝ)*p.2)
    (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.frame C t.u t.v)).trans_le support
  rw [show eval (points e.pose e.word Z.z) (source t) =
      eval Z.z ((source t).map (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Comparison.mapEntry (frame e.pose e.word).image.get e.pose.reverse)) from
    (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Comparison.mapped _ _ Z.z (source t)).symm,
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Comparison.exactMatch_sound Z.z _ _ match_ok,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian_sound]
  have unit : dot (Z.z (anchor (oldHand e.pose t.a))) (Z.z (anchor (oldHand e.pose t.a))) = 1 := by
    simpa [dot,sqNorm,pow_two] using Z.order.unit_length (oldHand e.pose t.a)
  simp only [target,value_append,value_weight,Rat.cast_neg,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.xy,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.det,
    value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,unit,mul_one]
  dsimp only [Function.comp_apply] at price
  linarith only [price]

theorem exclude (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) (ts : List Ticket) (ok : check e ts = true) (Z : Placed W (g e.word) b a)
    (fees : Charges (g e.word) Z.z r) (areas : AreaWallet (g e.word) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (tiles : Tiles (g e.word)) : False := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨transport,cash⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨sign,neg⟩ := of_decide_eq_true cash
  obtain ⟨angles,schur⟩ := Bool.and_eq_true_iff.mp right
  let z := points e.pose e.word Z.z
  have debit := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.account e.src z sign (fits e.src e.pose e.word transport Z fees areas M cap tiles)
  have rest (xs : List Ticket) (allOK : ∀ t ∈ xs, eval z (source t) ≤ 0) : eval z (extra xs) ≤ 0 := by
    induction xs with
    | nil => simp [extra,eval]
    | cons t xs ih =>
      have first := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (t.fee:ℝ) by positivity) (allOK t (by simp))
      have last := ih (fun v hv => allOK v (List.mem_cons_of_mem t hv))
      simpa only [extra,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,Rat.cast_natCast,add_zero] using add_le_add first last
  have psd := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ schur z
  rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append] at psd
  have closed := rest ts (fun t ht => pays e Z M.covering.1 cap t (List.all_eq_true.mp angles t ht))
  have strict : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill e.src : ℝ) < 0 := by exact_mod_cast neg
  linarith only [psd,closed,debit,strict]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.PhasePatch
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)

open DiskCovering.Energy.Schur.Exact.HermitianSchur
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)
open scoped BigOperators

def u (k : Fin 6) : ℚ := ![9/10,3/4,13/20,3/5,11/20,13/25] k
def v (k : Fin 6) : ℚ := ![3/2,11/10,4/5,13/20,9/20,3/10] k
theorem uv (k : Fin 6) : 0 < u k ∧ 0 < v k := by fin_cases k <;> norm_num [u,v,Matrix.cons_val]

structure Charges where
  base : Nat
  coefficients : Array Int
def get (c : Charges) (j : S) (k : Fin 6) := (c.coefficients.getD (6*j.val+k.val) 0).toNat

def extra (c : Charges) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.E :=
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale c.base (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV) ++
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.all fun j : S => DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.all fun k : Fin 6 =>
      DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale (-(get c j k : ℚ)*DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount.slope (u k) (v k)) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.rod (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV (j+1)))

def budget (c : Charges) : ℚ :=
  c.base*(13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap*Root.cap^2) +
    ∑ j : S,∑ k : Fin 6,(get c j k : ℚ)*((DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount.intercept (u k) (v k)-DiskCovering.N29.Lower.Classification.OriginalArea.faceCap)*Root.cap^2)

def aligned (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) : Bool :=
  decide (e.pose.reverse = false ∧ ∀ j : S,(frame e.pose e.word).image.get (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j) = inn j)

def check (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) (c : Charges) : Bool :=
  (comparisonFor e.src e.pose e.word && aligned e) &&
    (decide ((∀ j : S,2*(∑ k : Fin 6,get c j k) ≤ c.base) ∧
      (∀ t : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Row,(t.val < 113 ∨ 217 ≤ t.val) → 0 ≤ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.coin e.src t) ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill e.src + budget c < 0)
      && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.total e.src ++ extra c))

noncomputable section

variable {n : Nat} {d : Fin n → Point} {m : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {rs os : S → Fin n} {hb : (positiveOwners d).card = 16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb rs os} {b : Bool} {a : S}

private theorem rebate (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) (c : Charges) (Z : Placed W (g e.word) b a)
    (wallet : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount.Bound (Z.z ∘ inn) (shellArea Z.z)) (ok : aligned e = true)
    (freq : ∀ j : S,2*(∑ k : Fin 6,get c j k) ≤ c.base) :
    eval (points e.pose e.word Z.z) (extra c) ≤ (budget c:ℝ) := by
  let z := points e.pose e.word Z.z
  let U : ℝ := Root.cap
  let A : ℝ := DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  let edge (j : S) := sqDist (Z.z (inn j)) (Z.z (inn (j+1)))
  let side (j : S) (k : Fin 6) := -(get c j k : ℝ)*(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount.slope (u k) (v k):ℝ)*edge j
  let fee (j : S) (k : Fin 6) := (get c j k : ℝ)*(((DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount.intercept (u k) (v k):ℝ)-A)*U^2)
  obtain ⟨forward,images⟩ := of_decide_eq_true ok
  have sites (j : S) : z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j) = Z.z (inn j) := by simp [z,points,images,forward,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Function.comp_def]
  have angle : eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV) = shellArea Z.z := by
    simp only [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_all,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.crossTerm,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,sites,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,one_mul,add_zero,shellArea,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have cost (j : S) (k : Fin 6) : side j k ≤ fee j k + (get c j k : ℝ)*wallet.discount j := by
    have h := wallet.prices j (u k) (v k) (uv k).1 (uv k).2
    change (A-_)*U^2-_ * edge j ≤ _ at h
    have pos : 0 ≤ (get c j k:ℝ) := by positivity
    dsimp only [side,fee]
    nlinarith only [mul_le_mul_of_nonneg_left h pos]
  have count (j : S) : (∑ k : Fin 6, (get c j k:ℝ)) * wallet.discount j ≤
      (c.base:ℝ)/2*wallet.discount j := by
    have bound : (2:ℝ)*∑ k : Fin 6,(get c j k:ℝ) ≤ c.base := by exact_mod_cast freq j
    exact mul_le_mul_of_nonneg_right (by linarith only [bound]) (wallet.nonnegative j)
  have row (j : S) : ∑ k : Fin 6,side j k ≤ (∑ k : Fin 6,fee j k)+(c.base:ℝ)/2*wallet.discount j := by
    calc
      _ ≤ ∑ k : Fin 6, (fee j k + (get c j k : ℝ)*wallet.discount j) :=
        Finset.sum_le_sum (fun k _ => cost j k)
      _ = (∑ k : Fin 6, fee j k) + (∑ k : Fin 6, (get c j k : ℝ))*wallet.discount j := by
        rw [Finset.sum_add_distrib,Finset.sum_mul]
      _ ≤ _ := add_le_add_right (count j) _
  have all := Finset.sum_le_sum (s := Finset.univ) (fun j _ => row j)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at all
  have whole := mul_le_mul_of_nonneg_left wallet.cap (show 0 ≤ (c.base:ℝ) by positivity)
  have tickets : eval z (extra c) = (c.base:ℝ)*shellArea Z.z + ∑ j : S,∑ k : Fin 6,side j k := by
    simp only [extra,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_all,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,Rat.cast_neg,Rat.cast_mul,
      Rat.cast_natCast,angle,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.rod,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_one,one_mul,add_zero,sites,edge,side]
  have total : (budget c:ℝ) = (c.base:ℝ)*(13*A*U^2)+∑ j : S,∑ k : Fin 6,fee j k := by
    simp [budget,fee,A,U]
  change eval z (extra c) ≤ _
  rw [tickets,total]
  change (c.base:ℝ)*(shellArea Z.z+(∑ j,wallet.discount j)/2) ≤ (c.base:ℝ)*(13*A*U^2) at whole
  linarith only [all,whole]

theorem exclude (e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry) (c : Charges) (ok : check e c = true) (Z : Placed W (g e.word) b a)
    (fees : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Charges (g e.word) Z.z r) (areas : AreaWallet (g e.word) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (tiles : Tiles (g e.word))
    (discount : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount.Bound (Z.z ∘ inn) (shellArea Z.z)) : False := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨transport,frameOK⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨cash,schur⟩ := Bool.and_eq_true_iff.mp last
  obtain ⟨freq,sign,neg⟩ := of_decide_eq_true cash
  let z := points e.pose e.word Z.z
  have old := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.account e.src z sign (fits e.src e.pose e.word transport Z fees areas M cap tiles)
  have side := rebate e c Z discount frameOK freq
  have positive := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ schur z
  rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append] at positive
  have negative : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill e.src : ℝ) + (budget c:ℝ) < 0 := by exact_mod_cast neg
  linarith only [old,side,positive,negative]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice
