module

public import DiskCovering.N30.Lower.B18.Fans.Three.Witness

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFrame
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm vsmul vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness
noncomputable section

def coords (e v : Point) : Point:=(dot e v,cross e v)

theorem dot_coords (e : Point) (unit : sqNorm e=1) (u v : Point) :
    dot (coords e u) (coords e v)=dot u v:=by
  calc
    _=sqNorm e*dot u v:=by dsimp [coords,sqNorm,dot,cross];ring
    _=_:=by rw [unit,one_mul]

theorem cross_coords (e : Point) (unit : sqNorm e=1) (u v : Point) :
    cross (coords e u) (coords e v)=cross u v:=by
  calc
    _=sqNorm e*cross u v:=by dsimp [coords,sqNorm,dot,cross];ring
    _=_:=by rw [unit,one_mul]

theorem sub_coords (e u v : Point) : coords e (vsub u v)=vsub (coords e u) (coords e v):=by
  apply Prod.ext <;> dsimp [coords,vsub,cross,dot] <;> ring

theorem norm_coords (e : Point) (unit : sqNorm e=1) (u : Point) : sqNorm (coords e u)=sqNorm u:=by
  have h:=dot_coords e unit u u
  simpa only [sqNorm,dot,pow_two] using h

/-- Chord coordinates of three given points with the original target origin.
Positive h puts the common shell to the left of the forward chord. No order
is imposed on the two endpoint radii. -/
structure Frame (A C S : Point) where
  e : Point
  unit : sqNorm e=1
  a : ℝ
  b : ℝ
  h : ℝ
  w : ℝ
  c : ℝ
  a0 : 0<a
  left : coords e A=(w-a,-c)
  right : coords e C=(w+a,-c)
  shell : coords e S=(w+b,h-c)

def frame {A C : Point} (S : Point) (nonzero : 0<length (vsub C A)) : Frame A C S:=by
  let u:=vsub C A
  let q:=length u
  let e:=vsmul (1/q) u
  let a:=q/2
  let X:=coords e A
  let Y:=coords e C
  let Z:=coords e S
  have q0 : q≠0:=nonzero.ne'
  have unit : sqNorm e=1:=by
    calc
      _=(1/q)^2*sqNorm u:=by dsimp [e,sqNorm,vsmul];ring
      _=1:=by rw [←length_sq];change (1/q)^2*q^2=1;field_simp [q0]
  have uu : coords e u=(q,0):=by
    apply Prod.ext
    · change (1/q*u.1)*u.1+(1/q*u.2)*u.2=q
      have n : u.1^2+u.2^2=q^2:=(length_sq u).symm
      field_simp [q0]
      nlinarith only [n]
    · change (1/q*u.1)*u.2-(1/q*u.2)*u.1=0
      ring
  have diff : vsub Y X=(q,0):=by
    dsimp only [Y,X];rw [←sub_coords];exact uu
  have dx : Y.1-X.1=q:=congrArg Prod.fst diff
  have dy : Y.2-X.2=0:=congrArg Prod.snd diff
  let w:=X.1+a
  let c:= -X.2
  refine ⟨e,unit,a,Z.1-w,Z.2+c,w,c,by dsimp [a];linarith only [nonzero],?_,?_,?_⟩
  · change X=_
    apply Prod.ext <;> dsimp [w,c] <;> ring
  · change Y=_
    apply Prod.ext <;> dsimp [w,c,a] <;> linarith only [dx,dy]
  · change Z=_
    apply Prod.ext <;> dsimp <;> ring

variable {A C S : Point} (F : Frame A C S)

theorem data :
    cross A C=2*F.a*F.c ∧ orient S A C=2*F.a*F.h ∧
    dot (vsub A S) (vsub C S)=F.b^2+F.h^2-F.a^2 ∧
    legSq A S=(F.a+F.b)^2+F.h^2 ∧ legSq C S=(F.a-F.b)^2+F.h^2 ∧
    (length A)^2=(F.w-F.a)^2+F.c^2 ∧ (length C)^2=(F.w+F.a)^2+F.c^2 ∧
    dot (middle A C) S=F.w^2+F.c^2+F.w*F.b-F.c*F.h ∧
    (length S)^2=(F.w+F.b)^2+(F.h-F.c)^2:=by
  have dotMid : coords F.e (middle A C)=middle (coords F.e A) (coords F.e C):=by
    apply Prod.ext <;> dsimp [middle,coords,dot,cross] <;> ring
  have len (v : Point) : (length v)^2=sqNorm (coords F.e v):=(length_sq v).trans (norm_coords F.e F.unit v).symm
  have legs (p : Point) : legSq p S=sqNorm (vsub (coords F.e p) (coords F.e S)):=by
    change sqNorm (vsub p S)=_
    rw [←sub_coords,norm_coords F.e F.unit]
  rw [←cross_coords F.e F.unit A C,orient,←cross_coords F.e F.unit (vsub A S) (vsub C S),
    ←dot_coords F.e F.unit (vsub A S) (vsub C S),←dot_coords F.e F.unit (middle A C) S]
  simp only [sub_coords,legs,len,dotMid,F.left,F.right,F.shell]
  dsimp only [cross,dot,middle,sqNorm,vsub]
  constructor <;> repeat' first | constructor | ring

theorem budget (legs : legSq A S≤4 ∧ legSq C S≤4) :
    (F.a+|F.b|)^2+F.h^2≤4 ∧ F.a^2+F.h^2≤4 ∧
    legSq A S/2+legSq C S/2=F.a^2+F.b^2+F.h^2:=by
  obtain ⟨_,_,_,al,cl,_⟩:=data F
  rw [al,cl] at legs ⊢
  have abs : (F.a+|F.b|)^2+F.h^2≤4:=by
    rcases le_total 0 F.b with h|h
    · simpa only [abs_of_nonneg h] using legs.1
    · simpa [abs_of_nonpos h,sub_eq_add_neg] using legs.2
  exact ⟨abs,by nlinarith only [legs.1,legs.2,sq_nonneg F.b],by ring⟩

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFrame
