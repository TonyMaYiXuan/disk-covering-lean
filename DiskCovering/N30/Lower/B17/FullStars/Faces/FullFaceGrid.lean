module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Energy.Analytic.GapSimplex

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarFaceGeometry B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving Inhabited
structure Tick where
  sine : Interval
  cosine : Interval
  angle : Interval
  deriving Inhabited

def precision : ℤ:=10^12
def bounds (lo hi : ℚ) : Interval:=⟨⌊(precision:ℚ)*lo⌋,⌈(precision:ℚ)*hi⌉⟩
def sample (i : Fin 721) : Tick:=
  let t:ℚ:=(i.val:ℚ)/720
  let s:=Exact.Interval.RationalTrig.sinTurnBounds t
  let c:=Exact.Interval.RationalTrig.cosTurnBounds t
  ⟨bounds s.1 s.2,bounds c.1 c.2,bounds (Energy.Analytic.GapSimplex.piLower*t) (Energy.Analytic.GapSimplex.piUpper*t)⟩
@[noinline] def table : Vector Tick 721:=Vector.ofFn sample
def read (i : Fin 721) : Tick:=table.get i
@[csimp] theorem sample_read : sample=read:=by funext i;simp only [read,table,Exact.Certificate.FiniteTable.vector_get_ofFn]

def support (a:ℤ) (I:Interval):ℤ:=max (a*I.lo) (a*I.hi)
def tick (C a b:ℤ) (i:Fin 721):ℤ:=
  let t:=sample i
  support C t.sine+4*support b ⟨precision-t.cosine.hi,precision-t.cosine.lo⟩+2*support a t.angle

structure Price where
  w : ℤ
  a : Fin 3→ℤ
  b : Fin 3→ℤ
  raw : ℤ
  fare : ℤ

def unit : ℤ:=2*100000*precision
def den : ℤ:=2^32
def err (r : Price):ℚ:=
  ((3*|r.w|+4*(|r.b 0|+|r.b 1|+|r.b 2|):ℤ):ℚ)/100000*(Energy.Analytic.GapSimplex.piUpper/720)^2/4
def base (r:Price):ℚ:=
  let m:=max (r.a 0) (max (r.a 1) (r.a 2))
  (m:ℚ)/100000*(if 0≤m then Energy.Analytic.GapSimplex.piUpper else Energy.Analytic.GapSimplex.piLower)
def check (r:Price):Bool:=
  decide (base r≤(r.fare:ℚ)/den ∧ (r.raw:ℚ)/unit+err r≤(r.fare:ℚ)/den) &&
  decide (∀i j : Fin 721,∀h:i.val+j.val≤720,
    tick r.w (r.a 0) (r.b 0) i+tick r.w (r.a 1) (r.b 1) j+
      tick r.w (r.a 2) (r.b 2) ⟨720-i.val-j.val,by omega⟩≤r.raw)

noncomputable section
def Encloses (I:Interval) (x:ℝ):Prop:=(I.lo:ℝ)≤precision*x ∧ precision*x≤(I.hi:ℝ)

theorem bound {l h:ℚ} {x:ℝ} (lo:(l:ℝ)≤x) (hi:x≤(h:ℝ)) : Encloses (bounds l h) x:=by
  have L:((⌊(precision:ℚ)*l⌋:ℤ):ℝ)≤(precision:ℝ)*(l:ℝ):=by exact_mod_cast Int.floor_le ((precision:ℚ)*l)
  have H:(precision:ℝ)*(h:ℝ)≤((⌈(precision:ℚ)*h⌉:ℤ):ℝ):=by exact_mod_cast Int.le_ceil ((precision:ℚ)*h)
  exact ⟨L.trans (mul_le_mul_of_nonneg_left lo (by norm_num [precision])),
    (mul_le_mul_of_nonneg_left hi (by norm_num [precision])).trans H⟩

private theorem enclosed (i:Fin 721) :
    Encloses (sample i).sine (Real.sin (2*node 720 i.val)) ∧
    Encloses (sample i).cosine (Real.cos (2*node 720 i.val)) ∧
    Encloses (sample i).angle (node 720 i.val):=by
  let t:ℚ:=(i.val:ℚ)/720
  have t0:0≤t:=by dsimp [t];positivity
  have range:0≤t ∧ t≤1:=⟨t0,by
    have small:(i.val:ℚ)≤720:=by exact_mod_cast (show i.val≤720 by omega)
    dsimp only [t];linarith⟩
  have arg:2*Real.pi*(t:ℝ)=2*node 720 i.val:=by dsimp [node,B18.K9.Shell.Ears.NinePath.Ring.node,t];push_cast;ring
  have S:=Exact.Interval.RationalTrig.sinTurn_enclosed t range
  have C:=Exact.Interval.RationalTrig.cosTurn_enclosed t range
  rw [arg] at S C
  refine ⟨bound S.1 S.2,bound C.1 C.2,bound ?_ ?_⟩
  · rw [Rat.cast_mul]
    linarith only [arg,mul_le_mul_of_nonneg_right Energy.Analytic.GapSimplex.pi_bounds.1.le (Rat.cast_nonneg.mpr t0)]
  · rw [Rat.cast_mul]
    linarith only [arg,mul_le_mul_of_nonneg_right Energy.Analytic.GapSimplex.pi_bounds.2.le (Rat.cast_nonneg.mpr t0)]

theorem priced (a:ℤ) {I:Interval} {x:ℝ} (h:Encloses I x) :
    (a:ℝ)*(precision*x)≤(support a I:ℝ):=by
  dsimp only [support];push_cast
  rcases le_total (0:ℝ) a with pos|neg
  · exact (mul_le_mul_of_nonneg_left h.2 pos).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left h.1 neg).trans (le_max_left _ _)

theorem cost (c a b:ℤ) (i:Fin 721) :
    DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace.part (c/100000:ℝ) (a/100000:ℝ) (4*b/100000:ℝ) (node 720 i.val)≤(tick c a b i:ℝ)/unit:=by
  obtain ⟨S,C,A⟩:=enclosed i
  have H:Encloses ⟨precision-(sample i).cosine.hi,precision-(sample i).cosine.lo⟩
      (1-Real.cos (2*node 720 i.val)):=by
    dsimp only [Encloses];push_cast
    constructor <;> linarith only [C.1,C.2]
  have p:=priced c S
  have q:=priced b H
  have r:=priced a A
  dsimp only [DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace.part,tick,unit,precision] at *
  push_cast at *
  linarith only [p,q,r]

theorem paid {n:ℕ} {b:ℝ} (D:RadialStrictVoronoiCover n b) (hU:D.rho<upperRadius)
    (r:Price) (ok:check r=true) (f:D.Face) {x y z:Fin D.m}
    (xf:x∈f.val) (yf:y∈f.val) (zf:z∈f.val) (xy:x≠y) (xz:x≠z) (yz:y≠z) :
    (r.w/100000:ℝ)*area f upperRadius+
      (r.a 0/100000:ℝ)*angleAt x f+(r.a 1/100000:ℝ)*angleAt y f+(r.a 2/100000:ℝ)*angleAt z f+
      ((r.b 0:ℝ)*B18.TwoEars.Fan.Zero.sideSq D z y+(r.b 1:ℝ)*B18.TwoEars.Fan.Zero.sideSq D x z+(r.b 2:ℝ)*B18.TwoEars.Fan.Zero.sideSq D y x)/100000
      ≤(r.fare:ℝ)/den:=by
  obtain ⟨h,g⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨zeroCap,addCap⟩:=of_decide_eq_true h
  let E:=DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace.error 720 (r.w/100000:ℝ) (4*r.b 0/100000:ℝ)
      (4*r.b 1/100000:ℝ) (4*r.b 2/100000:ℝ)
  have upper:E≤(err r:ℝ):=by
    have hπ:=pow_le_pow_left₀ Real.pi_pos.le Energy.Analytic.GapSimplex.pi_bounds.2.le 2
    have p:=mul_le_mul_of_nonneg_left hπ
      (by positivity : 0≤(3*|(r.w:ℝ)|+4*(|(r.b 0:ℝ)|+|(r.b 1:ℝ)|+|(r.b 2:ℝ)|)))
    dsimp [E,DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace.error,err]
    push_cast
    simp only [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<100000)]
    linarith only [p]
  have endCap:(r.raw:ℝ)/unit+E≤(r.fare:ℝ)/den:=
    (add_le_add_right upper _).trans (by exact_mod_cast addCap)
  let m:=max (r.a 0) (max (r.a 1) (r.a 2))
  have maxEq:max (r.a 0/100000:ℝ) (max (r.a 1/100000:ℝ) (r.a 2/100000:ℝ))=(m:ℝ)/100000:=by
    dsimp only [m];push_cast
    rw [max_div_div_right (by norm_num : (0:ℝ)≤100000),max_div_div_right (by norm_num : (0:ℝ)≤100000)]
  have lim:(m:ℝ)/100000*Real.pi≤(base r:ℝ):=by
    dsimp only [base]
    change _≤(((m:ℚ)/100000*(if 0≤m then Energy.Analytic.GapSimplex.piUpper else Energy.Analytic.GapSimplex.piLower):ℚ):ℝ)
    by_cases positive:0≤m
    · rw [ite_eq_left positive];push_cast
      exact mul_le_mul_of_nonneg_left Energy.Analytic.GapSimplex.pi_bounds.2.le (by positivity)
    · rw [ite_eq_right positive];push_cast
      have nonpos:(m:ℝ)≤0:=by exact_mod_cast (le_of_not_ge positive)
      exact mul_le_mul_of_nonpos_left Energy.Analytic.GapSimplex.pi_bounds.1.le (div_nonpos_of_nonpos_of_nonneg nonpos (by norm_num))
  have zcap:max (r.a 0/100000:ℝ) (max (r.a 1/100000:ℝ) (r.a 2/100000:ℝ))*Real.pi≤(r.fare:ℝ)/den-E+E:=by
    rw [maxEq,sub_add_cancel];exact lim.trans (by exact_mod_cast zeroCap)
  have out:=DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace.face_price D hU f xf yf zf xy xz yz 720 (by decide)
    (r.w/100000:ℝ) (r.a 0/100000:ℝ) (r.a 1/100000:ℝ) (r.a 2/100000:ℝ)
    (4*r.b 0/100000:ℝ) (4*r.b 1/100000:ℝ) (4*r.b 2/100000:ℝ) ((r.fare:ℝ)/den-E) zcap (by
      intro i j l total
      have hi721 : i < 721 := by clear ok h g; omega
      have hj721 : j < 721 := by clear ok h g; omega
      have hl721 : l < 721 := by clear ok h g; omega
      have hij720 : i + j ≤ 720 := by clear ok h g; omega
      let I:Fin 721:=⟨i,hi721⟩
      let J:Fin 721:=⟨j,hj721⟩
      let L:Fin 721:=⟨l,hl721⟩
      have bound:tick r.w (r.a 0) (r.b 0) I+tick r.w (r.a 1) (r.b 1) J+
          tick r.w (r.a 2) (r.b 2) L≤r.raw:=by
        have q:=(of_decide_eq_true g) I J hij720
        have heq : (⟨720-I.val-J.val,by dsimp [I,J]; clear ok h g q; omega⟩:Fin 721)=L := by
          apply Fin.ext; dsimp [I,J,L]; clear ok h g q; omega
        simpa only [heq] using q
      have grid:((tick r.w (r.a 0) (r.b 0) I:ℝ)+(tick r.w (r.a 1) (r.b 1) J:ℝ)+
          (tick r.w (r.a 2) (r.b 2) L:ℝ))/unit≤(r.raw:ℝ)/unit:=
        div_le_div_of_nonneg_right (by exact_mod_cast bound) (by norm_num [unit,precision])
      have cI:=cost r.w (r.a 0) (r.b 0) I
      have cJ:=cost r.w (r.a 1) (r.b 1) J
      have cL:=cost r.w (r.a 2) (r.b 2) L
      dsimp only [I,J,L] at cI cJ cL grid
      rw [add_div,add_div] at grid
      linarith only [cI,cJ,cL,grid,endCap])
  change _≤(r.fare:ℝ)/den-E+E at out
  linarith only [out]

end
end DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid
