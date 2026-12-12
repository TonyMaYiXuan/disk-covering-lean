module

public import DiskCovering.N30.Lower.B18.TwoEarsRadius

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open DiskCovering.N30.Lower.B18.OriginalEars Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open scoped BigOperators
noncomputable section

structure SplitFee where
  low : ℚ
  high : ℚ
  square : ℚ
  height : ℚ
  cut : ℚ
  ordinary : ℚ

def SplitFee.line (r : SplitFee) : ChordBill := ⟨0,r.square,1/2,r.height⟩
def SplitFee.tariff (r : SplitFee) : Tariff := ⟨8.4,r.ordinary,1/2⟩

def SplitFee.pay (r : SplitFee) (l u : ℚ) : Prop :=
  let s:=Classification.ThreeEdge.Price.sine l
  let v:=Classification.ThreeEdge.Price.cosine u
  r.height+8.4*u-r.cut≤r.low*(q-1)*(s*v+r.square*s^2)

instance (r : SplitFee) (l u : ℚ) : Decidable (r.pay l u):=by unfold SplitFee.pay;infer_instance

def SplitFee.tree (r : SplitFee) : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>decide (r.pay l u)
  | k+1,l,u=>if r.pay l u then true else r.tree k l ((l+u)/2) && r.tree k ((l+u)/2) u

structure SplitFee.Pass (r : SplitFee) : Prop where
  l0 : 0≤r.low
  h0 : 0≤r.high
  w0 : 0≤r.square
  total : r.ordinary+r.cut≤4.846
  upper : clipped r.high 30 true (⟨0,32768,0,32768⟩ : Strip r.tariff true)=true
  chord : cutTree r.line 15 0 32768=true
  lower : r.tree 18 0 0.5654=true

theorem shared_cut {r : SplitFee} (ok : r.Pass) {a b : Point} {t d : ℝ}
    (G : EarGeometry a b t d) (low : (r.low:ℝ)*((q:ℝ)-1)*upperRadius^2≤length a*length b) :
    8.4*t-(r.cut:ℝ)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d := by
  let h:=Real.sqrt (length a*length b)
  have hh : h^2=length a*length b:=Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))
  have h0 : 0≤h:=Real.sqrt_nonneg _
  have Upos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have mass : 0≤(r.low:ℝ)*((q:ℝ)-1):=mul_nonneg (Rat.cast_nonneg.mpr ok.l0) (by norm_num [q,upperRadiusQ])
  have chord:=chord_support r.line ⟨le_rfl,ok.w0⟩ ok.chord G.d0 G.d1
  norm_num [SplitFee.line] at chord
  have leaf (l u : ℚ) (lo : 0≤l) (hi : u≤2) (left : (l:ℝ)≤t) (right : t≤(u:ℝ))
      (pass : r.pay l u) : 8.4*t-(r.cut:ℝ)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d:=by
    let s:=Classification.ThreeEdge.Price.sine l
    let v:=Classification.ThreeEdge.Price.cosine u
    have s0 : 0≤(s:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have v0 : 0≤(v:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    obtain ⟨sl,vl⟩:=Classification.ThreeEdge.Price.half_angles lo hi left right
    let m:=(r.low:ℝ)*((q:ℝ)-1)
    change m*upperRadius^2≤_ at low
    rw [←hh] at low
    have first:=mul_le_mul low (mul_le_mul sl vl v0 (s0.trans sl)) (mul_nonneg s0 v0) (sq_nonneg h)
    have sinc:=pow_le_pow_left₀ s0 sl 2
    have second:=mul_le_mul low sinc (sq_nonneg (s:ℝ)) (sq_nonneg h)
    have rod:=pow_le_pow_left₀ (mul_nonneg h0 (s0.trans sl)) G.rod 2
    have energy : m*upperRadius^2*(s:ℝ)^2≤upperRadius^2*d^2:=by nlinarith only [second,rod]
    have weighted:=mul_le_mul_of_nonneg_right energy (Rat.cast_nonneg.mpr ok.w0)
    have area:=(eq_div_iff (by positivity : upperRadius^2≠0)).mp G.area
    change cross a b/(2*upperRadius^2)*upperRadius^2=h^2*_ at area
    have price : (r.height:ℝ)+8.4*(u:ℝ)-(r.cut:ℝ)≤m*((s:ℝ)*(v:ℝ)+(r.square:ℝ)*(s:ℝ)^2):=by
      have pass' := Rat.cast_le (K := ℝ).mpr pass
      dsimp only [m]
      push_cast at pass'
      exact pass'
    have mulled:=mul_le_mul_of_nonneg_right price (sq_nonneg upperRadius)
    have support : ((r.height:ℝ)+8.4*(u:ℝ)-(r.cut:ℝ))*upperRadius^2≤
        (cross a b/(2*upperRadius^2)+(r.square:ℝ)*d^2)*upperRadius^2:=by
      linarith only [mulled,first,weighted,area]
    have cert:=le_of_mul_le_mul_right support (sq_pos_of_pos Upos)
    linarith only [chord,cert,right]
  have rule (k : ℕ) (l u : ℚ) (lo : 0≤l) (hi : u≤2) (left : (l:ℝ)≤t) (right : t≤(u:ℝ))
      (pass : r.tree k l u=true) : 8.4*t-(r.cut:ℝ)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d :=by
    induction k generalizing l u with
    | zero=>exact leaf l u lo hi left right (of_decide_eq_true pass)
    | succ k ih=>
      by_cases yes : r.pay l u
      · exact leaf l u lo hi left right yes
      · simp only [SplitFee.tree,ite_eq_right yes,Bool.and_eq_true] at pass
        have lu:=Rat.cast_le.mp (left.trans right)
        by_cases side : t≤(((l+u)/2:ℚ):ℝ)
        · exact ih l _ lo (by linarith only [lu,hi]) left side pass.1
        · exact ih _ u (by linarith only [lu,lo]) hi (le_of_not_ge side) right pass.2
  exact rule 18 0 0.5654 (by decide) (by norm_num) (by simpa using G.t0) (by exact_mod_cast G.t1) ok.lower

end
end DiskCovering.N30.Lower.B18.TwoEars
