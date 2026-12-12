module

public import DiskCovering.N30.Lower.B18.K9.Path.OneEndpoint
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers.RadialEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.OriginalEars DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

structure Profile (n : ℕ) where
  roof : ℚ
  alpha : ℚ
  slope : ℚ
  angle : ℚ
  plain : ℚ
  paired : ℚ
  cost : ℚ
  prices : Fin n→ℚ×ℚ

def floorR : ℚ:=q-1
variable {n : ℕ} (P : Profile n)
def tax (s : ℝ):=max 0 ((P.alpha:ℝ)*((P.roof:ℝ)^2-s))
def taxQ (s : ℚ):=max 0 (P.alpha*(P.roof^2-s))
def base : Tariff:=⟨P.slope,P.plain,P.angle⟩
def marked : Tariff:=⟨P.slope,P.paired,P.angle⟩
def line (i : Fin n) : ChordBill:=⟨0,(P.prices i).1,P.angle,(P.prices i).2⟩

def paid (i : Fin n) (l u t T : ℚ) : Prop:=
  let g:=l-floorR
  let k:=(line P i).quad
  let s:=Classification.ThreeEdge.Price.sine t
  let W:=s*Classification.ThreeEdge.Price.cosine T+k*s^2
  k*g/2≤l*W ∧ (line P i).cap+P.slope*T-P.cost≤floorR*l*W+k*g^2/4+P.alpha*(P.roof^2-u^2)
instance (i : Fin n) (l u t T : ℚ) : Decidable (paid P i l u t T):=by unfold paid;infer_instance

def tree : ℕ→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,l,u,t,T=>decide (∃i,paid P i l u t T)
  | n+1,l,u,t,T=>if ∃i,paid P i l u t T then true else if 8*(T-t)>u-l then
    tree n l u t ((t+T)/2) && tree n l u ((t+T)/2) T
    else tree n l ((l+u)/2) t T && tree n ((l+u)/2) u t T

/-- A tangent lower bound for the radial part of one and the same cut chord.
The last square is the slack in replacing the true radial difference by g. -/
private theorem tangent {L l x y w k : ℝ} (L0 : 0≤L) (low : L≤l) (xl : L≤x) (yl : l≤y)
    (w0 : 0≤w) (k0 : 0≤k) (slope : k*(l-L)/2≤l*w) :
    L*l*w+k*(l-L)^2/4≤x*y*w+k*(x-y)^2/4:=by
  have gain:=mul_le_mul_of_nonneg_right yl w0
  have a:=mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr (slope.trans gain))
  have b:=mul_nonneg (sub_nonneg.mpr yl) (add_nonneg (mul_nonneg L0 w0)
    (div_nonneg (mul_nonneg k0 (sub_nonneg.mpr low)) (by norm_num : (0:ℝ)≤2)))
  nlinarith only [a,b,mul_nonneg k0 (sq_nonneg (y-x-(l-L)))]

private theorem clamp (ha : 0≤P.alpha) (hr : 0≤P.roof) {l u y : ℝ} (lo : 0≤l) (ly : l≤min y (P.roof:ℝ)) (uy : min y (P.roof:ℝ)≤u) :
    (P.alpha:ℝ)*((P.roof:ℝ)^2-u^2)≤tax P (y^2):=by
  have a : (0:ℝ)≤(P.alpha:ℝ):=Rat.cast_nonneg.mpr ha
  rcases le_total y (P.roof:ℝ) with h|h
  · rw [min_eq_left h] at ly uy
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ (lo.trans ly) uy 2) _) a).trans (le_max_right _ _)
  · rw [min_eq_right h] at uy
    have hi:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr hr) uy 2
    exact (mul_nonpos_of_nonneg_of_nonpos a (sub_nonpos.mpr hi)).trans (le_max_left _ _)

theorem cut (ha : 0≤P.alpha) (hs : 0≤P.slope) (hr : floorR≤P.roof)
    (lines_checked : ∀i,0≤(line P i).quad ∧ cutTree (line P i) 15 0 32768=true)
    (radial_checked : tree P 34 floorR P.roof 0 0.5654=true) {a b : Point} {t d x y : ℝ} (G : EarGeometry a b t d) (lx : (floorR:ℝ)≤x) (ly : (floorR:ℝ)≤y)
    (product : x*y=((q:ℝ)*length a)*((q:ℝ)*length b))
    (square : 4*d^2=(x-y)^2+4*x*y*(Real.sin (t/2))^2) :
    (P.slope:ℝ)*t-(P.cost:ℝ)-tax P (y^2)≤cross a b/(2*upperRadius^2)-chordCapacity (P.angle:ℝ) d:=by
  let m:=min y (P.roof:ℝ)
  let goal:=(P.slope:ℝ)*t-(P.cost:ℝ)-tax P (y^2)≤cross a b/(2*upperRadius^2)-chordCapacity (P.angle:ℝ) d
  have L : (0:ℝ)≤(floorR:ℝ):=by norm_num [floorR,q,upperRadiusQ]
  have xy : 0≤x*y:=mul_nonneg (L.trans lx) (L.trans ly)
  have leaf (l u v V : ℚ) (floor : floorR≤l) (v0 : 0≤v) (V2 : V≤2)
      (lm : (l:ℝ)≤m) (mu : m≤(u:ℝ)) (lt : (v:ℝ)≤t) (tu : t≤(V:ℝ))
      (yes : ∃i,paid P i l u v V) : goal:=by
    obtain ⟨i,h0,h1⟩:=yes
    let s:=Classification.ThreeEdge.Price.sine v;let c:=Classification.ThreeEdge.Price.cosine V;let k:=(line P i).quad
    let w:=s*c+k*s^2
    have s0 : 0≤(s:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have c0 : 0≤(c:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have k0 : 0≤(k:ℝ):=Rat.cast_nonneg.mpr (lines_checked i).1
    have w0 : 0≤(w:ℝ):=by dsimp only [w];push_cast;positivity
    have rate:=chord_support (line P i) ⟨le_rfl,(lines_checked i).1⟩ (lines_checked i).2 G.d0 G.d1
    dsimp only [line] at rate; push_cast at rate; change (0:ℝ)*d+(k:ℝ)*d^2+chordCapacity (P.angle:ℝ) d≤((line P i).cap:ℝ) at rate
    obtain ⟨S,C⟩:=Classification.ThreeEdge.Price.half_angles v0 V2 lt tu
    have cross:=B18.K9.Path.NinePath.Rebate.geometry G s0 c0 (le_refl (0:ℝ)) S C
    rw [←product] at cross
    have rod:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 S 2) xy
    have grav : x*y*(s:ℝ)^2+(x-y)^2/4≤d^2:=by nlinarith only [rod,square]
    have face:=tangent L (Rat.cast_le.mpr floor) lx (lm.trans (min_le_left _ _)) w0 k0 (by exact_mod_cast h0)
    have r : ((line P i).cap:ℝ)+(P.slope:ℝ)*(V:ℝ)-(P.cost:ℝ)≤
        (floorR:ℝ)*(l:ℝ)*(w:ℝ)+(k:ℝ)*((l:ℝ)-(floorR:ℝ))^2/4+(P.alpha:ℝ)*((P.roof:ℝ)^2-(u:ℝ)^2):=by exact_mod_cast h1
    have rebate:=clamp P ha ((Rat.cast_nonneg.mp L).trans hr) (L.trans (Rat.cast_le.mpr floor)) lm mu
    dsimp only [w] at face r
    push_cast at face r
    dsimp only [goal]
    nlinarith only [r,face,cross,mul_le_mul_of_nonneg_left grav k0,rate,rebate,mul_le_mul_of_nonneg_left tu (Rat.cast_nonneg.mpr hs)]
  have visit (n : ℕ) (l u v V : ℚ) (floor : floorR≤l) (v0 : 0≤v) (V2 : V≤2)
      (lm : (l:ℝ)≤m) (mu : m≤(u:ℝ)) (lt : (v:ℝ)≤t) (tu : t≤(V:ℝ))
      (checked : tree P n l u v V=true) : goal:=by
    induction n generalizing l u v V with
    | zero=>exact leaf l u v V floor v0 V2 lm mu lt tu (of_decide_eq_true checked)
    | succ n ih=>
      by_cases h : ∃i,paid P i l u v V
      · exact leaf l u v V floor v0 V2 lm mu lt tu h
      have ang:=Rat.cast_le.mp (lt.trans tu);have rad:=Rat.cast_le.mp (lm.trans mu)
      by_cases along : 8*(V-v)>u-l
      · simp only [tree,ite_eq_right h,ite_eq_left along,Bool.and_eq_true] at checked
        rcases le_total t (((v+V)/2:ℚ):ℝ) with s|s
        · exact ih _ _ _ _ floor v0 (by linarith only [ang,V2]) lm mu lt s checked.1
        · exact ih _ _ _ _ floor (by linarith only [ang,v0]) V2 lm mu s tu checked.2
      · simp only [tree,ite_eq_right h,ite_eq_right along,Bool.and_eq_true] at checked
        rcases le_total m (((l+u)/2:ℚ):ℝ) with s|s
        · exact ih _ _ _ _ floor v0 V2 lm s lt tu checked.1
        · exact ih _ _ _ _ (by linarith only [floor,rad]) v0 V2 s mu lt tu checked.2
  exact visit 34 floorR P.roof 0 0.5654 le_rfl (by norm_num) (by norm_num) (le_min ly (Rat.cast_le.mpr hr))
    (min_le_right _ _) (by simpa using G.t0) (by exact_mod_cast G.t1) radial_checked

end
end DiskCovering.N30.Lower.B17.Mothers.RadialEar
