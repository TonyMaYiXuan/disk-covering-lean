module

public import DiskCovering.N30.Lower.B18.K9.Shell.CornerPrice
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.EdgeGeometry
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.EdgeGeometry
meta import DiskCovering.N30.Lower.B18.K9.Shell.CornerPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCutPrice
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps DiskCovering.N30.Lower.B18.TwoEars Ears.TwoEars.Fan TwoEars.Fan B16.StarFaceGeometry

def floorProduct (g : ℚ):=(Classification.B17Profile.Switch.SeventeenProfile.q-1)^2*(1+0.9958*Classification.B17Profile.Switch.SeventeenProfile.q*(max 0 (g-0.44))^2/4)
def upperCos (l u : ℚ):=min 1 ((Exact.Interval.RationalTrig.cosRadianBounds (mid l u)).2+half l u)
def cell (l u a b : ℚ):=decide (|mid l u|≤7 ∧ |mid (l/2) (u/2)|≤7 ∧ |mid a b|≤7 ∧
    (floorProduct l*(loSin (l/2) (u/2))^2>(hiSin a b)^2 ∨
     floorProduct l*loSin l u/2-hiSin a b*(1+upperCos a b)-b/2≥7.59*u-2.63))
def visit : Nat→Bool→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,_,l,u,a,b=>cell l u a b
  | n+1,s,l,u,a,b=>cell l u a b || (if s then
      visit n false l (mid l u) a b && visit n false (mid l u) u a b
    else visit n true l u a (mid a b) && visit n true l u (mid a b) b)
theorem checked : visit 26 true 0 0.5654 0 3.1416=true:=by native_decide

noncomputable section

theorem product_floor {x y α β g : ℝ} (xf : Ears.TwoEars.Fan.Single.Foot x α) (yf : Ears.TwoEars.Fan.Single.Foot y β)
    (xm : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤x) (ym : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤y) (sum : g≤α+β+0.44)
    (l : ℚ) (low : (l:ℝ)≤g) : (floorProduct l:ℝ)≤x*y := by
  let M:=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1
  let c:=0.9958*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*M/2
  have M0 : 0≤M:=by norm_num [M,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have c0 : 0≤c:=by norm_num [c,M,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have single {z v : ℝ} (f : Ears.TwoEars.Fan.Single.Foot z v) (h : M≤z) : M+c*v^2≤z:=by
    have hq : 0≤0.9958*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
    have lower:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hq) (sq_nonneg v)
    dsimp [M,c] at *
    nlinarith only [f.2.2,lower,sq_nonneg (z-((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1))]
  have d : max 0 ((l:ℝ)-0.44)≤α+β:=max_le (add_nonneg xf.1 yf.1) (by linarith only [low,sum])
  have ds:=pow_le_pow_left₀ (le_max_left 0 _) d 2
  have halfD : (max 0 ((l:ℝ)-0.44))^2≤2*(α^2+β^2):=by nlinarith only [ds,sq_nonneg (α-β)]
  have l₀:=single xf xm
  have r₀:=single yf ym
  have coeff:=mul_nonneg M0 c0
  have product:=mul_nonneg (sub_nonneg.mpr xm) (sub_nonneg.mpr ym)
  have add:=mul_le_mul_of_nonneg_left (add_le_add l₀ r₀) M0
  have extra:=mul_le_mul_of_nonneg_left halfD coeff
  dsimp only [floorProduct];push_cast
  dsimp only [M,c] at product add extra
  nlinarith only [product,add,extra]

theorem cosine {x : ℝ} (l u : ℚ) (h : |mid l u|≤7) (xl : (l:ℝ)≤x) (xu : x≤(u:ℝ)) :
    Real.cos x≤(upperCos l u:ℝ) := by
  have delta : |x-(mid l u:ℝ)|≤(half l u:ℝ):=by
    dsimp [mid,half];push_cast;rw [abs_le];constructor <;> linarith only [xl,xu]
  have e:=(abs_le.mp ((Real.abs_cos_sub_cos_le x (mid l u:ℝ)).trans delta)).2
  have c:=(Exact.Interval.RationalTrig.cosRadian_enclosed _ h).2
  dsimp [upperCos];push_cast
  exact le_min (Real.cos_le_one _) (by linarith only [e,c])

theorem scalar {g t A F x y : ℝ} (g0 : 0≤g) (g1 : g≤0.5654)
    (t0 : 0≤t) (t1 : t≤Real.pi) (area : 2*A=x*y*Real.sin g)
    (radius : ∀l : ℚ,(l:ℝ)≤g → (floorProduct l:ℝ)≤x*y)
    (length : x*y*Real.sin (g/2)^2≤Real.sin t^2)
    (face : F≤Real.sin t*(1+Real.cos t)) : 7.59*g-2.63≤A-(F+t/2) := by
  let result:=7.59*g-2.63≤A-(F+t/2)
  have q0 : 0≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have st:=Real.sin_nonneg_of_nonneg_of_le_pi t0 t1
  have sg:=Real.sin_nonneg_of_nonneg_of_le_pi g0 (by linarith only [g1,Real.pi_gt_three])
  have sh:=Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤g/2 by linarith only [g0]) (by linarith only [g1,Real.pi_gt_three])
  have leaf (l u a b : ℚ) (xl : (l:ℝ)≤g) (xu : g≤(u:ℝ))
      (yl : (a:ℝ)≤t) (yu : t≤(b:ℝ)) (ok : cell l u a b=true) : result:=by
    obtain ⟨m1,m2,m3,cut|pay⟩:=of_decide_eq_true ok
    · have short:=(enclosure (l/2) (u/2) m2 (by push_cast;linarith only [xl]) (by push_cast;linarith only [xu]) sh).1
      have hi:=(enclosure a b m3 yl yu st).2
      have n0 : 0≤(floorProduct l:ℝ):=by dsimp [floorProduct];push_cast;positivity
      have ks : 0≤(loSin (l/2) (u/2):ℝ):=by unfold loSin;push_cast;exact le_max_left _ _
      have a₀:=mul_le_mul (radius l xl) (pow_le_pow_left₀ ks short 2) (sq_nonneg _) ((radius l xl).trans' n0)
      have b₀:=pow_le_pow_left₀ st hi 2
      exact False.elim ((not_lt_of_ge (a₀.trans (length.trans b₀))) (by exact_mod_cast cut))
    · have lo:=(enclosure l u m1 xl xu sg).1
      have hi:=(enclosure a b m3 yl yu st).2
      have cos:=cosine a b m3 yl yu
      have n0 : 0≤(floorProduct l:ℝ):=by dsimp [floorProduct];push_cast;positivity
      have cross:=mul_le_mul lo (radius l xl) n0 sg
      have fac:=mul_le_mul hi (add_le_add_left cos 1) (by linarith only [Real.neg_one_le_cos t]) (st.trans hi)
      have paid : (floorProduct l:ℝ)*(loSin l u:ℝ)/2-(hiSin a b:ℝ)*(1+(upperCos a b:ℝ))-(b:ℝ)/2≥7.59*(u:ℝ)-2.63:=by
        have hp : ((floorProduct l*loSin l u/2-hiSin a b*(1+upperCos a b)-b/2:ℚ):ℝ)≥((7.59*u-2.63:ℚ):ℝ):=by exact_mod_cast pay
        push_cast at hp; norm_num at hp ⊢; linarith only [hp]
      dsimp only [result]
      nlinarith only [paid,area,face,cross,fac,yu,xu]
  have all (k : ℕ) (s : Bool) (l u a b : ℚ) (xl : (l:ℝ)≤g) (xu : g≤(u:ℝ))
      (yl : (a:ℝ)≤t) (yu : t≤(b:ℝ)) (ok : visit k s l u a b=true) : result:=by
    induction k generalizing s l u a b with
    | zero=>exact leaf l u a b xl xu yl yu ok
    | succ k ih=>
      rcases Bool.or_eq_true_iff.mp ok with valid|halves
      · exact leaf l u a b xl xu yl yu valid
      cases s
      · simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true] at halves
        rcases le_total t (mid a b:ℝ) with h|h
        · exact ih true _ _ _ _ xl xu yl h halves.1
        · exact ih true _ _ _ _ xl xu h yu halves.2
      · simp only [ite_true,Bool.and_eq_true] at halves
        rcases le_total g (mid l u:ℝ) with h|h
        · exact ih false _ _ _ _ xl h yl yu halves.1
        · exact ih false _ _ _ _ h xu yl yu halves.2
  exact all 26 true 0 0.5654 0 3.1416 (by simpa using g0) (by exact_mod_cast g1)
    (by simpa using t0) (by norm_num; linarith only [t1,Real.pi_lt_d6]) checked

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)

theorem original {i : Fin D.B} {f : Subscribers D} (ear : Ear D f.val i) {s : Fin D.m}
    (sf : s∈f.val.val) (sQ : s∈Q D) :
    let g:=edgeTurn D i+edgeTurn D (N D i)
    7.59*g-2.63≤Ears.NinePath.Retained.wedge D i (N D (N D i))-
      (area f.val upperRadius+angleAt s f.val/2) := by
  let j:=N D (N D i)
  let g:=edgeTurn D i+edgeTurn D (N D i)
  let t:=angleAt s f.val
  have E:=Ears.NinePath.Ring.cut_edge D (D.rho_lt.trans radius_lt_upperRadius) ear
  obtain ⟨S,X,Y,R,law⟩:=E.located
  obtain ⟨α,β,hα,hβ,span⟩:=E.footprint
  have sub (k : Fin D.B) : s≠O D k:=fun same=>out D k (same ▸ sQ)
  obtain ⟨r,r0,r1,wire,charge⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice.physical_face f.val sf ear.endpoints.1 ear.endpoints.2
    (sub i) (sub j) ear.distinct
  have half : S.rod^2=4*r^2*Real.sin t^2:=by
    dsimp [Ears.NinePath.Ring.square] at R
    linarith only [R,wire]
  have unit:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 r1 2) (sq_nonneg (Real.sin t))
  have len : S.x*S.y*Real.sin (g/2)^2≤Real.sin t^2:=by
    rw [←X,←Y] at law
    dsimp only [g]
    nlinarith only [unit,half,law,sq_nonneg (S.x-S.y)]
  have td:=angle_domain sf
  have bound:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 r1 2)
    (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi td.1 td.2) (by linarith only [Real.neg_one_le_cos t] : 0≤1+Real.cos t))
  have paid : area f.val upperRadius≤Real.sin t*(1+Real.cos t):=by nlinarith only [charge,bound]
  apply scalar S.tx.le S.tu td.1 td.2 S.measured _ len paid
  intro l low
  rw [X,Y]
  exact product_floor hα hβ E.xrange.1 E.yrange.1 (by simpa using span) l low

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCutPrice
