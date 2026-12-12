module

public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Turns
meta import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Turns

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile K9.Shell.Ears.TwoEars.Fan TwoEars.Fan

def cosFloor (a b : ℚ):=max (-1) ((Exact.Interval.RationalTrig.cosRadianBounds (mid a b)).1-half a b)
def curve {α : Type} [Field α] (c z : α) := 4+z^2/4-2*z*c
def basic : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨7.59,5.141,1/2⟩
def raised : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨8.1,5.832,0.55⟩
def marked : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨8.1,4.741,0.10⟩

def paid (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (l u a b : ℚ):=
  let S:=hiSin a b
  let C:=cosFloor a b
  let G:=(Classification.B17Profile.Switch.SeventeenProfile.q-1)^2*loSin l u/2-t.m*u+t.b
  let Z:=4*(Classification.B17Profile.Switch.SeventeenProfile.q-1)^2*(loSin (l/2) (u/2))^2
  let L:=if 0<S then max 0 ((2*G-2*t.angle*b)/S) else 0
  let U:=if S<0 then min 4 ((2*t.angle*b-2*G)/(-S)) else 4
  decide (|mid l u|≤7 ∧ |mid a b|≤7 ∧ |mid (l/2) (u/2)|≤7 ∧
    (2*max 0 S+t.angle*b≤G ∨ U<L ∨ max (curve C L) (curve C U)<Z))
def visit (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) : Nat→Bool→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,_,l,u,a,b=>paid t l u a b
  | n+1,s,l,u,a,b=>paid t l u a b || (if s then
      visit t n false l (mid l u) a b && visit t n false (mid l u) u a b
    else visit t n true l u a (mid a b) && visit t n true l u (mid a b) b)
theorem verified : visit basic 30 true 0 1.76 0 6.2832=true:=by native_decide

theorem raised_ok : visit raised 32 true 0 1.76 0 6.2832=true:=by native_decide
theorem marked_ok : visit marked 30 true 0 1.76 0 6.2832=true:=by native_decide

noncomputable section

theorem signed_band {a b : ℚ} {θ : ℝ} (dom : |mid a b|≤7) (xl : (a:ℝ)≤θ) (xu : θ≤(b:ℝ)) :
    Real.sin θ≤(hiSin a b:ℝ) ∧ (cosFloor a b:ℝ)≤Real.cos θ:=by
  have delta : |θ-(mid a b:ℝ)|≤(half a b:ℝ):=by
    dsimp [mid,half];push_cast;rw [abs_le];constructor <;> linarith only [xl,xu]
  have s:=(abs_le.mp ((Real.abs_sin_sub_sin_le θ _).trans delta)).2
  have c:=(abs_le.mp ((Real.abs_cos_sub_cos_le θ _).trans delta)).1
  have sr:=(Exact.Interval.RationalTrig.sinRadian_enclosed _ dom).2
  have cr:=(Exact.Interval.RationalTrig.cosRadian_enclosed _ dom).1
  dsimp [hiSin,cosFloor];push_cast
  exact ⟨le_min (Real.sin_le_one _) (by linarith only [s,sr]),
    max_le (Real.neg_one_le_cos _) (by linarith only [c,cr])⟩

theorem ends {l z u c : ℝ} (lo : l≤z) (hi : z≤u) : curve c z≤max (curve c l) (curve c u):=by
  by_cases h:z≤4*c
  · have p:=mul_nonneg (sub_nonneg.mpr lo) (show 0≤8*c-l-z by linarith only [lo,h])
    exact (show curve c z≤curve c l by dsimp [curve];nlinarith only [p]).trans (le_max_left _ _)
  · have p:=mul_nonneg (sub_nonneg.mpr hi) (show 0≤u+z-8*c by linarith only [hi,le_of_not_ge h])
    exact (show curve c z≤curve c u by dsimp [curve];nlinarith only [p]).trans (le_max_right _ _)

def Valid (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) : Prop:=0≤t.m ∧ 0≤t.angle ∧ ∃k,visit t k true 0 1.76 0 6.2832=true
theorem basic_valid : Valid basic:=⟨by norm_num [basic],by norm_num [basic],30,verified⟩
theorem raised_valid : Valid raised:=⟨by norm_num [raised],by norm_num [raised],32,raised_ok⟩
theorem marked_valid : Valid marked:=⟨by norm_num [marked],by norm_num [marked],30,marked_ok⟩

theorem scalar (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (valid : Valid t) {g θ z : ℝ} (g0 : 0≤g) (g1 : g≤1.76) (θ0 : 0≤θ) (θ1 : θ≤2*Real.pi)
    (z0 : 0≤z) (z4 : z≤4)
    (rod : 4*((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)^2*(Real.sin (g/2))^2≤curve (Real.cos θ) z) :
    (t.m:ℝ)*g-t.b≤((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)^2*Real.sin g/2-(z*Real.sin θ/2+(t.angle:ℝ)*θ):=by
  let result:=(t.m:ℝ)*g-t.b≤((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)^2*Real.sin g/2-(z*Real.sin θ/2+(t.angle:ℝ)*θ)
  have sg:=Real.sin_nonneg_of_nonneg_of_le_pi g0 (by linarith only [g1,Real.pi_gt_three])
  have sh:=Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤g/2 by linarith only [g0]) (by linarith only [g1,Real.pi_gt_three])
  have leaf (l u a b : ℚ) (xl : (l:ℝ)≤g) (xu : g≤(u:ℝ)) (yl : (a:ℝ)≤θ) (yu : θ≤(b:ℝ))
      (ok : paid t l u a b=true) : result:=by
    let S:=hiSin a b
    let C:=cosFloor a b
    let G:=(Classification.B17Profile.Switch.SeventeenProfile.q-1)^2*loSin l u/2-t.m*u+t.b
    let Z:=4*(Classification.B17Profile.Switch.SeventeenProfile.q-1)^2*(loSin (l/2) (u/2))^2
    let L:=if 0<S then max 0 ((2*G-2*t.angle*b)/S) else 0
    let U:=if S<0 then min 4 ((2*t.angle*b-2*G)/(-S)) else 4
    obtain ⟨m1,m2,m3,no⟩:=of_decide_eq_true ok
    change 2*max 0 S+t.angle*b≤G ∨ U<L ∨ max (curve C L) (curve C U)<Z at no
    have sn:=(signed_band m2 yl yu).1
    have cs:=(signed_band m2 yl yu).2
    have lo:=(enclosure l u m1 xl xu sg).1
    have halfLo:=(enclosure (l/2) (u/2) m3 (by push_cast;linarith only [xl]) (by push_cast;linarith only [xu]) sh).1
    have ge : (G:ℝ)≤((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)^2*Real.sin g/2-(t.m:ℝ)*g+t.b:=by
      dsimp [G];push_cast;nlinarith only [mul_le_mul_of_nonneg_left lo (sq_nonneg ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)),mul_le_mul_of_nonneg_left xu (Rat.cast_nonneg.mpr valid.1)]
    have pos : 0≤(loSin (l/2) (u/2):ℝ):=by simp only [loSin,Rat.cast_max,Rat.cast_zero];exact le_max_left _ _
    have sc:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos halfLo 2) (sq_nonneg ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1))
    have zreq : (Z:ℝ)≤curve (C:ℝ) z:=by
      have dir:=mul_le_mul_of_nonneg_left cs z0
      dsimp [Z,curve];push_cast;dsimp only [curve] at rod
      nlinarith only [sc,rod,dir]
    by_contra notPaid
    have loss : 2*(G:ℝ)<z*(S:ℝ)+2*(t.angle:ℝ)*(b:ℝ):=by
      have p:=mul_le_mul_of_nonneg_left sn z0
      change ¬(t.m:ℝ)*g-t.b≤_ at notPaid
      linarith only [lt_of_not_ge notPaid,ge,p,mul_le_mul_of_nonneg_left yu (Rat.cast_nonneg.mpr valid.2.1)]
    rcases no with angle|empty|edge
    · have sign : (S:ℝ)≤max 0 (S:ℝ):=le_max_right _ _
      have limited:=mul_le_mul_of_nonneg_left sign z0
      have bounded:=mul_le_mul_of_nonneg_right z4 (le_max_left 0 (S:ℝ))
      have a' : 2*max 0 (S:ℝ)+(t.angle:ℝ)*(b:ℝ)≤(G:ℝ):=by exact_mod_cast angle
      linarith only [bounded,limited,loss,a']
    all_goals
      have ll : (L:ℝ)≤z:=by
        by_cases h:0<S
        · have hr : 0<(S:ℝ):=by exact_mod_cast h
          simp only [L,ite_eq_left h,Rat.cast_max,Rat.cast_zero,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
          exact max_le z0 ((div_le_iff₀ hr).mpr (by linarith only [loss]))
        · simpa [L,h] using z0
      have uu : z≤(U:ℝ):=by
        by_cases h:S<0
        · have hr : 0< -(S:ℝ):=by exact_mod_cast neg_pos.mpr h
          simp only [U,ite_eq_left h,Rat.cast_min,Rat.cast_ofNat,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_neg]
          apply le_min z4 ((le_div_iff₀ hr).mpr ?_)
          linarith only [loss]
        · simpa [U,h] using z4
    · exact (not_lt_of_ge (ll.trans uu)) (by exact_mod_cast empty)
    · have c' : max (curve (C:ℝ) (L:ℝ)) (curve (C:ℝ) (U:ℝ))<(Z:ℝ):=by dsimp [curve] at edge ⊢;exact_mod_cast edge
      exact (not_lt_of_ge (zreq.trans (ends ll uu))) c'
  have go (k : ℕ) (s : Bool) (l u a b : ℚ) (xl : (l:ℝ)≤g) (xu : g≤(u:ℝ))
      (yl : (a:ℝ)≤θ) (yu : θ≤(b:ℝ)) (ok : visit t k s l u a b=true) : result:=by
    induction k generalizing s l u a b with
    | zero=>exact leaf l u a b xl xu yl yu ok
    | succ k ih=>
      rcases Bool.or_eq_true_iff.mp ok with yes|both
      · exact leaf l u a b xl xu yl yu yes
      cases s
      · simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true] at both
        rcases le_total θ (mid a b:ℝ) with h|h
        · exact ih true _ _ _ _ xl xu yl h both.1
        · exact ih true _ _ _ _ xl xu h yu both.2
      · simp only [ite_true,Bool.and_eq_true] at both
        rcases le_total g (mid l u:ℝ) with h|h
        · exact ih false _ _ _ _ xl h yl yu both.1
        · exact ih false _ _ _ _ h xu yl yu both.2
  obtain ⟨depth,checked⟩:=valid.2.2
  exact go depth true 0 1.76 0 6.2832 (by simpa using g0) (by exact_mod_cast g1)
    (by simpa using θ0) (by norm_num; linarith only [θ1,Real.pi_lt_d6]) checked

end
end DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice
