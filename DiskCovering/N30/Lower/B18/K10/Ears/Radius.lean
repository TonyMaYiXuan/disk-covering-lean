module

public import DiskCovering.N30.Lower.B18.Fans.Three.Bounds
public import DiskCovering.N30.Lower.B18.K10.Ears.Potentials

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius
open Root (upperRadiusQ)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPotentials

def improve (l h s : ℚ) := min s (Fans.Three.B18Actual.ThreeFanBounds.root ((1-(Classification.B17Profile.Switch.SeventeenProfile.q-h)^2)/(Classification.B17Profile.Switch.SeventeenProfile.q*l*(1-s^2/12))))
def span (l h : ℚ) : Nat→ℚ
  | 0=>0.22
  | k+1=> improve l h (span l h k)
def index (i : Nat) : Fin DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPotentials.length:=⟨min i 68,by change min i 68<69;omega⟩
def blend (j : Fin 4) (i : Nat) (z : ℚ) : ℚ :=
  mix (50*z-i) (rate j (index i)) (rate j (index (i+1)))

noncomputable section

/-- The auxiliary coordinate is a function of the physical radius alone. Both
neighbours of one original owner therefore evaluate exactly the same price. -/
def coordinate (x : ℝ) := Real.arccos (((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2+1-x^2)/(2*Classification.B17Profile.Switch.SeventeenProfile.q))
theorem original {x : ℝ} (lo : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤x) (hi : x≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) :
    0≤coordinate x ∧ coordinate x≤Real.pi/2 ∧
      x^2=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2+1-2*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*Real.cos (coordinate x):=by
  have q1 : 1≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have q0 : 0<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by linarith only [q1]
  have x0 : 0≤x:=by linarith only [lo,q1]
  have low:=pow_le_pow_left₀ (by linarith only [q1] : 0≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1) lo 2
  have high:=pow_le_pow_left₀ x0 hi 2
  let v:=((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2+1-x^2)/(2*Classification.B17Profile.Switch.SeventeenProfile.q)
  have nz:0≤v:=div_nonneg (by linarith only [high]) (by positivity)
  have lim:v≤1:=by
    apply (div_le_one (by positivity : 0<2*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ))).mpr
    nlinarith only [low]
  refine ⟨Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr nz,?_⟩
  rw [coordinate,Real.cos_arccos (by linarith only [nz] : -1≤v) lim]
  dsimp only [v]
  field_simp [q0.ne']; ring

def potential (j : Fin 4) (x : ℝ) :=
  let k:=⌊50*coordinate x⌋₊
  value j (index k) (index (k+1)) (50*coordinate x-k)

theorem base (x : ℝ) : potential 0 x=0:=zero _ _ _

theorem spill (j : Fin 4) (x : ℝ) : potential 3 x-potential j x≤(loss j:ℝ):=by
  have n:0≤50*coordinate x:=mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  have L:=Nat.floor_le n
  have H:=Nat.lt_floor_add_one (50*coordinate x)
  exact bound j _ _ (sub_nonneg.mpr L) (by linarith only [H])

theorem blade {j : Fin 4} {i : Nat} {l h : ℚ} {u : ℝ}
    (lo : (l:ℝ)≤u) (hi : u≤(h:ℝ)) :
    (min (blend j i l) (blend j i h):ℝ)≤value j (index i) (index (i+1)) (50*u-i) ∧
      value j (index i) (index (i+1)) (50*u-i)≤(max (blend j i l) (blend j i h):ℝ):=by
  let a:=(rate j (index i):ℝ)
  let b:=(rate j (index (i+1)):ℝ)
  let f:ℝ→ℝ:=fun t=>a+(50*t-i)*(b-a)
  have sam (z:ℚ) : (blend j i z:ℝ)=f z:=by dsimp only [blend,mix,f,a,b];push_cast;ring
  have val : value j (index i) (index (i+1)) (50*u-i)=f u:=by dsimp only [value,mix,f,a,b];ring
  rw [sam,sam,val]
  rcases le_total a b with sign|sign
  · have inc : Monotone f:=fun x y xy=>by dsimp only [f]; nlinarith only [xy,sign]
    exact ⟨(min_le_left _ _).trans (inc lo),(inc hi).trans (le_max_right _ _)⟩
  · have dec : Antitone f:=fun x y xy=>by dsimp only [f]; nlinarith only [xy,sign]
    exact ⟨(min_le_right _ _).trans (dec hi),(dec lo).trans (le_max_left _ _)⟩

theorem step {x t : ℝ} (P : Foot x t) {l h s : ℚ} (lp : 0<l)
    (lo : (l:ℝ)≤x) (hi : x≤(h:ℝ)) (hq : h≤Classification.B17Profile.Switch.SeventeenProfile.q)
    (hit : t≤(s:ℝ)) (cap : s≤0.22) :
    t≤(improve l h s:ℝ):=by
  have q0 : 0<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have l0 : (0:ℝ)<(l:ℝ):=Rat.cast_pos.mpr lp
  have x0 : 0≤x:=l0.le.trans lo
  have s0:=P.nonneg.trans hit
  have S:(s:ℝ)≤0.22:=by
    have h : (s:ℝ)≤((0.22:ℚ):ℝ):=Rat.cast_le.mpr cap
    norm_num at h ⊢; linarith only [h]
  have s2:=pow_le_pow_left₀ P.nonneg hit 2
  have slim:=pow_le_pow_left₀ s0 S 2
  have a0 : 0<1-(s:ℝ)^2/12:=by linarith only [slim]
  have t2:=sq_nonneg t
  have rest:=pow_le_pow_left₀ (sub_nonneg.mpr (Rat.cast_le.mpr hq))
    (sub_le_sub_left hi (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) 2
  have coef:(l:ℝ)*(1-(s:ℝ)^2/12)≤x*(1-t^2/12):=
    mul_le_mul lo (by linarith only [s2]) a0.le x0
  have mul:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right coef t2) q0.le
  have kw:=P.quartic x0
  have need : t^2≤(1-((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-h)^2)/((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*l*(1-(s:ℝ)^2/12)):=by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul,rest,kw]
  let B:=((1-(Classification.B17Profile.Switch.SeventeenProfile.q-h)^2)/(Classification.B17Profile.Switch.SeventeenProfile.q*l*(1-s^2/12)))
  have br:=(Fans.Three.B18Actual.ThreeFanBounds.root_ok B)
  have sqbound:t^2≤(B:ℝ):=by dsimp only [B];push_cast;exact need
  have priced : t≤(Fans.Three.B18Actual.ThreeFanBounds.root B:ℝ):=(sq_le_sq₀ P.nonneg (Rat.cast_nonneg.mpr br.1)).mp
    (sqbound.trans (by exact_mod_cast br.2))
  simpa only [improve,Rat.cast_min] using (show t≤min (s:ℝ) (Fans.Three.B18Actual.ThreeFanBounds.root B:ℝ) from le_min hit priced)

theorem span_le (l h : ℚ) (k : Nat) : span l h k≤0.22:=by
  induction k with
  | zero=>exact le_rfl
  | succ k ih=>exact (min_le_left _ _).trans ih

theorem physical_span {x t : ℝ} (P : Foot x t) {l h : ℚ} (lp : 0<l)
    (lo : (l:ℝ)≤x) (hi : x≤(h:ℝ)) (hq : h≤Classification.B17Profile.Switch.SeventeenProfile.q) (k : Nat) : t≤(span l h k:ℝ):=by
  induction k with
  | zero=>exact P.upper
  | succ k ih=>exact step P lp lo hi hq ih (span_le l h k)

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius
