module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames
public import DiskCovering.N30.Lower.Classification.B16Profile.LabelDispatch

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarAngleSupport B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open scoped Classical
noncomputable section

/-- The upper endpoint of w*pi depends on the sign of the deep angle price. -/
def piBill (w : ℚ) := if 0≤w then w*3.141593 else w*3.141592

theorem pi_bound (w : ℚ) : (w:ℝ)*Real.pi≤(piBill w:ℝ) := by
  by_cases h : 0≤w
  · rw [piBill,ite_eq_left h]; push_cast
    exact mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by exact_mod_cast h)
  · rw [piBill,ite_eq_right h]; push_cast
    exact mul_le_mul_of_nonpos_left Real.pi_gt_d6.le (by exact_mod_cast (le_of_not_ge h))

def obtuseLeaf (w c l r : ℚ) : Bool :=
  let m:=(l+r)/2
  decide (|m|≤7 ∧ 2*(Exact.Interval.RationalTrig.sinRadianBounds m).2+piBill w-(w+0.5)*m+
    (2+|w+0.5|)*((r-l)/2)≤c)

def obtuseCheck (w c : ℚ) : ℕ→ℚ→ℚ→Bool
  | 0,l,r=>obtuseLeaf w c l r
  | n+1,l,r=>obtuseLeaf w c l r || (obtuseCheck w c n l ((l+r)/2) && obtuseCheck w c n ((l+r)/2) r)

private theorem leaf {w c l r : ℚ} {a : ℝ} (yes : obtuseLeaf w c l r=true) (ha : (l:ℝ)≤a ∧ a≤(r:ℝ)) :
    2*Real.sin a+(w:ℝ)*Real.pi-((w:ℝ)+0.5)*a≤c := by
  let m:=(l+r)/2
  let e:=(r-l)/2
  change decide (|m|≤7 ∧ 2*(Exact.Interval.RationalTrig.sinRadianBounds m).2+piBill w-(w+0.5)*m+
    (2+|w+0.5|)*e≤c)=true at yes
  obtain ⟨dom,cost⟩:=of_decide_eq_true yes
  have sub : |a-(m:ℝ)|≤(e:ℝ):=by dsimp [m,e]; push_cast; rw [abs_le]; constructor <;> linarith only [ha.1,ha.2]
  have sinDiff:=(abs_le.mp ((Real.abs_sin_sub_sin_le a (m:ℝ)).trans sub)).2
  have cap:=(Exact.Interval.RationalTrig.sinRadian_enclosed m dom).2
  have shift : -((w:ℝ)+0.5)*(a-(m:ℝ))≤|(w:ℝ)+0.5| * (e:ℝ):=by
    calc
      _ ≤ |-((w:ℝ)+0.5)*(a-(m:ℝ))|:=le_abs_self _
      _ = |(w:ℝ)+0.5| * |a-(m:ℝ)|:=by rw [abs_mul,abs_neg]
      _ ≤ _:=mul_le_mul_of_nonneg_left sub (abs_nonneg _)
  have bound : 2*((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+(piBill w:ℝ)-((w:ℝ)+0.5)*(m:ℝ)+
      (2+|(w:ℝ)+0.5|)*(e:ℝ)≤(c:ℝ):=by
    have h':=(Rat.cast_le (K:=ℝ)).mpr cost
    push_cast at h'
    exact h'
  linarith only [bound,sinDiff,cap,shift,pi_bound w]

private theorem recurse (w c : ℚ) (n : ℕ) {l r : ℚ} {a : ℝ} (yes : obtuseCheck w c n l r=true)
    (ha : (l:ℝ)≤a ∧ a≤(r:ℝ)) : 2*Real.sin a+(w:ℝ)*Real.pi-((w:ℝ)+0.5)*a≤c := by
  induction n generalizing l r with
  | zero=>exact leaf yes ha
  | succ n ih=>
    simp only [obtuseCheck,Bool.or_eq_true,Bool.and_eq_true] at yes
    rcases yes with yes|⟨left,right⟩
    · exact leaf yes ha
    · by_cases h : a≤(((l+r)/2:ℚ):ℝ)
      · exact ih left ⟨ha.1,h⟩
      · exact ih right ⟨le_of_not_ge h,ha.2⟩

def PairPaid (w c : ℝ) := ∀ d : ℝ,0≤d → d≤1 → chordCapacity w d+chordCapacity (-0.5) d≤c

theorem paid (w c : ℚ) (acute : check ((w-0.5)/2) (c/2) 18 0 3.142=true)
    (obtuse : obtuseCheck w c 18 0 1.571=true) : PairPaid w c := by
  intro d low high
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=0.5) (by norm_num) low high
  · intro x hx
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=(w-0.5)/2) (C:=c/2) (by push_cast; ring) (by push_cast; ring) acute hx
  · intro x hx hi
    exact recurse w c 18 obtuse (by norm_num;exact ⟨hx,by linarith only [hi,Real.pi_lt_d6]⟩)

/-- The two prices are evaluated at the two indicated labels in one
original triangle with a single physical circumradius. -/
theorem face (p w cap : ℚ) (p0 : 0≤p)
    (accepted : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree p w 0 0 cap 36 true 0 3.1416 0 3.1416=true)
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    {x y : Fin D.m} (xy : x≠y) (f : D.Face) (xf : x∈f.val) (yf : y∈f.val) :
    area f upperRadius+(p:ℝ)*angleAt x f+(w:ℝ)*angleAt y f≤cap:=by
  obtain ⟨z,zf,zx,zy⟩:=face_exists_third_label f x y
  obtain ⟨r,r0,r1,total,ar,_,_,_⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f xf yf zf xy zx.symm zy.symm
  let a:=angleAt x f;let b:=angleAt y f;let c:=angleAt z f
  have A:=angle_domain xf;have B:=angle_domain yf;have C:=angle_domain zf
  have t:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.supported p w 0 0 cap p0 le_rfl le_rfl accepted A.1 B.1 (by linarith only [total,C.1])
  have sum : Real.sin (a+b)=Real.sin c:=by rw [show a+b=Real.pi-c by linarith only [total],Real.sin_pi_sub]
  change 2*Real.sin a*Real.sin b*Real.sin (a+b)+_+_+_+_≤_ at t
  rw [sum] at t
  have r2 : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have h:=mul_le_mul_of_nonneg_right r2 (mul_nonneg (mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi A.1 A.2) (Real.sin_nonneg_of_nonneg_of_le_pi B.1 B.2))
    (Real.sin_nonneg_of_nonneg_of_le_pi C.1 C.2))
  rw [ar]
  norm_num only [Rat.cast_zero,zero_mul,mul_zero,add_zero] at t
  linarith only [t,h]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
