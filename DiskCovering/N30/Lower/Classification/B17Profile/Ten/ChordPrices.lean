module

public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Price
public import DiskCovering.N30.Lower.Classification.B17Profile.TipPrice
meta import DiskCovering.N30.Lower.Classification.B17Profile.Path.Price
meta import DiskCovering.N30.Lower.Classification.B17Profile.TipPrice

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.ChordPrices
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity)

open DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators
noncomputable section

theorem scalar {s cap x : ℝ} {q C : ℚ} (eq : (q:ℝ)=s) (limit : (C:ℝ)=cap)
    (yes : check q C 18 0 3.142=true) (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x+s*x≤cap := by
  rw [←eq,←limit]
  exact check_sound 18 yes (by norm_num; exact ⟨hx.1,by linarith only [hx.2,Real.pi_lt_d6]⟩)

theorem single_owner {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) : faceSupport x-0.55*x≤0.780 := by
  linarith only [scalar (q:=-0.55) (C:=0.780) (s:=-0.55) (cap:=0.780)
    (by norm_num) (by norm_num) (by native_decide) hx]

theorem single_deep {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) : faceSupport x+0.234*x≤1.5555 :=
  scalar (q:=0.234) (C:=1.5555) (by norm_num) (by norm_num) (by native_decide) hx

theorem opposite_shell {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) : faceSupport x-0.234*x≤1.065 := by
  linarith only [scalar (q:=-0.234) (C:=1.065) (s:=-0.234) (cap:=1.065)
    (by norm_num) (by norm_num) (by native_decide) hx]

private theorem pair {d v B : ℝ} (d0 : 0≤d) (d1 : d≤1)
    (support : ∀ x∈Set.Icc 0 Real.pi,faceSupport x+((v-0.55)/2)*x≤B/2)
    (_vpos : 0≤v) (vm : v≤0.234) (Bm : 2.05≤B) :
    chordCapacity v d+chordCapacity (-0.55) d≤B := by
  let a:=Real.arcsin d
  let t:=Real.sqrt (1-d^2)
  have low : 0≤a:=Real.arcsin_nonneg.mpr d0
  have hi : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sine : Real.sin a=d:=Real.sin_arcsin (by linarith only [d0]) d1
  have cosine : Real.cos a=t:=Real.cos_arcsin _
  have pay:=support a ⟨low,by linarith only [hi,Real.pi_pos]⟩
  simp only [faceSupport,sine,cosine] at pay
  have dt:=mul_nonneg d0 (Real.sqrt_nonneg (1-d^2))
  change max (d*(1+t)+v*a) (d*(1-t)+v*(Real.pi-a))+
    max (d*(1+t)+(-0.55)*a) (d*(1-t)+(-0.55)*(Real.pi-a))≤B
  rw [max_eq_left (by linarith only [dt,hi] :
    d*(1-t)+(-0.55)*(Real.pi-a)≤d*(1+t)+(-0.55)*a),←max_add_add_right]
  apply max_le
  · linarith only [pay]
  · have vpi:=mul_le_mul vm (show Real.pi-a≤3.141593-a by linarith only [Real.pi_lt_d6])
        (show 0≤Real.pi-a by linarith only [hi,Real.pi_pos]) (by norm_num : (0:ℝ)≤0.234)
    have da := Real.sin_le low
    rw [sine] at da
    by_cases h : a≤1
    · linarith only [da,vpi,h,Bm]
    · linarith only [d1,vpi,le_of_not_ge h,Bm]

theorem dss_pair {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0.234 d+chordCapacity (-0.55) d≤2.278 := by
  apply pair d0 d1 _ (by norm_num) (by norm_num) (by norm_num)
  intro x hx
  exact scalar (q:=-0.158) (C:=1.139) (by norm_num) (by norm_num) (by native_decide) hx

theorem ear_pair {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0 d+chordCapacity (-0.55) d≤2.052 := by
  apply pair d0 d1 _ (by norm_num) (by norm_num) (by norm_num)
  intro x hx
  exact scalar (q:=-0.275) (C:=1.026) (by norm_num) (by norm_num) (by native_decide) hx

def tariff : Switch.SeventeenProfile.Tariff := ⟨8.1,1.833,0.55⟩

theorem accepted : Switch.SeventeenProfile.check (t:=tariff) 22 true ⟨0,2048,0,2048⟩=true := by native_decide

theorem strict :
    17*(1.833:ℝ)+6*2.278+2*2.052+2*0.780+2*1.5555+2*(0.234*Real.pi+1.065) <
      2*Real.pi*(8.1+0.55+2*0.234) := by linarith only [Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.ChordPrices
