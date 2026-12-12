module

public import DiskCovering.N29.Lower.Classification.AnnularApexEndpoints
public import DiskCovering.N29.Lower.Classification.TenInnerReplay
public import DiskCovering.Exact.Interval.ScalarTrigInterval

public import DiskCovering.N29.Lower.Classification.IntegerRadianBounds

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.Classification.TenInnerRadial

/-- Outward rational enclosure for an arbitrary interval of squared chords.
The apex price is an argument so several branches can share it. -/
structure Band where
  loSq : ℚ
  hiSq : ℚ
  cu : ℚ
  Cℓ : ℚ
  Cᵤ : ℚ
  Aℓ : ℚ
  Aᵤ : ℚ
open DiskCovering.N29.Lower.Classification.AnnularPrice.Band

def cost (rate : ℚ) (v : Band) := max (cu v*(1+Cᵤ v)/2+rate*Aᵤ v)
    (cu v*(1-Cℓ v)/2+rate*(piBounds.hi-Aℓ v))

def valid (v : Band) := decide (
    0≤cu v ∧ hiSq v≤(cu v)^2 ∧ 0≤Cℓ v ∧ Cℓ v≤1 ∧ 0≤Cᵤ v ∧
    (Cℓ v)^2≤1-hiSq v/4 ∧ 1-loSq v/4≤(Cᵤ v)^2 ∧
    0≤Aℓ v ∧ Aℓ v≤3 ∧ 0≤Aᵤ v ∧ Aᵤ v≤3 ∧
    (Aℓ v=0 ∨ Cᵤ v≤(Exact.Interval.RationalTrig.cosRadianBounds (Aℓ v)).1) ∧
    (Exact.Interval.RationalTrig.cosRadianBounds (Aᵤ v)).2≤Cℓ v)

def approx (c : ℚ) : ℚ := if 1≤c then 0 else
  ((bisectAngle c 0 (2*angleScale) 42:Nat):ℚ)/angleScale

def propose (L H : ℚ) : Band := Id.run do
  let l := max 0 L
  let h := min 4 H
  let lo := lowerRoot (1-h/4)
  let hi := lowerRoot (1-l/4)+1/(rootScale:ℚ)
  return ⟨l,h,lowerRoot h+1/(rootScale:ℚ),lo,hi,max 0 (approx hi-1/100000),
    approx lo+1/100000⟩

theorem band_enclosure {v : Band} (ok : valid v=true) {d : ℝ} (dp : 0≤d) (half : d/2≤1)
    (bin : (loSq v:ℝ)≤d^2 ∧ d^2≤(hiSq v:ℝ)) :
    let φ := Real.arcsin (d/2)
    d≤(cu v:ℝ) ∧ (Cℓ v:ℝ)≤Real.cos φ ∧ Real.cos φ≤(Cᵤ v:ℝ) ∧
      (Aℓ v:ℝ)≤φ ∧ φ≤(Aᵤ v:ℝ) := by
  obtain ⟨dc,du,lc,one,uc,l2,u2,al0,al3,au0,au3,al,au⟩ := of_decide_eq_true ok
  let φ := Real.arcsin (d/2)
  have sinφ : Real.sin φ=d/2 := Real.sin_arcsin (by linarith only [dp]) half
  have φ0 : 0≤φ := by dsimp [φ];simpa using (Real.arcsin_le_arcsin (show 0≤d/2 by linarith))
  have φ2 : φ≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have cp := Real.cos_nonneg_of_mem_Icc (show φ∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [φ0,Real.pi_pos],φ2⟩)
  have eq : (Real.cos φ)^2=1-d^2/4 := by have h := Real.sin_sq_add_cos_sq φ;rw [sinφ] at h;nlinarith only [h]
  have ub : d≤(cu v:ℝ) := (sq_le_sq₀ dp (by exact_mod_cast dc)).mp (bin.2.trans (by exact_mod_cast du))
  have cl : (Cℓ v:ℝ)≤Real.cos φ := by
    apply (sq_le_sq₀ (by exact_mod_cast lc) cp).mp
    rw [eq]
    have h : (Cℓ v:ℝ)^2≤1-(hiSq v:ℝ)/4 := by exact_mod_cast l2
    linarith only [h,bin.2]
  have ch : Real.cos φ≤(Cᵤ v:ℝ) := by
    apply (sq_le_sq₀ cp (by exact_mod_cast uc)).mp
    rw [eq]
    have h : 1-(loSq v:ℝ)/4≤(Cᵤ v:ℝ)^2 := by exact_mod_cast u2
    linarith only [h,bin.1]
  have hav (x y : ℝ) (x0 : 0≤x) (xπ : x≤Real.pi) (y0 : 0≤y) (yπ : y≤Real.pi)
      (cc : Real.cos y≤Real.cos x) : x≤y := by
    have c := Real.arccos_le_arccos cc
    rwa [Real.arccos_cos x0 xπ,Real.arccos_cos y0 yπ] at c
  have φπ : φ≤Real.pi := by linarith only [φ2,Real.pi_pos]
  have x0 : (0:ℝ)≤Aℓ v := by exact_mod_cast al0
  have y0 : (0:ℝ)≤Aᵤ v := by exact_mod_cast au0
  have x3 : (Aℓ v:ℝ)≤3 := by exact_mod_cast al3
  have y3 : (Aᵤ v:ℝ)≤3 := by exact_mod_cast au3
  have below : (Aℓ v:ℝ)≤φ := by
    rcases al with zero | guard
    · rw [zero];simpa using φ0
    · have s := (Exact.Interval.RationalTrig.cosRadian_enclosed (Aℓ v) (by rw [abs_of_nonneg al0];linarith only [al3])).1
      exact hav _ _ x0 (x3.trans Real.pi_gt_three.le) φ0 φπ (ch.trans ((show (Cᵤ v:ℝ)≤((Exact.Interval.RationalTrig.cosRadianBounds (Aℓ v)).1:ℝ) by exact_mod_cast guard).trans s))
  have above : φ≤(Aᵤ v:ℝ) := by
    have s := (Exact.Interval.RationalTrig.cosRadian_enclosed (Aᵤ v) (by rw [abs_of_nonneg au0];linarith only [au3])).2
    have guard : ((Exact.Interval.RationalTrig.cosRadianBounds (Aᵤ v)).2:ℝ)≤(Cℓ v:ℝ) := by exact_mod_cast au
    exact hav _ _ φ0 φπ y0 (y3.trans Real.pi_gt_three.le) (s.trans (guard.trans cl))
  exact ⟨ub,cl,ch,below,above⟩

theorem band_sound {rate : ℚ} (rpos : 0≤rate) {v : Band} (ok : valid v=true)
    {d R β : ℝ} (dp : 0<d) (r0 : 0≤R) (r1 : R≤1) (br : β∈Set.Ioo (0:ℝ) Real.pi)
    (side : d=2*R*Real.sin β) (bin : (loSq v:ℝ)≤d^2 ∧ d^2≤(hiSq v:ℝ)) :
    R^2*(Real.sin (2*β)/2+Real.sin β)+(rate:ℝ)*β≤(cost rate v:ℝ) := by
  let φ := Real.arcsin (d/2)
  have half : d/2≤1 := by nlinarith only [side,mul_le_mul_of_nonneg_left (Real.sin_le_one β) r0,r1]
  obtain ⟨ub,cl,ch,below,above⟩ := band_enclosure ok dp.le half bin
  have cp : 0≤Real.cos φ := Real.cos_arcsin_nonneg _
  have dc := (of_decide_eq_true ok).1
  have rp : 0≤(rate:ℝ) := by exact_mod_cast rpos
  have acute : (cu v:ℝ)*(1+(Cᵤ v:ℝ))/2+(rate:ℝ)*(Aᵤ v:ℝ)≤(cost rate v:ℝ) := by exact_mod_cast (le_max_left _ _ : _≤cost rate v)
  have obtuse : (cu v:ℝ)*(1-(Cℓ v:ℝ))/2+(rate:ℝ)*(piBounds.hi-(Aℓ v:ℝ))≤(cost rate v:ℝ) := by exact_mod_cast (le_max_right _ _ : _≤cost rate v)
  have A := mul_le_mul ub (add_le_add_left ch 1) (by linarith only [cp]) (by exact_mod_cast dc)
  have B := mul_le_mul ub (sub_le_sub_left cl 1) (by linarith only [Real.cos_le_one φ]) (by exact_mod_cast dc)
  apply (B17Unit22.FanOuter.endpoint_cap (k:=(rate:ℝ)) dp r0 r1 br side).trans
  apply max_le
  · linarith only [A,acute,mul_le_mul_of_nonneg_left above rp]
  · linarith only [B,obtuse,mul_le_mul_of_nonneg_left (sub_le_sub pi_contains.2 below) rp]

end DiskCovering.N29.Lower.Classification.AnnularPrice
