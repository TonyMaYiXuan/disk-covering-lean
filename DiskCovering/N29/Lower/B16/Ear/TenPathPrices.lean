module

public import DiskCovering.N29.Lower.B16.Ear.TenRowFirst
meta import DiskCovering.N29.Lower.B16.Ear.TenRowFirst

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve
open Exact.Interval Geometry.Circle.HarmonicCapTree

structure Schedule where
  rate : ℚ
  solo : ℚ
  double : ℚ
  joined : ℚ
  deriving DecidableEq

def path : Schedule:=⟨9/25,17020/10000,20776/10000,23125/10000⟩
def usual : Schedule:=⟨5/8,20342/10000,26811/10000,25825/10000⟩

def curves (p : Schedule) : Fin 4→Price:=![
  ⟨1,1/2,p.rate,p.solo⟩,⟨1,1/2,-p.rate,p.double-p.rate*piUp⟩,
  ⟨2,1,p.rate-16/25,p.joined⟩,⟨2,0,-(p.rate+16/25),p.joined-p.rate*piUp⟩]

def Valid (p : Schedule) : Prop:=0≤p.rate ∧ ∀ j : Fin 4,run (curves p j) (domain j) 24=true
theorem usual_valid : Valid usual:=by
  refine ⟨by norm_num [usual],?_⟩
  have same (j : Fin 4) : curves usual j = table j := by
    fin_cases j <;> decide +kernel
  intro j
  rw [same]
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
theorem path_valid : Valid path:=by
  refine ⟨by norm_num [path],?_⟩
  native_decide

noncomputable section
theorem supports {p : Schedule} (v : Valid p) {x : ℝ} (lo : 0≤x) (hi : x≤Real.pi) :
    Real.sin x+Real.sin (2*x)/2+(p.rate:ℝ)*x≤p.solo ∧
    Real.sin x+Real.sin (2*x)/2+(p.rate:ℝ)*(Real.pi-x)≤p.double ∧
    (x≤Real.pi/2 → 2*Real.sin x+Real.sin (2*x)+((p.rate:ℝ)-16/25)*x≤p.joined ∧
      2*Real.sin x-((p.rate:ℝ)+16/25)*x+(p.rate:ℝ)*Real.pi≤p.joined) := by
  have piR : Real.pi≤(piUp:ℝ):=by norm_num [piUp];linarith only [Real.pi_lt_d6]
  have lift:=mul_le_mul_of_nonneg_left piR (show (0:ℝ)≤p.rate by exact_mod_cast v.1)
  have pay (j : Fin 4) (top : x≤(if j.val<2 then (piUp:ℝ) else piUp/2)) : curve (curves p j) x≤(curves p j).u :=
    sound 24 (v.2 j) ⟨by simpa only [domain, Rat.cast_zero] using lo,by by_cases cut : j.val<2 <;> simpa [domain,cut] using top⟩
  have one:=pay 0 (by simpa using hi.trans piR)
  have two:=pay 1 (by simpa using hi.trans piR)
  norm_num [curve,curves] at one two
  refine ⟨by linarith only [one],by linarith only [two,lift],?_⟩
  intro half
  have bound : x≤(piUp:ℝ)/2:=by linarith only [half,piR]
  have a:=pay 2 (by simpa using bound)
  have b:=pay 3 (by simpa using bound)
  norm_num [curve,curves] at a b
  exact ⟨by linarith only [a],by linarith only [b,lift]⟩
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve
