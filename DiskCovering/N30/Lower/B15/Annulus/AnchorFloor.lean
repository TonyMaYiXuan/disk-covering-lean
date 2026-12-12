module

public import DiskCovering.N30.Lower.B15.Annulus.Rows
public import DiskCovering.Energy.Analytic.CircleAnchorArea
meta import DiskCovering.N30.Lower.B15.Annulus.Rows
meta import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Annulus
open Geometry.Basic (sqNorm)
open scoped BigOperators

theorem sine_bounds :
    Exact.Interval.RationalTrig50.checkSinPi (139932284/10^9) ⟨4255867/10^7,4255869/10^7⟩ = true ∧
    Exact.Interval.RationalTrig50.checkSinPi (40948024/10^9) ⟨1282874/10^7,1282876/10^7⟩ = true := by
  native_decide

/-- The 15 physical anchor gaps wind once and obey the same turn cap as the
original terminal-area verifier. Fourteen saturated gaps and a remainder
are the minimizing gap profile even when some of the other gaps vanish. -/
theorem sine_area_floor (g : Fin 15 → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ Real.pi * (139932284/10^9))
    (hs : ∑ i, g i = 2*Real.pi) :
    (floorArea : ℝ) ≤ (1/2) * ∑ i, Real.sin (g i) := by
  let cap : ℝ := Real.pi * (139932284/10^9)
  have hp := Real.pi_pos
  have h := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave (cap := cap) g 14
    (by dsimp [cap]; positivity) (by dsimp [cap]; linarith)
    hg hs (by norm_num [cap]; linarith) (by norm_num [cap]; linarith)
  have hc := (Exact.Interval.RationalTrig50.checkSinPi_sound sine_bounds.1).1
  have hr := (Exact.Interval.RationalTrig50.checkSinPi_sound sine_bounds.2).1
  norm_num at hc hr
  have he : 2*Real.pi - (14:ℝ)*cap = Real.pi * (40948024/10^9) := by dsimp [cap]; ring
  norm_num only [Nat.cast_ofNat] at h
  rw [he] at h
  dsimp [cap] at h
  norm_num [floorArea] at h hc hr ⊢
  linarith

def anchor (i : Fin 15) : Site := site i.val
def next (i : Fin 15) : Fin 15 := i+1

theorem anchor_edges : anchorCycle = (List.finRange 15).map fun i => (anchor i,anchor (next i)) := by
  decide +kernel

theorem area_eq (z : Site → Point) :
    area anchorCycle z = Energy.Analytic.CircleAnchorArea.area next (z ∘ anchor) := by
  rw [anchor_edges]
  simp only [area,List.map_map,Function.comp_def,Energy.Analytic.CircleAnchorArea.area,Fin.sum_univ_def]
  ring

theorem exclude_angles {r : Row} (h : Valid r) (z : Site → Point) (θ g : Fin 15 → ℝ)
    (hr : ∀ e ∈ r.rods, e.cost z≤(radiusCap : ℝ)^2)
    (hu : ∀ j ∈ r.diag.zipIdx, sqNorm (z (site j.2))=1)
    (ho : area outerCycle z ≤ (ownerCap : ℝ)*(radiusCap : ℝ)^2)
    (hc : area (cutCycle r.word) z ≤ (cutCap r.word : ℝ)*(radiusCap : ℝ)^2)
    (hq : ∀ i, z (anchor i) = (Real.cos (θ i),Real.sin (θ i)))
    (hd : ∀ i, Real.sin (θ (next i)-θ i)=Real.sin (g i))
    (hg : ∀ i, 0≤g i ∧ g i≤Real.pi*(139932284/10^9))
    (hs : ∑ i, g i=2*Real.pi) : False := by
  apply h z hr hu ho hc
  rw [area_eq,Energy.Analytic.CircleAnchorArea.area_eq_sin next θ g (z ∘ anchor) hq hd]
  exact sine_area_floor g hg hs

end DiskCovering.N30.Lower.B15.Annulus
