module

public import DiskCovering.N26.Root.Isolation
public import DiskCovering.N26.Root.Accepted
public import DiskCovering.N26.Lower.Exact.Threshold

@[expose] public section

namespace DiskCovering.N26.Root.Tape
open Exact.Interval
noncomputable section

def refinedWidth : ℝ := 1/10^50

private theorem nine_derivatives : ∀ i j (z : Variables), z ∈ box →
    ∃ d : ℝ, |d| ≤ 1/100 ∧
      HasDerivAt (fun s => updateWith model (Function.update z j s) i) d (z j) := by
  intro i j z hz
  simp only [update_model]
  fin_cases i <;> fin_cases j
  · refine ⟨w968 z,?_,d436_0 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe968 z hz) (by decide +kernel) (by decide +kernel))
  · refine ⟨w1375 z,?_,d436_1 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe1375 z hz) (by decide +kernel) (by decide +kernel))
  · refine ⟨w2093 z,?_,d436_2 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe2093 z hz) (by decide +kernel) (by decide +kernel))
  · refine ⟨w2099 z,?_,d437_0 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe2099 z hz) (by decide +kernel) (by decide +kernel))
  · refine ⟨w2105 z,?_,d437_1 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe2105 z hz) (by decide +kernel) (by decide +kernel))
  · refine ⟨w2111 z,?_,d437_2 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe2111 z hz) (by decide +kernel) (by decide +kernel))
  · refine ⟨w2113 z,?_,d438_0 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe2113 z hz) (by decide +kernel) (by decide +kernel))
  · refine ⟨w2115 z,?_,d438_1 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe2115 z hz) (by decide +kernel) (by decide +kernel))
  · refine ⟨w2117 z,?_,d438_2 z hz⟩
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (bounded_abs (m := 1/100) (xe2117 z hz) (by decide +kernel) (by decide +kernel))

private theorem refined_sub {x : Variables} (hx : x ∈ Exact.Root.BoxContraction.box midpoint refinedWidth) :
    x ∈ box := fun i => (hx i).trans (by norm_num [refinedWidth,halfWidth])

theorem coordinates_refined : coordinates ∈ Exact.Root.BoxContraction.box midpoint refinedWidth := by
  obtain ⟨x,hx,hzero,_⟩ := Exact.Root.BoxContraction.exists_zero_and_unique model preconditioner
    midpoint refinedWidth (1/(10:ℝ)^55) (3/100)
    (by norm_num [refinedWidth]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [refinedWidth]) preconditioner_injective
    (by
      intro i
      rw [preconditioned_model]
      fin_cases i
      · change |w425 midpoint| ≤ 1/(10:ℝ)^55
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using
          (bounded_abs (m := 1/(10:ℚ)^(55:ℕ)) me425 (by decide +kernel) (by decide +kernel))
      · change |w433 midpoint| ≤ 1/(10:ℝ)^55
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using
          (bounded_abs (m := 1/(10:ℚ)^(55:ℕ)) me433 (by decide +kernel) (by decide +kernel))
      · change |w435 midpoint| ≤ 1/(10:ℝ)^55
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using
          (bounded_abs (m := 1/(10:ℚ)^(55:ℕ)) me435 (by decide +kernel) (by decide +kernel)))
    (fun x hx y hy i => update_lipschitz model nine_derivatives x (refined_sub hx) y (refined_sub hy) i)
  have hroot : IsRoot x := ⟨refined_sub hx,(model_eq_system x (refined_sub hx)).symm.trans hzero⟩
  rwa [coordinates_eq_of_unique hroot (fun y hy => root_unique.unique hy hroot)]

end
end DiskCovering.N26.Root.Tape

namespace DiskCovering.N26.Root
open Lower.Exact (workingUpper workingUpper_pos)

theorem radius_lt_workingUpper : radius < workingUpper := by
  have hbox := abs_le.mp (coordinates_spec.1 (2 : Fin 3))
  obtain ⟨hlo, hhi⟩ := hbox
  norm_num [Root.midpoint, Root.halfWidth] at hlo hhi
  apply (Real.sqrt_lt' workingUpper_pos).mpr
  norm_num [workingUpper]
  linarith

theorem radius_le_workingUpper : radius ≤ workingUpper := radius_lt_workingUpper.le

end DiskCovering.N26.Root
