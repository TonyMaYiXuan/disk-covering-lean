module

public import DiskCovering.N26.Root.DerivativeRows
public import DiskCovering.N26.Root.CenterRows

@[expose] public section

namespace DiskCovering.N26.Root.Tape
open _root_.DiskCovering.Interval
noncomputable section

set_option maxRecDepth 8192

/-- The original operations of the circumradius schedule: no algebraic
simplification is applied before the residual output wire. -/
theorem value_eq (z : Variables) : w122 z = residual z := rfl

def model (z : Variables) : Variables := ![w122 z,w297 z,w417 z]

theorem model_eq_system (z : Variables) (hz : z ∈ box) : model z = system z := by
  have hfun (i : Fin 3) : (fun s => w122 (Function.update z i s)) =
      (fun s => residual (Function.update z i s)) := funext (fun s => value_eq _)
  have hd : HasDerivAt (fun s => residual (Function.update z 0 s)) (w297 z) (z 0) := by
    rw [← hfun 0]
    exact d122_0 z hz
  have hg : HasDerivAt (fun s => residual (Function.update z 1 s)) (w417 z) (z 1) := by
    rw [← hfun 1]
    exact d122_1 z hz
  funext i
  fin_cases i
  · exact value_eq z
  · exact hd.deriv.symm
  · exact hg.deriv.symm

theorem preconditioned_model (z : Variables) :
    preconditioner.mulVec (model z) = ![w425 z,w433 z,w435 z] := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,model,preconditioner,w418,w419,w420,w421,w422,w423,w424,w425,w426,w427,w428,w429,w430,w431,w432,w433,w434,w435] <;> ring

theorem update_model (z : Variables) :
    updateWith model z = ![w436 z,w437 z,w438 z] := by
  rw [updateWith,preconditioned_model]
  funext i
  fin_cases i <;> rfl

theorem root_unique : ∃! x, IsRoot x := by
  apply isolated_model model model_eq_system
  · intro i
    rw [preconditioned_model]
    fin_cases i
    · have cap := (bounded_abs (m := 1/10^31) me425 (by decide +kernel) (by decide +kernel))
      norm_num [halfWidth] at cap ⊢
      exact cap
    · have cap := (bounded_abs (m := 1/10^31) me433 (by decide +kernel) (by decide +kernel))
      norm_num [halfWidth] at cap ⊢
      exact cap
    · have cap := (bounded_abs (m := 1/10^31) me435 (by decide +kernel) (by decide +kernel))
      norm_num [halfWidth] at cap ⊢
      exact cap
  · intro i j z hz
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

end
end DiskCovering.N26.Root.Tape
