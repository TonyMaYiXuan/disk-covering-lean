module

public import DiskCovering.N22.Lower.Residual.InnerEarGates.Tail

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.InnerEarGates.Tail

open Compact.RectanglePrimitives Compact.RectangleGate DiskCovering.N22.Lower.Residual.MarkedCalculus

theorem free_bound {a d : ℝ} (ha : a∈physical U) (g : Geometry .ordinary a d) :
    g.angle+(7/10 : ℝ)*a≤(intercept : ℝ) := by
  let c := Compact.InnerEarGates.Band0.certificate
  have hc : Compact.InnerEarGate.check c=true := Compact.InnerEarGates.Band0.checked
  obtain ⟨i,hilo,hihi⟩ := Compact.InnerEarGate.arc_cell c hc ha
  have hT := Compact.InnerEarGate.row_radius c hc ha i hilo
  have hr := Compact.InnerEarGate.row_of_check c hc i
  simp only [Compact.InnerEarGate.rowCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
  have he := Compact.InnerEarGate.ball_bound g _ _ _ hr.1.1.2 hT (fun hm => by
    have hf := hr.1.2.1
    simp [hm] at hf)
  have h := checked
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hbudget : ((c.free i).upper : ℝ)+(7/10 : ℝ)*(c.arcCut i.succ : ℝ)≤
      (intercept : ℝ) := by
    have hh := Rat.cast_le (K := ℝ).mpr (h.2 i)
    push_cast at hh
    norm_num at hh
    exact hh
  have hp := mul_le_mul_of_nonneg_left hihi (by norm_num : (0 : ℝ)≤7/10)
  linarith

theorem cap_checked : ballCheck (8/5) 1 0 cap=true :=
  (Bool.and_eq_true_iff.mp checked).1

end DiskCovering.N22.Lower.Residual.InnerEarGates.Tail
