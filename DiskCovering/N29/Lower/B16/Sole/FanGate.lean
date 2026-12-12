module

public import DiskCovering.N29.Lower.B16.Sole.FanSteps
public import DiskCovering.N29.Lower.B16.Sole.FanThree

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
theorem all : Missing := by
  have checked (g : Fin 4) (ok : familyCheck g = true) : ∀ i : Fin 650, pay g i = true := by
    unfold familyCheck at ok
    exact of_decide_eq_true ok
  apply from_slots
  intro g i
  fin_cases g
  · simp [pay]
  · exact checked 1 step_one i
  · exact checked 2 step_two i
  · exact checked 3 step_three i

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
