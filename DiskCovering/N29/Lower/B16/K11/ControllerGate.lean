module

public import DiskCovering.N29.Lower.B16.K11.ControllerBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.ControllerBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller

def item (j : Fin 221) : Receipt :=
  if j.val < 40 then ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block000.item (j.val-0) else
  if j.val < 80 then ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block001.item (j.val-40) else
  if j.val < 120 then ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block002.item (j.val-80) else
  if j.val < 160 then ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block003.item (j.val-120) else
  if j.val < 200 then ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block004.item (j.val-160) else
  ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block005.item (j.val-200)

theorem paid (j : Fin 221) : check (item j) = true := by
  have bound : j.val < 221 := j.isLt
  unfold item
  by_cases h0 : j.val < 40
  · rw [ite_eq_left h0]
    exact ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block000.checked ⟨j.val-0,by omega⟩
  rw [ite_eq_right h0]
  by_cases h1 : j.val < 80
  · rw [ite_eq_left h1]
    exact ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block001.checked ⟨j.val-40,by omega⟩
  rw [ite_eq_right h1]
  by_cases h2 : j.val < 120
  · rw [ite_eq_left h2]
    exact ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block002.checked ⟨j.val-80,by omega⟩
  rw [ite_eq_right h2]
  by_cases h3 : j.val < 160
  · rw [ite_eq_left h3]
    exact ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block003.checked ⟨j.val-120,by omega⟩
  rw [ite_eq_right h3]
  by_cases h4 : j.val < 200
  · rw [ite_eq_left h4]
    exact ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block004.checked ⟨j.val-160,by omega⟩
  rw [ite_eq_right h4]
  exact ControllerBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller.Block005.checked ⟨j.val-200,by omega⟩

def High (i : Id) (z : Node → Point) : Prop := ∀ j : Fin 221,(item j).entry.word = i →
  (floor (item j) : ℝ) < shellArea z

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller
