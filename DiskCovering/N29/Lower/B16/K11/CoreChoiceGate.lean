module

public import DiskCovering.N29.Lower.B16.K11.CoreChoiceBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.CoreChoiceBlocks.Group01
meta import DiskCovering.N29.Lower.B16.K11.CoreChoiceBlocks.Group00
meta import DiskCovering.N29.Lower.B16.K11.CoreChoiceBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices
def item (k : Fin 235) : Menu :=
  if k.val < 24 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block000.item (k.val-0) else
  if k.val < 48 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block001.item (k.val-24) else
  if k.val < 72 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block002.item (k.val-48) else
  if k.val < 96 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block003.item (k.val-72) else
  if k.val < 120 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block004.item (k.val-96) else
  if k.val < 144 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block005.item (k.val-120) else
  if k.val < 168 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block006.item (k.val-144) else
  if k.val < 192 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block007.item (k.val-168) else
  if k.val < 216 then CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block008.item (k.val-192) else
  CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block009.item (k.val-216)

theorem paid (k : Fin 235) : check (item k) = true := by
  have bound : k.val < 235 := k.isLt
  unfold item
  by_cases b0 : k.val < 24
  · rw [ite_eq_left b0]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block000.checked ⟨k.val-0,by omega⟩
  rw [ite_eq_right b0]
  by_cases b1 : k.val < 48
  · rw [ite_eq_left b1]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block001.checked ⟨k.val-24,by omega⟩
  rw [ite_eq_right b1]
  by_cases b2 : k.val < 72
  · rw [ite_eq_left b2]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block002.checked ⟨k.val-48,by omega⟩
  rw [ite_eq_right b2]
  by_cases b3 : k.val < 96
  · rw [ite_eq_left b3]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block003.checked ⟨k.val-72,by omega⟩
  rw [ite_eq_right b3]
  by_cases b4 : k.val < 120
  · rw [ite_eq_left b4]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block004.checked ⟨k.val-96,by omega⟩
  rw [ite_eq_right b4]
  by_cases b5 : k.val < 144
  · rw [ite_eq_left b5]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block005.checked ⟨k.val-120,by omega⟩
  rw [ite_eq_right b5]
  by_cases b6 : k.val < 168
  · rw [ite_eq_left b6]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block006.checked ⟨k.val-144,by omega⟩
  rw [ite_eq_right b6]
  by_cases b7 : k.val < 192
  · rw [ite_eq_left b7]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block007.checked ⟨k.val-168,by omega⟩
  rw [ite_eq_right b7]
  by_cases b8 : k.val < 216
  · rw [ite_eq_left b8]
    exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block008.checked ⟨k.val-192,by omega⟩
  rw [ite_eq_right b8]
  exact CoreChoiceBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices.Block009.checked ⟨k.val-216,by omega⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
private theorem align : ∀ j : Fin 221, ∃ k : Fin 235,
    (item k).word=(Shifted.Controller.item j).entry.word ∧
      ((item k).cents:ℚ)/100=(Shifted.Controller.item j).loss := by native_decide

def AtThreshold (i : Id) : Prop :=
  ∀ j : Fin 221,(Shifted.Controller.item j).entry.word=i →
    ∃ cents : Nat, (cents:ℚ)/100=(Shifted.Controller.item j).loss ∧ Available i cents

theorem original (i : Id) : AtThreshold i := by
  intro j eq
  obtain ⟨k,word,fee⟩ := align j
  exact ⟨(item k).cents,fee,(word.trans eq) ▸ available (item k) (paid k)⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices
