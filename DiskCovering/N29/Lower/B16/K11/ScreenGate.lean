module

public import DiskCovering.N29.Lower.B16.K11.ScreenBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.ScreenBlocks.Group01
meta import DiskCovering.N29.Lower.B16.K11.ScreenBlocks.Group00
meta import DiskCovering.N29.Lower.B16.K11.ScreenBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen
def menu (j : Fin 221) : Menu :=
  if j.val<32 then ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block000.item (j.val-0) else
  if j.val<64 then ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block001.item (j.val-32) else
  if j.val<96 then ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block002.item (j.val-64) else
  if j.val<128 then ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block003.item (j.val-96) else
  if j.val<160 then ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block004.item (j.val-128) else
  if j.val<192 then ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block005.item (j.val-160) else
  ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block006.item (j.val-192)

theorem bound (j : Fin 221) : certificates (menu j) := by
  have h := j.isLt
  unfold menu
  by_cases h0 : j.val<32
  · rw [ite_eq_left h0];exact ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block000.checked ⟨j.val-0,by omega⟩
  rw [ite_eq_right h0]
  by_cases h1 : j.val<64
  · rw [ite_eq_left h1];exact ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block001.checked ⟨j.val-32,by omega⟩
  rw [ite_eq_right h1]
  by_cases h2 : j.val<96
  · rw [ite_eq_left h2];exact ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block002.checked ⟨j.val-64,by omega⟩
  rw [ite_eq_right h2]
  by_cases h3 : j.val<128
  · rw [ite_eq_left h3];exact ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block003.checked ⟨j.val-96,by omega⟩
  rw [ite_eq_right h3]
  by_cases h4 : j.val<160
  · rw [ite_eq_left h4];exact ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block004.checked ⟨j.val-128,by omega⟩
  rw [ite_eq_right h4]
  by_cases h5 : j.val<192
  · rw [ite_eq_left h5];exact ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block005.checked ⟨j.val-160,by omega⟩
  rw [ite_eq_right h5]
  exact ScreenBlocks.Classification.SixteenRingCore.Eleven.Annular.Screen.Block006.checked ⟨j.val-192,by omega⟩

def ids : Array (Fin 221) := #[0,1,2,3,4,7,10,19,22,23,27,28,31,32,34,35,36,38,41,44,45,48,50,51,52,55,58,62,67,71,76,80,82,84,85,88,94,102,103,106,116,117,120,136,142,154,155,156,160,161,177,178,179,183,185,186,189,191,196,200,201,204,210]
def finished (i : Id) := ∃ k : Fin 63, (menu (ids.getD k.val 0)).word=i
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem complete : ∀ k : Fin 63,∀ s b a,covers (menu (ids.getD k.val 0)) s b a := by native_decide
theorem select {i : Id} (h : finished i) : ∃ j : Fin 221,(menu j).word=i ∧ ∀ s b a,covers (menu j) s b a := by
  obtain ⟨k,eq⟩:=h
  exact ⟨_,eq,complete k⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen
