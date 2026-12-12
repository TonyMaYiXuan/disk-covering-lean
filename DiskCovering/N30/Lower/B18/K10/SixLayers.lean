module

public import DiskCovering.N30.Lower.B18.K10.Chambers
meta import DiskCovering.N30.Lower.B18.K10.Chambers
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part00
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part01
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part02
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part03
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part04
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part05
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part06
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part07
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part08
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part09
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part10
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part11
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part12
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part13
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part14
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part15
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part16
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part17
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part18
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part19
import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part20
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part00
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part01
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part02
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part03
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part04
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part05
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part06
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part07
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part08
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part09
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part10
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part11
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part12
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part13
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part14
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part15
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part16
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part17
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part18
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part19
meta import DiskCovering.N30.Lower.B18.K10.SixLayersChecks.Part20

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenSixLayers
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open Stars.B18Actual.TenStarRates

private theorem len_choices :
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 2 3).length = 1190 ∧
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 2 4).length = 440 ∧
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 3 3).length = 440 ∧
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 3 4).length = 90 := by
  native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram

include hb in
theorem excluded (hm : M.diagram.m=30) (l : Layer) (lo : T.a=a l) (hi : T.b=b l)
    (count : ears D=ear l) : False := by
  have bounds : ear l = 0 ∨ ear l = 1 := by fin_cases l <;> decide
  have original : ears D = if decide (ear l = 1) then 1 else 0 := by
    rcases bounds with e | e <;> simp [count, e]
  have hlen := len_choices
  fin_cases l
  · -- Layer 0: a=2, b=3, ear=0
    apply DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers.exclude_of_completeFastScanSlices M T hb hm false original [(0, 1190)]
    · intro i hi'; rw [lo, hi] at hi'; exact ⟨(0, 1190), by simp, Nat.zero_le _, by simp [a, b, hlen.1] at hi'; omega⟩
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [lo, hi]; exact SixLayersChecks.Part00.checked
  · -- Layer 1: a=2, b=4, ear=0
    apply DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers.exclude_of_completeFastScanSlices M T hb hm false original [(0, 440)]
    · intro i hi'; rw [lo, hi] at hi'; exact ⟨(0, 440), by simp, Nat.zero_le _, by simp [a, b, hlen.2.1] at hi'; omega⟩
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [lo, hi]; exact SixLayersChecks.Part01.checked
  · -- Layer 2: a=3, b=3, ear=0
    apply DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers.exclude_of_completeFastScanSlices M T hb hm false original [(0, 440)]
    · intro i hi'; rw [lo, hi] at hi'; exact ⟨(0, 440), by simp, Nat.zero_le _, by simp [a, b, hlen.2.2.1] at hi'; omega⟩
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [lo, hi]; exact SixLayersChecks.Part02.checked
  · -- Layer 3: a=3, b=4, ear=0
    apply DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers.exclude_of_completeFastScanSlices M T hb hm false original [(0, 90)]
    · intro i hi'; rw [lo, hi] at hi'; exact ⟨(0, 90), by simp, Nat.zero_le _, by simp [a, b, hlen.2.2.2] at hi'; omega⟩
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [lo, hi]; exact SixLayersChecks.Part03.checked
  · -- Layer 4: a=3, b=3, ear=1 (24 canonical centers split 2 per shard)
    apply DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers.exclude_of_completeFastScanSlices M T hb hm true original
      [(0, 70), (70, 150), (150, 213), (213, 215), (215, 269), (269, 271), (271, 358), (358, 401), (401, 413), (413, 432), (432, 436), (436, 440)]
    · intro i hi'; rw [lo, hi] at hi'
      change i < (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 3 3).length at hi'
      rw [hlen.2.2.1] at hi'
      rcases lt_or_ge i 70 with h | h; · exact ⟨(0, 70), by simp, by omega, h⟩
      rcases lt_or_ge i 150 with h | h; · exact ⟨(70, 150), by simp, by omega, h⟩
      rcases lt_or_ge i 213 with h | h; · exact ⟨(150, 213), by simp, by omega, h⟩
      rcases lt_or_ge i 215 with h | h; · exact ⟨(213, 215), by simp, by omega, h⟩
      rcases lt_or_ge i 269 with h | h; · exact ⟨(215, 269), by simp, by omega, h⟩
      rcases lt_or_ge i 271 with h | h; · exact ⟨(269, 271), by simp, by omega, h⟩
      rcases lt_or_ge i 358 with h | h; · exact ⟨(271, 358), by simp, by omega, h⟩
      rcases lt_or_ge i 401 with h | h; · exact ⟨(358, 401), by simp, by omega, h⟩
      rcases lt_or_ge i 413 with h | h; · exact ⟨(401, 413), by simp, by omega, h⟩
      rcases lt_or_ge i 432 with h | h; · exact ⟨(413, 432), by simp, by omega, h⟩
      rcases lt_or_ge i 436 with h | h; · exact ⟨(432, 436), by simp, by omega, h⟩
      exact ⟨(436, 440), by simp, by omega, by omega⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [lo, hi]
      · exact SixLayersChecks.Part04.checked
      · exact SixLayersChecks.Part05.checked
      · exact SixLayersChecks.Part06.checked
      · exact SixLayersChecks.Part07.checked
      · exact SixLayersChecks.Part08.checked
      · exact SixLayersChecks.Part09.checked
      · exact SixLayersChecks.Part10.checked
      · exact SixLayersChecks.Part11.checked
      · exact SixLayersChecks.Part12.checked
      · exact SixLayersChecks.Part13.checked
      · exact SixLayersChecks.Part14.checked
      · exact SixLayersChecks.Part15.checked
  · -- Layer 5: a=3, b=4, ear=1 (9 canonical centers split 2/2/2/2/1 per shard)
    apply DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers.exclude_of_completeFastScanSlices M T hb hm true original
      [(0, 74), (74, 76), (76, 78), (78, 80), (80, 90)]
    · intro i hi'; rw [lo, hi] at hi'
      change i < (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 3 4).length at hi'
      rw [hlen.2.2.2] at hi'
      rcases lt_or_ge i 74 with h | h; · exact ⟨(0, 74), by simp, by omega, h⟩
      rcases lt_or_ge i 76 with h | h; · exact ⟨(74, 76), by simp, by omega, h⟩
      rcases lt_or_ge i 78 with h | h; · exact ⟨(76, 78), by simp, by omega, h⟩
      rcases lt_or_ge i 80 with h | h; · exact ⟨(78, 80), by simp, by omega, h⟩
      exact ⟨(80, 90), by simp, by omega, by omega⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rw [lo, hi]
      · exact SixLayersChecks.Part16.checked
      · exact SixLayersChecks.Part17.checked
      · exact SixLayersChecks.Part18.checked
      · exact SixLayersChecks.Part19.checked
      · exact SixLayersChecks.Part20.checked

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenSixLayers
