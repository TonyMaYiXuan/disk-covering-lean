module

public import DiskCovering.N29.Lower.B17.SparseFull

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SparseFull
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi

private theorem packet_mem (a : Array Packet) {i : Nat} (hi : i < a.size) : a[i]! ∈ a.toList := by
  rw [getElem!_pos a i hi]
  exact Array.getElem_mem_toList hi

/-- For a physical cover matching this marked central disk, an original word
must lie at an analytic exit: all sparse rows, all switches and all borrowed
words have been eliminated on the actual configuration. The remaining finite
index identifies exactly which geometric analytic theorem is needed. -/
theorem physical_word_at_analytic_exit {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) :
    ∃ i, words[i]? = some w ∧ 1 ≤ codeAt i ∧ codeAt i ≤ 12 ∧ analyticOK (codeAt i) w = true := by
  by_contra hn
  apply exclude_of_exits hw
  · intro i hi h₁ h₂ h₃
    exact hn ⟨i,hi,h₁,h₂,h₃⟩
  · intro j row hrow _ keep hit
    have mem : row ∈ sourceRows.toList := Array.mem_toList_iff.mpr
      (Array.mem_iff_getElem?.mpr ⟨j,hrow⟩)
    exact exclude_original_rectangle freq cover cap mem keep hw hit H actualFaces
  · intro j hj c hc he
    subst w
    exact exclude_original_switch freq cover cap (packet_mem switchPackets (by exact hj)) hc H actualFaces far total
  · intro j hj c hc he
    subst w
    exact exclude_original_donor freq cover cap (packet_mem donorPackets (by exact hj)) hc H actualFaces

end DiskCovering.N29.Lower.B17.B17Unit22.SparseFull
