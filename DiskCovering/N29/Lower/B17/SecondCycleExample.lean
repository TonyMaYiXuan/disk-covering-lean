module

public import DiskCovering.N29.Lower.B17.SecondCycleData
meta import DiskCovering.N29.Lower.B17.SecondCycleData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
theorem original_example : words[6817]?=some exampleWord ∧ codeAt 6817=7 ∧ validFaces exampleWord=true := by native_decide
theorem original_cycles (a b : Bool) : cycleTest exampleWord a b (receipt a b)=true := by
  cases a <;> cases b <;> native_decide

noncomputable section
def required {n : Nat} (w : List Int) (d : Fin n→Point) (lab : Fin 29 ↪ Fin n) (r : ℝ) (i : Nat) : Prop :=
  frontierOrOutlier w d lab r i ∧ (i=6817 → outlier d lab)

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hn : n≤29) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (rem : DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile.remaining T.word i=true) : required T.word d T.label r i := by
  have alt := original_turns T L hn cap hit rem
  refine ⟨alt,?_⟩
  rintro rfl
  have word : T.word=exampleWord := Option.some.inj (hit.symm.trans original_example.1)
  rcases alt (by simp [selectedGate,original_example.2.1]) with deep|normal
  · exact deep
  · obtain ⟨a,b,⟨M⟩⟩ := actual T L cap (by rw [word];exact original_example.2.2) normal
    exact (impossible M (receipt a b) (by rw [word];exact original_cycles a b)).elim
end
end DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
