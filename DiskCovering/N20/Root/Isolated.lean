module

public import DiskCovering.N20.Root.IntegerCertificate

@[expose] public section

namespace DiskCovering.N20.Root

noncomputable abbrev RootPoint := Actual.largeBox

/-- A checked original integer table proves a unique root in the original
large box, and the very same root also lies in the original tiny box. -/
theorem unique_root : ∃! x : RootPoint, equations x.val = 0 := by
  obtain ⟨x, _, large, zero, _, unique⟩ := IntegerRuntime.actualTwoBoxRoot
  refine ⟨⟨x, large⟩, zero, ?_⟩
  intro y hy
  exact Subtype.ext (unique y.val y.property hy)

noncomputable def exactRoot : RootPoint := Classical.choose unique_root.exists

theorem exactRoot_spec : equations exactRoot.val = 0 :=
  Classical.choose_spec unique_root.exists

theorem eq_exactRoot (x : RootPoint) (hx : equations x.val = 0) : x = exactRoot :=
  unique_root.unique hx exactRoot_spec

theorem exactRoot_mem_tinyBox : exactRoot.val ∈ Actual.tinyBox := by
  obtain ⟨x, tiny, _, _, _, unique⟩ := IntegerRuntime.actualTwoBoxRoot
  rw [unique _ exactRoot.property exactRoot_spec]
  exact tiny

/-- Positive-radius coordinate of the designated geometric system's root. -/
noncomputable def radius : ℝ := Real.sqrt (radiusSq exactRoot.val)

end DiskCovering.N20.Root
