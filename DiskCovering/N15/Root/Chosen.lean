module

public import DiskCovering.N15.Root.ContractionSoundness

@[expose] public section

/-! Selection occurs only after the actual 148-equation root has been
proved to exist uniquely.  There is no fallback value or unconstrained
choice in the public construction. -/
namespace DiskCovering.N15.Root

noncomputable def rootPoint : Vector := Classical.choose actual_root_exists_unique

theorem rootPoint_spec : RootSpec rootPoint :=
  (Classical.choose_spec actual_root_exists_unique).1

theorem rootPoint_equations : system rootPoint = 0 := rootPoint_spec.1

theorem rootPoint_in_tightBox : tightBox.Contains rootPoint := rootPoint_spec.2

theorem rootPoint_in_outerBox : outerBox.Contains rootPoint :=
  tightBox_subset_outerBox rootPoint rootPoint_spec.2

theorem rootPoint_unique (z : Vector) (hz : RootSpec z) : z = rootPoint :=
  (Classical.choose_spec actual_root_exists_unique).2 z hz

end DiskCovering.N15.Root
