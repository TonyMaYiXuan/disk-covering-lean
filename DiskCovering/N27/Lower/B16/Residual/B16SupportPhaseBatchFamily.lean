module

public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactSourcesSupport

@[expose] public section

/-! All 194 original positive B16 support sources, read from the compact
provider by their unchanged original index. The paired endpoint uses the
same source twice, so its actual premise is supplied by the one original
framed incidence, with definitionally equal physical center maps. -/
namespace DiskCovering.N27.Residual.B16SupportPhaseBatchFamily
open Classification PhaseClosure
def key (i : Fin 194) : PhaseBatch.Key := ⟨"b16-support", i.val, none⟩
def data : Fin 194 → Data := CompactSources.supportData
theorem all_excluded (i : Fin 194) : FramedSourceFamily.Excluded 15 (data i) := by
  intro R C hcount frame hframe I
  exact CompactSourcesExclusion.support_excluded i C hcount frame hframe I I rfl

end DiskCovering.N27.Residual.B16SupportPhaseBatchFamily
