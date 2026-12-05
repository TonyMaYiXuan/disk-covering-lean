module

public import DiskCovering.N27.Lower.B17.Area17.Original
public import DiskCovering.N27.Lower.B17.Area17.ThinMounted

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open PhaseClosure

/-- A matched original support word, with any actual central graph and
any actual outer triangulation, is incompatible with the same radius. -/
theorem excluded {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (h : P.word ∈ ThinMounted.bank.val) : False :=
  ThinMounted.bank.property _ h C.coveringRadius (point P hc) C.radius_nonneg
    C.below_upper.le (original P hc)

end DiskCovering.N27.Classification.Area17
