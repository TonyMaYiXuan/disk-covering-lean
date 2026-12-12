module

public import DiskCovering.N17.Lower.Classification.WeakBareCertificate
meta import DiskCovering.N17.Lower.Classification.WeakBareCertificate

@[expose] public section

/-! A necessary domain, not a chosen symmetry class.

`BareFanBounds` proves these bounds from the original responsibility arcs
of an arbitrary cover. B11 zero fans remain allowed. B13 positivity is
obtained separately from injectivity of actual support owners. The full
18,032-row table is retained for archival replay; no original role or
scalar certificate is changed by this restriction. -/

namespace DiskCovering.N17.Lower.Classification.BareRoles
open Geometry.Basic (length)

/-- The bounds actually forced by the common-footprint theorem. -/
def physicalFanCheck (p : Parameter) : Bool :=
  if p.b = 11 then p.fan.all (fun k => decide (k ≤ 3))
  else if p.b = 13 then p.fan.all (fun k => decide (0 < k ∧ k ≤ 5))
  else false

def reducedDomain : List Parameter := weakDomain.filter physicalFanCheck

theorem reducedDomain_subset {p : Parameter} (hp : p ∈ reducedDomain) :
    p ∈ weakDomain := (List.mem_filter.mp hp).1

theorem reducedDomain_complete {p : Parameter} (hp : p ∈ weakDomain)
    (hB : p.b = 11 ∨ p.b = 13)
    (h11 : p.b = 11 → ∀ k ∈ p.fan, k ≤ 3)
    (h13 : p.b = 13 → ∀ k ∈ p.fan, 0 < k ∧ k ≤ 5) :
    p ∈ reducedDomain := by
  apply List.mem_filter.mpr
  refine ⟨hp,?_⟩
  rcases hB with hb | hb
  · simp only [physicalFanCheck,hb,ite_true]
    exact List.all_eq_true.mpr (fun k hk => decide_eq_true (h11 hb k hk))
  · simp only [physicalFanCheck,hb,show ¬(13:ℕ)=11 by decide,ite_false,ite_true]
    exact List.all_eq_true.mpr (fun k hk => decide_eq_true (h13 hb k hk))

theorem reducedDomain_count : reducedDomain.length = 1904 := by native_decide

theorem reducedDomain_eleven_count :
    (reducedDomain.filter (fun p => p.b == 11)).length = 1824 := by native_decide

theorem reducedDomain_thirteen_count :
    (reducedDomain.filter (fun p => p.b == 13)).length = 80 := by native_decide

end DiskCovering.N17.Lower.Classification.BareRoles
