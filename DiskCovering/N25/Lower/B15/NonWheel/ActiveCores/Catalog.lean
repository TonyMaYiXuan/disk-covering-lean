module

public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block000
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block001
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block002
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block003
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block004
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block005
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block006
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block007
public import DiskCovering.N25.Lower.B15.NonWheel.ActiveCores.Block008

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.ActiveCores

open DiskCovering.N25.Lower.Classification
theorem sections (b : Fin 9) : sectionCheck b=true := by
  fin_cases b
  · exact Block000.actual_check
  · exact Block001.actual_check
  · exact Block002.actual_check
  · exact Block003.actual_check
  · exact Block004.actual_check
  · exact Block005.actual_check
  · exact Block006.actual_check
  · exact Block007.actual_check
  · exact Block008.actual_check

theorem indexed {ρ : ℝ} {C : Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15} (s : Source C D P hB) :
    ∃(j : Fin 462) (s' : Source C D P hB),s'.core=«at» j ∧ s'.key=s.key ∧ s'.book.mark=s.book.mark := by
  let k := s.core.number
  let b : Fin 9 := ⟨k.val/12,by have := k.isLt; omega⟩
  have mem := List.all_eq_true.mp (sections b) k (List.mem_finRange k)
  have eqn : k.val/12=b.val := rfl
  have verified : check «at» k (rule k)=true := by simpa only [eqn,ne_self_iff_false,decide_false,Bool.false_or] using mem
  exact descend «at» s (rule k) verified

end DiskCovering.N25.Lower.B15.NonWheel.ActiveCores
