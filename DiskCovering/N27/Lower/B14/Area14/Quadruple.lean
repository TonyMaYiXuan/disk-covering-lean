module

public import DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles
public import DiskCovering.N27.Lower.Classification.CompleteBoundary

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open SupportAccounting OneDeepTwelveProfiles

variable {R : ℝ} (C : ActualCompetitor R)

/-- A quadruple physical support costs two edges beyond its contribution
to the number of used plus repeated supporters.  The unlifted scalar
certificate excludes this excess below twelve actual shell edges. -/
theorem quadruple_forces_twelve (hB : C.owners.card = 14)
    (hk : C.boundaryCycleOfBlock.length ≤ 12)
    (hq : 0 < classCount C.cycleSupportOwner 4) :
    C.boundaryCycleOfBlock.length = 12 := by
  let u := C.cycleSupportOwner
  let K := (used u).card
  let M := (repeated u).card
  have hmax := C.fourteen_support_multiplicity_le_four hB hk
  have hsum := classCount_sum u hmax
  have hrep := classCount_repeated u hmax
  have hw := classCount_weighted u hmax
  have hm : M ≤ K := repeated_le_used u
  have htotal : K+M ≤ C.boundaryCycleOfBlock.length := used_add_repeated_le u
  have hstrict : 0 < M := by dsimp [M]; change 0 < classCount u 4 at hq; omega
  have hextra : K+M+2 ≤ C.boundaryCycleOfBlock.length := by
    change 0 < classCount u 4 at hq
    dsimp [K,M]
    omega
  have hscalar : scalarAdmissible 14 K M = true := by
    simpa only [Nat.add_zero] using C.fourteen_lift_scalar hB 0
  have hexcess := (of_decide_eq_true excess_check)
    (⟨K,by omega⟩ : Fin 13) (⟨M,by omega⟩ : Fin 13) hstrict hm
    (by dsimp [K,M]; omega) hscalar
  dsimp [K,M] at hexcess
  omega

theorem quadruple_no_outside (hB : C.owners.card = 14) (hdeep : C.blockDeep.card = 1)
    (hq : 0 < classCount C.cycleSupportOwner 4) :
    C.boundaryCycleOfBlock.length = 12 ∧ C.outsideBlock.card = 0 := by
  have budget := C.actualShell_four_part_budget
  rw [hB,hdeep] at budget
  have hk := quadruple_forces_twelve C hB (by omega) hq
  exact ⟨hk,by omega⟩

end DiskCovering.N27.Classification.Area14
