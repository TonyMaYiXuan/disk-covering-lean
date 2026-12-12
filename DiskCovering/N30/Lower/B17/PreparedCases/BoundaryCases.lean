module

public import DiskCovering.N30.Lower.B15.PositiveCells.Consequences
public import DiskCovering.N30.Lower.Classification.TwoFanClosure

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Interface
public import DiskCovering.N30.Lower.B17.PreparedCases.B17Profile.Interface

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.Classification
open DiskCovering.N30.Lower.Classification (PreparedCase StrictModel preparedRealizes prepared_case_cover)
open Root (radius)
open DiskCovering.Proof (NoStrictCover StrictCaseCover)

/-- A remaining model has thirty sites and sixteen through eighteen actual boundary owners. -/
inductive RemainingCase where
  | thirty (owners : Fin 3)

def RemainingCase.prepared : RemainingCase→PreparedCase
  | .thirty j => .thirty (j.succ.castLE (by decide))

def RemainingCase.count (k : RemainingCase) := k.prepared.count
def RemainingCase.boundaryCount (k : RemainingCase) := k.prepared.boundaryCount

def realizes (ρ : ℝ) (k : RemainingCase) (M : StrictModel ρ) : Prop :=
  preparedRealizes ρ k.prepared M

theorem twelve_nonowners (k : RemainingCase) {ρ : ℝ} (M : StrictModel ρ)
    (h : realizes ρ k M) : M.diagram.B+12≤M.diagram.m ∧ M.diagram.B≤18 := by
  have hm : M.diagram.m = k.prepared.count := M.same_count.trans h.1
  rw [hm,h.2]
  cases k with
  | thirty j => change 15+(j.val+1)+12≤30 ∧ 15+(j.val+1)≤18; omega

theorem remaining_case_cover : StrictCaseCover 30 radius realizes := by
  intro c r hc hr
  obtain ⟨ρ,k,M,hlo,hhi,hm⟩ := prepared_case_cover c r hc hr
  have chooseCase : ∃ t : RemainingCase,t.prepared=k := by
    cases k with
    | twentyNine j =>
      exfalso
      have total : M.diagram.m=29 := M.same_count.trans hm.1
      have hb : M.diagram.B=16+j.val := hm.2
      fin_cases j
      · exact B16Profile.Classification.SixteenProfile.no_competitor M total (by simpa using hb)
      · exact B17Profile.Classification.SeventeenProfile.no_competitor M total (by simpa using hb)
      · have hb18 : M.diagram.B = 18 := by simpa using hb
        exact DiskCovering.N30.Lower.Classification.TwoFanClosure.eleven_interior_excluded M (by omega) (by omega)
    | thirty j =>
      have count : M.count=30 := hm.1
      have hn : M.diagram.m=30 := M.same_count.trans count
      have hb : M.diagram.B=15+j.val := hm.2
      fin_cases j
      · exact (B15.PositiveCells.excluded M (by simpa using hb) count.le).elim
      · exact ⟨.thirty 0,rfl⟩
      · exact ⟨.thirty 1,rfl⟩
      · exact ⟨.thirty 2,rfl⟩
      · have b : M.diagram.B=19 := by simpa using hb
        exact (DiskCovering.N30.Lower.Classification.TwoFanClosure.eleven_interior_excluded M (by omega) (by omega)).elim
  obtain ⟨t,ht⟩ := chooseCase
  exact ⟨ρ,t,M,hlo,hhi,show preparedRealizes ρ t.prepared M from ht.symm ▸ hm⟩

/-- No cover by at most 29 disks beats the isolated-root radius. The minimum
cardinality of a strict cover is independent of padding in the 30-slot input. -/
theorem no_cover_at_most_twenty_nine {n : ℕ} (hn : n≤29) : NoStrictCover n radius := by
  intro c r hc hr
  let pad : Fin 30 → Point:=fun i=>if h : i.val<n then c ⟨i.val,h⟩ else (0,0)
  have cover : covers 30 pad r:=by
    refine ⟨hc.1,?_⟩
    intro p hp
    obtain ⟨i,hit⟩:=hc.2 p hp
    let j : Fin 30:=⟨i.val,by omega⟩
    exact ⟨j,by simpa only [pad,j,dite_eq_left i.isLt] using hit⟩
  obtain ⟨_,k,M,_,_,realized⟩:=remaining_case_cover pad r cover hr
  have small:=M.least n r ⟨c,hc⟩ hr
  cases k with
  | thirty j =>
    have size : M.count=30:=realized.1
    omega

theorem no_29_competitor : NoStrictCover 29 radius:=no_cover_at_most_twenty_nine le_rfl

end DiskCovering.N30.Lower.B17.PreparedCases.Classification
