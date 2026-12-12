module

public import DiskCovering.N29.Lower.B17.AngleExtremaProbe
meta import DiskCovering.N29.Lower.B17.AngleExtremaProbe

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanSample
def rest (t : Both) := (decide (t=sample) || t.pack.bankOK) &&
  (List.finRange 128).all (fun i=>decide (t=sample ∧ i=19) || (t.row false i && t.row true i))
theorem remainingChecks : poles.all rest=true := by native_decide
theorem physical_end (t : Both) (m : t∈poles) : t.ready=true := by
  obtain ⟨bank,radial⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp remainingChecks t m)
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rcases Bool.or_eq_true_iff.mp bank with extra|ok
    · rw [of_decide_eq_true extra];exact representative.2.2.1
    · exact ok
  · apply List.all_eq_true.mpr
    intro i mi
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp radial i mi) with extra|ok
    · obtain ⟨eqT,eqI⟩:=of_decide_eq_true extra
      subst t;subst i
      exact Bool.and_eq_true_iff.mpr representative.2.2.2
    · exact ok

def augmented (j : Nat) :=
  (((poles.filter (fun t=>decide (t.pack.delta<0))).map (fun t=>t.quote j))++
  oldBank.rows j)++((poles.filter (fun t=>decide (0<t.pack.delta))).map (fun t=>t.quote j))
def bank : Curves := ⟨augmented 2,augmented 1⟩
theorem bank_actual {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (good : outerRows T.word=true) : Physical bank T.word (scaled d T.label) := by
  constructor
  intro j jm t m a b l h
  have change (x : Both) : x.quote (if j=1 then 1 else 2)=x.quote j := by by_cases marked : j=1 <;> simp [Both.quote,Both.matrixAt,Valence.B17Unit22.ValenceBudget.FanRate.Pack.edge,marked]
  have core : oldBank.rows (if j=1 then 1 else 2)=oldBank.rows j := by by_cases marked : j=1 <;> simp [DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Curves.rows,marked]
  have inc : t∈augmented (if j=1 then 1 else 2) := by by_cases marked : j=1 <;> simpa [DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Curves.rows,bank,marked] using m
  simp only [augmented,List.mem_append,List.mem_map,core,change] at inc
  rcases inc with (⟨x,m0,rfl⟩|prev)|⟨x,m0,rfl⟩
  · exact edge_receipt T L coarse cap good x (physical_end x (List.mem_of_mem_filter m0)) jm a b l h
  · exact (deposited T L coarse cap good).used j jm _ prev a b l h
  · exact edge_receipt T L coarse cap good x (physical_end x (List.mem_of_mem_filter m0)) jm a b l h
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema
