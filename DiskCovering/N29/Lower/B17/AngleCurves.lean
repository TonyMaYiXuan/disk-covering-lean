module

public import DiskCovering.N29.Lower.B17.AngleTransfer

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanSample
def zero (j : Nat) : Quote := ⟨0,Fan.B17Unit22.FanFine.rates j⟩
def quoted (t : Pack) : Quote := ⟨t.delta,t.edge 2⟩
def oldBank : Curves where
  ordinary := (Valence.B17Unit22.ValenceBudget.Paid.packets.filter (fun t=>decide (t.delta<0))).map quoted ++
    zero 2::(Valence.B17Unit22.ValenceBudget.Paid.packets.filter (fun t=>decide (0<t.delta))).map quoted
  jump := [zero 1]

theorem deposited {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (good : outerRows T.word=true) : Physical oldBank T.word (scaled d T.label) := by
  constructor
  intro j jm q m a b h u
  let p:=scaled d T.label
  have z:=Fan.B17Unit22.FanFine.word_edge good L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem jm a b h u
  by_cases marked : j=1
  · have eq : q=zero 1 := by simpa [Curves.rows,oldBank,marked] using m
    subst q;subst j;simpa [zero] using z
  · have row (t : Pack) (mem : t∈Valence.B17Unit22.ValenceBudget.Paid.packets) : (value (quoted t).cost a b:ℝ)≤(unit:ℝ)*(net T.word p j+((quoted t).delta:ℝ)*shellAngle T.word p j) := by
      obtain ⟨initial,radial⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp Valence.B17Unit22.ValenceBudget.Paid.tariffs t mem)
      have cost:=Valence.B17Unit22.ValenceBudget.FanRate.word_edge good L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem t (Bool.and_eq_true_iff.mp initial).1
        (fun i=>List.all_eq_true.mp radial i (List.mem_finRange i)) jm marked a b h u
      have bill : netFor (t.k:ℝ) T.word p j =
          net T.word p j + (t.delta:ℝ)*shellAngle T.word p j := by
        simp only [netFor,net,Valence.B17Unit22.ValenceBudget.FanRate.Pack.k,Rat.cast_sub]
        ring
      change (value (t.edge j) a b:ℝ) ≤ (unit:ℝ)*(net T.word p j+(t.delta:ℝ)*shellAngle T.word p j)
      rw [←bill]
      exact cost
    simp only [Curves.rows,marked,ite_false,oldBank,List.mem_append,List.mem_cons,List.mem_map] at m
    rcases m with ⟨t,mem,rfl⟩|rfl|⟨t,mem,rfl⟩
    · exact row t (List.mem_of_mem_filter mem)
    · simpa [zero,Fan.B17Unit22.FanFine.rates,marked] using z
    · exact row t (List.mem_of_mem_filter mem)
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate
