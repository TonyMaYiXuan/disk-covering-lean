module

public import DiskCovering.N29.Lower.B17.Valence.Paid
meta import DiskCovering.N29.Lower.B17.Valence.Paid

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Fan.B17Unit22.FanCentral Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanFine Fan.B17Unit22.FanSample Exact.Interval.ScalarTrigInterval
open DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample

theorem tariffs : (packets.all (fun t=>t.bankOK && t.portOK && (List.finRange 128).all t.radialRow))=true := by native_decide

theorem holds_at (μ : Nat→Int) {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (good : outerRows T.word=true) {s : Step} (input : shapeAt μ T.word s=true) (a b : Fin 32)
    (left : Fan.B17Unit22.FanDual.band (length (scaled d T.label (owner s.first).val)) a)
    (right : Fan.B17Unit22.FanDual.band (length (scaled d T.label (owner s.last).val)) b) :
    (value (fareAt μ s) a b:ℝ)≤(unit:ℝ)*segment (rate μ) T.word (scaled d T.label) s := by
  let p := scaled d T.label
  obtain ⟨both,params⟩ := Bool.and_eq_true_iff.mp input
  obtain ⟨trace,connected⟩ := Bool.and_eq_true_iff.mp both
  have phys := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp trace).1).1
  rw [actual_segment (rate μ) p phys]
  cases pick : lookup μ s with
  | none=>
    rw [pick] at params
    have nil : μ (17+s.shell)=0 := of_decide_eq_true params
    simp only [rate,nil,Int.cast_zero,zero_div,sub_zero]
    change (value (fareAt μ s) a b:ℝ)≤(unit:ℝ)*charge T.word p s
    have f := Fan.B17Unit22.FanCoarse.weighted_word_path (Bool.and_eq_true_iff.mp good).1 L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem
      Fan.B17Unit22.FanFine.rates (fun j jm x y l u=>Fan.B17Unit22.FanFine.word_edge good L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem jm x y l u) s connected a b left right
    have port := Fan.B17Unit22.FanPort.shared_word good L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem s trace a b left right
    simp only [fareAt,full,pick,value,Exact.Certificate.FiniteTable.vector_get_ofFn,Int.cast_max,max_le_iff]
    exact ⟨f,port⟩
  | some t=>
    rw [pick] at params
    obtain ⟨inList,priceAt,ordinaryOnly⟩ := of_decide_eq_true params
    have row := List.all_eq_true.mp tariffs t inList
    obtain ⟨both,allRadial⟩ := Bool.and_eq_true_iff.mp row
    obtain ⟨bank,ports⟩ := Bool.and_eq_true_iff.mp both
    have sign := of_decide_eq_true (Bool.and_eq_true_iff.mp bank).1
    have rewrite : (eta:ℝ)-rate μ (17+s.shell)=(t.k:ℝ) := by unfold FanRate.Pack.k rate;rw [priceAt];push_cast;ring
    rw [rewrite]
    have cost := Fan.B17Unit22.FanCoarse.weighted_word_path_for (netFor (t.k:ℝ) T.word p) (Bool.and_eq_true_iff.mp good).1 L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem
      s connected t.edge (fun j jm x y lo hi=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate.word_edge good L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem t bank
        (fun i=>List.all_eq_true.mp allRadial i (List.mem_finRange i)) ((of_decide_eq_true connected).2.2.2.2 j jm).1
        (fun eq=>ordinaryOnly (eq ▸ jm)) x y lo hi) a b left right
    have port := two_ends good L D.incidences.recurs coarse cap T.order T.arcs T.faces_mem s trace t sign ports a b left right
    simp only [fareAt,full,pick,value,Exact.Certificate.FiniteTable.vector_get_ofFn,Int.cast_max,max_le_iff]
    exact ⟨cost,port⟩

theorem holds_for {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (good : outerRows T.word=true) {s : Step} (input : inputsAt T.word s=true) (a b : Fin 32)
    (left : Fan.B17Unit22.FanDual.band (length (scaled d T.label (owner s.first).val)) a)
    (right : Fan.B17Unit22.FanDual.band (length (scaled d T.label (owner s.last).val)) b) :
    (value (fare s) a b:ℝ)≤(unit:ℝ)*segment (rate atNode) T.word (scaled d T.label) s := holds_at atNode T L coarse cap good input a b left right

theorem holds {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (ident : T.word=sourceWord) {s : Step} (mem : s∈runs sourceWord) (a b : Fin 32)
    (left : Fan.B17Unit22.FanDual.band (length (scaled d T.label (owner s.first).val)) a)
    (right : Fan.B17Unit22.FanDual.band (length (scaled d T.label (owner s.last).val)) b) :
    (value (fare s) a b:ℝ)≤(unit:ℝ)*segment (rate atNode) T.word (scaled d T.label) s := by
  apply holds_for T L coarse cap (ident.symm ▸ facts.2.2.2.2.1) _ a b left right
  rw [ident]
  exact List.all_eq_true.mp facts.2.2.2.1 s mem
theorem excludes {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (hit : words[6526]?=some T.word) (central : DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample.Required T.word (scaled d T.label) 6526) : False := by
  have ident := Option.some.inj (hit.symm.trans source_inputs.1)
  obtain ⟨route,connect,perm,_,good,finite,margin⟩ := facts
  rw [←ident] at good
  have geometric := DiskCovering.N29.Lower.B17.B17Unit22.TipChain.from_original T.word D.incidences.recurs L.covering cap T.arcs (Bool.and_eq_true_iff.mp good).1 T.faces_mem
  obtain ⟨idx,bins⟩ := owner_bins geometric L coarse 31
  rw [route] at perm
  have each (s : Step) (ms : s∈first::tail) := holds T L coarse cap ident (route.symm ▸ ms) _ _ (bins (owner s.first)) (bins (owner s.last))
  have chain := paid_lap_for (rate atNode) geometric fare idx first tail perm connect each
  rw [←finite] at chain
  have upper := central.2 rfl
  have numeric : (sourceCeiling:ℝ)+221/10000<2*(price:ℝ)*(piBounds.lo:ℝ)+(floor:ℝ)/unit := by
    have cast := (Rat.cast_lt (K:=ℝ)).mpr margin
    push_cast at cast
    exact cast
  norm_num [price] at chain numeric
  linarith only [chain,upper,numeric,pi_contains.1]

def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.Propagation.remaining w i && decide (i≠6526)
theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (atWord : words[i]?=some T.word) (last : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.Propagation.remaining T.word i=true)
    (central : DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample.Required T.word (scaled d T.label) i) : remaining T.word i=true := by
  refine Bool.and_eq_true_iff.mpr ⟨last,decide_eq_true ?_⟩
  rintro rfl;exact excludes T L coarse cap atWord central

end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid
