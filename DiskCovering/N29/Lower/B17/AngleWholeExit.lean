module

public import DiskCovering.N29.Lower.B17.AngleWholeCheck
meta import DiskCovering.N29.Lower.B17.AngleWholeCheck
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block000
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block001
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block002
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block003
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block004
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block005
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block006
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block007
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block008
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block009
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block010
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block011
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block012
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block013
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block014
import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block015
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block000
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block001
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block002
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block003
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block004
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block005
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block006
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block007
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block008
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block009
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block010
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block011
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block012
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block013
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block014
meta import DiskCovering.N29.Lower.B17.AngleWholeBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Whole
open AngleWholeBlocks.B17Unit22.ValenceBudget.AngleRate.Whole (checkBlock000 checkBlock001 checkBlock002 checkBlock003 checkBlock004 checkBlock005 checkBlock006 checkBlock007 checkBlock008 checkBlock009 checkBlock010 checkBlock011 checkBlock012 checkBlock013 checkBlock014 checkBlock015)
open Valence.B17Unit22.ValenceBudget (paid_lap_for rate segment shell)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanCentral Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanSample Exact.Interval.ScalarTrigInterval

open Valence.B17Unit22.ValenceBudget.Refit

private theorem checkBlocks : ∀ block : Fin 16,
    checkSlice (supports.toList.drop 1) chartCheck 64 block.val = true ∧
    checkSlice routes routeCheck 3 block.val = true := by
  intro block
  fin_cases block
  · exact checkBlock000
  · exact checkBlock001
  · exact checkBlock002
  · exact checkBlock003
  · exact checkBlock004
  · exact checkBlock005
  · exact checkBlock006
  · exact checkBlock007
  · exact checkBlock008
  · exact checkBlock009
  · exact checkBlock010
  · exact checkBlock011
  · exact checkBlock012
  · exact checkBlock013
  · exact checkBlock014
  · exact checkBlock015

attribute [local irreducible] supports Valence.B17Unit22.ValenceBudget.Grid.packet in
theorem all_supports : supports.toList.all (fun (t,v)=>t.bound v)=true := by
  have length : (supports.toList.drop 1).length ≤ 64*16 := by native_decide
  have tail := all_of_slices (supports.toList.drop 1) chartCheck (by decide) length
    (fun block => (checkBlocks block).1)
  have decomp : supports.toList=Valence.B17Unit22.ValenceBudget.Grid.packet supports 0::supports.toList.drop 1 := by native_decide
  conv_lhs => rw [decomp]
  simp only [List.all_cons, Bool.and_eq_true_iff]
  exact ⟨first_chart,tail⟩

private theorem sourceShape : routes.length=45 ∧ (routes.map Prod.fst).Nodup ∧
    (routes.filter (fun x=>decide (codeAt x.1=8))).length=5 ∧
    (routes.filter (fun x=>decide (codeAt x.1=10))).length=31 ∧
    (routes.filter (fun x=>decide (codeAt x.1=11))).length=3 ∧
    (routes.filter (fun x=>decide (codeAt x.1=12))).length=6 := by native_decide

attribute [local irreducible] words policies routes book in
theorem source : routes.length=45 ∧ (routes.map Prod.fst).Nodup ∧
    (routes.filter (fun x=>decide (codeAt x.1=8))).length=5 ∧
    (routes.filter (fun x=>decide (codeAt x.1=10))).length=31 ∧
    (routes.filter (fun x=>decide (codeAt x.1=11))).length=3 ∧
    (routes.filter (fun x=>decide (codeAt x.1=12))).length=6 ∧ routes.all (fun (i,k)=>match words[i]? with
    | some w=>Valence.B17Unit22.ValenceBudget.Refit.remaining w i && decide (k<policies.size) && book (plan k) w
    | none=>false)=true := by
  obtain ⟨size, unique, eighth, tenth, eleventh, twelfth⟩ := sourceShape
  have cover : routes.length ≤ 3*16 := by omega
  exact ⟨size, unique, eighth, tenth, eleventh, twelfth,
    all_of_slices routes routeCheck (by decide) cover (fun block => (checkBlocks block).2)⟩

theorem complete : (DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.selected.all fun i=>match words[i]? with
    | some w=> !Valence.B17Unit22.ValenceBudget.Refit.remaining w i || (routes.map Prod.fst).contains i
    | none=>false)=true := by native_decide

theorem same {t : Policy} {s : Step} (ok : «matches» t s=true) : cached t s=fare DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema.bank (Valence.B17Unit22.ValenceBudget.Blend.qr t.price (17+s.shell)) s := by
  cases h : pool[location t s]? with
  | none=>simp [«matches»,h] at ok
  | some x=>
    obtain ⟨k,z⟩ := x
    have eq : sign t s=sign (plan k) z := of_decide_eq_true (by simpa [«matches»,h] using ok)
    have coeff : Valence.B17Unit22.ValenceBudget.Blend.qr t.price (17+s.shell)=Valence.B17Unit22.ValenceBudget.Blend.qr (plan k).price (17+z.shell) := congrArg Prod.fst eq
    have sem:=identical DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema.bank (Valence.B17Unit22.ValenceBudget.Blend.qr (plan k).price (17+z.shell)) (congrArg Prod.snd eq)
    simpa [cached,tables_eq,h,coeff] using sem.symm

theorem excludes {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    {i : Nat} (hit : words[i]?=some T.word) (past : VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true)
    (t : Valence.B17Unit22.ValenceBudget.Refit.Policy) (fund : book t T.word=true) : False := by
  cases h : runs T.word with
  | nil=>simp [book,h] at fund
  | cons step tail=>
    simp only [book,h] at fund
    obtain ⟨three,test⟩ := Bool.and_eq_true_iff.mp fund
    obtain ⟨two,segments⟩ := Bool.and_eq_true_iff.mp three
    obtain ⟨one,charts⟩ := Bool.and_eq_true_iff.mp two
    obtain ⟨ready,outer⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨link,perm,margin⟩ := of_decide_eq_true test
    have ring := DiskCovering.N29.Lower.B17.B17Unit22.TipChain.from_original T.word D.incidences.recurs L.covering cap T.arcs (Bool.and_eq_true_iff.mp outer).1 T.faces_mem
    obtain ⟨idx,bins⟩ := owner_bins ring L coarse 31
    have priceAt (s : Step) (m : s∈step::tail) :
        (value (cached t s) (idx (owner s.first)) (idx (owner s.last)):ℝ)≤(unit:ℝ)*segment (rate t.price) T.word (scaled d T.label) s := by
      obtain ⟨geometry,support⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp segments s m)
      rw [same support]
      exact on_segment DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema.bank t.price T L coarse cap (DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema.bank_actual T L coarse cap outer) outer geometry _ _ (bins _) (bins _)
    have low := paid_lap_for (rate t.price) ring (cached t) idx step tail perm link priceAt
    have high := Valence.B17Unit22.ValenceBudget.Refit.upper supports all_supports T L cap hit past t ready charts
    have num : (ceilingAt supports t T.word:ℝ)<2*(price:ℝ)*(piBounds.lo:ℝ)+(lower (cached t step) (tail.map (cached t)):ℝ)/unit := by exact_mod_cast margin
    norm_num [price] at low num
    linarith only [low,high,num,pi_contains.1]

attribute [local irreducible] words policies routes book in
theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (was : Valence.B17Unit22.ValenceBudget.Refit.remaining T.word i=true) : False := by
  have g2:= (Bool.and_eq_true_iff.mp was).1
  have g3:= (Bool.and_eq_true_iff.mp g2).1
  have g4:= (Bool.and_eq_true_iff.mp g3).1
  have g5:= (Bool.and_eq_true_iff.mp g4).1
  have g6:= (Bool.and_eq_true_iff.mp g5).1
  have past:= (Bool.and_eq_true_iff.mp g6).1
  have root:=List.all_eq_true.mp DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.selected_inputs.2.2.1 (T.word,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  have member : i∈DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.selected := of_decide_eq_true (by simpa only [past,Bool.not_true,Bool.false_or] using root)
  have covered:=List.all_eq_true.mp complete i member
  have ticket : i∈routes.map Prod.fst := List.contains_iff_mem.mp (by simpa only [hit,was,Bool.not_true,Bool.false_or] using covered)
  obtain ⟨⟨j,k⟩,belong,eq⟩:=List.mem_map.mp ticket
  change j=i at eq
  subst j
  have cell:=List.all_eq_true.mp source.2.2.2.2.2.2 (i,k) belong
  simp only [hit] at cell
  exact excludes T L coarse cap hit past (plan k) (Bool.and_eq_true_iff.mp cell).2
end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Whole
