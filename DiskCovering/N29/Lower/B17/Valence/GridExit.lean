module

public import DiskCovering.N29.Lower.B17.Valence.GridData
public import DiskCovering.N29.Lower.B17.Valence.GridProbe
meta import DiskCovering.N29.Lower.B17.Valence.GridProbe

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
open DiskCovering.N29.Lower.B17.B17Unit22 (codeAt words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanCentral Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanSample Exact.Interval.ScalarTrigInterval

def plan (i : Nat) := policies[i]?.getD default
def sign (t : Policy) (s : Step) := (t.price (17+s.shell),(slots s).map (fun j=>decide (j=1)))
def tables : Array (Matrix 31) := pool.map fun (i,s)=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fareAt (plan i).price s
def location (t : Policy) (s : Step) := pool.toList.findIdx fun (i,z)=>decide (sign t s=sign (plan i) z)
def cached (t : Policy) (s : Step) := tables[location t s]?.getD (matrix 31 #[] 0)
def «matches» (t : Policy) (s : Step) := (pool[location t s]?).any fun (i,z)=>decide (sign t s=sign (plan i) z)
def book (t : Policy) (w : List Int) := match runs w with
  | []=>false
  | h::tail=>(insideCheck w && outerRows w) && compatible supports t w &&
    (h::tail).all (fun s=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.shapeAt t.price w s && «matches» t s) && decide (
      joined h.last tail h.first ∧ ((h::tail).flatMap slots).Perm (1::ordinary) ∧
      ceilingAt supports t w<2*(price:ℚ)*piBounds.lo+(lower (cached t h) (tail.map (cached t)):ℚ)/unit)

attribute [local irreducible] supports packet in
theorem all_supports : supports.toList.all (fun (t,v)=>t.bound v)=true := by
  have tail : (supports.toList.drop 1).all (fun (t,v)=>t.bound v)=true := by native_decide
  have decomp : supports.toList=packet supports 0::supports.toList.drop 1 := by native_decide
  conv_lhs => rw [decomp]
  simp only [List.all_cons,Bool.and_eq_true_iff]
  exact ⟨representative.2.2.2.2.2.2.2,tail⟩

def routeCheckAt (i k : Nat) (o : Option (List Int)) : Bool :=
  match o with
  | some w => DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.remaining w i && decide (k < policies.size) && book (plan k) w
  | none => false

private theorem routeCheckAt_book {i k : Nat} {w : List Int} {o : Option (List Int)}
    (hit : o = some w) (hc : routeCheckAt i k o = true) : book (plan k) w = true := by
  rw [hit] at hc
  exact (Bool.and_eq_true_iff.mp hc).2

theorem all_routeCheck_eq (W : List (List Int))
    (hroutes : routes.all (fun p => routeCheckAt p.1 p.2 W[p.1]?) = true) :
    routes.all (fun (i,k)=>match W[i]? with
      | some w=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.remaining w i && decide (k<policies.size) && book (plan k) w
      | none=>false)=true := by
  apply List.all_eq_true.mpr
  intro ⟨i, k⟩ hm
  have hrc : routeCheckAt i k W[i]? = true := List.all_eq_true.mp hroutes (i, k) hm
  dsimp only
  cases h : W[i]? <;> (rw [h] at hrc; exact hrc)

private theorem source_core : routes.length=313 ∧ (routes.map Prod.fst).Nodup ∧
    (routes.filter (fun x=>decide (codeAt x.1=5))).length=96 ∧
    (routes.filter (fun x=>decide (codeAt x.1=8))).length=197 ∧
    (routes.filter (fun x=>decide (codeAt x.1=10))).length=19 ∧
    (routes.filter (fun x=>decide (codeAt x.1=12))).length=1 ∧
    routes.all (fun p => routeCheckAt p.1 p.2 words[p.1]?) = true := by native_decide

theorem source : routes.length=313 ∧ (routes.map Prod.fst).Nodup ∧
    (routes.filter (fun x=>decide (codeAt x.1=5))).length=96 ∧
    (routes.filter (fun x=>decide (codeAt x.1=8))).length=197 ∧
    (routes.filter (fun x=>decide (codeAt x.1=10))).length=19 ∧
    (routes.filter (fun x=>decide (codeAt x.1=12))).length=1 ∧ routes.all (fun (i,k)=>match words[i]? with
    | some w=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.remaining w i && decide (k<policies.size) && book (plan k) w
    | none=>false)=true :=
  ⟨source_core.1, source_core.2.1, source_core.2.2.1, source_core.2.2.2.1,
    source_core.2.2.2.2.1, source_core.2.2.2.2.2.1, all_routeCheck_eq words source_core.2.2.2.2.2.2⟩

theorem same {t : Policy} {s : Step} (ok : «matches» t s=true) : cached t s=DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fareAt t.price s := by
  cases h : pool[location t s]? with
  | none=>simp [«matches»,h] at ok
  | some x=>
    obtain ⟨k,z⟩ := x
    have eq : sign t s=sign (plan k) z := of_decide_eq_true (by simpa [«matches»,h] using ok)
    have sem := DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse.equal_fares_at t.price (plan k).price (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    simpa [cached,tables,h] using sem.symm

theorem excludes {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    {i : Nat} (hit : words[i]?=some T.word) (past : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true)
    (t : Policy) (fund : book t T.word=true) : False := by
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
      exact DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.holds_at t.price T L coarse cap outer geometry _ _ (bins _) (bins _)
    have low := paid_lap_for (rate t.price) ring (cached t) idx step tail perm link priceAt
    have high := upper supports all_supports T L cap hit past t ready charts
    have num : (ceilingAt supports t T.word:ℝ)<2*(price:ℝ)*(piBounds.lo:ℝ)+(lower (cached t step) (tail.map (cached t)):ℝ)/unit := by exact_mod_cast margin
    norm_num [price] at low num
    linarith only [low,high,num,pi_contains.1]

def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.remaining w i && !(routes.any (fun p=>decide (p.1=i)))
theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (was : DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.remaining T.word i=true) : remaining T.word i=true := by
  apply Bool.and_eq_true_iff.mpr ⟨was,?_⟩
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro bought
  obtain ⟨⟨j,k⟩,m,sameIndex⟩ := List.any_eq_true.mp bought
  have eq : j=i := of_decide_eq_true sameIndex
  subst j
  have sourceCell : routeCheckAt i k words[i]? = true := List.all_eq_true.mp source_core.2.2.2.2.2.2 (i,k) m
  have past := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp was).1).1).1).1
  exact excludes T L coarse cap hit past (plan k) (routeCheckAt_book hit sourceCell)
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
