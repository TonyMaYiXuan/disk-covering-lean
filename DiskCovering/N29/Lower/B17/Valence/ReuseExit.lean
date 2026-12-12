module

public import DiskCovering.N29.Lower.B17.Valence.ReuseData
meta import DiskCovering.N29.Lower.B17.Valence.ReuseData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse
open DiskCovering.N29.Lower.B17.B17Unit22 (codeAt words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanCentral Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanFine Fan.B17Unit22.FanSample Exact.Interval.ScalarTrigInterval
open DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample

def prices : Array (Matrix 31) := pool.map DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fare
def location (s : Step) := pool.toList.findIdx fun t=>decide (signature s=signature t)
def cached (s : Step) : Matrix 31 := prices[location s]?.getD (matrix 31 #[] 0)
def «matches» (s : Step) := (pool[location s]?).any fun t=>decide (signature s=signature t)
def book (w : List Int) := match runs w with
  | []=>false
  | h::tail=>(insideCheck w && outerRows w) && fits w &&
    (h::tail).all (fun s=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.inputsAt w s && «matches» s) && decide (
      joined h.last tail h.first ∧ ((h::tail).flatMap slots).Perm (1::ordinary) ∧
      sourceCeiling+221/10000<2*(price:ℚ)*piBounds.lo+(lower (cached h) (tail.map cached):ℚ)/unit)

theorem source : selected.length=145 ∧ selected.Nodup ∧
    (selected.filter (fun i=>decide (codeAt i=5))).length=85 ∧ (selected.filter (fun i=>decide (codeAt i=8))).length=60 ∧
    (selected.all fun i=>match words[i]? with | some w=>DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.remaining w i && book w | none=>false)=true := by native_decide

theorem identical {s : Step} (verified : «matches» s=true) : cached s=DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fare s := by
  cases val : pool[location s]? with
  | none=>simp [«matches»,val] at verified
  | some t=>
    have eq : signature s=signature t := of_decide_eq_true (by simpa [«matches»,val] using verified)
    simpa [cached,prices,val] using (equal_fares eq).symm

theorem excludes {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    {i : Nat} (hit : words[i]?=some T.word) (past : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true)
    (costs : book T.word=true) : False := by
  cases split : runs T.word with
  | nil=>simp [book,split] at costs
  | cons h tail=>
    simp only [book,split] at costs
    obtain ⟨three,arithmetic⟩ := Bool.and_eq_true_iff.mp costs
    obtain ⟨two,segments⟩ := Bool.and_eq_true_iff.mp three
    obtain ⟨one,charts⟩ := Bool.and_eq_true_iff.mp two
    obtain ⟨inside,outer⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨link,perms,margin⟩ := of_decide_eq_true arithmetic
    have ring := DiskCovering.N29.Lower.B17.B17Unit22.TipChain.from_original T.word D.incidences.recurs L.covering cap T.arcs (Bool.and_eq_true_iff.mp outer).1 T.faces_mem
    obtain ⟨idx,bins⟩ := owner_bins ring L coarse 31
    have each (s : Step) (m : s∈h::tail) :
        (value (cached s) (idx (owner s.first)) (idx (owner s.last)):ℝ)≤(unit:ℝ)*segment (rate atNode) T.word (scaled d T.label) s := by
      obtain ⟨actual,same⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp segments s m)
      rw [identical same]
      exact DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.holds_for T L coarse cap outer actual _ _ (bins _) (bins _)
    have lap := paid_lap_for (rate atNode) ring cached idx h tail perms link each
    have upper := central T L cap hit past inside charts
    have bound : (sourceCeiling:ℝ)+221/10000<2*(price:ℝ)*(piBounds.lo:ℝ)+(lower (cached h) (tail.map cached):ℝ)/unit := by
      have cast := (Rat.cast_lt (K:=ℝ)).mpr margin
      push_cast at cast
      exact cast
    norm_num [price] at lap bound
    linarith only [lap,upper,bound,pi_contains.1]

def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.remaining w i && decide (i∉selected)
theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    {i : Nat} (hit : words[i]?=some T.word) (was : DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.remaining T.word i=true) : remaining T.word i=true := by
  apply Bool.and_eq_true_iff.mpr ⟨was,decide_eq_true ?_⟩
  intro mem
  have data := List.all_eq_true.mp source.2.2.2.2 i mem
  rw [hit] at data
  have past := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp was).1).1
  exact excludes T L coarse cap hit past (Bool.and_eq_true_iff.mp data).2

end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse
