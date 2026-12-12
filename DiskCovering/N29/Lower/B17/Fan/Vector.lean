module

public import DiskCovering.N29.Lower.B17.Fan.PairExit

@[expose] public section

/-! The nine validated fan matrices are shared unchanged by all words.
A 32-entry row vector propagates the price of the actual terminal owner
of a path, with the same radius index on both sides of each joined edge. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector
open DiskCovering.N29.Lower.B17.B17Unit22 (upperBound words)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords

abbrev State := Vector Int 32
def advance (v : State) (k : Nat) : State := Vector.ofFn fun b => meet (fun a => v.get a+value (costs k) a b)
def start : State := Vector.replicate 32 0
def propagate (v : State) (xs : List Step) := xs.foldl (fun value s => advance value s.table) v
def floor (xs : List Step) := meet (propagate start xs).get

theorem advance_le (v : State) (k : Nat) (a b : Fin 32) : (advance v k).get b≤v.get a+value (costs k) a b := by
  change (Vector.ofFn (fun i => meet (fun j => v.get j+value (costs k) j i)))[b.val]≤_
  rw [Vector.getElem_ofFn]
  exact meet_le (fun j => v.get j+value (costs k) j b) a

private theorem chain_le {p : Nat→Point} {w : List Int} (idx : Fin 17→Fin 32)
    (pay : ∀ s : Step,stepOK w s=true → (value (costs s.table) (idx (owner s.first)) (idx (owner s.last)):ℝ)≤
      (unit:ℝ)*charge w p s) (xs : List Step) (v : State) (a b : Nat) (valid : xs.all (stepOK w)=true) (glue : joined a xs b) :
    ((propagate v xs).get (idx (owner b)):ℝ)≤(v.get (idx (owner a)):ℝ)+(unit:ℝ)*(xs.map (charge w p)).sum := by
  induction xs generalizing v a with
  | nil =>
    have e : a=b := glue
    simp [propagate,e]
  | cons s ss ih =>
    obtain ⟨src,tail⟩ := glue
    have funded := pay s (List.all_eq_true.mp valid s (by simp))
    have tailPay := ih (advance v s.table) s.last
      (List.all_eq_true.mpr (fun q member => List.all_eq_true.mp valid q (by simp [member]))) tail
    have one : ((advance v s.table).get (idx (owner s.last)):ℝ)≤(v.get (idx (owner s.first)):ℝ)+
        (value (costs s.table) (idx (owner s.first)) (idx (owner s.last)):ℝ) := by
      rw [←Int.cast_add]
      exact Int.cast_le.mpr (advance_le v s.table (idx (owner s.first)) (idx (owner s.last)))
    rw [src] at one funded
    rw [propagate, List.foldl_cons, ←propagate, List.map_cons, List.sum_cons, mul_add]
    exact tailPay.trans (by
      calc
        _ ≤ ((v.get (idx (owner a)) : ℝ) + (value (costs s.table) (idx (owner a)) (idx (owner s.last)) : ℝ)) +
            (unit:ℝ)*(ss.map (charge w p)).sum := add_le_add one le_rfl
        _ ≤ ((v.get (idx (owner a)) : ℝ) + (unit:ℝ)*charge w p s) +
            (unit:ℝ)*(ss.map (charge w p)).sum := add_le_add (add_le_add le_rfl funded) le_rfl
        _ = _ := add_assoc _ _ _)

def certificateAt (tolerance : ℚ) (w : List Int) (k : Nat) :=
  let xs := orderedRuns w k
  let v := (xs.headD default).first
  (insideCheck w && xs.all (stepOK w)) &&
    decide ((xs.flatMap slots).Perm (1::ordinary) ∧ joined v xs v ∧
     upper+tolerance<2*price*(31415/10000)+(floor xs:ℚ)/unit)

def certificate := certificateAt (881/10000)

theorem excludes_at {tolerance : ℚ} {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} {i k : Nat} (hit : words[i]?=some w)
    (live : needsFan w i=true) (receipt : certificateAt tolerance w k=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) (inside : insideCheck w=true →
      interior w (scaled d label)<(upper:ℝ)+(tolerance:ℝ)) : False := by
  let p := scaled d label
  let xs := orderedRuns w k
  let anchor := (xs.headD default).first
  unfold certificateAt at receipt
  obtain ⟨one,other⟩ := Bool.and_eq_true_iff.mp receipt
  obtain ⟨center,shapes⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨perm,join,margin⟩ := of_decide_eq_true other
  have rows := outer_rows_of_original hit live
  have D := from_original w freq L.covering cap H (Bool.and_eq_true_iff.mp rows).1 real
  obtain ⟨idx,within⟩ := owner_bins D L coarse 31
  have paid := chain_le (p:=p) (w:=w) idx (fun s ok => word_step hit live L freq coarse cap order H real ok _ _ (within _) (within _))
      xs start anchor anchor shapes join
  have low : (floor xs:ℝ)≤((propagate start xs).get (idx (owner anchor)):ℝ) :=
    Int.cast_le.mpr (meet_le (propagate start xs).get (idx (owner anchor)))
  have U : (floor xs:ℝ)/(unit:ℝ)≤(xs.map (charge w p)).sum := by
    apply (div_le_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr
    have zero : start.get (idx (owner anchor))=0 := Vector.getElem_replicate _
    simp only [zero,Int.cast_zero,zero_add] at paid
    simpa only [mul_comm] using low.trans paid
  have exactSum := exact_ledger D xs perm
  have upperBound := inside center
  change upper+tolerance<2*price*(31415/10000)+(floor xs:ℚ)/unit at margin
  have strict := (Rat.cast_lt (K:=ℝ)).mpr margin
  push_cast at strict
  have πlo := mul_le_mul_of_nonneg_left (show (31415/10000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d4])
    (show 0≤2*(price:ℝ) by norm_num [price])
  linarith only [exactSum,upperBound,U,strict,πlo]

theorem excludes {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} {i k : Nat} (hit : words[i]?=some w)
    (live : needsFan w i=true) (receipt : certificate w k=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) : False :=
  excludes_at hit live receipt L freq coarse cap order H real (fun inside => by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using inside_bound inside L freq cap real)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanVector
