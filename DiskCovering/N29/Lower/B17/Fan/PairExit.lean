module

public import DiskCovering.N29.Lower.B17.Fan.PairTariff
meta import DiskCovering.N29.Lower.B17.Fan.PairTariff
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
open DiskCovering.Exact.Certificate
def singleRates : Array Int := #[-23100000, -36836596, -46200000, -57911771, -57911771, -66611276, -73302126, -71868648, -73302126]
def pairPayload : CompactStream.Payload := ⟨81, String.intercalate "" [
    "0RdA(92):p9UUDV05U)w1qA:A9+&qJW9vKELf$[jR@5SXnuLc^YGvCM+ar883dPQuAx_LVs8%my(%)xUuOC1baT@1~,61N&3q4xxrT&gQIx4mYC#J3o(@AZ!",
    "sfNPp/c.6aj5x3sy2pB2F6UFVo6/5BQu)0n0A4((0seu6yBqyL/=lei@la0n#m_b#8WQyYL-vgknL#?*Qmq1mb_3.pw,/xr1r+2e1(UCCIrcd8F9i_P0gG"
  ]⟩
def wordCutsPayload : CompactStream.Payload := ⟨274, String.intercalate "" [
    "00C1&0RRG$5fB3cQ&JKV0006c?p?ktzRJbQefum2iu.y[]3G9f=4~$P,[_/.554.$68roCi;#Q@zvB0E70xf$.4JRj=A/c*$a9=tte4-F]qQfoujB32?;x6F",
    ":8tqrKV=IX.VWoyAH9hE(I392[jq4NAKtIy5g+8IfC;l1]D5MdujB/li(ewkoc6v..n0vvr]wK6leZ^6S/GNNrz.:(Wq&L92CMmC%LggTsmll]VI)fkK4]H3",
    ",9Bj5m90K#]+K-JHT?J()T]boj+&fwl+n]v[jqtgbo(^[HkA7^J37;+:@/x@eV;f8%6*==pW1z&.Fox8)I4?7G1[cZZx%aIc.tjy!TBA$?mspG6;0DqRE1p.",
    "RyiS8(iM.M(mRD]6]U9y]4MzIN.%:nG!&4~Ne!?1+Zsb[BsTbvaw!eJkld0(Oe8lZL/!0x7;A^h5eB40Iz&OqL]O0ti4hc_k6pw?5g$8.5+omYLKKMzNRWvl",
    "2=)hDB7a1Q@DG,AiT@e3]UU$lDOO0Igo-(trDY.O(kWU.04;s"
  ]⟩
def pairRates : Array Int := pairPayload.decode.getD #[]
def wordCuts : Array (Nat × Nat) :=
  let flat := (wordCutsPayload.decode.getD #[]).map Int.toNat
  Array.ofFn (n := 137) fun i => (flat[2*i.val]!, flat[2*i.val+1]!)
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
open DiskCovering.N29.Lower.B17.B17Unit22 (contains_index words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine

def savedOne (k : Nat) := singleRates[k]?.getD 0
def savedTwo (i j : Nat) := pairRates[9*i+j]?.getD 0
theorem stored : (∀ i : Fin 9,savedOne i.val=single i.val) ∧
    (∀ i j : Fin 9,savedTwo i.val j.val=double i.val j.val) := by native_decide

def orderedRuns (w : List Int) (k : Nat) := (runs w).drop k++(runs w).take k
def earns : List Step→Int
  | [] => 0
  | [a] => savedOne a.table
  | a::b::t => savedTwo a.table b.table+earns t
def joins : List Step→Bool
  | [] | [_] => true
  | a::b::t => decide (a.last=b.first) && joins t

def certificate (w : List Int) (k : Nat) :=
  let xs := orderedRuns w k
  (insideCheck w && xs.all (stepOK w)) &&
    decide ((xs.flatMap slots).Perm (1::ordinary) ∧ joins xs=true ∧
      upper+881/10000<2*price*(31415/10000)+(earns xs:ℚ)/unit)

theorem certificates : wordCuts.size=137 ∧ (wordCuts.toList.map Prod.fst).Nodup ∧
    wordCuts.all (fun item => match words.toArray[item.1]? with
      | none => false
      | some w => DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine.remaining w item.1 && certificate w item.2)=true := by native_decide

private theorem price_sum {p : Nat→Point} {w : List Int} (idx : Fin 17→Fin 32)
    (pay : ∀ s : Step,stepOK w s=true → (value (costs s.table) (idx (owner s.first)) (idx (owner s.last)):ℝ)≤
        (unit:ℝ)*charge w p s) :
    ∀ xs : List Step,xs.all (stepOK w)=true → joins xs=true → (earns xs:ℝ)≤(unit:ℝ)*(xs.map (charge w p)).sum
  | [],_,_ => by simp [earns]
  | [s],good,_ => by
    have ok := List.all_eq_true.mp good s (by simp)
    have lt : s.table<9 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    have fixed := stored.1 ⟨s.table,lt⟩
    have e := single_le s.table (idx (owner s.first)) (idx (owner s.last))
    simp only [earns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change (savedOne s.table:ℝ)≤_
    rw [fixed]
    exact (show (single s.table:ℝ)≤_ by exact_mod_cast e).trans (pay s ok)
  | s::t::xs,good,chain => by
    have gi := List.all_eq_true.mp good
    have S := gi s (by simp)
    have T := gi t (by simp)
    have sh : s.table<9 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp S).1).2
    have th : t.table<9 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp T).1).2
    obtain ⟨same,linked⟩ := Bool.and_eq_true_iff.mp chain
    have v : s.last=t.first := of_decide_eq_true same
    have fixed := stored.2 ⟨s.table,sh⟩ ⟨t.table,th⟩
    have joint := double_le s.table t.table (idx (owner s.first)) (idx (owner s.last)) (idx (owner t.last))
    have e : (double s.table t.table:ℝ)≤
      (value (costs s.table) (idx (owner s.first)) (idx (owner s.last)):ℝ)+
      (value (costs t.table) (idx (owner t.first)) (idx (owner t.last)):ℝ) := by
      rw [←v];exact_mod_cast joint
    have tail := price_sum idx pay xs (List.all_eq_true.mpr (fun x xm => gi x (by simp [xm]))) linked
    simp only [earns,fixed,Int.cast_add,List.map_cons,List.sum_cons,mul_add]
    linarith only [e,pay s S,pay t T,tail]

theorem excludes {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} {i k : Nat}
    (hit : words[i]?=some w) (live : needsFan w i=true) (proof : certificate w k=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) : False := by
  let p := scaled d label
  let xs := orderedRuns w k
  unfold certificate at proof
  obtain ⟨one,other⟩ := Bool.and_eq_true_iff.mp proof
  obtain ⟨center,shapes⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨perm,touch,rates⟩ := of_decide_eq_true other
  have rows := outer_rows_of_original hit live
  have D := from_original w freq L.covering cap H (Bool.and_eq_true_iff.mp rows).1 real
  obtain ⟨idx,within⟩ := owner_bins D L coarse 31
  have paid := price_sum (p:=p) (w:=w) idx (fun s ok => word_step hit live L freq coarse cap order H real ok
    (idx (owner s.first)) (idx (owner s.last)) (within _) (within _)) xs shapes touch
  have signed := exact_ledger D xs perm
  have upper' := inside_bound center L freq cap real
  change upper+881/10000<2*price*(31415/10000)+(earns xs:ℚ)/unit at rates
  have strict := (Rat.cast_lt (K:=ℝ)).mpr rates
  push_cast at strict
  have πlo := mul_le_mul_of_nonneg_left (show (31415/10000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d4])
    (show 0≤2*(price:ℝ) by norm_num [price])
  have ν : (earns xs:ℝ)/(unit:ℝ)≤(xs.map (charge w p)).sum :=
    (div_le_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr (by simpa only [mul_comm] using paid)
  linarith only [signed,upper',strict,πlo,ν]

def named (i : Nat) := wordCuts.toList.any fun v => decide (v.1=i)

def namedIndices : Std.HashSet Nat := Std.HashSet.ofList (wordCuts.toList.map fun v => v.1)
def namedByIndex (i : Nat) : Bool := namedIndices.contains i

@[csimp] theorem named_eq_index : named=namedByIndex := by
  funext i
  exact (contains_index Prod.fst wordCuts.toList i).symm
def remaining (w : List Int) (i : Nat) := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine.remaining w i && !named i

theorem counts : (words.zipIdx.filter (fun v => remaining v.1 v.2)).length=2872 ∧
    (words.zipIdx.filter (fun v => remaining v.1 v.2 || DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine.isRadial v.1 v.2)).length=2876 := by native_decide

theorem original_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int}
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (mem : w∈words) (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) :
    ∃ i,words[i]?=some w ∧ (remaining w i=true ∨ (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine.isRadial w i=true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,plain | special⟩ := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine.classified_original L freq coarse cap mem order H real
  · have outside : named i=false := by
      by_contra bad
      have yes : named i=true := by cases e : named i <;> simp_all
      obtain ⟨q,member,qi⟩ := List.any_eq_true.mp yes
      have eq : q.1=i := of_decide_eq_true qi
      have all : wordCuts.toList.all (fun item => match words.toArray[item.1]? with
        | none => false
        | some v => DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine.remaining v item.1 && certificate v item.2)=true := by simpa using certificates.2.2
      have ok := List.all_eq_true.mp all q member
      simp only [eq,List.getElem?_toArray,hit] at ok
      exact excludes hit (by simp [needsFan,plain]) (Bool.and_eq_true_iff.mp ok).2 L freq coarse cap order H real
    exact ⟨i,hit,Or.inl (by simp [remaining,plain,outside])⟩
  · exact ⟨i,hit,Or.inr special⟩

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
