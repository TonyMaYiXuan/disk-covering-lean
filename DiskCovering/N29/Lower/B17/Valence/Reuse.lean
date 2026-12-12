module

public import DiskCovering.N29.Lower.B17.Valence.PaidExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanCentral Fan.B17Unit22.FanScalar Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanFine Fan.B17Unit22.FanSample Exact.Interval.ScalarTrigInterval
open DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample

def signature (s : Step) := (atNode (17+s.shell),(slots s).map fun j=>decide (j=1))
def edges (z : Option Pack) (j : Nat) := match z with | none=>Fan.B17Unit22.FanFine.rates j | some t=>t.edge j

private theorem edgeAt (z : Option Pack) (j : Nat) : edges z j=edges z (if j=1 then 1 else 2) := by
  cases z with
  | none=>by_cases h : j=1 <;> simp [edges,Fan.B17Unit22.FanFine.rates,h]
  | some t=>rfl

private theorem estimates {s t : Step} (z : Option Pack)
    (ids : (slots s).map (fun j=>decide (j=1))=(slots t).map (fun j=>decide (j=1))) (a b : Fin 32) :
    Fan.B17Unit22.FanCoarse.estimateFor (edges z) s a b=Fan.B17Unit22.FanCoarse.estimateFor (edges z) t a b := by
  let norm : Bool→Matrix 31 := fun x=>edges z (if x then 1 else 2)
  have seq (l : List Nat) : l.map (edges z)=(l.map (fun j=>decide (j=1))).map norm := by
    rw [List.map_map];apply List.map_congr_left;intro j _
    simpa only [norm,Function.comp_def,decide_eq_true_eq] using edgeAt z j
  let run (ms : List (Matrix 31)) := match ms with | []=>0 | m::ls=>value (accumulate m ls) a b
  have eq (v : Step) : Fan.B17Unit22.FanCoarse.estimateFor (edges z) v a b=run ((slots v).map (edges z)) := by
    cases h : slots v with | nil=>simp [Fan.B17Unit22.FanCoarse.estimateFor,h,run] | cons j js=>simp [Fan.B17Unit22.FanCoarse.estimateFor,h,run]
  rw [eq,eq,seq,seq,ids]

attribute [local irreducible] DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.lookup DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.packets Fan.B17Unit22.FanFine.rates Fan.B17Unit22.FanCoarse.estimateFor Fan.B17Unit22.FanPort.sharpMatrix in
theorem equal_fares_at (μ ν : Nat→Int) {s t : Step} (c : μ (17+s.shell)=ν (17+t.shell))
    (f : (slots s).map (fun j=>decide (j=1))=(slots t).map (fun j=>decide (j=1))) : DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fareAt μ s=DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fareAt ν t := by
  have pick : DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.lookup μ s=DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.lookup ν t := by simp only [DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.lookup,c]
  unfold DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fareAt
  rw [pick]
  generalize DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.lookup ν t = z
  let edge : Nat→Matrix 31 := match z with | none => Fan.B17Unit22.FanFine.rates | some packet => packet.edge
  let port : Matrix 31 := match z with | none => Fan.B17Unit22.FanPort.sharpMatrix | some packet => packet.port
  have row (a b : Fin 32) : Fan.B17Unit22.FanCoarse.estimateFor edge s a b=Fan.B17Unit22.FanCoarse.estimateFor edge t a b := by
    cases z
    · exact estimates none f a b
    · rename_i packet
      exact estimates (some packet) f a b
  unfold full
  refine congrArg (Vector.ofFn (n:=32)) ?_
  funext a
  refine congrArg (Vector.ofFn (n:=32)) ?_
  funext b
  exact congrArg (fun x : Int=>max x (value port a b)) (row a b)

theorem equal_fares {s t : Step} (id : signature s=signature t) : DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fare s=DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Paid.fare t :=
  equal_fares_at atNode atNode (congrArg Prod.fst id) (congrArg Prod.snd id)

def noAnchor (s : Payment) := {s with c:=0}
def target (s : Payment) := noAnchor (shifted atNode s (radiusCap s))
def sourceShapes := (currentRows sourceWord).map target
def fits (w : List Int) := (currentRows w).all (fun s=>decide (target s∈sourceShapes)) && decide (
    ((currentStars w).map (fun s=>atNode s.center)).sum=0 ∧
    (gammaFor (currentRows w)).all (fun x=>decide (atNode x.1=0))=true ∧
    ((currentRows w).map (fun s=>upperFace atNode s (radiusCap s))).sum-
      (18668+12132)*(2*piBounds.lo)/100000≤sourceCeiling+221/10000)

theorem retarget (s : Payment) : checksAt 8 (noAnchor s)=checksAt 8 s := by
  simp only [checksAt,noAnchor,Fan.B17Unit22.FanWords.same_walk]; rfl

attribute [local irreducible] words currentRows currentStars gammaFor sourceWord atNode upperFace checksAt in
set_option maxHeartbeats 550000 in
theorem central {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {i : Nat} (hit : words[i]?=some T.word) (past : DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true)
    (inside : insideCheck T.word=true) (shapes : fits T.word=true) :
    adjusted (rate atNode) T.word (scaled d T.label)≤(sourceCeiling:ℝ)+221/10000 := by
  let p := scaled d T.label
  have ledger := sound (rate atNode) T L cap inside (DiskCovering.N29.Lower.B17.B17Unit22.OuterStar.original T L cap hit past)
  obtain ⟨real,arithmetic⟩ := Bool.and_eq_true_iff.mp shapes
  obtain ⟨total,zeros,last⟩ := of_decide_eq_true arithmetic
  have z : owners (rate atNode) T.word p=0 :=
    zero_owner_sum _ _ (fun x m=>of_decide_eq_true (List.all_eq_true.mp zeros x m))
  have a : starTotal (rate atNode) T.word=0 := by unfold starTotal;rw [convert_star_totals,total];norm_num
  let upper (s : Payment) := upperFace atNode s (radiusCap s)
  have prices := sum_face_le (currentRows T.word) (centerCost (rate atNode) p) upper (by
    intro s ms
    have ht : target s∈sourceShapes := of_decide_eq_true (List.all_eq_true.mp real s ms)
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp ht
    have same := congrArg (checksAt 8) eq
    simp only [target,retarget] at same
    have check := same.symm.trans (List.all_eq_true.mp charts v mv)
    have geometry := s.actual_chart L D.incidences.recurs cap T.faces_mem ((of_decide_eq_true (Bool.and_eq_true_iff.mp inside).1).1 s ms)
    exact shifted_upper atNode p s _ (current_checks T.word ms) check geometry)
  unfold ceiling at ledger
  rw [a,z,zero_mul,add_zero,add_zero] at ledger
  have bound : (((currentRows T.word).map upper).sum:ℝ)-(18668+12132)*(2*(piBounds.lo:ℝ))/100000≤(sourceCeiling:ℝ)+221/10000 := by
    have cast := (Rat.cast_le (K:=ℝ)).mpr last
    push_cast at cast
    rw [Rat.cast_list_sum]
    exact cast
  linarith only [ledger,prices,bound,pi_contains.1]
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Reuse
