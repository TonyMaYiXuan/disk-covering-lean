module

public import DiskCovering.N29.Lower.B15.Four.Network
meta import DiskCovering.N29.Lower.B15.Four.Network

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id gAt price table)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame O)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full)
open DiskCovering.Energy.Graph (edgeNetwork weightedEnergy)
open DiskCovering.Energy DiskCovering.Energy.Graph
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain (low scale)
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.Net (mask mode ordered_phases whole_circle)
open scoped BigOperators
noncomputable section

def graph {α : Type*} [Fintype α] (e : α→Node×Node) (w : α→ℤ) (i j : Node) : ℤ :=
  ∑ k,if (e k).1≠(e k).2 then (if (e k).1=i ∧ (e k).2=j then w k else 0)+
    (if (e k).1=j ∧ (e k).2=i then w k else 0) else 0
theorem graph_cast {α : Type*} [Fintype α] (e : α→Node×Node) (w : α→ℤ) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix (graph e w)=edgeNetwork e (fun k=>(w k:ℝ)) := by
  funext i j
  unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix graph edgeNetwork
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases loop : (e k).1=(e k).2
  · simp [loop]
  · by_cases forward : (e k).1=i ∧ (e k).2=j <;>
      by_cases backward : (e k).1=j ∧ (e k).2=i <;> simp [loop,forward,backward]

def money (j : J) (e : Edge) : ℤ := (((weights.get j).get e*scale):ℕ)
def pivots := (List.range 70).reverse.map (·+15)
def input (j : J) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph (edge j) (money j))
def terminal (j : J) := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=85) pivots (input j)).getD #[]
def keep (a : Array (Array ℤ)) (p : BoundaryPair) := if p.1<p.2 then (a.getD p.1.val #[]).getD p.2.val 0 else 0
def limit (j : J) : ℚ := (∑ e : Edge,(money j e:ℚ))*Root.cap^2
def cert (j : J) (a : Array (Array ℤ)) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 85 where
  boundary := 15
  pivots := pivots
  input := input j
  output := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph boundary (keep a))
instance (t : Triple) : Decidable (central t) := by
  unfold central
  infer_instance

instance (t : Triple) : Decidable (outer t) := by
  unfold outer
  infer_instance

def checked (j : J) : Bool :=
  let a:=terminal j
  decide (∀ h,central (table j h) ∨ outer (table j h)) &&
  (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 70 (cert j a) &&
   decide ((∀ p,0≤keep a p) ∧ ∀ u v : O,limit j+1≤∑ p : BoundaryPair,
      2*(keep a p:ℚ)*low (mode p) (mask p u) (mask p v)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem first : checked 0=true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem remaining_rows : ∀ i : Fin 5, checked i.succ = true := by native_decide

/-- Both shell parities of each of the three exceptional four-deep disks. -/
theorem all_six (j : J) : checked j = true :=
  Fin.cases first remaining_rows j

open scoped Classical

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem exclude {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (j : J) («matches» : Matches C j) (ok : checked j=true) : False := by
  let a:=terminal j
  unfold checked at ok
  obtain ⟨source,next⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨network,price⟩:=Bool.and_eq_true_iff.mp next
  obtain ⟨positive,pos⟩:=of_decide_eq_true price
  obtain ⟨z,qa,_,rods⟩:=physical C M j «matches» (of_decide_eq_true source)
  change DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 70 (cert j a)=true at network
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at network
  have cut:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (cert j a) network z z (fun _ _ => rfl)
  have bound : weightedEnergy boundary (fun p=>(keep a p:ℝ)) z≤weightedEnergy (edge j) (fun e=>(money j e:ℝ)) z := by
    simpa only [cert,input,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,graph_cast,networkEnergy_edgeNetwork] using cut
  have pay : weightedEnergy (edge j) (fun e=>(money j e:ℝ)) z≤(limit j:ℝ) := by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ M.covering.1 cap 2))
    unfold money;positivity
  have high:=bound.trans pay
  change (∑ p : BoundaryPair,(keep a p:ℝ)*sqDist (z (anchorId p.1)) (z (anchorId p.2)))≤_ at high
  simp only [qa] at high
  obtain ⟨u,phase⟩:=ordered_phases U.order
  have low:=whole_circle (keep a) (limit j) positive (fun p hp=>by simp [keep,hp]) pos
    U.order.degree_one (fun i=>⟨U.order.nonnegative i,U.order.capped i⟩) U.anchor phase
  exact low.not_ge high

variable {m : ℕ} {v o : Fin m→Fin n}
def Residual {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (_T : Frame m) : Prop :=
  have _ := hb
  ∀ _ : m=10,∃ (idx : Id) (U : Placement (gAt idx) r),DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.price idx=(-1) ∧ Nonempty (Drawing D Q U) ∧
    ∀ h : idx=59,∀ C : Drawing D Q (h ▸ U),¬Matches C 0 ∧ ∀ j,checked j=true → ¬Matches C j

theorem residual {A : Full D Q v o} {hb : (positiveOwners d).card=15} {T : Frame m}
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (src : Original (hb:=hb) A T) :
    Residual (hb:=hb) A T := by
  intro size
  obtain ⟨idx,U,rest,draw⟩:=src size
  refine ⟨idx,U,rest,draw,?_⟩
  rintro rfl C
  exact ⟨fun «matches»=>exclude C M cap 0 «matches» first,fun j ok «matches»=>exclude C M cap j «matches» ok⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten
