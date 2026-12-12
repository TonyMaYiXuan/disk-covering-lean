module

public import DiskCovering.N29.Lower.B18.EarOrder
public import DiskCovering.N29.Lower.B18.EarKeys
meta import DiskCovering.N29.Lower.B18.EarOrder
meta import DiskCovering.N29.Lower.B18.EarKeys

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord

def base (B : Finset (Fin 9)) (j : Fin 9) : List ℕ :=
  (List.range (live B).card).filter fun k => decide (advance B j k∈B)
def bits (v : List ℕ) : ℕ := (v.map (fun i => 2^i)).sum
def mirror (p k : ℕ) (i : ℕ) : ℕ := (k+p-1-i)%p
def accepts (B : Finset (Fin 9)) (j : Fin 9) (k : ℕ) : Bool :=
  let I := base B j
  actualKeys.contains (k,bits I) || actualKeys.contains (k,bits (I.map (mirror (live B).card k)))

private def keyCheck (B : Finset (Fin 9)) : Bool :=
  !(decide (∀ i ∈ B, slot i 1 ∉ B) && decide (0 < B.card)) ||
    (List.finRange 9).all fun j =>
      !decide (j ∈ live B) ||
        (List.finRange 5).all fun k =>
          !(decide (2 ≤ k.val) && decide (2*k.val ≤ (live B).card) &&
            (decide (1 < B.card) || decide (k.val = 2))) || accepts B j k.val

private theorem keyCheck_true : ∀ B : Finset (Fin 9), keyCheck B = true := by
  native_decide

theorem covers_keys : ∀ B : Finset (Fin 9),(∀ i∈B,slot i 1∉B) → 0<B.card →
    ∀ j∈live B,∀ k : Fin 5,2≤k.val → 2*k.val≤(live B).card →
      (1<B.card ∨ k.val=2) → accepts B j k.val=true := by
  intro B sep nonempty j liveAt k atLeast fits size
  have casesB := keyCheck_true B
  simp only [keyCheck, decide_eq_true sep, decide_eq_true nonempty, Bool.and_self,
    Bool.not_true, Bool.false_or] at casesB
  have casesJ := List.all_eq_true.mp casesB j (List.mem_finRange j)
  simp only [decide_eq_true liveAt, Bool.not_true, Bool.false_or] at casesJ
  have key := List.all_eq_true.mp casesJ k (List.mem_finRange k)
  have more : (decide (1 < B.card) || decide (k.val = 2)) = true := by
    rcases size with more | two
    · simp only [decide_eq_true more, Bool.true_or]
    · simp only [decide_eq_true two, Bool.or_true]
  simpa only [decide_eq_true atLeast, decide_eq_true fits, more, Bool.and_self,
    Bool.not_true, Bool.false_or] using key

open scoped Classical
noncomputable section
def Addressed {n : ℕ} (F : FaceSet n) (v : Fin 9→Fin n) (x y : Fin n) : Prop :=
  let B := earStarts F v
  let k := (starOnly F x y).card
  ∃ i∈live B,(∀ j∈live B,coreFace B v j (if j∈coreArc B i k then x else y)∈F) ∧
    ({x,y,v i}:Finset (Fin n))∈F ∧ ({x,y,v (advance B i k)}:Finset (Fin n))∈F ∧
    (0<B.card → 2*k≤(live B).card → 1<B.card ∨ k=2 → accepts B i k=true)

/-- The same starting point supplies the physical sector faces, both DDS
faces and the source address, with the source's allowed reflection. -/
theorem original {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (ears : EarPositions (onBlock D.labels.1 Q) (shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2) :
    Addressed (onBlock D.labels.1 Q) v x y := by
  let F := onBlock D.labels.1 Q
  let B := earStarts F v
  let k := (starOnly F x y).card
  obtain ⟨i,hi,sectors,h₁,h₂⟩ := original_core_order D P inc ears xy pair dd fans dds
  refine ⟨i,hi,sectors,h₁,h₂,?_⟩
  intro e small wanted
  have size := (finite_pairs B ears.2.1).1
  have le : 2≤k := fans.1
  have k4 : k<5 := by change 2*k≤(live B).card at small; omega
  exact covers_keys B ears.2.1 e i hi ⟨k,k4⟩ le small wanted

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup
