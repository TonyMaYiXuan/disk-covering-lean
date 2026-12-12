module

public import DiskCovering.N29.Lower.B15.Four.ChordPrice
public import DiskCovering.N29.Lower.B17.Central.Chord
public import DiskCovering.N29.Lower.B18.Ears
meta import DiskCovering.N29.Lower.B15.Four.ChordPrice
meta import DiskCovering.N29.Lower.B17.Central.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.Chord (sharp)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin 10→Fin n} {a : Lifts 10}

variable (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
variable (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
variable (G : NineGeometry d v a)
variable (nonneg : ∀ j,0≤(a j).val)
variable (cone : ∀ z∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i=>o i=z),(a i).val/2)≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d z)

include M W cap hb L G nonneg cone in
theorem no_three (i : Fin 10) : v (B18.K9.Classification.Eighteen.Chord.slot i 3)∉neighbors D.labels.1 (v i) := by
  intro edge
  have pos:=DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap
  have mem (k : Fin 10) : v k∈shell Q (positiveOwners d) D.labels.1 := L.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have crude:=span_abs a (step_limit (D:=D) M W cap L G pos) i 3
  have exactAngle:=sharp M W cap hb (mem i) (mem (B18.K9.Classification.Eighteen.Chord.slot i 3)) edge
  have cut:=unwrap (u:=span a i 3) (by norm_num at crude;linarith only [crude,Real.pi_gt_d4])
    (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) exactAngle (cos_span G pos i 3)
  let start:=B18.K9.Classification.Eighteen.Chord.slot i 3
  let map7 (j : Fin 7):=B18.K9.Classification.Eighteen.Chord.slot start j.val
  have inj : Function.Injective map7:=(by native_decide : ∀ k : Fin 10,Function.Injective (fun j : Fin 7=>B18.K9.Classification.Eighteen.Chord.slot k j.val)) start
  let T:=Finset.univ.image map7
  have card : T.card=7:=by simp [T,Finset.card_image_of_injective _ inj]
  have sum : (∑ j∈T,(a j).val/2)=span a start 7/2 := by
    dsimp only [T]
    rw [Finset.sum_image inj.injOn,←Finset.sum_div]
    unfold span;rw [←Fin.sum_univ_eq_sum_range]
  have b:=seven M W cap L G hb nonneg cone T card.le
  rw [sum] at b
  have full : span a i 3+span a start 7=2*Real.pi:=(span_add a i 3 7).symm.trans ((B17.Central.Classification.SeventeenCentral.Chord.full a i).trans G.1)
  linarith only [b,full,cut,le_abs_self (span a i 3),Real.pi_gt_d4]

def OnlyEars {m : ℕ} [NeZero m] (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) :=
  (∀ i j,v j∈neighbors D.labels.1 (v i) → j=B18.K9.Classification.Eighteen.Chord.slot i 1 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 1 ∨ j=B18.K9.Classification.Eighteen.Chord.slot i 2 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 2) ∧
  ∀ i,v (B18.K9.Classification.Eighteen.Chord.slot i 2)∈neighbors D.labels.1 (v i) →
    ({v i,v (B18.K9.Classification.Eighteen.Chord.slot i 1),v (B18.K9.Classification.Eighteen.Chord.slot i 2)} : Finset (Fin n))∈onBlock D.labels.1 Q

include M W cap hb L G nonneg cone in
/-- The ten-shell central disk has no interior SS diagonals except genuine
ears, proved on the original cycle before choosing any four-deep type. -/
theorem ears : OnlyEars D Q v := by
  constructor
  · intro i j e
    obtain ⟨k,hk,c⟩:=B17.Central.Classification.SeventeenCentral.Chord.short M W cap L G (by omega) e
    rcases (show k.val=1 ∨ k.val=2 ∨ k.val=3 by omega) with h|h|h
    · rw [h] at c;rcases c with s|s;exact Or.inl s;exact Or.inr (Or.inl s)
    · rw [h] at c;exact Or.inr (Or.inr c)
    · rw [h] at c;rcases c with s|s
      · exact (no_three M W cap hb L G nonneg cone i (s ▸ e)).elim
      · exact (no_three M W cap hb L G nonneg cone j (s ▸ neighbor_symm e)).elim
  · have step (i : Fin 10) : v (B18.K9.Classification.Eighteen.Chord.slot i 1)∈neighbors D.labels.1 (v i) := by
      have ne : ∀ j : Fin 10,j≠B18.K9.Classification.Eighteen.Chord.slot j 1 := by native_decide
      have one : B18.K9.Classification.Eighteen.Chord.slot i 1=finRotate 10 i := by simpa only [slot_zero] using slot_succ i 0
      apply adjacent_of_face (L.2.2.2 i) (L.1.ne (ne i)) (by simp)
      simp [one]
    intro i edge
    have mem (j : Fin 10) : v j∈Q := (Finset.mem_filter.mp (show v j∈shell Q (positiveOwners d) D.labels.1 from
      L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j))).1
    refine Finset.mem_filter.mpr ⟨original_three D (step i) (by simpa only [slot_add] using step (B18.K9.Classification.Eighteen.Chord.slot i 1)) (neighbor_symm edge),?_⟩
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> exact mem _

def Actual {m : ℕ} (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) :=
  ∀ sz : m=10,OnlyEars D Q (fun i : Fin 10=>v (finCongr sz.symm i))

theorem original {m : ℕ} {v o : Fin m→Fin n} {a : Lifts m}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (forward : DiskCovering.N29.Lower.B15.Classification.FifteenTurns.Forward a)
    (cone : m=10 → ∀ z∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i=>o i=z),(a i).val/2)≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d z) :
    Actual D Q v := by
  intro sz
  subst m
  exact ears M W cap hb L G (DiskCovering.N29.Lower.B15.Classification.FifteenTen.positive rfl forward) (cone rfl)

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord
