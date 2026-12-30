module

public import DiskCovering.N21.Lower.Classification.B14WheelFaces
meta import DiskCovering.N21.Lower.Classification.B14WheelFaces
public import DiskCovering.N21.Lower.Classification.GuardWordReindex
meta import DiskCovering.N21.Lower.Classification.GuardWordReindex

@[expose] public section

/-!
The original twelve six-wheel source words and their complete physical
prefix transport.  Source arc zero is the guard preceding source inner
vertex zero.  Consequently its guard zero is at step zero, rather than at
the zero prefix used by SupportedLabels.  The one frame shift below is
applied to every original owner and every retained three-face fan.
-/

namespace DiskCovering.N21.Lower.Classification.B14WheelWords

open DiskCovering.N21.Lower.Residual DiskCovering.N21.Lower.Classification.GuardWordReindex
open scoped BigOperators

def Matching (s : Fin 6→ℕ) (j : Fin 12) (o : Fin 6) (r : Bool) : Prop :=
  ∀ i,1+DiskCovering.N21.Lower.Classification.B14WheelFaces.gap j i=s (ringIndex o r i)

instance (s : Fin 6→ℕ) (j : Fin 12) (o : Fin 6) (r : Bool) :
    Decidable (Matching s j o r) := by unfold Matching;infer_instance

def shift (s : Fin 6→ℕ) (j : Fin 12) (o : Fin 6) (r : Bool) : Fin 14 :=
  ownerIndex (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark 14 (by decide) s (edgeIndex o r 0)) r
    (-⟨(1+DiskCovering.N21.Lower.Classification.B14WheelFaces.gap j 0)%14,by omega⟩)

def sourceOwner (s : Fin 6→ℕ) (j : Fin 12) (o : Fin 6) (r : Bool)
    (i : Fin 14) : Fin 14 := ownerIndex (shift s j o r) r i

def Binding (s : Fin 6→ℕ) (j : Fin 12) (o : Fin 6) (r : Bool) : Prop :=
  (∀ i,sourceOwner s j o r (DiskCovering.N21.Lower.Classification.B14WheelFaces.guard j i)=
    DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark 14 (by decide) s (edgeIndex o r i)) ∧
  (∀ i,DiskCovering.N21.Lower.Classification.B14WheelFaces.gap j i=2 → ∀ t : Fin 4,
    sourceOwner s j o r
      (DiskCovering.N21.Lower.Classification.B14WheelFaces.start j i+⟨t.val,by omega⟩)=
      DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark 14 (by decide) s (ringIndex o r i-1)+
        ⟨(if r then 3-t.val else t.val),by split_ifs <;> omega⟩)

instance (s : Fin 6→ℕ) (j : Fin 12) (o : Fin 6) (r : Bool) :
    Decidable (Binding s j o r) := by unfold Binding;infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rotate_binding : ∀ (o i : Fin 6) (r : Bool),
    Residual.B14WheelExclusion.rotateOrReflect r o i=ringIndex o r i := by native_decide

theorem complete (s : Fin 6→ℕ) (hrange : ∀ i,1≤s i ∧ s i≤3)
    (hsum : (∑ i,s i)=14) :
    ∃ j : Fin 12,∃ o : Fin 6,∃ r : Bool,Matching s j o r := by
  let g : Fin 6→Fin 3 := fun i=>⟨s i-1,by have:=hrange i;omega⟩
  have hpoint (i : Fin 6) : (g i).val+1=s i := by
    dsimp [g]
    have:=hrange i
    omega
  have hsum' : (∑ i,(g i).val)=8 := by
    have he : (∑ i : Fin 6,((g i).val+1))=14 := by
      simpa only [hpoint] using hsum
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] at he
    omega
  obtain ⟨j,r,o,hj⟩ := Residual.B14WheelExclusion.maps_complete g hsum'
  refine ⟨j,o,r,?_⟩
  intro i
  change 1+(Residual.B14WheelData.source j).word.getD i.val 0=s (ringIndex o r i)
  rw [hj i,rotate_binding]
  simpa only [Nat.add_comm] using hpoint (ringIndex o r i)

/-- Exhaustive equality check on the complete bounded word domain,
including every rotation, reflection, seam and retained fan endpoint. -/
def check : Bool := decide (∀ w : Fin 6→Fin 4,
  (∀ i,0<(w i).val) → (∑ i,(w i).val)=14 →
    ∀ (j : Fin 12) (o : Fin 6) (r : Bool),
      Matching (fun i=>(w i).val) j o r → Binding (fun i=>(w i).val) j o r)

theorem actual_check : check=true := by native_decide

theorem binding (s : Fin 6→ℕ) (hrange : ∀ i,1≤s i ∧ s i≤3)
    (hsum : (∑ i,s i)=14) (j : Fin 12) (o : Fin 6) (r : Bool)
    (hm : Matching s j o r) : Binding s j o r := by
  let w : Fin 6→Fin 4 := fun i=>⟨s i,by have:=hrange i;omega⟩
  exact (of_decide_eq_true actual_check) w
    (fun i=>by have:=hrange i;change 0<s i;omega) hsum j o r hm

end DiskCovering.N21.Lower.Classification.B14WheelWords
