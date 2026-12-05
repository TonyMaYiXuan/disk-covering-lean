module

public import DiskCovering.N25.Lower.Classification.B16CandidateSource
public import DiskCovering.N25.Lower.Classification.Annulus.ShortFan

@[expose] public section

/-! For an unmarked wheel the order of the eight actual OSS supports
suffices. The intermediate OOS incidences follow from the original link. -/

namespace DiskCovering.N25.B16.UniformWord

open Classification Classification.B16CandidateSource
open CentralBarrier TwoLayerBoundaryCount

noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)

private theorem prev_source (i : Fin 8) :
    sourceIndex C hB (previousShell i) =
      VoronoiAnnulusLink.previous C.centralBoundary (sourceIndex C hB i) := by
  apply (finRotate C.centralBoundary.size).injective
  rw [VoronoiAnnulusLink.next_previous]
  apply Fin.ext
  have hi := i.isLt
  rw [FiniteDirectedCycles.finRotate_val]
  simp only [sourceIndex,previousShell,Fin.val_cast,B16CoreActual.boundary_size C C.centralBoundary hB]
  omega

private theorem step_endpoints (i : Fin 8) :
    Annulus.Endpoints C C.centralBoundary (sourceIndex C hB i)
      (index16 C hB (previousSupport C hB i))
      (index16 C hB (previousSupport C hB (nextShell i))) := by
  apply Or.inl
  constructor
  · change Fin.cast hB.symm (Fin.cast hB _) = _
    apply Fin.ext
    change (C.centralSupporter _ (sourceIndex C hB (previousShell i))).val=_
    rw [prev_source]
  · have h : previousShell (nextShell i)=i := by
      apply Fin.ext
      have := i.isLt
      change ((i.val+1)%8+7)%8=i.val
      omega
    change Fin.cast hB.symm (Fin.cast hB (C.centralSupporter _ (sourceIndex C hB (previousShell (nextShell i)))))=_
    apply Fin.ext
    change (C.centralSupporter _ (sourceIndex C hB (previousShell (nextShell i)))).val=_
    rw [h]

private theorem mid_position (o : Fin 16) (rev : Bool) :
    let a := index16 C hB o
    let b := index16 C hB (moveOwner rev o 2)
    let t := index16 C hB (moveOwner rev o 1)
    (0<Annulus.coordinate a t ∧ Annulus.coordinate a t<Annulus.coordinate a b) ∨
    (0<Annulus.coordinate b t ∧ Annulus.coordinate b t<Annulus.coordinate b a) := by
  have := o.isLt
  have coord (a b : Fin 16) : Annulus.coordinate (index16 C hB a) (index16 C hB b)=Annulus.coordinate a b :=
    Annulus.coordinate_cast hB.symm a b
  dsimp only
  rw [coord o (moveOwner rev o 1), coord o (moveOwner rev o 2),
    coord (moveOwner rev o 2) (moveOwner rev o 1), coord (moveOwner rev o 2) o]
  cases rev <;> simp only [Annulus.coordinate,moveOwner,Bool.false_eq_true,
    ite_true,ite_false] <;> split_ifs <;> omega

def Occurs : Prop :=
  (B16CoreActual.neighbors C C.centralBoundary hB).card=8 ∧ Annulus.SingleSteps C ∧
    ∃ rev : Bool, ∀ i : Fin 8, previousSupport C hB (nextShell i) = moveOwner rev (previousSupport C hB i) 2

theorem uniform (actual : Occurs C hB) : UniformTwoSteps C hB := by
  obtain ⟨wheel,simple,rev,step⟩ := actual
  refine ⟨wheel,rev,step,?_⟩
  intro i
  have ends := step_endpoints C hB i
  rw [step i] at ends
  exact Annulus.intermediate_either C C.centralBoundary (sourceIndex C hB i) (C.b16_central_eq_interior hB)
    (by omega) (by omega) ends (mid_position C hB (previousSupport C hB i) rev) simple

end
end DiskCovering.N25.B16.UniformWord
