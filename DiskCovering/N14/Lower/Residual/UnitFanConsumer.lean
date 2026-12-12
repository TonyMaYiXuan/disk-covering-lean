module

public import DiskCovering.N14.Lower.Residual.UnitFanData
public import DiskCovering.N14.Lower.Classification.ModelRealization

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.UnitFan
open Geometry.Basic (length length_vsub_swap vsub)
open DiskCovering.N14.Lower.Classification Classification.ModelTransport Geometry.Radial.BoundaryPhase Geometry.Rod.BoundaryPhase Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi

/-- The two full models use the very same 35-rod certificate. These data
select its original shared sites and its five original common-face nodes. -/
structure Binding where
  node : Fin 28 → Fin 40
  shift : Fin 10
  reversed : Bool

def checkBinding (M : Model 10 16) (B : Binding) : Bool := decide (
  Function.Injective B.node ∧
  (∀ i : Fin 10, (B.node ⟨i.val,by omega⟩).val=
    if B.reversed then (B.shift.val+10-i.val)%10 else (B.shift.val+i.val)%10) ∧
  (∀ k : Fin 35,
    let pair := ((B.node (actual.edges k).1).val,(B.node (actual.edges k).2).val)
    pair ∈ M.edges ∨ (pair.2,pair.1) ∈ M.edges))

noncomputable section

def Binding.frameMap (B : Binding) : CyclicMap 10 := ⟨B.shift,B.reversed⟩

theorem excludes_model (M : Model 10 16) (B : Binding) (hB : checkBinding M B=true)
    {rho : ℝ} {D : ActualBoundaryData rho} (R : FullModelRealization D M)
    (hrho : rho < radiusMajorant) : False := by
  rcases of_decide_eq_true hB with ⟨hinj,hanchor,hrods⟩
  let F := B.frameMap
  let z : Fin 28 → Point := fun i => F.frame R.turn (R.point (B.node i))
  have hanchor' (i : Fin 10) : z ⟨i.val,by omega⟩=boundaryPoint (F.turn R.turn i) := by
    dsimp only [z]
    have hi : (B.node ⟨i.val,by omega⟩).val=F.index i := hanchor i
    rw [hi,R.anchor_phase ⟨F.index i,F.index_lt i⟩]
    exact F.frame_point R.turn i
  have hgap (i : Fin 10) :
      F.turn R.turn (i.val+1)-F.turn R.turn i ≤ responsibilityCap := by
    rw [F.turn_step R.turn R.turn_period]
    exact (R.gap_domain ⟨F.gapIndex i,F.gapIndex_lt i⟩).2
  have hprefix (i : Fin 10) :
      (i.val : ℝ)*responsibilityCap-(10*responsibilityCap-1) ≤ F.turn R.turn i ∧
      F.turn R.turn i ≤ (i.val : ℝ)*responsibilityCap := by
    simpa only [F.turn_zero,sub_zero,Nat.cast_ofNat] using
      normalized_turn_bounds (F.turn R.turn) responsibilityCap (F.turn_period R.turn)
        (fun j hj => hgap ⟨j,hj⟩) i.val i.isLt.le
  apply excludes z (fun i => F.turn R.turn (i.val+1)) rho D.prepared.cover.1
  · have hu : radiusMajorant=(upper : ℝ) := by
      norm_num [radiusMajorant,radiusMajorantRat,upper]
    exact (hrho.trans_eq hu).le
  · have h := hanchor' 0
    simpa [F.turn_zero,boundaryPoint] using h
  · intro i
    exact hanchor' i.succ
  · intro i
    have h := hprefix i.succ
    norm_num [responsibilityCap,responsibilityCapRat] at h ⊢
    exact h
  · intro k
    change length (vsub (F.frame R.turn (R.point (B.node (actual.edges k).1)))
      (F.frame R.turn (R.point (B.node (actual.edges k).2)))) ≤ rho
    rw [F.frame_length]
    rcases hrods k with h | h
    · exact R.rods _ h
    · rw [length_vsub_swap]
      exact R.rods _ h

end
end DiskCovering.N14.Lower.Residual.UnitFan
