module

public import DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy
meta import DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixGuardFrame
open DiskCovering.N24.Lower.Minimality (comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy DiskCovering.N24.Lower.B15.Circle.SixGuardRods DiskCovering.Geometry.Basic.SignedAngle DiskCovering.N24.Lower.B15.Circle.CoreLabels
open scoped BigOperators
noncomputable section

def move (m : Mark) (j : Port) : Bool := decide (guard m (finRotate 8 j)≠guard m j)
private theorem rules : ∀ m j,move m j=true → guard m (finRotate 8 j)=finRotate 6 (guard m j) := by
  native_decide
private theorem once : ∀ (m : Mark) (t : Fin 6),
    (Finset.univ.filter (fun j : Port => move m j=true ∧ guard m j=t)).card=1 := by native_decide

private theorem collapse (m : Mark) (f : Fin 6 → ℝ) :
    (∑ j : Port,if move m j then f (guard m j) else 0)=∑ t,f t := by
  have one (t : Fin 6) : (∑ j : Port, if move m j=true ∧ guard m j=t then f t else 0)=f t := by
    rw [←Finset.sum_filter]
    simp [once m t]
  rw [←Finset.sum_congr rfl (fun t _=>one t), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : move m j=true
  · simp [h,eq_comm]
  · simp [h]

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : DiskCovering.N24.Lower.B14.CentralGeometry D}
variable {H : ActualLayer D C} {L : Labels D C} {i : Core} {a : Action}

def orientation (a : Action) (d : ℝ) := if a.val<8 then d else -d

/-- Delete precisely the two repeated turns, retaining the same six owner
centers, the actual cut, and the common orientation of all the ports. -/
theorem coords (X : Priced D C H L i a) (hu : D.rho≤comparisonRadius)
    (m : Mark) (σ : Fin 6 ≃ Fin 6) (hg : σ ∘ guard m=X.physical.guard) :
    let pt := fun j => D.center (D.boundary.owner (X.physical.owners (σ j)))
    ∃ x : Fin 6 → ℝ, (∀ j,0≤x j) ∧ (∑ j,x j)=1 ∧
      (∀ j,0≤(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-(6*(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-1)*x j) ∧ ∀ j,
      orientation a (turn (pt j) (pt (finRotate 6 j)))=
        (DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-(6*(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-1)*x j := by
  let pt := fun j => D.center (D.boundary.owner (X.physical.owners (σ j)))
  let d := fun j => orientation a (turn (pt j) (pt (finRotate 6 j)))
  let addr := rimEdge D C H a
  let idx : Port ≃ Fin C.rim.size :=
    (Equiv.ofBijective (gapPort a) (Finite.injective_iff_bijective.mp (perm_gap a))).trans (finCongr H.shells.symm)
  have atGuard (j) : pt (guard m j) = DiskCovering.N24.Lower.B15.Circle.GuardAngles.point D C (addr j) := by
    have id := congrFun hg j
    change σ (guard m j)=X.physical.guard j at id
    dsimp only [pt]
    rw [id,X.physical.guard_id]
    exact congrArg D.center ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _)
  have self (t) : turn (pt t) (pt t)=0 := by
    have far := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering
      (D.boundary.owner_boundary (X.physical.owners (σ t)))
    have pos : 0<length (pt t) := by dsimp only [pt]; linarith [comparison_lt_quarter]
    have hp := turn_antisymm_of_common_witness (w:=pt t) (r:=0) (by norm_num) pos pos
      (by simp [sqDist]) (by simp [sqDist])
    linarith
  have physical (j : Port) :
      DiskCovering.N24.Lower.B15.Circle.GuardAngles.step D C (idx j) =
        orientation a (turn (pt (guard m j)) (pt (guard m (finRotate 8 j)))) := by
    simp only [atGuard]
    have h := edge_steps a j
    by_cases fwd : a.val<8
    · simp only [ite_eq_left fwd] at h
      have ce : addr (finRotate 8 j)=finRotate _ (addr j) := by
        dsimp only [addr,rimEdge]; rw [h,transport_step D C H.shells]
      have same : idx j=addr j := by simp [idx,addr,rimEdge,gapPort,fwd]
      rw [ce,same,orientation,ite_eq_left fwd]
      rfl
    · simp only [ite_eq_right fwd] at h
      have ce : addr j=finRotate _ (addr (finRotate 8 j)) := by
        dsimp only [addr,rimEdge]; rw [h,transport_step D C H.shells]
      have same : idx j=addr (finRotate 8 j) := by simp [idx,addr,rimEdge,gapPort,fwd]
      rw [ce,same,orientation,ite_eq_right fwd,DiskCovering.N24.Lower.B15.Circle.GuardAngles.reverse D C hu,neg_neg]
  have hits (j) : DiskCovering.N24.Lower.B15.Circle.GuardAngles.step D C (idx j)=(if move m j then d (guard m j) else 0) := by
    rw [physical]
    by_cases h : move m j=true
    · rw [ite_eq_left h,rules m j h]
    · have eq : guard m (finRotate 8 j)=guard m j := by simpa [move] using h
      rw [eq, self, ite_eq_right h]
      simp [orientation]
  have total : (∑ j,d j)=1 := by
    rw [←collapse m,←Finset.sum_congr rfl (fun j _=>hits j),Equiv.sum_comp]
    exact X.winding
  have bounds (t) : 0≤d t ∧ d t≤(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ) := by
    have hp : 0<(Finset.univ.filter (fun j : Port => move m j=true ∧ guard m j=t)).card := by rw [once]; decide
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
    obtain ⟨hm,eq⟩ := (Finset.mem_filter.mp hj).2
    have mid := hits j
    rw [ite_eq_left hm,eq] at mid
    rw [←mid]
    exact ⟨X.turn_nonneg _,(le_abs_self _).trans (X.turn_bound _)⟩
  let w : ℝ := 6*(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-1
  have wpos : 0<w := by norm_num [w,DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap]
  refine ⟨fun t=>((DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-d t)/w,fun t=>div_nonneg (sub_nonneg.mpr (bounds t).2) wpos.le,?_,?_,?_⟩
  · rw [←Finset.sum_div,Finset.sum_sub_distrib,total]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact div_self wpos.ne'
  · intro j
    change 0≤(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-w*(((DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-d j)/w)
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ wpos.ne']
    linarith only [(bounds j).1]
  · intro j
    change d j=(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-w*(((DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-d j)/w)
    field_simp [wpos.ne']
    ring

def Frames (X : Priced D C H L i a) : Prop :=
  ∀ (m : Mark) (σ : Fin 6 ≃ Fin 6), σ ∘ guard m=X.physical.guard →
    let pt := fun j => D.center (D.boundary.owner (X.physical.owners (σ j)))
    ∃ x : Fin 6 → ℝ, (∀ j,0≤x j) ∧ (∑ j,x j)=1 ∧
      (∀ j,0≤(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-(6*(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-1)*x j) ∧ ∀ j,
      orientation a (turn (pt j) (pt (finRotate 6 j)))=
        (DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-(6*(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-1)*x j

end
end DiskCovering.N24.Lower.B15.Circle.SixGuardFrame
