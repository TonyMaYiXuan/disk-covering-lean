module

public import DiskCovering.N29.Lower.B16.SourceWind
public import DiskCovering.N29.Lower.Residual.Orbit00Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K9.Classification.SixteenNinePlain
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcGap arcTurnCap cycleNext positiveOwners switchPoint)
open Geometry.Basic (sqNorm)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
open Geometry.Basic.OrthogonalPhase Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

structure Ordered (q : O→Point) (a : O→ℝ) : Prop where
  unit_length : ∀ i,sqNorm (q i)=1
  nonnegative : ∀ i,0≤a i
  capped : ∀ i,a i≤2*Real.pi*(arcTurnCap:ℝ)
  degree_one : ∑ i,a i=2*Real.pi
  transport : ∀ i,q (i+1)=Residual.Receiver00.rotate (a i) (q i)

private theorem flip_step (p : Point) (u : ℝ) : reflect p=Residual.Receiver00.rotate u (reflect (Residual.Receiver00.rotate u p)) := by
  have h := Real.sin_sq_add_cos_sq u
  have hx := congrArg (fun a : ℝ => a*p.1) h
  have hy := congrArg (fun a : ℝ => a*p.2) h
  ext <;> dsimp [reflect,Residual.Receiver00.rotate] <;> nlinarith only [hx,hy]

def payAt (P : Pose) (i : O) := face P (if P.backwards then i else i+1)
private theorem order_index (P : Pose) :
    Function.Bijective (payAt P) ∧ ∀ i,
      face P i=(if P.backwards then payAt P i else payAt P i-1) ∧
      face P (i+1)=(if P.backwards then payAt P i-1 else payAt P i) := by
  rcases P with ⟨t,a,b⟩
  have all : ∀ a b,Function.Bijective (payAt ⟨0,a,b⟩) ∧ ∀ i,
      face ⟨0,a,b⟩ i=(if b then payAt ⟨0,a,b⟩ i else payAt ⟨0,a,b⟩ i-1) ∧
      face ⟨0,a,b⟩ (i+1)=(if b then payAt ⟨0,a,b⟩ i-1 else payAt ⟨0,a,b⟩ i) := by decide
  exact all a b

theorem original_order {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {v o : S→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=16}
    (B : BoundWord A hb) (Y : Measured A) :
    ∃ g,Ordered (fun i => z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i)) g := by
  let path := (Equiv.ofBijective (payAt B.pose) (order_index B.pose).1).trans (slot hb)
  let raw := fun j : O => switchPoint D.turns (slot hb j)
  let g := fun i : O => 2*Real.pi*arcGap D.turns (path i)
  have turn : ∑ i : O,arcGap D.turns (path i)=1 := (path.sum_comp _).trans Y.turn
  refine ⟨g,unit B Y,fun _ => mul_nonneg (by positivity) (Y.interval _).1.le,
    fun _ => mul_le_mul_of_nonneg_left (Y.interval _).2.le (by positivity),?_,?_⟩
  · simp only [g,←Finset.mul_sum,turn,mul_one]
  · intro i
    let k := payAt B.pose i
    have h := Y.advance (slot hb (k-1))
    have next : cycleNext (slot hb (k-1))=slot hb k := by
      change cycleNext (finCongr hb.symm (k-1))=finCongr hb.symm k
      rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot_next hb,sub_add_cancel]
    rw [next] at h
    change raw k=Residual.Receiver00.rotate (g i) (raw (k-1)) at h
    obtain ⟨left,right⟩ := (order_index B.pose).2 i
    change face B.pose i=(if B.pose.backwards then k else k-1) at left
    change face B.pose (i+1)=(if B.pose.backwards then k-1 else k) at right
    simp only [zq,q]
    change reflected B.pose.backwards (raw (face B.pose (i+1)))=Residual.Receiver00.rotate (g i) (reflected B.pose.backwards (raw (face B.pose i)))
    rw [left,right]
    cases f : B.pose.backwards
    · simpa [reflected] using h
    · change reflect (raw (k-1))=Residual.Receiver00.rotate (g i) (reflect (raw k))
      rw [h]
      exact flip_step _ _
end
end DiskCovering.N29.Lower.B16.K9.Classification.SixteenNinePlain
