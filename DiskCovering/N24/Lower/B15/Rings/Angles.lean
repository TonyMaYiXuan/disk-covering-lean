module

public import DiskCovering.N24.Lower.B15.Rings.SignedTerminal
public import DiskCovering.N24.Lower.B14.AnnularWindows

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open B14.PlacedStress DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget
open scoped BigOperators

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15} {fs : List ℕ}
variable (P : Placed D hb fs)

def angleSum (k : ℕ) := ∑ j∈Finset.range k,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (edgeOwner P (label15 j))
def turnStart := if P.reversed then -(D.boundary.turns (seam P 0).succ) else D.boundary.turns (seam P 0).succ
def angle (k : ℕ) := turnStart P+angleSum P k

theorem zero_angle : angle P 0=turnStart P := by simp [angle,angleSum]

theorem angle_step (k : ℕ) : angle P (k+1)=angle P k+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (edgeOwner P (label15 k)) := by
  simp [angle,angleSum,Finset.sum_range_succ,add_assoc]

theorem complete_turn : angle P 15=angle P 0+1 := by
  let f (i : Fin 15) := Fin.cast hb (edgeOwner P i)
  have inj : Function.Injective f := by
    intro i j eq
    apply owner_injective P
    apply Fin.ext
    exact congrArg (fun x : Fin 15 => x.val) eq
  let e := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)).trans (finCongr hb.symm)
  have same : ∀ i : Fin 15,edgeOwner P (label15 i.val)=e i := fun i=>
    congrArg (edgeOwner P) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have eq:=Fin.sum_univ_eq_sum_range (fun k=>(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (edgeOwner P (label15 k))) 15
  have sum : angleSum P 15=1 := by unfold angleSum; rw [←eq]; simpa only [same] using (e.sum_comp (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D)).trans (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)
  rw [angle,zero_angle,sum]

theorem angle_bounds (hu : D.rho≤comparisonRadius) (i : ℕ) :
    angle P (i+1)-angle P i∈Set.Icc (0:ℝ) (788880/10^7) := by
  rw [angle_step];simp only [add_sub_cancel_left]
  have small := B14.AnnularWindows.arc_cap hu (edgeOwner P (label15 i))
  exact ⟨((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,small.trans (by norm_num [B14.AnnularWindows.cap])⟩

theorem monotone_turn : Monotone (angle P) := monotone_nat_of_le_succ fun i => by
  rw [angle_step];linarith [((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (edgeOwner P (label15 i)))]

theorem turn_range (i j : Fin 15) (lt : i<j) :
    angle P j.val-angle P i.val∈Set.Icc (0:ℝ) 1 := by
  have lo:=monotone_turn P lt.le
  have low:=monotone_turn P (Nat.zero_le i.val)
  have high:=monotone_turn P (Nat.le_of_lt j.isLt)
  rw [complete_turn] at high
  exact ⟨by linarith,by linarith⟩

private theorem shift {u v : ℝ} (h : boundaryPoint u=boundaryPoint v) (d : ℝ) :
    boundaryPoint (u+d)=boundaryPoint (v+d) := by
  rw [←rotatePoint_boundaryPoint,←rotatePoint_boundaryPoint,h]

theorem angle_at (k : ℕ) : view P.reversed (D.boundary.switch (seam P (label15 k)))=boundaryPoint (angle P k) := by
  induction k with
  | zero =>
    rw [zero_angle, show label15 0 = 0 from rfl]
    change view P.reversed (boundaryPoint (D.boundary.turns (seam P 0).succ)) =
      boundaryPoint (turnStart P)
    cases hr : P.reversed <;> simp [view, turnStart, hr, boundaryPoint]
  | succ k ih =>
    let i:=label15 k
    let a:=edgeOwner P i
    have next : label15 (k+1)=i+1 := Fin.ext (by simp [i,label15,Fin.val_add,Nat.mod_add_mod])
    have n:=next_seam P i
    have e:=end_seam P i
    rw [next,angle_step]
    cases hr : P.reversed with
    | false =>
      simp only [hr,Bool.false_eq_true,ite_false,view] at n e ih ⊢
      have h := D.boundary.switch_eq_next_start (seam P i)
      rw [n] at h
      rw [e]
      have eq : boundaryPoint (D.boundary.turns a.castSucc)=boundaryPoint (angle P k) := h.symm.trans ih
      change boundaryPoint (D.boundary.turns a.succ)=boundaryPoint (angle P k+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) a)
      rw [show D.boundary.turns a.succ=D.boundary.turns a.castSucc+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) a by dsimp [DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc];ring]
      exact shift eq _
    | true =>
      simp only [hr,ite_true] at n e ih ⊢
      have neg (u : ℝ) : view true (boundaryPoint u)=boundaryPoint (-u) := by simp [view,boundaryPoint]
      have h:=D.boundary.switch_eq_next_start (seam P (i+1))
      rw [n] at h
      change view true (D.boundary.switch (seam P i))=boundaryPoint (angle P k) at ih
      rw [e] at ih
      change view true (boundaryPoint (D.boundary.turns a.succ))=boundaryPoint _ at ih
      rw [neg] at ih
      rw [h,neg]
      change boundaryPoint (-(D.boundary.turns a.castSucc))=boundaryPoint (angle P k+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) a)
      rw [show -(D.boundary.turns a.castSucc)=-(D.boundary.turns a.succ)+(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) a by
        dsimp [DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc];ring]
      exact shift ih _

theorem point_at (r : DiskCovering.N24.Lower.B15.Packet.Row) (i : Fin 15) :
    view P.reversed (coords P r (pin15 i))=boundaryPoint (angle P i.val) := by
  rw [coords_pin]
  have read := angle_at P i.val
  rw [show label15 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at read
  exact read

end
end DiskCovering.N24.Lower.B15.Rings
