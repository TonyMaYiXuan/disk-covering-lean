module

public import DiskCovering.N24.Lower.B15.SharpMap

@[expose] public section

namespace DiskCovering.N24.Lower.B15.SharpMap
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
open DiskCovering.N24.Lower.Candidate Candidate.CenterBalance DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=15)

def port (k : ℕ) : Fin D.B := ⟨k%15,by have := Nat.mod_lt k (by decide : 0<15); omega⟩
def liftCut (k : ℕ) : ℝ := D.boundary.turns (port D hb k).castSucc + (k/15:ℕ)

theorem next_port (k : ℕ) : D.boundary.next (port D hb k)=port D hb (k+1) := by
  apply Fin.ext
  change (k%15+1)%D.B=(k+1)%15
  rw [hb,Nat.mod_add_mod]

theorem lift_period (k : ℕ) : liftCut D hb (k+15)=liftCut D hb k+1 := by
  have he : port D hb (k+15)=port D hb k := Fin.ext (by simp [port])
  have hq : (k+15)/15=k/15+1 := by omega
  simp [liftCut,he,hq,add_assoc]

theorem lift_step (k : ℕ) : liftCut D hb (k+1)-liftCut D hb k=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (port D hb k) := by
  let i := port D hb k
  have he : i.val=k%15 := rfl
  unfold liftCut DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc
  by_cases seam : k%15=14
  · have a : (port D hb k).succ=Fin.last D.B := Fin.ext (by change k%15+1=D.B; omega)
    have b : (port D hb (k+1)).castSucc=0 := Fin.ext (by change (k+1)%15=0; omega)
    have q : (k+1)/15=k/15+1 := by omega
    rw [a,b,D.boundary.period,q]
    push_cast
    have zero : (⟨0, by omega⟩ : Fin (D.B+1)) = 0 := Fin.ext rfl
    rw [zero]
    ring
  · have a : (port D hb (k+1)).castSucc=(port D hb k).succ := Fin.ext (by
        change (k+1)%15=k%15+1; omega)
    have q : (k+1)/15=k/15 := by omega
    rw [a,q];ring

theorem lift_point (k : ℕ) (hk : k<30) :
    boundaryPoint (liftCut D hb k)=boundaryPoint (D.boundary.turns (port D hb k).castSucc) := by
  unfold liftCut
  by_cases h : k<15
  · rw [Nat.div_eq_of_lt h];simp
  · have hh : k/15=1 := by omega
    rw [hh];simpa using boundaryPoint_period_one _

/-- A clockwise simplicial embedding is read in an actual reflected Euclidean
frame. The closing sector and both incident owners use the same switch. -/
def reverseFrame (start : Anchor) (site : Fin 24 → Fin D.m)
    (hs : ∀ i : Anchor, site (i.castLE (by decide)) =
      D.boundary.owner (port D hb (start.val+15-i.val))) : Frame D := by
  let k (j : ℕ) := start.val+15-j
  let angle (j : ℕ) := -(2*Real.pi)*liftCut D hb (k j)
  let pin (i : Anchor) := boundaryPoint (liftCut D hb (k i.val))
  have kgap (i : Anchor) : k (i.val+1)+1=k i.val := by dsimp [k];omega
  have cells (i : Anchor) :
      VoronoiCell D.center (site (i.castLE (by decide))) (pin i) ∧
      VoronoiCell D.center (site ((i+1).castLE (by decide))) (pin i) := by
    let a := port D hb (k (i.val+1))
    have next : D.boundary.next a=port D hb (k i.val) := by rw [next_port,kgap]
    have p : D.boundary.switch a=pin i := by
      rw [D.boundary.switch_eq_next_start,next]
      exact (lift_point D hb _ (by dsimp [k];have := start.isLt;omega)).symm
    have e : a=port D hb (k (i+1).val) := by
      apply Fin.ext
      change (start.val+15-(i.val+1))%15=(start.val+15-(i+1).val)%15
      have hi : (i+1).val=(i.val+1)%15 := by simp [Fin.val_add]
      have hv := i.isLt
      rw [hi]
      omega
    have H := D.boundary.switch_cells a
    rw [p,next] at H
    rw [hs i,hs (i+1),←e]
    exact ⟨H.2,H.1⟩
  refine ⟨site,angle,?_,?_,fun p => (p.1,-p.2),?_,pin,?_,fun i => (cells i).1,fun i => (cells i).2⟩
  · change -(2*Real.pi)*liftCut D hb (start.val+15-15) =
      -(2*Real.pi)*liftCut D hb (start.val+15-0)+2*Real.pi
    rw [Nat.add_sub_cancel,Nat.sub_zero,lift_period]
    ring
  · intro i
    have st := lift_step D hb (k (i.val+1))
    rw [kgap] at st
    have ha := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D (upper:=D.rho)) le_rfl (port D hb (k (i.val+1)))
    have hp := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (port D hb (k (i.val+1)))
    have hu := (le_div_iff₀ Real.pi_pos).mp ha
    have eq : angle (i.val+1)-angle i.val=2*Real.pi*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (port D hb (k (i.val+1))) := by
      dsimp [angle]; rw [←st];ring
    rw [eq]
    exact ⟨by positivity,by nlinarith only [hu]⟩
  · intro p q;dsimp [sqDist];ring
  · intro i
    have he : angle i.val = -(2*Real.pi*liftCut D hb (k i.val)) := by dsimp [angle];ring
    simp [he,pin,boundaryPoint]

end
end DiskCovering.N24.Lower.B15.SharpMap
