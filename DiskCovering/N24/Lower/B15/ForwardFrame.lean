module

public import DiskCovering.N24.Lower.B15.ReverseFrame

@[expose] public section

namespace DiskCovering.N24.Lower.B15.SharpMap
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
open DiskCovering.N24.Lower.Candidate Candidate.CenterBalance DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B = 15)

/-- In the forward order the pin numbered i is the end of owner's arc i. -/
def forwardFrame (start : Anchor) (site : Fin 24 → Fin D.m)
    (hs : ∀ i : Anchor, site (i.castLE (by decide)) =
      D.boundary.owner (port D hb (start.val+i.val))) : Frame D := by
  let k (j : ℕ) := start.val+1+j
  let angle (j : ℕ) := 2*Real.pi*liftCut D hb (k j)
  let pin (i : Anchor) := D.boundary.switch (port D hb (start.val+i.val))
  have cells (i : Anchor) :
      VoronoiCell D.center (site (i.castLE (by decide))) (pin i) ∧
      VoronoiCell D.center (site ((i+1).castLE (by decide))) (pin i) := by
    have hn : D.boundary.next (port D hb (start.val+i.val)) =
        port D hb (start.val+(i+1).val) := by
      rw [next_port]
      apply Fin.ext
      change (start.val+i.val+1)%15=(start.val+(i+1).val)%15
      have hv : (i+1).val=(i.val+1)%15 := by simp [Fin.val_add]
      omega
    simpa only [hs, hn, pin] using D.boundary.switch_cells (port D hb (start.val+i.val))
  refine ⟨site,angle,?_,?_,id,fun _ _ => rfl,pin,?_,fun i => (cells i).1,fun i => (cells i).2⟩
  · change 2*Real.pi*liftCut D hb ((start.val+1)+15) =
        2*Real.pi*liftCut D hb ((start.val+1)+0)+2*Real.pi
    rw [Nat.add_zero,lift_period]
    ring
  · intro i
    have hs' := lift_step D hb (k i.val)
    have he : k (i.val+1) = k i.val+1 := by dsimp [k]; omega
    have hg : angle (i.val+1)-angle i.val = 2*Real.pi*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (port D hb (k i.val)) := by
      dsimp only [angle]
      rw [he,←mul_sub,hs']
    have hp := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (port D hb (k i.val))
    have hu := (le_div_iff₀ Real.pi_pos).mp
      ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D (upper := D.rho)) le_rfl (port D hb (k i.val)))
    rw [hg]
    exact ⟨by positivity,by nlinarith only [hu]⟩
  · intro i
    have hh : k i.val = (start.val+i.val)+1 := by dsimp [k]; omega
    have hk : k i.val < 30 := by dsimp [k]; have := start.isLt; have := i.isLt; omega
    change D.boundary.switch _ = boundaryPoint (liftCut D hb (k i.val))
    rw [D.boundary.switch_eq_next_start,next_port,←hh,lift_point D hb _ hk]

end
end DiskCovering.N24.Lower.B15.SharpMap
