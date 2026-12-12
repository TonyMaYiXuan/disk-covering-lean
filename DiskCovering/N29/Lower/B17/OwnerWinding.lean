module

public import DiskCovering.N29.Lower.B17.JumpEdge
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

/-! The ordered original switches fix the signs and total turn of the actual
owner polygon. Removing original owner 1 preserves that total because the
three incident owners have the very same original ear witness. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
open Geometry.Basic (dot sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix Geometry.Radial.BoundaryCenterWinding

theorem original_turn {n : Nat} {d : Fin n → Point} {r : ℝ} {label : Fin 29 ↪ Fin n} {t : TurnBox 17}
    (cover : covers n d r) (cap : r≤(Root.cap:ℝ)) (H : StrictArcFamily (rimOrder label) d t) :
    ∑ i : Fin 17, Geometry.Basic.SignedAngle.value (d (rimOrder label i)) (d (rimOrder label (cycleNext i))) = 2*Real.pi := by
  let D := fun i : Fin 17 => d (rimOrder label i)
  let S := fun i : Fin 17 => DiskCovering.N29.Lower.Classification.arcStart t i
  let Z := fun i : Fin 17 => switchPoint t i
  let α := fun i : Fin 17 => Geometry.Basic.SignedAngle.turn (S i) (D i)
  let β := fun i : Fin 17 => Geometry.Basic.SignedAngle.turn (D i) (Z i)
  have r1 : r<1 := cap.trans_lt (by norm_num [Root.cap])
  have zs (i : Fin 17) : Z i=S (cycleNext i) := H.closed_arcs.switch_next i
  have nearS (i : Fin 17) : sqDist (S i) (D i)≤r^2 :=
    cell_distance_le cover (H.closed_arcs.cell_at i ⟨le_rfl,H.closed_arcs.2.1 _⟩)
  have nearZ (i : Fin 17) : sqDist (Z i) (D i)≤r^2 := cell_distance_le cover (H.closed_arcs.switch_cells i).1
  have adj (i : Fin 17) : sqDist (Z i) (D (cycleNext i))≤r^2 := cell_distance_le cover (H.closed_arcs.switch_cells i).2
  have unitS (i : Fin 17) : sqNorm (S i)=1 := boundaryPoint_sqNorm _
  have unitZ (i : Fin 17) : sqNorm (Z i)=1 := boundaryPoint_sqNorm _
  have onArc (i : Fin 17) : α i+β i=arcGap t i := by
    have u := unit_near_dot_pos_swap cover.1 r1 (unitS i) (nearS i)
    have v := unit_near_dot_pos_swap cover.1 r1 (unitZ i) (nearZ i)
    have dd : 0<dot (D i) (D i) := by
      simpa only [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos u
    change Geometry.Basic.SignedAngle.turn (S i) (D i)+Geometry.Basic.SignedAngle.turn (D i) (Z i)=_
    rw [Geometry.Basic.SignedAngle.turn_add_of_halfPlane u dd v]
    apply turn_boundaryPoint
    have lo := H.gap_positive i
    have hi := H.closed_arcs.2.2.1 i
    change 0<(t i.succ).val-(t i.castSucc).val at lo
    constructor <;> linarith
  have onEdge (i : Fin 17) : Geometry.Basic.SignedAngle.turn (D i) (D (cycleNext i))=β i+α (cycleNext i) := by
    have u := unit_near_dot_pos cover.1 r1 (unitZ i) (nearZ i)
    have v := unit_near_dot_pos cover.1 r1 (unitZ i) (adj i)
    have zz : 0<dot (Z i) (Z i) := by
      have eq : dot (Z i) (Z i)=sqNorm (Z i) := by dsimp [dot,sqNorm]; ring
      rw [eq,unitZ]; norm_num
    change _ = Geometry.Basic.SignedAngle.turn (D i) (Z i)+Geometry.Basic.SignedAngle.turn (S (cycleNext i)) (D (cycleNext i))
    rw [← zs,Geometry.Basic.SignedAngle.turn_add_of_halfPlane u zz v]
  have perm : (∑ j : Fin 17, α (cycleNext j)) = ∑ j, α j :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 17)) α
  have total : ∑ i : Fin 17,Geometry.Basic.SignedAngle.turn (D i) (D (cycleNext i))=1 := by
    calc
      _ = ∑ i : Fin 17, (β i + α (cycleNext i)) := Finset.sum_congr rfl (fun i _ => onEdge i)
      _ = ∑ i : Fin 17, (α i + β i) := by simp only [Finset.sum_add_distrib, perm]; ring
      _ = ∑ i : Fin 17,arcGap t i := Finset.sum_congr rfl (fun i _ => onArc i)
      _ = 1 := H.degree_one
  simp only [Geometry.Basic.SignedAngle.turn,←Finset.sum_div] at total
  simpa [D] using (div_eq_iff (show 2*Real.pi≠0 by positivity)).mp total

end DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
