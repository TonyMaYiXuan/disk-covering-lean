module

public import DiskCovering.N29.Lower.Residual.Bridge.OwnerCount
meta import DiskCovering.N29.Lower.Residual.Bridge.OwnerCount

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)

def fourLimit : ℚ := 146204926/1000000000
def chordJump (i j : Slot) : ℝ := liftDiff D.turns (finCongr hb.symm i) (finCongr hb.symm j)

private theorem four_margin : (4:ℝ)*(Root.cap:ℝ)<2*Real.sin (Real.pi*(fourLimit:ℝ)) := by
  have s := (Exact.Interval.RationalTrig.sinTurnBounds_sound (fourLimit/2) (2*Root.cap+1/10000000000) 1 (by native_decide)).1
  have eq : 2*Real.pi*((fourLimit/2:ℚ):ℝ)=Real.pi*(fourLimit:ℝ) := by push_cast; ring
  rw [eq] at s
  push_cast at s
  linarith

theorem jump_upper (i j : Slot) : chordJump D hb i j≤(steps i j:ℝ)*(arcTurnCap:ℝ) := by
  simpa only [chordJump,Window.castStep] using lifted_step_bound D.arcs (finCongr hb.symm i) (finCongr hb.symm j)

/-- Four actual rods join the start of owner i to the finish of any
original owner j adjacent to i. Thus the bound holds with the genuine
endpoints of both disks even for an internal OO chord. -/
theorem four_owner_turn (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i))
    (branch : (steps i (j+1):ℚ)*arcTurnCap<1-fourLimit) :
    chordJump D hb i (j+1)<(fourLimit:ℝ) := by
  let e := finCongr hb.symm
  have bound : (steps (e i) (e (j+1)):ℝ)*(arcTurnCap:ℝ)<1-(fourLimit:ℝ) := by
    rw [show steps (e i) (e (j+1))=steps i (j+1) from Window.castStep _ _ _]
    exact_mod_cast branch
  apply lifted_short_of_rod D hu 4 fourLimit (by norm_num [fourLimit]) (by norm_num [fourLimit]) bound _ four_margin
  let o := ownerAt D hb
  let t := D.turns
  have a : length (vsub (arcStart t (e i)) (d (o i)))≤r :=
    length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc
      (D.arcs.closed_arcs.cell_at (e i) ⟨le_rfl,D.arcs.closed_arcs.2.1 _⟩))
  have b : length (vsub (arcStart t (e (j+1))) (d (o j)))≤r := by
    change length (vsub (arcStart D.turns (finCongr hb.symm (Window.next17 j))) (d (o j))) ≤ r
    rw [←Window.castNext hb.symm j,←D.arcs.closed_arcs.switch_next]
    exact length_le_radius_of_sqDist_le hc.1 (D.arcs.closed_arcs.switch_incidence hc (e j)).2.2
  have mid := edge_length D hc edge
  have p := length_vsub_triangle (arcStart t (e i)) (d (o i)) (arcStart t (e (j+1)))
  have s := length_vsub_triangle (d (o i)) (d (o j)) (arcStart t (e (j+1)))
  rw [length_vsub_swap (d (o j)) (arcStart t (e (j+1)))] at s
  change _≤(4:ℝ)*r
  linarith only [a,b,mid,p,s]

private theorem long_table : ∀ i j : Slot,5≤steps i j → steps i j≤8 →
    (steps i (j+1):ℚ)*arcTurnCap<1-fourLimit ∧
    (steps (j+1) i:ℚ)*arcTurnCap<1-fourLimit ∧ i≠j+1 := by native_decide
private theorem pick_short : ∀ i j : Slot,5≤steps i j → 5≤steps j i → steps i j≤8 ∨ steps j i≤8 := by decide

/-- Throughout the B17 domain every real owner-owner chord spans at most
four original owner edges on its short index side. -/
theorem owner_chord_steps (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) : steps i j≤4 ∨ steps j i≤4 := by
  have exclude (a b : Slot) (adj : ownerAt D hb b∈neighbors D.labels.1 (ownerAt D hb a))
      (lo : 5≤steps a b) (hi : steps a b≤8) : False := by
    obtain ⟨fw,bw,ne⟩ := long_table a b lo hi
    have now := four_owner_turn D hb hc hu adj fw
    have rev := jump_upper D hb (b+1) a
    have limit : (steps (b+1) a:ℝ)*(arcTurnCap:ℝ)<1-(fourLimit:ℝ) := by exact_mod_cast bw
    have wrap : Window.wrap a (b+1)+Window.wrap (b+1) a=1 := by
      have nz : a.val≠(b+1).val := fun eq => ne (Fin.ext eq)
      rcases lt_or_gt_of_ne nz with q|q <;> simp [Window.wrap,q,not_lt_of_gt q]
    have sum : chordJump D hb a (b+1)+chordJump D hb (b+1) a=1 := by
      simp only [chordJump, Window.delta (D := D) (hb := hb)]
      have H : (Window.wrap a (b+1):ℝ)+(Window.wrap (b+1) a:ℝ)=1 := by exact_mod_cast wrap
      linarith only [H]
    linarith only [now,rev,limit,sum]
  by_contra! both
  rcases pick_short i j (by omega) (by omega) with L|R
  · exact exclude i j edge (by omega) L
  · exact exclude j i (neighbor_symm edge) (by omega) R

private theorem four_wrap : ∀ i j k : Slot,steps i j=4 → steps (j+1) k<12 →
    Window.wrap i (j+1)+Window.wrap (j+1) k+Window.wrap k (k+1)+Window.wrap (k+1) i=1 ∧
      steps (j+1) k+steps (k+1) i=11 := by native_decide

/-- For a four-index chord every one of the twelve exterior physical
gaps exceeds 0.071144843 turns. Its allowed distance to the common cap
is less than 0.000005178 turns, uniformly around the actual disk. -/
theorem four_external_gap (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (four : steps i j=4)
    (k : Slot) (outside : steps (j+1) k<12) :
    (71144843/1000000000:ℝ)<chordJump D hb k (k+1) := by
  have limit := four_owner_turn D hb hc hu edge ((by native_decide :
    ∀ i j : Slot,steps i j=4 → (steps i (j+1):ℚ)*arcTurnCap<1-fourLimit) i j four)
  have before := jump_upper D hb (j+1) k
  have after := jump_upper D hb (k+1) i
  obtain ⟨wrap,num⟩ := four_wrap i j k four outside
  have W : (Window.wrap i (j+1):ℝ)+(Window.wrap (j+1) k:ℝ)+
      (Window.wrap k (k+1):ℝ)+(Window.wrap (k+1) i:ℝ)=1 := by exact_mod_cast wrap
  have loop : chordJump D hb i (j+1)+chordJump D hb (j+1) k+
      chordJump D hb k (k+1)+chordJump D hb (k+1) i=1 := by
    simp only [chordJump, Window.delta (D := D) (hb := hb)]
    linarith only [W]
  have sum : (steps (j+1) k:ℝ)+(steps (k+1) i:ℝ)=11 := by exact_mod_cast num
  norm_num [fourLimit,arcTurnCap] at limit before after
  linarith only [limit,before,after,loop,sum]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
