module

public import DiskCovering.N29.Lower.Residual.Bridge.Chord
meta import DiskCovering.N29.Lower.Residual.Bridge.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot chordJump fourLimit four_external_gap four_owner_turn jump_upper ownerAt steps)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)

def knot (i : Slot) := arcStart D.turns (finCongr hb.symm i)

theorem knot_of_lift (i j : Slot) :
    boundaryPoint (Bridge.Receiver.BridgeLeaf.Window.turn D hb j + (Bridge.Receiver.BridgeLeaf.Window.wrap i j : ℝ)) = knot D hb j := by
  change boundaryPoint (Bridge.Receiver.BridgeLeaf.Window.turn D hb j + (Bridge.Receiver.BridgeLeaf.Window.wrap i j : ℝ)) =
    boundaryPoint (Bridge.Receiver.BridgeLeaf.Window.turn D hb j)
  by_cases e : j.val < i.val <;> simp [Bridge.Receiver.BridgeLeaf.Window.wrap, e, boundaryPoint_period_one]

theorem chordJump_eq_lift (i j : Slot) : chordJump D hb i j =
    Bridge.Receiver.BridgeLeaf.Window.turn D hb j + (Bridge.Receiver.BridgeLeaf.Window.wrap i j : ℝ) - Bridge.Receiver.BridgeLeaf.Window.turn D hb i := by
  rw [chordJump, Bridge.Receiver.BridgeLeaf.Window.delta (D := D) (hb := hb)]
  ring

private def gapFloor (long : Bool) : ℚ := if long then 146199748/1000000000 else 71144843/1000000000
private def lengthFloor (long : Bool) : ℚ := if long then 8866/10000 else 4433/10000

private theorem margin (long : Bool) : (lengthFloor long:ℝ)≤2*Real.sin (Real.pi*(gapFloor long:ℝ)) := by
  have s := (Exact.Interval.RationalTrig.sinTurnBounds_sound (gapFloor long/2) (lengthFloor long/2) 1
    (by cases long <;> native_decide)).1
  have eq : 2*Real.pi*((gapFloor long/2:ℚ):ℝ)=Real.pi*(gapFloor long:ℝ) := by push_cast; ring
  rw [eq] at s
  push_cast at s
  linarith only [s]

private theorem wide_endpoints (long : Bool) (i j : Slot) (lo : (gapFloor long:ℝ)≤chordJump D hb i j)
    (hi : chordJump D hb i j≤1/2) : (lengthFloor long:ℝ)≤length (vsub (knot D hb i) (knot D hb j)) := by
  let a := Bridge.Receiver.BridgeLeaf.Window.turn D hb i
  let b := Bridge.Receiver.BridgeLeaf.Window.turn D hb j+(Bridge.Receiver.BridgeLeaf.Window.wrap i j:ℝ)
  have eq : chordJump D hb i j=b-a := chordJump_eq_lift D hb i j
  rw [eq] at lo hi
  have same : boundaryPoint b=knot D hb j := knot_of_lift D hb i j
  have non : 0≤(gapFloor long:ℝ) := by cases long <;> norm_num [gapFloor]
  have h := Geometry.FiniteComplex.FiniteRodArc.chord_sine_le (non.trans lo) (by linarith : b-a≤1)
    (le_refl (length (vsub (boundaryPoint a) (boundaryPoint b))))
  have comp := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x:=Real.pi*(gapFloor long:ℝ)) (y:=Real.pi*(b-a))
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left lo Real.pi_pos.le)
  rw [same] at h
  change (lengthFloor long:ℝ)≤length (vsub (boundaryPoint a) (knot D hb j))
  linarith only [margin long,comp,h]

private def mix (t : ℝ) (a b : Point) := vadd (vsmul (1-t) a) (vsmul t b)
private theorem mix_norm (t : ℝ) (a b : Point) (ha : sqNorm a=1) (hb : sqNorm b=1) :
    length (mix t a b)^2=1-t*(1-t)*length (vsub a b)^2 := by
  simp only [length_sq]
  dsimp [mix,vadd,vsmul,vsub,sqNorm] at *
  linear_combination (1-t)*ha+t*hb

private theorem mix_distance (t : ℝ) (a b x : Point) :
    length (vsub (mix t a b) x)^2=(1-t)*length (vsub a x)^2+
      t*length (vsub b x)^2-t*(1-t)*length (vsub a b)^2 := by
  simp only [length_sq]; dsimp [mix,vadd,vsmul,vsub,sqNorm]; ring

private theorem radial (long : Bool) (a b x : Point) (ha : sqNorm a=1) (hb : sqNorm b=1)
    (L : (lengthFloor long:ℝ)≤length (vsub a b))
    (A : length (vsub a x)≤(Root.cap:ℝ))
    (B : length (vsub b x)≤(if long then 3 else 1:ℝ)*(Root.cap:ℝ)) :
    (if long then 91/100 else 97/100:ℝ)≤length x := by
  let t : ℝ := if long then 1/4 else 1/2
  have up := length_vsub_triangle a x b
  rw [length_vsub_swap x b] at up
  have sn := mix_norm t a b ha hb
  have sd := mix_distance t a b x
  have tri := length_vsub_triangle (mix t a b) x (0,0)
  rw [length_vsub_zero,length_vsub_zero] at tri
  have AA := pow_le_pow_left₀ (length_nonneg _) A 2
  have BB := pow_le_pow_left₀ (length_nonneg _) B 2
  have bd : length (vsub a b)≤(Root.cap:ℝ)+(if long then 3 else 1:ℝ)*(Root.cap:ℝ) := up.trans (add_le_add A B)
  have LL := pow_le_pow_left₀ (show 0≤(lengthFloor long:ℝ) by cases long <;> norm_num [lengthFloor]) L 2
  have UU := pow_le_pow_left₀ (length_nonneg _) bd 2
  have nn := length_nonneg (mix t a b)
  have nd := length_nonneg (vsub (mix t a b) x)
  cases long <;> norm_num [lengthFloor,Root.cap,t] at AA BB LL UU sn sd nn nd tri ⊢
  · have m : 975/1000≤length (mix (1/2) a b) := by nlinarith only [UU,sn,nn]
    have e : length (vsub (mix (1/2) a b) x)≤5/1000 := by nlinarith only [AA,BB,LL,sd,nd]
    linarith only [tri,m,e]
  · have m : 923/1000≤length (mix (1/4) a b) := by nlinarith only [UU,sn,nn]
    have e : length (vsub (mix (1/4) a b) x)≤13/1000 := by nlinarith only [AA,BB,LL,sd,nd]
    linarith only [tri,m,e]

theorem two_rods (hc : covers n d r) (k : Slot) :
    length (vsub (knot D hb k) (d (ownerAt D hb k)))≤r ∧
    length (vsub (knot D hb (k+1)) (d (ownerAt D hb k)))≤r := by
  constructor
  · exact length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc
      (D.arcs.closed_arcs.cell_at (finCongr hb.symm k) ⟨le_rfl,D.arcs.closed_arcs.2.1 _⟩))
  · change length (vsub (arcStart D.turns (finCongr hb.symm (Bridge.Receiver.BridgeLeaf.Window.next17 k)))
      (d (ownerAt D hb k))) ≤ r
    rw [←Bridge.Receiver.BridgeLeaf.Window.castNext hb.symm k,←D.arcs.closed_arcs.switch_next]
    exact length_le_radius_of_sqDist_le hc.1 (D.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm k)).2.2

/-- A genuine four-index OO chord forces twelve high-radial owners and
two further high-radial chord ends in the same original diagram. -/
theorem four_radii (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (four : steps i j=4) :
    (91/100:ℝ)≤length (d (ownerAt D hb i)) ∧ (91/100:ℝ)≤length (d (ownerAt D hb j)) ∧
    ∀ k : Slot,steps (j+1) k<12 → (97/100:ℝ)≤length (d (ownerAt D hb k)) := by
  have circ (k : Slot) : sqNorm (knot D hb k)=1 := boundaryPoint_sqNorm _
  have count := (by native_decide : ∀ i j : Slot,steps i j=4 → steps (j+1) i=12 ∧
    Bridge.Receiver.BridgeLeaf.Window.wrap i (j+1)+Bridge.Receiver.BridgeLeaf.Window.wrap (j+1) i=1 ∧ (steps i (j+1):ℚ)*arcTurnCap<1-fourLimit) i j four
  obtain ⟨twelve,wrap,short⟩ := count
  have rev := jump_upper D hb (j+1) i
  rw [twelve] at rev
  have loop : chordJump D hb i (j+1)+chordJump D hb (j+1) i=1 := by
    simp only [chordJump, Bridge.Receiver.BridgeLeaf.Window.delta (D := D) (hb := hb)]
    have W : (Bridge.Receiver.BridgeLeaf.Window.wrap i (j+1):ℝ)+(Bridge.Receiver.BridgeLeaf.Window.wrap (j+1) i:ℝ)=1 := by exact_mod_cast wrap
    linarith only [W]
  have min : (gapFloor true:ℝ)≤chordJump D hb i (j+1) := by
    norm_num [gapFloor,arcTurnCap] at rev ⊢
    linarith only [loop,rev]
  have max := four_owner_turn D hb hc hu edge short
  have chord := wide_endpoints D hb true i (j+1) min (max.le.trans (by norm_num [fourLimit]))
  have e := edge_length D hc edge
  have l := (two_rods D hb hc i).1
  have z := (two_rods D hb hc j).2
  have capL := length_vsub_triangle (knot D hb (j+1)) (d (ownerAt D hb j)) (d (ownerAt D hb i))
  rw [length_vsub_swap (d (ownerAt D hb j)) (d (ownerAt D hb i))] at capL
  have capR := length_vsub_triangle (knot D hb i) (d (ownerAt D hb i)) (d (ownerAt D hb j))
  refine ⟨radial true _ _ _ (circ i) (circ (j+1)) chord (l.trans hu) (by change _≤3*(Root.cap:ℝ); linarith only [capL,z,e,hu]),
    radial true _ _ _ (circ (j+1)) (circ i) (by simpa only [length_vsub_swap (knot D hb (j+1)) (knot D hb i)] using chord)
      (z.trans hu) (by change _≤3*(Root.cap:ℝ); linarith only [capR,l,e,hu]),?_⟩
  intro k inside
  have low := four_external_gap D hb hc hu edge four k inside
  have up := jump_upper D hb k (k+1)
  rw [(by decide : ∀ i : Slot,steps i (i+1)=1) k] at up
  have floor : (gapFloor false : ℝ) ≤ chordJump D hb k (k+1) := by
    norm_num [gapFloor]
    exact low.le
  have hL := wide_endpoints D hb false k (k+1) floor (up.trans (by norm_num [arcTurnCap]))
  have rod := two_rods D hb hc k
  exact radial false _ _ _ (circ k) (circ (k+1)) hL (rod.1.trans hu) (by simpa using rod.2.trans hu)

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf
