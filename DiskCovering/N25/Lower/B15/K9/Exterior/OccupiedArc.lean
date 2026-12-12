module

public import DiskCovering.N25.Lower.B15.K9.Exterior.NormalizedWindows
public import DiskCovering.Geometry.Basic.PrincipalAngleLift

@[expose] public section

/-! Extremal switches on one actual covered arc. A complementary gap is
between consecutive occupied labels and has enough original arc capacity. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.OccupiedArc
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open scoped BigOperators

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ)

def phase (i : Fin C.boundary.count) : ℝ := C.boundary.turns i.succ

theorem phase_lt {i j : Fin C.boundary.count} (h : i.val<j.val) :
    phase C i<phase C j := C.boundary.turns_strict (Fin.lt_def.mpr (by simp [h]))

theorem spread (i j : Fin C.boundary.count) : phase C i<phase C j+1 := by
  have before := C.boundary.turns_strict (show (0 : Fin (C.boundary.count+1))<j.succ by
    apply Fin.lt_def.mpr; simp)
  have after := C.boundary.turns_strict.monotone (show i.succ≤Fin.last C.boundary.count by
    apply Fin.le_def.mpr; simp only [Fin.val_succ,Fin.val_last]; exact i.isLt)
  have hp : C.boundary.turns (Fin.last C.boundary.count)=C.boundary.turns 0+1 := C.boundary.period
  dsimp only [phase]
  linarith

theorem turn_lt_one (a b : Fin C.boundary.count) : turn C a b<1 := by
  by_cases h : a.val≤b.val
  · have one := spread C b a
    simpa only [phase,turn,ite_eq_left h] using sub_lt_iff_lt_add.mpr (by linarith : phase C b<1+phase C a)
  · have strict := phase_lt C (Nat.lt_of_not_ge h)
    simp only [turn,ite_eq_right h]
    dsimp only [phase] at strict
    linarith

theorem index_order {a b d : Fin C.boundary.count} (h : turn C a b≤turn C a d) :
    width a b≤width a d := by
  by_contra bad
  have ha := a.isLt
  have hb := b.isLt
  have hd := d.isLt
  by_cases l : a.val≤b.val <;> by_cases r : a.val≤d.val <;>
    simp only [width,turn,l,r,ite_true,ite_false] at bad h
  · have cmp := phase_lt C (show d.val<b.val by omega)
    dsimp only [phase] at cmp
    linarith
  · omega
  · have bound := spread C d b
    dsimp only [phase] at bound
    linarith
  · have cmp := phase_lt C (show d.val<b.val by omega)
    dsimp only [phase] at cmp
    linarith

private theorem integer_shift {z : Fin C.boundary.count} {u : ℝ}
    (h : boundaryPoint u=C.boundary.switch z) : ∃k : ℤ, u-phase C z=(k : ℝ) := by
  let q := C.boundary.switch z
  have one : length q=1 := by simp [length,q,C.boundary.switch_unit]
  apply DiskCovering.Geometry.Basic.PrincipalAngleLift.polar_phase_difference_integer (p:=q) (by linarith)
  · rw [one]
    simpa only [q,boundaryPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,one_mul] using h.symm
  · rw [one]
    simp [q,phase,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch,boundaryPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]

private theorem unique_turn {a b : Fin C.boundary.count} {u v : ℝ} (lo : 0≤v-u) (hi : v-u<1)
    (ua : boundaryPoint u=C.boundary.switch a) (vb : boundaryPoint v=C.boundary.switch b) :
    turn C a b=v-u := by
  obtain ⟨j,hj⟩ := integer_shift C ua
  obtain ⟨k,hk⟩ := integer_shift C vb
  let n : ℤ := if a.val≤b.val then j-k else j-k+1
  have hn : turn C a b-(v-u)=(n : ℝ) := by
    dsimp only [phase] at hj hk
    by_cases h : a.val ≤ b.val <;> dsimp only [n,turn] <;> simp only [h,ite_true,ite_false] <;>
      push_cast <;> linarith
  have neg : (-1 : ℝ)<(n : ℝ) := by linarith [turn_nonneg C a b]
  have pos : (n : ℝ)<1 := by linarith [turn_lt_one C a b]
  have l : (-1 : ℤ)<n := by exact_mod_cast neg
  have r : n<1 := by exact_mod_cast pos
  have zero : n=0 := by omega
  rw [zero,Int.cast_zero] at hn
  linarith

def complementWidth {n : Nat} (a b : Fin n) : Nat := n-width a b

theorem complement (a b : Fin C.boundary.count) (he : a≠b) :
    turn C a b+turn C b a=1 ∧ complementWidth a b=width b a := by
  have ha := a.isLt
  have hb := b.isLt
  have hn : a.val≠b.val := fun h => he (Fin.ext h)
  dsimp only [turn,width,complementWidth]
  split_ifs
  · exfalso; omega
  · exact ⟨by ring,by omega⟩
  · exact ⟨by ring,by omega⟩
  · exfalso; omega

/-- Picking extremal representatives from the common disk proves that every
occupied label occurs between the same two switches in positive order. -/
theorem extremal (S : Finset (Fin C.boundary.count)) (nonempty : S.Nonempty)
    (distinct : ∃i∈S, ∃j∈S,i≠j) {φ L : ℝ} (bound : L<1)
    (common : ∀i∈S, ∃u, boundaryPoint u=C.boundary.switch i ∧ |u-φ|<L/2) :
    ∃a∈S, ∃b∈S, a≠b ∧ turn C a b<L ∧ (∀z∈S,width a z≤width a b) ∧
      1-L<(complementWidth a b : ℝ)*(Classification.AngularCaps.cap 0 : ℝ) := by
  classical
  let lift := fun i => if hi : i∈S then Classical.choose (common i hi) else 0
  have record (i : Fin C.boundary.count) (hi : i∈S) :
      boundaryPoint (lift i)=C.boundary.switch i ∧ |lift i-φ|<L/2 := by
    simpa only [lift,dite_eq_left hi] using Classical.choose_spec (common i hi)
  obtain ⟨a,ha,small⟩ := S.exists_min_image lift nonempty
  obtain ⟨b,hb,large⟩ := S.exists_max_image lift nonempty
  have smallgap (j : Fin C.boundary.count) (hj : j∈S) : lift j-lift a<L := by
    have left := (abs_lt.mp (record a ha).2).1
    have right := (abs_lt.mp (record j hj).2).2
    linarith
  have same (j : Fin C.boundary.count) (hj : j∈S) : turn C a j=lift j-lift a :=
    unique_turn C (sub_nonneg.mpr (small j hj)) ((smallgap j hj).trans bound) (record a ha).1 (record j hj).1
  have within (j : Fin C.boundary.count) (hj : j∈S) : width a j≤width a b :=
    index_order C (by rw [same j hj,same b hb]; linarith [large j hj])
  have diff : a≠b := by
    rintro rfl
    have collapse (i : Fin C.boundary.count) (hi : i∈S) : i=a := by
      apply Fin.ext
      have h := within i hi
      have hv := i.isLt
      have av := a.isLt
      by_cases e : a.val ≤ i.val <;> simp only [width,le_refl,ite_true,e,ite_false] at h <;> omega
    obtain ⟨i,hi,j,hj,neq⟩ := distinct
    exact neq ((collapse i hi).trans (collapse j hj).symm)
  have upper : turn C a b<L := by rw [same b hb]; exact smallgap b hb
  have comp := complement C a b diff
  have gap := turn_le C b a
  rw [←comp.2] at gap
  exact ⟨a,ha,b,hb,diff,upper,within,by linarith [comp.1]⟩

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.OccupiedArc
