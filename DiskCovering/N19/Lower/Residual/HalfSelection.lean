module

public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck
public import DiskCovering.N19.Lower.Residual.HalfRealization
public import DiskCovering.N19.Lower.Residual.TwoEarPair

@[expose] public section

/-!
Selection semantics for the original 217 closed boxes and the two original
pairings, roles 0+1 and 0+2.  A selected branch either contradicts the true
endpoint distance, contradicts one original infeasibility dual, or bounds
the two true triples of responsibilities.  Finite source certificates are
checked separately from the literal real geometry.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.Hexagon.HalfRealization HalfGeometryData.Hexagon
open scoped BigOperators

noncomputable section

theorem checked_entry_feasible {e : Entry} (hc : Entry.fullCheck e = true)
    {leaf : Fin 217} {role : Fin 3} (hleaf : e.input.leaf = leaf)
    (hrole : e.input.role = role) {x : Fin 3 → ℝ}
    (hx : (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes leaf).Contains x)
    {v p q t : Point} {cap : Fin 3 → ℝ}
    (hgeo : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 0) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 1)
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 2) v p q t cap) :
    DiskCovering.N19.Lower.Residual.Hexagon.GramDual.Feasible e.input.problem
      (vectors (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 0) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 1)
        (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 2) v p q t) cap := by
  have hh : e.check = true ∧ e.input.check = true ∧
      DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes e.input = true := by
    simpa only [Entry.fullCheck, Bool.and_eq_true, and_assoc] using hc
  have hbox := DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.input_contains DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes e.input hh.2.2 x
    (by simpa only [hleaf] using hx)
  rw [hrole] at hbox
  have hp := hgeo.physical (input := e.input) (hbox 0) (hbox 1) (hbox 2)
  have he := Bool.and_eq_true_iff.mp hh.1
  exact DiskCovering.N19.Lower.Residual.Hexagon.HalfRealization.build_sound he.1 he.2 hp

theorem checked_entry_infeasible {e : Entry} (hc : Entry.fullCheck e = true)
    {leaf : Fin 217} {role : Fin 3} (hleaf : e.input.leaf = leaf)
    (hrole : e.input.role = role) (hkind : e.input.kind = .infeasible)
    {x : Fin 3 → ℝ} (hx : (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes leaf).Contains x)
    {v p q t : Point} {cap : Fin 3 → ℝ}
    (hgeo : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 0) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 1)
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 2) v p q t cap) : False := by
  have hi := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  exact e.input.infeasible hi hkind _ _ (checked_entry_feasible hc hleaf hrole hx hgeo)

/-- An endpoint-distance exclusion consumes the actual chord.  The midpoint
is an explicit common unit-disk center whenever the squared chord is ≤4. -/
theorem checked_empty {c : DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.Certificate}
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.check c = true)
    (hb : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkEmpty DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes c = true)
    {leaf : Fin 217} {role : Fin 3} (hleaf : c.leaf = leaf) (hrole : c.role = role)
    {x : Fin 3 → ℝ} (hx : (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes leaf).Contains x)
    (hchord : sqDist
      (w (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 1) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 2))
      (u (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 0)) ≤ 4) : False := by
  have he : c.rLower = (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleBox (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes c.leaf) c.role).lower 0 ∧
      c.rUpper = (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleBox (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes c.leaf) c.role).upper 0 ∧
      c.sLower = (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleBox (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes c.leaf) c.role).lower 1 ∧
      c.sUpper = (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleBox (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes c.leaf) c.role).upper 1 ∧
      c.dLower = (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleBox (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes c.leaf) c.role).lower 2 ∧
      c.dUpper = (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleBox (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes c.leaf) c.role).upper 2 :=
    of_decide_eq_true hb
  have hbox := DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.role_contains (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes leaf) role x hx
  rw [hleaf, hrole] at he
  have hr : (c.rLower : ℝ) ≤ DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 0 ∧
      DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 0 ≤ (c.rUpper : ℝ) := by
    rw [he.1, he.2.1]
    exact hbox 0
  have hs : (c.sLower : ℝ) ≤ DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 1 ∧
      DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 1 ≤ (c.sUpper : ℝ) := by
    rw [he.2.2.1, he.2.2.2.1]
    exact hbox 1
  have hd : (c.dLower : ℝ) ≤ DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 2 ∧
      DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 2 ≤ (c.dUpper : ℝ) := by
    rw [he.2.2.2.2.1, he.2.2.2.2.2]
    exact hbox 2
  let a := u (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 0)
  let b := w (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 1) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x role 2)
  let m : Point := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  have ha : sqDist a m ≤ 1 := by
    change sqDist b a ≤ 4 at hchord
    dsimp [m, sqDist] at *
    nlinarith
  have hw : sqDist b m ≤ 1 := by
    change sqDist b a ≤ 4 at hchord
    dsimp [m, sqDist] at *
    nlinarith
  exact DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalf.sound c hc _ _ _ hr.1 hr.2 hs.1 hs.2 hd.1 hd.2 m ⟨ha, hw⟩

theorem Branch.sound {leaf : Fin 217} {other : Fin 3} {branch : Branch}
    (hc : branch.check leaf other = true)
    (hother : other = 1 ∨ other = 2)
    {x : Fin 3 → ℝ} (hx : (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes leaf).Contains x)
    {vl pl ql tl vr pr qr tr : Point} {cl cr : Fin 3 → ℝ}
    (hl : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines (x 0) (x 1) (x 2) vl pl ql tl cl)
    (hr : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 0) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 1)
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 2) vr pr qr tr cr) :
    (∑ j, cl j) + (∑ j, cr j) < (3731 / 10000 : ℝ) := by
  have hcheck := Bool.and_eq_true_iff.mp hc
  have hf : branch.Facts leaf other := of_decide_eq_true hcheck.2
  have hl0 : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x 0 0) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x 0 1)
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x 0 2) vl pl ql tl cl := by
    simpa only [DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters, ↓reduceIte] using hl
  cases branch with
  | empty c =>
      have hs := Bool.and_eq_true_iff.mp hcheck.1
      rcases hf with ⟨hleaf, hrole | hrole⟩
      · exact (checked_empty hs.1 hs.2 hleaf hrole hx hl0.chord).elim
      · exact (checked_empty hs.1 hs.2 hleaf hrole hx hr.chord).elim
  | infeasible e =>
      rcases hf with ⟨hleaf, hrole, hkind⟩
      rcases hrole with hrole | hrole
      · exact (checked_entry_infeasible hcheck.1 hleaf hrole hkind hx hl0).elim
      · exact (checked_entry_infeasible hcheck.1 hleaf hrole hkind hx hr).elim
  | bounds l r =>
      have hs := Bool.and_eq_true_iff.mp hcheck.1
      rcases hf with ⟨hll, hrl, hlr, hrr, hlk, hrk, hsum⟩
      have hright : r.input.role = 1 ∨ r.input.role = 2 := by
        simpa only [hrr] using hother
      let pair : DiskCovering.N19.Lower.Residual.Hexagon.TwoEarPair.Certificate := ⟨l.input, r.input, 3731 / 10000⟩
      have hp : DiskCovering.N19.Lower.Residual.Hexagon.TwoEarPair.check pair = true := by
        apply DiskCovering.N19.Lower.Residual.Hexagon.TwoEarPair.check_of
        · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs.1).1).2
        · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs.2).1).2
        · exact decide_eq_true ⟨hlk, hrk, hll.trans hrl.symm, hlr, hright, hsum⟩
      have hbound := DiskCovering.N19.Lower.Residual.Hexagon.TwoEarPair.sound pair hp _ _ _ _
        (checked_entry_feasible hs.1 hll hlr hx hl0)
        (checked_entry_feasible hs.2 hrl hrr hx hr)
      simpa only [pair, Rat.cast_div, Rat.cast_ofNat] using hbound

end
end DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection
