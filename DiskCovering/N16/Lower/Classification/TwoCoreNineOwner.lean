module

public import DiskCovering.N16.Lower.Classification.TwoCoreAdjacentSpan
public import DiskCovering.N16.Lower.Classification.TwoCoreOwnerBlock

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

private theorem cyclic_forward_radian_anchor (ρ : ℝ) (s : TwoCoreInput ρ)
    (k : Fin s.B) (j : ℕ) (hj : j < s.B) :
    circlePoint (2 * Real.pi * (twoCoreBoundaryTurn ρ s k.val +
      cyclicTurn s.B k.val j false (twoCoreBoundaryTurn ρ s))) =
    circlePoint (s.boundary.angle ⟨(k.val + j) % s.B, by
      exact Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))⟩) := by
  let a := twoCoreBoundaryTurn ρ s
  let q := (k.val + j) % s.B
  have hq : q < s.B := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
  have hturn : cyclicTurn s.B k.val j false a =
      a q - a k.val + (if s.B ≤ k.val + j then 1 else 0) := by
    rw [cyclicTurn_eq s.B k.val j false a k.isLt hj.le
      (twoCoreBoundaryTurn_first ρ s) (twoCoreBoundaryTurn_last ρ s)]
    rfl
  have haq : 2 * Real.pi * a q = s.boundary.angle ⟨q, by omega⟩ := by
    simp only [a, twoCoreBoundaryTurn, dite_eq_left hq.le, twoCoreAnchorTurn]
    field_simp [Real.pi_ne_zero]
  change circlePoint (2 * Real.pi * (a k.val + cyclicTurn s.B k.val j false a)) =
    circlePoint (s.boundary.angle ⟨q, by omega⟩)
  rw [hturn, ← haq]
  split_ifs with h
  · rw [show 2 * Real.pi * (a k.val + (a q - a k.val + 1)) =
        2 * Real.pi * a q + 2 * Real.pi by ring]
    simp [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · congr 1
    ring

/-- Three specified faces of two adjacent fans cannot span nine consecutive
owners. The middle support is between the third and sixth forward anchors. -/
theorem twoCore_nine_owner_faces_false (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 12) (start : Fin s.B) (m : ℕ) (hmlo : 3 ≤ m) (hmhi : m ≤ 6)
    (u v : Fin 16) (hl hm hr : Fin s.faces.length)
    (hlo : start.val ∈ faceVertices (s.faces.get hl))
    (hlu : u.val ∈ faceVertices (s.faces.get hl))
    (hmo : ((start.val + m) % s.B) ∈ faceVertices (s.faces.get hm))
    (hmu : u.val ∈ faceVertices (s.faces.get hm))
    (hmv : v.val ∈ faceVertices (s.faces.get hm))
    (hro : ((start.val + 8) % s.B) ∈ faceVertices (s.faces.get hr))
    (hrv : v.val ∈ faceVertices (s.faces.get hr)) : False := by
  have hstart := start.isLt
  let a := twoCoreBoundaryTurn ρ s
  let t := fun j => cyclicTurn s.B start.val j false a
  let angle := fun j => 2 * Real.pi * (a start.val + t j)
  let middle : Fin s.B := ⟨(start.val+m)%s.B, Nat.mod_lt _ (by omega)⟩
  let right : Fin s.B := ⟨(start.val+8)%s.B, Nat.mod_lt _ (by omega)⟩
  have hzero : t 0 = 0 := cyclicTurn_first s.B start.val false a start.isLt
  have hleft : circlePoint (angle 0) =
      circlePoint (s.boundary.angle ⟨start.val, by omega⟩) := by
    simpa [angle, t, a, Nat.mod_eq_of_lt start.isLt] using
      cyclic_forward_radian_anchor ρ s start 0 (by omega)
  have hmid : circlePoint (angle m) =
      circlePoint (s.boundary.angle ⟨middle.val, by omega⟩) :=
    cyclic_forward_radian_anchor ρ s start m (by omega)
  have hright : circlePoint (angle 9) =
      circlePoint (s.boundary.angle ⟨right.val+1, by omega⟩) := by
    rw [cyclic_forward_radian_anchor ρ s start 9 (by omega)]
    have hrlt := right.isLt
    have hidx : (start.val+9)%s.B < s.B+1 :=
      Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))
    have he : (start.val + 9) % s.B = (right.val + 1) % s.B := by
      simpa only [right, Nat.add_assoc] using (Nat.mod_add_mod (start.val+8) s.B 1).symm
    by_cases h : right.val + 1 = s.B
    · have hzeroIndex : (start.val+9)%s.B = 0 := by rw [he,h,Nat.mod_self]
      have hfirst : (⟨(start.val+9)%s.B, hidx⟩ : Fin (s.B+1)) = 0 :=
        Fin.ext hzeroIndex
      have hlast : (⟨right.val+1, by omega⟩ : Fin (s.B+1)) = ⟨s.B, by omega⟩ :=
        Fin.ext h
      rw [hfirst, hlast, s.boundary.first, s.boundary.last]
      simp [circlePoint]
    · have hsame : (⟨(start.val+9)%s.B, hidx⟩ : Fin (s.B+1)) =
          ⟨right.val+1, by omega⟩ := Fin.ext (he.trans (Nat.mod_eq_of_lt (by omega)))
      rw [hsame]
  have horder := (twoCore_cyclicTurn_ordered ρ s start.val start.isLt false).2.2.2.1
  have hgap := (twoCore_cyclicTurn_ordered ρ s start.val start.isLt false).2.2.2.2
  have hL : t m - t 0 < 3/5 := by
    have h := fan_gap_chain_upper t s.B _ hgap 0 m (by omega) (by omega)
    have hcast : (m : ℝ) ≤ 6 := by exact_mod_cast hmhi
    simp only [Nat.sub_zero] at h
    linarith
  have hR : t 9 - t m < 3/5 := by
    have h := fan_gap_chain_upper t s.B _ hgap m 9 (by omega) (by omega)
    have hcast : ((9-m : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show 9-m ≤ 6 by omega)
    linarith
  have hLnon : t 0 ≤ t m := horder 0 m (by omega) (by omega) (by omega)
  have hRnon : t m ≤ t 9 := horder m 9 (by omega) (by omega) (by omega)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hangle := twoCore_adjacent_fan_shared_anchor ρ s start middle right u v hl hm hr
    hlo hlu hmo hmu hmv hro hrv _ _ _ hleft hmid hright
    (by dsimp [angle]; nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr hLnon)])
    (by dsimp [angle]; nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr hRnon)])
    (by dsimp [angle]; nlinarith [mul_lt_mul_of_pos_left hL hpi])
    (by dsimp [angle]; nlinarith [mul_lt_mul_of_pos_left hR hpi])
  have hblock := twoCoreOwnerBlock_sum ρ s start 9 (by omega)
  apply twoCore_nine_owner_shared_anchor_false ρ s hB (twoCoreOwnerBlockSet ρ s start 9)
    (twoCoreOwnerBlock_card ρ s start 9 (by omega)) _ hangle
  rw [hblock]
  change 2 * Real.pi * t 9 ≤ angle 9 - angle 0
  dsimp [angle]
  rw [hzero]
  ring_nf
  exact le_rfl

end
end DiskCovering.N16.Lower.Classification
