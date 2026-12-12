module

public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-! A direct algebraic partition of the unit disk by a unit-vertex polygon.

An exterior half-plane of a positively oriented unit chord is its short
circular cap.  A point inside every polygon half-plane belongs to the fan
from vertex zero, by a finite adjacent-sign argument.  Thus there is no
assumed planar embedding, winding number, or global triangulation theorem.
-/

namespace DiskCovering.N20.Upper.Polygon
open Geometry.Rod (orient orient_reverse triangle_of_halfplanes)
open Geometry.Basic (cross dot sqNorm sqNorm_nonneg vadd vsub)
open Geometry.Circle (CircularCap)

theorem cap_of_outer_halfplane {a b p : Point}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hab : 0 < cross a b) (hp : inUnitDisk p) (hout : orient a b p ≤ 0) :
    CircularCap a b p := by
  refine ⟨hp, ?_⟩
  have hfactor : 0 ≤ 1 + dot a b := by
    have hn := sqNorm_nonneg (vadd a b)
    dsimp [sqNorm, vadd, dot] at *
    nlinarith only [ha, hb, hn]
  have hid : cross a b * (dot (vadd a b) p - dot (vadd a b) a) =
      -(1 + dot a b) * orient a b p := by
    dsimp [sqNorm, cross, dot, vadd, orient, vsub] at *
    linear_combination
      (b.2*p.1-b.1*p.2-(a.1*b.2-a.2*b.1))*ha +
      (a.1*p.2-a.2*p.1)*hb
  have hprod : 0 ≤ cross a b * (dot (vadd a b) p - dot (vadd a b) a) := by
    rw [hid]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hfactor) hout
  have hh := ((mul_nonneg_iff_of_pos_left hab).mp hprod)
  linarith

/-- An adjacent change of sign occurs between finite endpoint signs. -/
theorem adjacent_sign_change (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ)
    (h0 : 0 ≤ f 0) (hnf : f n ≤ 0) :
    ∃ i : Fin n, 0 ≤ f i.val ∧ f (i.val + 1) ≤ 0 := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases h1 : f 1 ≤ 0
    · exact ⟨0, h0, h1⟩
    · have hnpos : 0 < n := by
        by_contra! hz
        have hn0 : n = 0 := by omega
        subst n
        exact h1 hnf
      obtain ⟨i, hi, hi1⟩ := ih hnpos (fun k => f (k+1))
        (le_of_not_ge h1) (by simpa [Nat.succ_eq_add_one] using hnf)
      refine ⟨⟨i.val+1, by omega⟩, ?_, ?_⟩
      · exact hi
      · simpa [Nat.add_assoc] using hi1

/-- The fan is an exact finite list, not an abstract coverage premise. -/
def fan (n : ℕ) : List Geometry.Rod.MeshCertificate.Face :=
  (List.range (n-2)).map (fun i => ⟨0, i+1, i+2⟩)

theorem fan_mem (n i : ℕ) (hi : i < n-2) :
    (⟨0, i+1, i+2⟩ : Geometry.Rod.MeshCertificate.Face) ∈ fan n := by
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- For arbitrary unit anchors satisfying the stated finite orientation
tests, every unit-disk point lies in a literal fan triangle or a short cap.
The implication does not require that the full boundary was already proved
to be a simple polygon. -/
theorem disk_partition (n : ℕ) (hn : 3 ≤ n) (q : ℕ → Point)
    (hunit : ∀ i, i < n → sqNorm (q i) = 1)
    (hedge : ∀ i, i < n → 0 < cross (q i) (q ((i+1)%n)))
    (hfan : ∀ i, i < n-2 → 0 < orient (q 0) (q (i+1)) (q (i+2)))
    (p : Point) (hp : inUnitDisk p) :
    Geometry.Rod.MeshCertificate.Contains q (fan n) p ∨
      ∃ i : Fin n, CircularCap (q i.val) (q ((i.val+1)%n)) p := by
  classical
  by_cases hout : ∃ i : Fin n, orient (q i.val) (q ((i.val+1)%n)) p ≤ 0
  · obtain ⟨i, hi⟩ := hout
    right
    refine ⟨i, cap_of_outer_halfplane (hunit i.val i.isLt)
      (hunit ((i.val+1)%n) (Nat.mod_lt _ (by omega))) (hedge i.val i.isLt) hp hi⟩
  · have hinside : ∀ i : Fin n, 0 ≤ orient (q i.val) (q ((i.val+1)%n)) p := by
      intro i
      have h : ¬orient (q i.val) (q ((i.val+1)%n)) p ≤ 0 :=
        fun h => hout ⟨i,h⟩
      exact (lt_of_not_ge h).le
    let f : ℕ → ℝ := fun k => orient (q 0) (q (k+1)) p
    have hfirst : 0 ≤ f 0 := by
      have h := hinside ⟨0, by omega⟩
      simpa [f, Nat.mod_eq_of_lt (show 1 < n by omega)] using h
    have hlast : f (n-2) ≤ 0 := by
      have h := hinside ⟨n-1, by omega⟩
      have hsum : n-1+1 = n := by omega
      have hidx : n-2+1 = n-1 := by omega
      rw [hsum, Nat.mod_self, orient_reverse] at h
      simpa only [f, hidx] using neg_nonneg.mp h
    obtain ⟨i, hi, hi1⟩ := adjacent_sign_change (n-2) (by omega) f hfirst hlast
    left
    refine ⟨⟨0,i.val+1,i.val+2⟩, fan_mem n i.val i.isLt, ?_⟩
    apply triangle_of_halfplanes (hfan i.val i.isLt)
    · exact hi
    · have h := hinside ⟨i.val+1, by omega⟩
      simpa only [Nat.add_assoc, Nat.reduceAdd,
        Nat.mod_eq_of_lt (show i.val+2 < n by omega)] using h
    · rw [orient_reverse]
      have h : orient (q 0) (q (i.val+2)) p ≤ 0 := by
        simpa [f, Nat.add_assoc] using hi1
      exact neg_nonneg.mpr h

end DiskCovering.N20.Upper.Polygon
