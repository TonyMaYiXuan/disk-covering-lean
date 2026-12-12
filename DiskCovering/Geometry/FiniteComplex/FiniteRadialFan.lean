module

public import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

/-! A finite algebraic upper-covering entrance.  Three surrounding rays,
positive consecutive determinants, a covered chord fan and endpoint disks
suffice for the whole closed unit disk.  No winding-number theorem, inverse
trigonometry, or sampled angle ordering is needed. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteRadialFan
open DiskCovering.Geometry.Basic (InTriangle cross sector_triangle_or_cap sqNorm)
open DiskCovering.Geometry.Circle (CircularCap)

def next {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩

theorem exists_sign_transition {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ)
    (hp : ∃ i, 0 ≤ f i) (hm : ∃ i, f i ≤ 0) :
    ∃ i, 0 ≤ f i ∧ f (next hn i) ≤ 0 := by
  classical
  by_contra hnone
  have hstep (i : Fin n) (hi : 0 ≤ f i) : 0 < f (next hn i) := by
    apply lt_of_not_ge
    intro hle
    exact hnone ⟨i, hi, hle⟩
  obtain ⟨s, hs⟩ := hp
  have hseq (k : ℕ) : 0 < f ⟨(s.val+k+1)%n, Nat.mod_lt _ hn⟩ := by
    induction k with
    | zero => simpa only [Nat.add_zero, next] using hstep s hs
    | succ k ih =>
        have h := hstep ⟨(s.val+k+1)%n, Nat.mod_lt _ hn⟩ ih.le
        have he : next hn ⟨(s.val+k+1)%n, Nat.mod_lt _ hn⟩ =
            (⟨(s.val+(k+1)+1)%n, Nat.mod_lt _ hn⟩ : Fin n) := by
          apply Fin.ext
          dsimp only [next]
          rw [Nat.mod_add_mod]
          congr 1
        rw [he] at h
        exact h
  obtain ⟨j, hj⟩ := hm
  let k := j.val+n-s.val-1
  have he : s.val+k+1 = j.val+n := by
    have hsn := s.isLt
    dsimp [k]
    omega
  have hidx : (⟨(s.val+k+1)%n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
    apply Fin.ext
    simp [he, Nat.mod_eq_of_lt j.isLt]
  have h := hseq k
  rw [hidx] at h
  exact (not_lt_of_ge hj) h

theorem plucker_cross (a b c p : Point) :
    cross b c * cross a p + cross c a * cross b p +
      cross a b * cross c p = 0 := by
  dsimp [cross]
  ring

theorem sector_exists {n : ℕ} (hn : 0 < n) (a : Fin n → Point)
    (i j k : Fin n)
    (hij : 0 < cross (a i) (a j)) (hjk : 0 < cross (a j) (a k))
    (hki : 0 < cross (a k) (a i)) (p : Point) :
    ∃ t, 0 ≤ cross (a t) p ∧ 0 ≤ cross p (a (next hn t)) := by
  have hid := plucker_cross (a i) (a j) (a k) p
  have hp : ∃ t, 0 ≤ cross (a t) p := by
    by_contra! h
    have h1 := mul_neg_of_pos_of_neg hjk (h i)
    have h2 := mul_neg_of_pos_of_neg hki (h j)
    have h3 := mul_neg_of_pos_of_neg hij (h k)
    linarith
  have hm : ∃ t, cross (a t) p ≤ 0 := by
    by_contra! h
    have h1 := mul_pos hjk (h i)
    have h2 := mul_pos hki (h j)
    have h3 := mul_pos hij (h k)
    linarith
  obtain ⟨t, ht, ht'⟩ := exists_sign_transition hn (fun v => cross (a v) p) hp hm
  refine ⟨t, ht, ?_⟩
  have hswap : cross p (a (next hn t)) = -cross (a (next hn t)) p := by
    dsimp [cross]
    ring
  rw [hswap]
  exact neg_nonneg.mpr ht'

/-- A complete upper-covering theorem.  The fan-triangle premise can be
supplied by the existing exact mesh-rewrite checker.  The cap conclusion
uses only actual endpoint rod bounds and unit-anchor identities. -/
theorem covers_of_fan {B n : ℕ} (hB : 0 < B) (a : Fin B → Point)
    (centers : Fin n → Point) (owner : Fin B → Fin n) (r : ℝ)
    (hr : 0 ≤ r) (hrsmall : r^2 < 1)
    (i j k : Fin B)
    (hij : 0 < cross (a i) (a j)) (hjk : 0 < cross (a j) (a k))
    (hki : 0 < cross (a k) (a i))
    (hunit : ∀ t, sqNorm (a t) = 1)
    (hcross : ∀ t, 0 < cross (a t) (a (next hB t)))
    (hleft : ∀ t, sqDist (a t) (centers (owner t)) ≤ r^2)
    (hright : ∀ t, sqDist (a (next hB t)) (centers (owner t)) ≤ r^2)
    (hfan : ∀ t p, InTriangle (0,0) (a t) (a (next hB t)) p →
      ∃ c, sqDist p (centers c) ≤ r^2) :
    covers n centers r := by
  refine ⟨hr, ?_⟩
  intro p hp
  obtain ⟨t, ht, ht'⟩ := sector_exists hB a i j k hij hjk hki p
  obtain htri | hcap := sector_triangle_or_cap (hunit t) (hunit (next hB t))
    hp (hcross t) ht ht'
  · exact hfan t p htri
  · exact ⟨owner t, Circle.CircularCap.distance_le (hunit t) (hunit (next hB t))
      hrsmall (hleft t) (hright t) hcap⟩

end DiskCovering.Geometry.FiniteComplex.FiniteRadialFan
