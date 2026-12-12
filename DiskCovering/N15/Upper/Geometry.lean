module

public import DiskCovering.N15.Upper.IntervalCertificate
public import DiskCovering.N15.Configuration

@[expose] public section

/-! Pointwise coverage lemmas.  The argument uses finite triangle rewrites
and oriented halfplanes; it does not assume a PL embedding, a topological
disk classification, or an unproved winding-number computation. -/
namespace DiskCovering.N15.Upper
open Geometry.Basic (InTriangle common_witness_covers cross disk_contains_barycentric dot sqNorm sqNorm_nonneg switching_triangle_covered vadd vsub)
open Geometry.Rod (orient orient_reverse triangle_of_halfplanes)
open Geometry.Circle (CircularCap)
open Geometry.Rod.MeshCertificate

/-- A single closed disk contains the convex hull of its three vertices. -/
theorem one_disk_triangle {a b c o p : Point} {r : ℝ}
    (ha : sqDist a o ≤ r ^ 2) (hb : sqDist b o ≤ r ^ 2)
    (hc : sqDist c o ≤ r ^ 2) (hp : InTriangle a b c p) :
    sqDist p o ≤ r ^ 2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![a, b, c] p o r hw hs hx hy
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb
  · simpa using hc

/-- Two center disks cover their switching triangle with a common point. -/
theorem two_disk_triangle {q a b p : Point} {r : ℝ}
    (ha : sqDist q a ≤ r ^ 2) (hb : sqDist q b ≤ r ^ 2)
    (hp : InTriangle q a b p) : sqDist p a ≤ r ^ 2 ∨ sqDist p b ≤ r ^ 2 :=
  switching_triangle_covered ha hb (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)

/-- The common witness need not be interior to the center triangle. -/
theorem three_disk_triangle {a b c q p : Point} {r : ℝ}
    (ha : sqDist q a ≤ r ^ 2) (hb : sqDist q b ≤ r ^ 2)
    (hc : sqDist q c ≤ r ^ 2) (hp : InTriangle a b c p) :
    sqDist p a ≤ r ^ 2 ∨ sqDist p b ≤ r ^ 2 ∨ sqDist p c ≤ r ^ 2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have hcover : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      sqDist q (![a, b, c] i) ≤ r ^ 2 := by
    intro i hi
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc
  obtain ⟨i, hi, h⟩ := common_witness_covers Finset.univ w ![a, b, c] q p r
    (fun i _ => hw i) (by simpa using hs) (by simpa using hx) (by simpa using hy) hcover
  fin_cases i
  · exact Or.inl (by simpa using h)
  · exact Or.inr (Or.inl (by simpa using h))
  · exact Or.inr (Or.inr (by simpa using h))

/-- For a positively oriented short chord, the right halfplane inside the
unit disk is exactly its circular cap.  Only the implication needed below
is stated; all endpoint equalities are retained exactly. -/
theorem cap_of_right_halfplane {a b p : Point}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hk : 0 < cross a b)
    (hp : inUnitDisk p) (hside : orient a b p ≤ 0) : CircularCap a b p := by
  refine ⟨hp, ?_⟩
  have hnormal : 0 ≤ 1 + dot a b := by
    have h := sqNorm_nonneg (vadd a b)
    dsimp [sqNorm, vadd, dot] at *
    nlinarith
  have hid : cross a b * (dot (vadd a b) p - dot (vadd a b) a) =
      -(1 + dot a b) * orient a b p := by
    dsimp [sqNorm] at ha hb
    dsimp [cross, dot, vadd, orient, vsub]
    linear_combination
      (b.2 * p.1 - b.1 * p.2 - (a.1 * b.2 - a.2 * b.1)) * ha +
      (a.1 * p.2 - a.2 * p.1) * hb
  have hprod : 0 ≤ cross a b * (dot (vadd a b) p - dot (vadd a b) a) := by
    rw [hid]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hnormal) hside
  by_contra! hn
  have := mul_neg_of_pos_of_neg hk (sub_neg.mpr hn)
  linarith

/-- The nine-triangle fan contains every point on the inner side of all
11 boundary chords.  The proof is a finite sign-change argument along
rays from anchor 0; it requires no angular branch selection. -/
theorem initial_fan_contains (z : Root.Vector) (hz : Root.tightBox.Contains z)
    (p : Point)
    (hinside : ∀ i : Fin 11,
      0 ≤ orient (Root.node z i.val) (Root.node z ((i.val + 1) % 11)) p) :
    Geometry.Rod.MeshCertificate.Contains (Root.node z) initialFaces p := by
  have h1 : 0 ≤ orient (Root.node z 0) (Root.node z 1) p := by
    simpa using hinside 0
  have h10 : orient (Root.node z 0) (Root.node z 10) p ≤ 0 := by
    have h := hinside 10
    norm_num at h
    rw [orient_reverse] at h
    simpa only [Root.node_zero] using (neg_nonneg.mp h)
  by_cases h2 : 0 ≤ orient (Root.node z 0) (Root.node z 2) p
  · by_cases h3 : 0 ≤ orient (Root.node z 0) (Root.node z 3) p
    · by_cases h4 : 0 ≤ orient (Root.node z 0) (Root.node z 4) p
      · by_cases h5 : 0 ≤ orient (Root.node z 0) (Root.node z 5) p
        · by_cases h6 : 0 ≤ orient (Root.node z 0) (Root.node z 6) p
          · by_cases h7 : 0 ≤ orient (Root.node z 0) (Root.node z 7) p
            · by_cases h8 : 0 ≤ orient (Root.node z 0) (Root.node z 8) p
              · by_cases h9 : 0 ≤ orient (Root.node z 0) (Root.node z 9) p
                · refine ⟨⟨0, 9, 10⟩, by decide, ?_⟩
                  apply triangle_of_halfplanes
                  · exact initial_orientation z hz ⟨0, 9, 10⟩ (by decide)
                  · exact h9
                  · simpa using hinside 9
                  · rw [orient_reverse]
                    exact neg_nonneg.mpr h10
                · refine ⟨⟨0, 8, 9⟩, by decide, ?_⟩
                  apply triangle_of_halfplanes
                  · exact initial_orientation z hz ⟨0, 8, 9⟩ (by decide)
                  · exact h8
                  · simpa using hinside 8
                  · rw [orient_reverse]
                    exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h9))
              · refine ⟨⟨0, 7, 8⟩, by decide, ?_⟩
                apply triangle_of_halfplanes
                · exact initial_orientation z hz ⟨0, 7, 8⟩ (by decide)
                · exact h7
                · simpa using hinside 7
                · rw [orient_reverse]
                  exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h8))
            · refine ⟨⟨0, 6, 7⟩, by decide, ?_⟩
              apply triangle_of_halfplanes
              · exact initial_orientation z hz ⟨0, 6, 7⟩ (by decide)
              · exact h6
              · simpa using hinside 6
              · rw [orient_reverse]
                exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h7))
          · refine ⟨⟨0, 5, 6⟩, by decide, ?_⟩
            apply triangle_of_halfplanes
            · exact initial_orientation z hz ⟨0, 5, 6⟩ (by decide)
            · exact h5
            · simpa using hinside 5
            · rw [orient_reverse]
              exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h6))
        · refine ⟨⟨0, 4, 5⟩, by decide, ?_⟩
          apply triangle_of_halfplanes
          · exact initial_orientation z hz ⟨0, 4, 5⟩ (by decide)
          · exact h4
          · simpa using hinside 4
          · rw [orient_reverse]
            exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h5))
      · refine ⟨⟨0, 3, 4⟩, by decide, ?_⟩
        apply triangle_of_halfplanes
        · exact initial_orientation z hz ⟨0, 3, 4⟩ (by decide)
        · exact h3
        · simpa using hinside 3
        · rw [orient_reverse]
          exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h4))
    · refine ⟨⟨0, 2, 3⟩, by decide, ?_⟩
      apply triangle_of_halfplanes
      · exact initial_orientation z hz ⟨0, 2, 3⟩ (by decide)
      · exact h2
      · simpa using hinside 2
      · rw [orient_reverse]
        exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h3))
  · refine ⟨⟨0, 1, 2⟩, by decide, ?_⟩
    apply triangle_of_halfplanes
    · exact initial_orientation z hz ⟨0, 1, 2⟩ (by decide)
    · exact h1
    · simpa using hinside 1
    · rw [orient_reverse]
      exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h2))

end DiskCovering.N15.Upper
