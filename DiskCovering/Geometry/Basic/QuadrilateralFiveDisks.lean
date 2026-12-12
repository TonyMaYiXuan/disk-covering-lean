module

public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-! The algebraic five-disk filling. All triangle membership is closed
barycentric membership. No orientation, Jordan curve, actual adjacency,
Voronoi responsibility, or minimality is needed. -/
namespace DiskCovering.Geometry.Basic.QuadrilateralFiveDisks
open scoped BigOperators
noncomputable section

def mid (a b : Point) : Point := blend (1 / 2) a b

theorem mid_comm (a b : Point) : mid a b = mid b a := by
  apply Prod.ext <;> dsimp [mid, blend] <;> ring

private theorem sqDist_swap (a b : Point) : sqDist a b = sqDist b a := by
  unfold sqDist
  ring

/-- A common witness covers the whole closed triangle by its vertex disks. -/
theorem triangle_common_witness {a b c q p : Point} {r : ℝ}
    (ha : sqDist q a ≤ r ^ 2) (hb : sqDist q b ≤ r ^ 2)
    (hc : sqDist q c ≤ r ^ 2) (hp : InTriangle a b c p) :
    sqDist p a ≤ r ^ 2 ∨ sqDist p b ≤ r ^ 2 ∨ sqDist p c ≤ r ^ 2 := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  obtain ⟨i, _, hi⟩ := common_witness_covers Finset.univ w ![a, b, c] q p r
    (fun i _ => hw i) hs hx hy (by
      intro i _
      fin_cases i
      · exact ha
      · exact hb
      · exact hc)
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

/-- Splitting at a side midpoint needs no orientation or nondegeneracy.
The equality case of the two endpoint weights belongs to the first branch. -/
theorem triangle_mid_split {a b c p : Point} (hp : InTriangle a b c p) :
    InTriangle a b (mid a c) p ∨ InTriangle c b (mid a c) p := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp [Fin.sum_univ_succ] at hs hx hy
  by_cases h : w 2 ≤ w 0
  · left
    refine ⟨![w 0 - w 2, w 1, 2 * w 2], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]; linarith
    · simp [Fin.sum_univ_succ, mid, blend]; nlinarith only [hx]
    · simp [Fin.sum_univ_succ, mid, blend]; nlinarith only [hy]
  · right
    refine ⟨![w 2 - w 0, w 1, 2 * w 0], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]; linarith
    · simp [Fin.sum_univ_succ, mid, blend]; nlinarith only [hx]
    · simp [Fin.sum_univ_succ, mid, blend]; nlinarith only [hy]

/-- The first small triangle uses the original side midpoint as witness. -/
theorem corner_triangle_covered {a b c p : Point} {r : ℝ}
    (hab : sqDist a b ≤ 4 * r ^ 2) (hbc : sqDist b c ≤ 4 * r ^ 2)
    (hp : InTriangle a b (mid a c) p) :
    sqDist p a ≤ r ^ 2 ∨ sqDist p b ≤ r ^ 2 ∨ sqDist p (mid a c) ≤ r ^ 2 := by
  apply triangle_common_witness (q := mid a b) _ _ _ hp
  · have he : 4 * sqDist (mid a b) a = sqDist a b := by
      dsimp [mid, blend, sqDist]; ring
    linarith only [hab, he]
  · have he : 4 * sqDist (mid a b) b = sqDist a b := by
      dsimp [mid, blend, sqDist]; ring
    linarith only [hab, he]
  · have he : 4 * sqDist (mid a b) (mid a c) = sqDist b c := by
      dsimp [mid, blend, sqDist]; ring
    linarith only [hbc, he]

/-- Two bounded sides suffice after adding their opposite-side midpoint. -/
theorem triangle_plus_midpoint {a b c p : Point} {r : ℝ}
    (hab : sqDist a b ≤ 4 * r ^ 2) (hbc : sqDist b c ≤ 4 * r ^ 2)
    (hp : InTriangle a b c p) :
    sqDist p a ≤ r ^ 2 ∨ sqDist p b ≤ r ^ 2 ∨
      sqDist p c ≤ r ^ 2 ∨ sqDist p (mid a c) ≤ r ^ 2 := by
  rcases triangle_mid_split hp with hp | hp
  · have h := corner_triangle_covered hab hbc hp
    aesop
  · have hcb : sqDist c b ≤ 4 * r ^ 2 := by
      rw [sqDist_swap c b]
      exact hbc
    have hba : sqDist b a ≤ 4 * r ^ 2 := by
      rw [sqDist_swap b a]
      exact hab
    have hp' : InTriangle c b (mid c a) p := by
      rw [mid_comm c a]
      exact hp
    have h := corner_triangle_covered hcb hba hp'
    rw [mid_comm c a] at h
    aesop

/-- Four side bounds give five closed disks covering both diagonal triangles.
Identifying this union with an actual quadrilateral is a separate theorem. -/
theorem five_disks_cover_diagonal_triangles {a b c d p : Point} {r : ℝ}
    (hab : sqDist a b ≤ 4 * r ^ 2) (hbc : sqDist b c ≤ 4 * r ^ 2)
    (hcd : sqDist c d ≤ 4 * r ^ 2) (hda : sqDist d a ≤ 4 * r ^ 2)
    (hp : InTriangle a b c p ∨ InTriangle a c d p) :
    sqDist p a ≤ r ^ 2 ∨ sqDist p b ≤ r ^ 2 ∨ sqDist p c ≤ r ^ 2 ∨
      sqDist p d ≤ r ^ 2 ∨ sqDist p (mid a c) ≤ r ^ 2 := by
  rcases hp with hp | hp
  · have h := triangle_plus_midpoint hab hbc hp
    aesop
  · have hp' : InTriangle c d a p := Rod.MeshCertificate.triangle_cycle.mp hp
    have h := triangle_plus_midpoint hcd hda hp'
    rw [mid_comm c a] at h
    aesop

end
end DiskCovering.Geometry.Basic.QuadrilateralFiveDisks
