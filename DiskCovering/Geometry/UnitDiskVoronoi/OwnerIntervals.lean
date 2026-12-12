module

public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary

@[expose] public section

/-! Cyclic intervals of owners in a sorted partition of the unit circle. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (length)

/-- If each owner's short arc between two contacts stays in the same cell,
all of its open sectors lie in one cyclic interval of the cut list. -/
theorem same_owner_gaps_form_cyclic_interval
    {n : ℕ} {centers : Fin n → Point}
    (cuts : List ℝ) (hsorted : cuts.SortedLT)
    (hcutBounds : ∀ j (hj : j < cuts.length), cuts.get ⟨j, hj⟩ ∈ Set.Icc (0 : ℝ) 1)
    (gapOwner : Fin (cuts.length - 1) → Fin n)
    (hgap : ∀ (k : Fin (cuts.length - 1)) (hk : k.val + 1 < cuts.length)
      (u : ℝ), u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩) (cuts.get ⟨k.val + 1, hk⟩) →
      VoronoiCell centers (gapOwner k) (boundaryPoint u))
    (hgapUnique : ∀ (k : Fin (cuts.length - 1)) (hk : k.val + 1 < cuts.length)
      {i j : Fin n},
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩) (cuts.get ⟨k.val + 1, hk⟩) →
        VoronoiCell centers i (boundaryPoint u)) →
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k.val, by omega⟩) (cuts.get ⟨k.val + 1, hk⟩) →
        VoronoiCell centers j (boundaryPoint u)) → i = j)
    (hshort : ∀ (i : Fin n) {u v : ℝ}, v - u ≤ 1 / 2 →
      VoronoiCell centers i (boundaryPoint u) →
      VoronoiCell centers i (boundaryPoint v) →
      ∀ x, x ∈ Set.Icc u v → VoronoiCell centers i (boundaryPoint x))
    (k l : ℕ) (hk : k + 1 < cuts.length)
    (hl : l + 1 < cuts.length) (hkl : k < l)
    (i : Fin n)
    (hki : gapOwner ⟨k, by omega⟩ = i)
    (hli : gapOwner ⟨l, by omega⟩ = i) :
    (∀ j (_hkj : k < j) (_hjl : j < l)
        (hjvalid : j + 1 < cuts.length),
      gapOwner ⟨j, by omega⟩ = i) ∨
    ((∀ j (_hjk : j < k) (hjvalid : j + 1 < cuts.length),
        gapOwner ⟨j, by omega⟩ = i) ∧
      (∀ j (_hlj : l < j) (hjvalid : j + 1 < cuts.length),
        gapOwner ⟨j, by omega⟩ = i)) := by
  have cut_get_le {j k : ℕ} (hj : j < cuts.length) (hk : k < cuts.length)
      (hjk : j ≤ k) : cuts.get ⟨j, hj⟩ ≤ cuts.get ⟨k, hk⟩ :=
    hsorted.strictMono_get.monotone (show (⟨j, hj⟩ : Fin cuts.length) ≤ ⟨k, hk⟩ from hjk)
  let ak := cuts.get ⟨k, by omega⟩
  let bk := cuts.get ⟨k + 1, hk⟩
  let al := cuts.get ⟨l, by omega⟩
  let bl := cuts.get ⟨l + 1, hl⟩
  have habK : ak < bk := by
    have h := hsorted.getElem_lt_getElem_of_lt
      (i := k) (j := k + 1) (hi := by omega) (hj := by omega) (by omega)
    simpa [ak, bk] using h
  have habL : al < bl := by
    have h := hsorted.getElem_lt_getElem_of_lt
      (i := l) (j := l + 1) (hi := by omega) (hj := by omega) (by omega)
    simpa [al, bl] using h
  have hbetween : bk ≤ al := by
    have h := cut_get_le (j := k + 1) (k := l)
      (by omega) (by omega) (by omega)
    simpa [bk, al] using h
  let u := (ak + bk) / 2
  let v := (al + bl) / 2
  have huBounds : 0 ≤ u ∧ u ≤ 1 := by
    have ha := hcutBounds k (by omega)
    have hb := hcutBounds (k + 1) (by omega)
    change 0 ≤ ak ∧ ak ≤ 1 at ha
    change 0 ≤ bk ∧ bk ≤ 1 at hb
    constructor <;> dsimp [u] <;> linarith
  have hvBounds : 0 ≤ v ∧ v ≤ 1 := by
    have ha := hcutBounds l (by omega)
    have hb := hcutBounds (l + 1) (by omega)
    change 0 ≤ al ∧ al ≤ 1 at ha
    change 0 ≤ bl ∧ bl ≤ 1 at hb
    constructor <;> dsimp [v] <;> linarith
  have huLeft : ak < u := by dsimp [u]; linarith [habK]
  have huRight : u < bk := by dsimp [u]; linarith [habK]
  have hvLeft : al < v := by dsimp [v]; linarith [habL]
  have hvRight : v < bl := by dsimp [v]; linarith [habL]
  have huv : u < v := huRight.trans_le hbetween |>.trans hvLeft
  have huCell : VoronoiCell centers i (boundaryPoint u) := by
    have h := hgap ⟨k, by omega⟩ hk u
      (by simpa [ak, bk] using ⟨huLeft, huRight⟩)
    simpa [hki] using h
  have hvCell : VoronoiCell centers i (boundaryPoint v) := by
    have h := hgap ⟨l, by omega⟩ hl v
      (by simpa [al, bl] using ⟨hvLeft, hvRight⟩)
    simpa [hli] using h
  by_cases hforward : v - u ≤ 1 / 2
  · have hpath := hshort i hforward huCell hvCell
    left
    intro j hkj hjl hjvalid
    have hjStart : u ≤ cuts.get ⟨j, by omega⟩ := by
      have hmono := cut_get_le (j := k + 1) (k := j)
        (by omega) (by omega) (by omega)
      exact huRight.le.trans (by simpa [bk] using hmono)
    have hjEnd : cuts.get ⟨j + 1, by omega⟩ ≤ v := by
      have hmono := cut_get_le (j := j + 1) (k := l)
        (by omega) (by omega) (by omega)
      have hmono' : cuts.get ⟨j + 1, by omega⟩ ≤ al := by
        simpa [al] using hmono
      exact hmono'.trans hvLeft.le
    have hcell : ∀ x, x ∈ Set.Ioo
        (cuts.get ⟨j, by omega⟩)
        (cuts.get ⟨j + 1, by omega⟩) →
        VoronoiCell centers i (boundaryPoint x) := by
      intro x hx
      exact hpath x ⟨hjStart.trans hx.1.le, hx.2.le.trans hjEnd⟩
    have huniq := hgapUnique ⟨j, by omega⟩ hjvalid hcell
      (hgap ⟨j, by omega⟩ hjvalid)
    exact huniq.symm
  · have hbackward : 1 - (v - u) < 1 / 2 := by
      linarith [huv, huBounds.1, hvBounds.2]
    have hspan : (u + 1) - v ≤ 1 / 2 := by linarith
    have huPlusCell : VoronoiCell centers i
        (boundaryPoint (u + 1)) := by
      rw [boundaryPoint_period_one u]
      exact huCell
    have hpath := hshort i hspan hvCell huPlusCell
    right
    constructor
    · intro j hjk hjvalid
      have hjEnd : cuts.get ⟨j + 1, by omega⟩ ≤ ak :=
        cut_get_le (j := j + 1) (k := k)
          (by omega) (by omega) (by omega)
      have hjStartShift : v ≤ cuts.get ⟨j, by omega⟩ + 1 := by
        have hjStart := hcutBounds j (by omega)
        linarith [hvBounds.2, hjStart.1]
      have hjEndShift : cuts.get ⟨j + 1, by omega⟩ + 1 ≤ u + 1 := by
        linarith [hjEnd, huLeft]
      have hcell : ∀ x, x ∈ Set.Ioo
          (cuts.get ⟨j, by omega⟩)
          (cuts.get ⟨j + 1, by omega⟩) →
          VoronoiCell centers i (boundaryPoint x) := by
        intro x hx
        have hpathx := hpath (x + 1)
          ⟨by linarith [hjStartShift, hx.1],
            by linarith [hjEndShift, hx.2]⟩
        rw [boundaryPoint_period_one x] at hpathx
        exact hpathx
      have huniq := hgapUnique ⟨j, by omega⟩ hjvalid hcell
        (hgap ⟨j, by omega⟩ hjvalid)
      exact huniq.symm
    · intro j hlj hjvalid
      have hjStart' : v ≤ cuts.get ⟨j, by omega⟩ := by
        have hmono := cut_get_le (j := l + 1) (k := j)
          (by omega) (by omega) (by omega)
        exact hvRight.le.trans (by simpa [bl] using hmono)
      have hjEnd' : cuts.get ⟨j + 1, by omega⟩ ≤ u + 1 := by
        have hjEnd := (hcutBounds (j + 1) (by omega)).2
        linarith [huBounds.1]
      have hcell : ∀ x, x ∈ Set.Ioo
          (cuts.get ⟨j, by omega⟩)
          (cuts.get ⟨j + 1, by omega⟩) →
          VoronoiCell centers i (boundaryPoint x) := by
        intro x hx
        exact hpath x ⟨hjStart'.trans hx.1.le, hx.2.le.trans hjEnd'⟩
      have huniq := hgapUnique ⟨j, by omega⟩ hjvalid hcell
        (hgap ⟨j, by omega⟩ hjvalid)
      exact huniq.symm

end DiskCovering.Geometry.UnitDiskVoronoi
