module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.FanFinite
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Soundness of the finite fan coverage and of closed difference bounds. -/

namespace DiskCovering.N16.Classification

noncomputable section

theorem fanPermCheck_sound (n : ℕ) (p : List ℕ) (h : fanPermCheck n p = true) :
    p.length = n ∧ ∀ j < n, p.count j = 1 := by
  simp only [fanPermCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun j hj => h.2 j (List.mem_range.mpr hj)⟩

theorem fanSameFace_sound (p : List ℕ) (f g : DiskCovering.N16.Face)
    (h : fanSameFace p f g = true) :
    ∀ j < 16, ((Face.sites f).map (fanGet p)).count j = (Face.sites g).count j := by
  simp only [fanSameFace, List.all_eq_true, beq_iff_eq] at h
  exact fun j hj => h j (List.mem_range.mpr hj)

/-- The checked map has the original boundary size, explicit dihedral
    boundary action, and the checked face multiplicities in the actual table. -/
theorem fanMapCheck_sound (key : FanKey) (m : FanMap) (hi : m.caseIndex < 176)
    (h : fanMapCheck key m = true) :
    key.boundary = DiskCovering.N16.Classification.Input.caseBoundary ⟨m.caseIndex, hi⟩ ∧
    m.rotation < key.boundary ∧
    (m.site.length = 16 ∧ ∀ j < 16, m.site.count j = 1) ∧
    (m.face.length = (fanFaces key).length ∧
      ∀ j < (fanFaces key).length, m.face.count j = 1) ∧
    (fanFaces key).length =
      (DiskCovering.N16.Classification.Input.caseFaces ⟨m.caseIndex, hi⟩).length ∧
    (∀ j < key.boundary, fanGet m.site j =
      if m.reverse then (m.rotation+key.boundary-j)%key.boundary
      else (m.rotation+j)%key.boundary) ∧
    (∀ i < (fanFaces key).length, ∀ j < 16,
      ((Face.sites (((fanFaces key)[i]?).getD (0,0,0))).map (fanGet m.site)).count j =
        (Face.sites
          (((DiskCovering.N16.Classification.Input.caseFaces ⟨m.caseIndex, hi⟩)[fanGet m.face i]?).getD
            (0,0,0))).count j) := by
  simp only [fanMapCheck, hi, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨htarget, hB⟩, hr⟩, hs⟩, hf⟩, hl⟩, hb⟩, hm⟩
  obtain ⟨_, hfaces, hboundary⟩ := fanTarget_binding m.caseIndex htarget
  have hB' : key.boundary = DiskCovering.N16.Classification.Input.caseBoundary ⟨m.caseIndex, hi⟩ := by
    rw [← hboundary]
    exact hB
  have hl' : (fanFaces key).length =
      (DiskCovering.N16.Classification.Input.caseFaces ⟨m.caseIndex, hi⟩).length := by
    rw [← hfaces]
    exact hl
  refine ⟨hB', hr, fanPermCheck_sound _ _ hs, fanPermCheck_sound _ _ hf, hl', ?_, ?_⟩
  · intro j hj
    have h' := (List.all_eq_true.mp hb) j (List.mem_range.mpr hj)
    simpa using h'
  · intro i hi' j hj
    have h' := (List.all_eq_true.mp hm) i (List.mem_range.mpr hi')
    rw [← hfaces]
    exact fanSameFace_sound _ _ _ h' j hj

/-- Any valid sequence of difference inequalities telescopes along a walk. -/
theorem fanWalkEnd_bound (cycle : List FanEdge) (start stop : ℕ) (angle : ℕ → ℝ)
    (hend : fanWalkEnd start cycle = some stop)
    (hedges : ∀ e ∈ cycle, angle e.target - angle e.source ≤ (e.weight : ℝ)) :
    angle stop - angle start ≤ ((cycle.map FanEdge.weight).sum : ℝ) := by
  induction cycle generalizing start with
  | nil =>
      simp [fanWalkEnd] at hend
      subst stop
      simp
  | cons e rest ih =>
      by_cases hstep : e.source = start
      · have hrestEnd : fanWalkEnd e.target rest = some stop := by
          simpa [fanWalkEnd, hstep] using hend
        have hrest := ih e.target hrestEnd (by
          intro f hf
          exact hedges f (by simp [hf]))
        have hfirst := hedges e (by simp)
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        rw [hstep] at hfirst
        linarith
      · simp [fanWalkEnd, hstep] at hend

/-- A checked negative cycle contradicts any realization of all of its
    elementary difference bounds.  Geometry must establish those bounds. -/
theorem fanCycleCheck_excludes (key : FanKey) (cycle : List FanEdge)
    (angle : ℕ → ℝ) (hcheck : fanCycleCheck key cycle = true)
    (hedges : ∀ e ∈ cycle, angle e.target - angle e.source ≤ (e.weight : ℝ)) : False := by
  simp only [fanCycleCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨_, _⟩, hwalk⟩, hnegative⟩
  have hb := fanWalkEnd_bound cycle (fanFirst cycle).source (fanFirst cycle).source angle hwalk hedges
  have hn : (((cycle.map FanEdge.weight).sum : ℤ) : ℝ) < 0 := by exact_mod_cast hnegative
  linarith

/-- The finite check supplies a checked witness for each semantic fan key. -/
theorem fanCertificateCheck_sound (rows : List FanRow)
    (hcheck : fanCertificateCheck rows = true) (key : FanKey) (hkey : key ∈ fanDomain) :
    ∃ row ∈ rows, row.key = key ∧ fanRowCheck row = true := by
  simp only [fanCertificateCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨_, hrows⟩, hcounts⟩
  have hcount := (List.all_eq_true.mp hcounts) key hkey
  have hone : (rows.map FanRow.key).count key = 1 := by simpa using hcount
  have hmem : key ∈ rows.map FanRow.key := List.count_pos_iff.mp (by omega)
  obtain ⟨row, hr, he⟩ := List.mem_map.mp hmem
  exact ⟨row, hr, he, (List.all_eq_true.mp hrows) row hr⟩

end
end DiskCovering.N16.Classification
