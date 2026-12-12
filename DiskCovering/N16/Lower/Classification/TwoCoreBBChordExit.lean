module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortEars
public import DiskCovering.N16.Lower.Classification.TwoCoreChordSpan

@[expose] public section

/-! The shorter direction of an actual BB chord, retaining the original
two-core owner order and the incident face row. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

private theorem shortDirection11 : ∀ a b : Fin 11, a ≠ b →
    (a.val+1)%11 ≠ b.val → (b.val+1)%11 ≠ a.val →
    let d := (b.val+11-a.val)%11
    let e := (a.val+11-b.val)%11
    (2 ≤ d ∧ d ≤ 11/2 ∧ (finRotate 11)^[d] a = b) ∨
      (2 ≤ e ∧ e ≤ 11/2 ∧ (finRotate 11)^[e] b = a) := by
  decide +kernel

private theorem shortDirection12 : ∀ a b : Fin 12, a ≠ b →
    (a.val+1)%12 ≠ b.val → (b.val+1)%12 ≠ a.val →
    let d := (b.val+12-a.val)%12
    let e := (a.val+12-b.val)%12
    (2 ≤ d ∧ d ≤ 12/2 ∧ (finRotate 12)^[d] a = b) ∨
      (2 ≤ e ∧ e ≤ 12/2 ∧ (finRotate 12)^[e] b = a) := by
  decide +kernel

private theorem shortDirection {B : ℕ} (hB : B = 11 ∨ B = 12)
    (a b : Fin B) (hne : a ≠ b)
    (hnext : (a.val+1)%B ≠ b.val) (hprev : (b.val+1)%B ≠ a.val) :
    let d := (b.val+B-a.val)%B
    let e := (a.val+B-b.val)%B
    (2 ≤ d ∧ d ≤ B/2 ∧ (finRotate B)^[d] a = b) ∨
      (2 ≤ e ∧ e ≤ B/2 ∧ (finRotate B)^[e] b = a) := by
  rcases hB with rfl | rfl
  · exact shortDirection11 a b hne hnext hprev
  · exact shortDirection12 a b hne hnext hprev

/-- Every actual non-boundary BB edge has a direction of span 2 or 3,
with the very same s.faces row witnessing its two owners. -/
theorem twoCore_actual_BB_chord_short_exit (ρ : ℝ) (s : TwoCoreInput ρ)
    (a b : Fin s.B)
    (hedge : (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s a)
      (twoCoreBoundaryOwner ρ s b))
    (hboundary : ¬ IsBoundaryEdge s.B a.val b.val) :
    ∃ (start : Fin s.B) (span : ℕ) (h : Fin s.faces.length),
      ((start = a ∧ (finRotate s.B)^[span] start = b) ∨
       (start = b ∧ (finRotate s.B)^[span] start = a)) ∧
      (span = 2 ∨ (s.B = 12 ∧ span = 3)) ∧
      (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
        (twoCoreOwnerAfter ρ s start span) ∧
      start.val ∈ faceVertices (s.faces.get h) ∧
      ((finRotate s.B)^[span] start).val ∈ faceVertices (s.faces.get h) := by
  have hB : s.B = 11 ∨ s.B = 12 := by rcases s.counts with h | h <;> omega
  have hne : a ≠ b := by
    intro h
    apply hedge.ne
    rw [h]
  have hnext : (a.val+1)%s.B ≠ b.val := by
    intro he
    apply hboundary
    refine ⟨a,Or.inl ⟨rfl,?_⟩⟩
    simpa [next] using he.symm
  have hprev : (b.val+1)%s.B ≠ a.val := by
    intro he
    apply hboundary
    refine ⟨b,Or.inr ⟨rfl,?_⟩⟩
    simpa [next] using he.symm
  obtain ⟨h,ha,hb⟩ := twoCore_actual_edge_row ρ s _ _ hedge
  have ha' : a.val ∈ faceVertices (s.faces.get h) := by
    simpa [twoCoreBoundaryOwner] using ha
  have hb' : b.val ∈ faceVertices (s.faces.get h) := by
    simpa [twoCoreBoundaryOwner] using hb
  rcases shortDirection hB a b hne hnext hprev with hdir | hdir
  · let d := (b.val+s.B-a.val)%s.B
    have hbound := twoCore_actual_BB_short_span ρ s a b h ha' hb' hdir.2.1
    have hd : d = 2 ∨ (s.B = 12 ∧ d = 3) := by
      rcases s.counts with h11 | h12
      · have hmax := hbound.1 h11.1
        dsimp [d] at *
        omega
      · have hmax := hbound.2 h12.1
        dsimp [d] at *
        omega
    refine ⟨a,d,h,Or.inl ⟨rfl,hdir.2.2⟩,hd,?_,ha',?_⟩
    · change (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s a)
        (twoCoreBoundaryOwner ρ s ((finRotate s.B)^[d] a))
      rw [hdir.2.2]
      exact hedge
    · rw [show (finRotate s.B)^[d] a = b from hdir.2.2]
      exact hb'
  · let d := (a.val+s.B-b.val)%s.B
    have hbound := twoCore_actual_BB_short_span ρ s b a h hb' ha' hdir.2.1
    have hd : d = 2 ∨ (s.B = 12 ∧ d = 3) := by
      rcases s.counts with h11 | h12
      · have hmax := hbound.1 h11.1
        dsimp [d] at *
        omega
      · have hmax := hbound.2 h12.1
        dsimp [d] at *
        omega
    refine ⟨b,d,h,Or.inr ⟨rfl,hdir.2.2⟩,hd,?_,hb',?_⟩
    · change (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s b)
        (twoCoreBoundaryOwner ρ s ((finRotate s.B)^[d] b))
      rw [hdir.2.2]
      exact hedge.symm
    · rw [show (finRotate s.B)^[d] b = a from hdir.2.2]
      exact ha'

private theorem afterThreeDistance11 : ∀ i : Fin 11,
    (((i.val+3)%11)+11-i.val)%11 = 3 := by
  decide +kernel

/-- For B=11 even a 3-step actual BB chord is impossible; the four
short-side owner arcs and seven remaining gaps violate the four-rod bound. -/
theorem twoCore_no_three_step_chord_B11 (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 11) (i : Fin s.B) :
    ¬ (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3) := by
  intro chord
  let j := (finRotate s.B)^[3] i
  obtain ⟨h,hb,hc⟩ := twoCore_short_chord_has_row ρ s i 3 chord
  have hj : j.val = (i.val+3)%11 := by
    simpa [j,hB] using finRotate_iterate_val 3 i
  let x : ℕ := i.val
  have hx : x < 11 := by dsimp [x]; omega
  have hdist' : (((x+3)%11)+s.B-x)%s.B = 3 := by
    rw [hB]
    exact afterThreeDistance11 ⟨x,hx⟩
  have hdist : (j.val+s.B-i.val)%s.B = 3 := by
    calc
      (j.val+s.B-i.val)%s.B = (((x+3)%11)+s.B-x)%s.B := by rw [hj]
      _ = 3 := hdist'
  have hshort : (j.val+s.B-i.val)%s.B ≤ s.B/2 := by rw [hdist,hB]; decide
  have hspan := twoCore_actual_BB_short_span ρ s i j h hb hc hshort
  have hmax := hspan.1 hB
  omega

end
end DiskCovering.N16.Lower.Classification
