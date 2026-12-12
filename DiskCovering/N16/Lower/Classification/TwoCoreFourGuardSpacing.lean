module

public import DiskCovering.N16.Lower.Classification.TwoCoreCapGuardBudget
public import DiskCovering.N16.Lower.Classification.TwoCoreSupportCapacity
public import DiskCovering.N16.Lower.Classification.TwoCoreNodes

@[expose] public section

/-! Adjacent core edges cannot have adjacent original boundary guards in B12. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

theorem TwoCoreSupportedCycle.four_guards_not_adjacent {ρ : ℝ}
    {s : TwoCoreInput ρ} {hn : 4 = s.I}
    (c : TwoCoreSupportedCycle ρ s 4 hn) (i : Fin 4)
    (hadj : next (c.guardIndex i) = c.guardIndex (next i) ∨
      next (c.guardIndex (next i)) = c.guardIndex i) : False := by
  classical
  let j := next i
  let u := twoCoreInnerSite ρ s 4 hn i
  let v := twoCoreInnerSite ρ s 4 hn j
  let w := twoCoreInnerSite ρ s 4 hn (next j)
  let a := c.guardIndex i
  let b := c.guardIndex j
  have ha : a.val ∈ faceVertices (s.faces.get (c.face i)) := by
    rw [c.face_eq i]
    simp [a,TwoCoreSupportedCycle.guardIndex]
  have hb : b.val ∈ faceVertices (s.faces.get (c.face j)) := by
    rw [c.face_eq j]
    simp [b,TwoCoreSupportedCycle.guardIndex]
  have hu : u.val ∈ faceVertices (s.faces.get (c.face i)) := by rw [c.face_eq i]; simp [u]
  have hv : v.val ∈ faceVertices (s.faces.get (c.face i)) := by rw [c.face_eq i]; simp [v,j]
  have hw : w.val ∈ faceVertices (s.faces.get (c.face j)) := by rw [c.face_eq j]; simp [w]
  have hu0 := twoCore_face_site_nonzero ρ s a u (c.face i) ha hu
  have hv0 := twoCore_face_site_nonzero ρ s a v (c.face i) ha hv
  have hw0 := twoCore_face_site_nonzero ρ s b w (c.face j) hb hw
  have hnet : |signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w)| < 4*Real.pi/5 := by
    rcases hadj with he | he
    · change next a = b at he
      have hq := (twoCore_next_anchor ρ s a).trans
        (congrArg (fun k : Fin s.B => circlePoint (s.boundary.angle ⟨k.val,by omega⟩)) he)
      apply commonAnchor_net ρ (s.boundary.angle ⟨b.val,by omega⟩) _ _ _
        s.radius_nonneg (twoCore_radius_le_sharp ρ s) hu0 hv0 hw0
      · simpa only [hq] using twoCore_right_anchor_near ρ s a u (c.face i) ha hu
      · simpa only [hq] using twoCore_right_anchor_near ρ s a v (c.face i) ha hv
      · exact twoCore_left_anchor_near ρ s b w (c.face j) hb hw
    · change next b = a at he
      have hq := (twoCore_next_anchor ρ s b).trans
        (congrArg (fun k : Fin s.B => circlePoint (s.boundary.angle ⟨k.val,by omega⟩)) he)
      apply commonAnchor_net ρ (s.boundary.angle ⟨a.val,by omega⟩) _ _ _
        s.radius_nonneg (twoCore_radius_le_sharp ρ s) hu0 hv0 hw0
      · exact twoCore_left_anchor_near ρ s a u (c.face i) ha hu
      · exact twoCore_left_anchor_near ρ s a v (c.face i) ha hv
      · simpa only [hq] using twoCore_right_anchor_near ρ s b w (c.face j) hb hw
  let inc := fun k : Fin 4 => signedIncrement (c.cycle.point k) (c.cycle.point (next k))
  let inside : Finset (Fin 4) := {i,j}
  have hj : j ≠ i := (show ∀ k : Fin 4, next k ≠ k by decide +kernel) i
  have hcard : inside.card = 2 := by simp [inside,Ne.symm hj]
  have hout : ∃ k : Fin 4, k ∉ inside := by
    by_contra h
    push Not at h
    have he : inside = Finset.univ := Finset.eq_univ_of_forall h
    simp [he] at hcard
  have hblock : |∑ k ∈ inside, inc k| ≤ 2*Real.pi*(2/5) := by
    simp [inside,Ne.symm hj,inc,c.point_eq]
    change |signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w)| ≤ _
    linarith
  have hprice (k : Fin 4) :
      |inc k| < 2*Real.pi*(3/10) := by
    have hp := smallCycle_edge_increment_sharp 4 c.cycle k
    change |inc k| < _ at hp
    linarith
  have htotal := winding_block_strict_price inc (fun _ => (3/10 : ℝ)) inside
    (2/5) hout c.four_winding_lower hblock (fun k _ => hprice k)
  have hcount : ((Finset.univ : Finset (Fin 4)) \ inside).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ inside),hcard]
    decide
  simp [hcount] at htotal
  norm_num at htotal

end
end DiskCovering.N16.Lower.Classification
