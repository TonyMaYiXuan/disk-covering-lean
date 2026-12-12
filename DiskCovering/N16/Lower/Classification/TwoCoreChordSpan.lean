module

public import DiskCovering.N16.Lower.Classification.TwoCoreAnchorCap
public import DiskCovering.N16.Lower.Classification.CyclicAngleReindex
public import DiskCovering.N16.Lower.Classification.FanAngleLift

@[expose] public section

/-! A real BB edge cannot place both complementary anchor arcs inside
seven responsibility gaps. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- The face witness supplies four actual rods. If both complementary
anchor arcs fit into seven capped gaps, the four-rod short-arc theorem
forces each below `C₄`, contradicting their sum of one. -/
theorem twoCore_shared_face_not_two_seven_gap_arcs (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (h : Fin s.faces.length)
    (hb : ib.val ∈ faceVertices (s.faces.get h))
    (hc : ic.val ∈ faceVertices (s.faces.get h))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ha : a ≤ 7*(9974/100000)) (hcomp : 1-a ≤ 7*(9974/100000))
    (hangle : Real.cos (s.boundary.angle ⟨ic.val+1, by omega⟩ -
        s.boundary.angle ⟨ib.val, by omega⟩) = Real.cos (2*Real.pi*a)) : False := by
  have hbranch : a < 1-21143/100000 := by linarith
  have hcbranch : 1-a < 1-21143/100000 := by linarith
  have hangle' : Real.cos (s.boundary.angle ⟨ic.val+1, by omega⟩ -
        s.boundary.angle ⟨ib.val, by omega⟩) = Real.cos (2*Real.pi*(1-a)) := by
    rw [show 2*Real.pi*(1-a) = 2*Real.pi-2*Real.pi*a by ring, Real.cos_two_pi_sub]
    exact hangle
  have hs := twoCore_shared_face_short_width ρ s ib ic h hb hc a ha0 ha1 hbranch hangle
  have hs' := twoCore_shared_face_short_width ρ s ib ic h hb hc (1-a)
    (by linarith) (by linarith) hcbranch hangle'
  linarith

/-- The existing forward-turn definition is exactly the ordinary cyclic lift
of the same actual boundary angles. -/
theorem twoCore_forwardTurn_eq_lift (ρ : ℝ) (s : TwoCoreInput ρ) (i j : Fin s.B) :
    twoCoreForwardTurn ρ s i j =
      twoCoreBoundaryTurn ρ s j.val-twoCoreBoundaryTurn ρ s i.val+
        (if j.val < i.val then 1 else 0) := by
  by_cases h : j.val < i.val
  · have hlt : s.boundary.angle ⟨j.val,by omega⟩ <
        s.boundary.angle ⟨i.val,by omega⟩ :=
      twoCore_boundary_angle_strictMono ρ s (show (⟨j.val,by omega⟩ : Fin (s.B+1)) <
        ⟨i.val,by omega⟩ from h)
    have hnot : ¬s.boundary.angle ⟨i.val,by omega⟩ ≤
        s.boundary.angle ⟨j.val,by omega⟩ := not_le.mpr hlt
    simp [twoCoreForwardTurn,twoCoreBoundaryTurn,twoCoreAnchorTurn,hnot,h,
      show i.val ≤ s.B by omega, show j.val ≤ s.B by omega]
    ring
  · have hle : s.boundary.angle ⟨i.val,by omega⟩ ≤
        s.boundary.angle ⟨j.val,by omega⟩ :=
      (twoCore_boundary_angle_strictMono ρ s).monotone
        (show (⟨i.val,by omega⟩ : Fin (s.B+1)) ≤ ⟨j.val,by omega⟩ from by
          change i.val ≤ j.val
          omega)
    simp [twoCoreForwardTurn,twoCoreBoundaryTurn,twoCoreAnchorTurn,hle,h,
      show i.val ≤ s.B by omega, show j.val ≤ s.B by omega]
    ring

/-- The actual right anchor and the following owner's left anchor are the
same circle point, including the wrap, so their cosines agree. -/
theorem twoCore_next_anchor_cos (ρ : ℝ) (s : TwoCoreInput ρ) (ib ic : Fin s.B) :
    Real.cos (s.boundary.angle ⟨ic.val+1,by omega⟩ - s.boundary.angle ⟨ib.val,by omega⟩) =
      Real.cos (s.boundary.angle ⟨(next ic).val,by omega⟩ - s.boundary.angle ⟨ib.val,by omega⟩) := by
  by_cases hn : ic.val+1 < s.B
  · have hnext : (next ic).val = ic.val+1 := by simp [next,Nat.mod_eq_of_lt hn]
    have he : (⟨ic.val+1,by omega⟩ : Fin (s.B+1)) = ⟨(next ic).val,by omega⟩ :=
      Fin.ext hnext.symm
    rw [he]
  · have heq : ic.val+1 = s.B := by omega
    have hnext : (next ic).val = 0 := by simp [next,heq]
    have he : (⟨ic.val+1,by omega⟩ : Fin (s.B+1)) = ⟨s.B,by omega⟩ := Fin.ext heq
    have hz : (⟨(next ic).val,by omega⟩ : Fin (s.B+1)) = 0 := Fin.ext hnext
    rw [he,s.boundary.last,hz,s.boundary.first,Real.cos_two_pi_sub]
    simp

/-- The two seven-gap hypotheses are concrete cyclic index counts of the
same two owners. Their real arc bounds come from the actual boundary lift. -/
theorem twoCore_actual_edge_not_two_seven_gaps (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (h : Fin s.faces.length)
    (hb : ib.val ∈ faceVertices (s.faces.get h))
    (hc : ic.val ∈ faceVertices (s.faces.get h))
    (hne : ib.val ≠ (next ic).val)
    (hsteps : (((next ic).val+s.B-ib.val)%s.B) ≤ 7)
    (hsteps' : ((ib.val+s.B-(next ic).val)%s.B) ≤ 7) : False := by
  let u := twoCoreBoundaryTurn ρ s
  let a := twoCoreForwardTurn ρ s ib (next ic)
  have hB : 0 < s.B := by rcases s.counts with hh | hh <;> omega
  have hclose : u s.B = u 0+1 := by
    simp [u,twoCoreBoundaryTurn_first,twoCoreBoundaryTurn_last]
  have hlinear : ∀ i < s.B, u (i+1)-u i ≤ 9974/100000 := by
    intro i hi
    exact (twoCoreBoundaryTurn_gap ρ s i hi).2
  have hforward := fan_lift_forward_upper u s.B (9974/100000) hB hclose hlinear
    ib.val (next ic).val ib.isLt (next ic).isLt
  have hreverse := fan_lift_forward_upper u s.B (9974/100000) hB hclose hlinear
    (next ic).val ib.val (next ic).isLt ib.isLt
  have heq : a = u (next ic).val-u ib.val+
      (if (next ic).val < ib.val then 1 else 0) :=
    twoCore_forwardTurn_eq_lift ρ s ib (next ic)
  have hrev : 1-a = u ib.val-u (next ic).val+
      (if ib.val < (next ic).val then 1 else 0) := by
    rw [heq]
    by_cases hlt : ib.val < (next ic).val
    · have hnlt : ¬(next ic).val < ib.val := by omega
      simp [hlt,hnlt]
      ring
    · have hlt' : (next ic).val < ib.val := by omega
      simp [hlt,hlt']
  have hstepsR : (((((next ic).val+s.B-ib.val)%s.B) : ℕ) : ℝ) ≤ 7 := by
    exact_mod_cast hsteps
  have hstepsR' : ((((ib.val+s.B-(next ic).val)%s.B) : ℕ) : ℝ) ≤ 7 := by
    exact_mod_cast hsteps'
  have ha : a ≤ 7*(9974/100000) := by rw [heq]; nlinarith
  have hcomp : 1-a ≤ 7*(9974/100000) := by rw [hrev]; nlinarith
  have hab := twoCoreForwardTurn_bounds ρ s ib (next ic)
  have hangle := (twoCore_next_anchor_cos ρ s ib ic).trans
    (twoCoreForwardTurn_cos ρ s ib (next ic))
  exact twoCore_shared_face_not_two_seven_gap_arcs ρ s ib ic h hb hc a hab.1 hab.2
    ha hcomp hangle

/-- Finite boundary indexing only: no coordinates or face data occur here. -/
private theorem chordIndex11 : ∀ i j : Fin 11,
    3 ≤ (j.val+11-i.val)%11 → (j.val+11-i.val)%11 ≤ 5 →
    i.val ≠ (j.val+1)%11 ∧
    (((j.val+1)%11)+11-i.val)%11 ≤ 7 ∧
    (i.val+11-(j.val+1)%11)%11 ≤ 7 := by
  decide +kernel

private theorem chordIndex12 : ∀ i j : Fin 12,
    4 ≤ (j.val+12-i.val)%12 → (j.val+12-i.val)%12 ≤ 6 →
    i.val ≠ (j.val+1)%12 ∧
    (((j.val+1)%12)+12-i.val)%12 ≤ 7 ∧
    (i.val+12-(j.val+1)%12)%12 ≤ 7 := by
  decide +kernel

/-- A real face containing two boundary owners has the paper's 2/3-edge
short-side bound. The selected direction must be the shorter owner arc. -/
theorem twoCore_actual_BB_short_span (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (h : Fin s.faces.length)
    (hb : ib.val ∈ faceVertices (s.faces.get h))
    (hc : ic.val ∈ faceVertices (s.faces.get h))
    (hshort : (ic.val+s.B-ib.val)%s.B ≤ s.B/2) :
    (s.B = 11 → (ic.val+s.B-ib.val)%s.B ≤ 2) ∧
      (s.B = 12 → (ic.val+s.B-ib.val)%s.B ≤ 3) := by
  constructor
  · intro hB
    by_contra hbad
    have hlo : 3 ≤ (ic.val+s.B-ib.val)%s.B := by omega
    let i : Fin 11 := ⟨ib.val,by omega⟩
    let j : Fin 11 := ⟨ic.val,by omega⟩
    have hlo' : 3 ≤ (j.val+11-i.val)%11 := by simpa [i,j,hB] using hlo
    have hhi' : (j.val+11-i.val)%11 ≤ 5 := by simpa [i,j,hB] using hshort
    obtain ⟨hne,ha,hrevSteps⟩ := chordIndex11 i j hlo' hhi'
    apply twoCore_actual_edge_not_two_seven_gaps ρ s ib ic h hb hc
    · simpa [i,j,next,hB] using hne
    · simpa [i,j,next,hB] using ha
    · simpa [i,j,next,hB] using hrevSteps
  · intro hB
    by_contra hbad
    have hlo : 4 ≤ (ic.val+s.B-ib.val)%s.B := by omega
    let i : Fin 12 := ⟨ib.val,by omega⟩
    let j : Fin 12 := ⟨ic.val,by omega⟩
    have hlo' : 4 ≤ (j.val+12-i.val)%12 := by simpa [i,j,hB] using hlo
    have hhi' : (j.val+12-i.val)%12 ≤ 6 := by simpa [i,j,hB] using hshort
    obtain ⟨hne,ha,hrevSteps⟩ := chordIndex12 i j hlo' hhi'
    apply twoCore_actual_edge_not_two_seven_gaps ρ s ib ic h hb hc
    · simpa [i,j,next,hB] using hne
    · simpa [i,j,next,hB] using ha
    · simpa [i,j,next,hB] using hrevSteps

end
end DiskCovering.N16.Lower.Classification
