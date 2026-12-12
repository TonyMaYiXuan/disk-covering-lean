module

public import DiskCovering.N16.Lower.Classification.TwoCoreGuardLink

@[expose] public section

/-! An inner-to-inner step in a boundary link identifies the actual
supported core edge and its unique boundary guard. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

theorem TwoCoreSupportedCycle.inner_link_step_guard {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (v a b : Fin 16) (hv : v.val < s.B) (ha : s.B ≤ a.val) (hb : s.B ≤ b.val)
    (hpair : (a,b) ∈ (s.link v).zip (s.link v).tail) :
    ∃ i : Fin n, (c.guardIndex i).val = v.val ∧
      ({a,b} : Finset (Fin 16)) =
        {twoCoreInnerSite ρ s n hn i,twoCoreInnerSite ρ s n hn (next i)} ∧
      faceVertices (s.faces.get (c.face i)) = {v.val,a.val,b.val} := by
  classical
  obtain ⟨k,hk,ha',hb'⟩ :=
    Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair (s.link v) a b hpair
  have hne : a ≠ b := by
    intro he
    have hget : (s.link v)[k]'(by omega) = (s.link v)[k+1]'hk :=
      ha'.trans (he.trans hb'.symm)
    have heq : k = k+1 := (s.link_nodup v).getElem_inj_iff.mp hget
    omega
  obtain ⟨h,hface⟩ := twoCore_boundary_link_pair_face ρ s v a b hv hpair
  obtain ⟨i,hi,hset⟩ := twoCore_BII_row_is_selected ρ s n hn c h v a b
    hv ha hb hne hface
  have hshape : faceVertices (s.faces.get (c.face i)) = {v.val,a.val,b.val} := by
    simpa [←hi] using hface
  have hg : (c.cycle.support i).val ∈ faceVertices (s.faces.get (c.face i)) := by
    rw [c.face_eq i]
    simp
  rw [hshape] at hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  have hs : (c.cycle.support i).val < s.B :=
    lt_of_lt_of_le (c.cycle.support i).isLt (le_of_eq c.boundary_eq)
  have hvguard : (c.cycle.support i).val = v.val := by
    rcases hg with h | h | h
    · exact h
    · omega
    · omega
  exact ⟨i,by simpa [TwoCoreSupportedCycle.guardIndex] using hvguard,hset,hshape⟩

end
end DiskCovering.N16.Lower.Classification
