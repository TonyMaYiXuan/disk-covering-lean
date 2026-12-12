module

public import DiskCovering.N16.Lower.Classification.TwoCoreMixedFaces
public import DiskCovering.Geometry.FiniteComplex.FinitePathInner

@[expose] public section

/-! Relate original actual face rows to consecutive vertices of the same
input's boundary-neighbor path. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open scoped Classical

noncomputable section

/-- A real triangular face at a boundary site appears as a consecutive
pair, in one of the two possible path directions. -/
theorem twoCore_boundary_face_link_pair (ρ : ℝ) (s : TwoCoreInput ρ)
    (v a b : Fin 16) (hv : v.val < s.B)
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (h : Fin s.faces.length)
    (hface : faceVertices (s.faces.get h) = {v.val,a.val,b.val}) :
    (a,b) ∈ (s.link v).zip (s.link v).tail ∨
      (b,a) ∈ (s.link v).zip (s.link v).tail := by
  classical
  have hvin : v.val ∈ faceVertices (s.faces.get h) := by rw [hface]; simp
  have hm : faceVertices (s.faces.get h) ∈
      ((s.faces.filter (fun f => decide (v.val ∈ faceVertices f))).map faceVertices).toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨s.faces.get h,List.mem_filter.mpr ⟨List.get_mem s.faces h,by simpa only [decide_eq_true_eq] using hvin⟩,rfl⟩
  rw [s.link_faces v] at hm
  obtain ⟨⟨x,y⟩,hxy,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hxy' : (x,y) ∈ (s.link v).zip (s.link v).tail := by
    simpa [linkPairs,show ¬ s.B ≤ v.val by omega] using hxy
  have hset : ({v.val,x.val,y.val} : Finset ℕ) = {v.val,a.val,b.val} := he.trans hface
  have ha0 : a.val ≠ v.val := fun h => hva ((Fin.ext h).symm)
  have hb0 : b.val ≠ v.val := fun h => hvb ((Fin.ext h).symm)
  have hab0 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have ha : a.val = x.val ∨ a.val = y.val := by
    have hmem : a.val ∈ ({v.val,x.val,y.val} : Finset ℕ) := by rw [hset]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact False.elim (ha0 h)
    · exact Or.inl h
    · exact Or.inr h
  have hb : b.val = x.val ∨ b.val = y.val := by
    have hmem : b.val ∈ ({v.val,x.val,y.val} : Finset ℕ) := by rw [hset]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact False.elim (hb0 h)
    · exact Or.inl h
    · exact Or.inr h
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hab0 (ha.trans hb.symm))
  · left
    simpa [Fin.ext ha,Fin.ext hb] using hxy'
  · right
    simpa [Fin.ext ha,Fin.ext hb] using hxy'
  · exact False.elim (hab0 (ha.trans hb.symm))

/-- Every consecutive pair in the actual boundary link is supplied by an
original actual face row, with its existing witness still at the same index. -/
theorem twoCore_boundary_link_pair_face (ρ : ℝ) (s : TwoCoreInput ρ)
    (v a b : Fin 16) (hv : v.val < s.B)
    (hpair : (a,b) ∈ (s.link v).zip (s.link v).tail) :
    ∃ h : Fin s.faces.length, faceVertices (s.faces.get h) = {v.val,a.val,b.val} := by
  classical
  have hmem : ({v.val,a.val,b.val} : Finset ℕ) ∈
      ((linkPairs s.B v (s.link v)).map
        (fun ab => ({v.val,ab.1.val,ab.2.val} : Finset ℕ))).toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨(a,b),?_,rfl⟩
    simpa [linkPairs,show ¬ s.B ≤ v.val by omega] using hpair
  rw [←s.link_faces v] at hmem
  obtain ⟨row,hrow,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  have hrow' : row ∈ s.faces := (List.mem_filter.mp hrow).1
  obtain ⟨h,hh⟩ := List.get_of_mem hrow'
  exact ⟨h,by rw [hh]; exact heq⟩

/-- Every inner--inner link step at a selected guard is the very same
supported core edge and the same original BII face row. -/
theorem twoCore_guard_inner_link_pair (ρ : ℝ) (s : TwoCoreInput ρ)
    (n : ℕ) (hn : n = s.I) (cy : TwoCoreSupportedCycle ρ s n hn)
    (hsupport : Function.Injective cy.cycle.support)
    (i : Fin n) (v a b : Fin 16) (hv : v.val < s.B)
    (hvGuard : v.val = (cy.cycle.support i).val)
    (ha : s.B ≤ a.val) (hb : s.B ≤ b.val)
    (hpair : (a,b) ∈ (s.link v).zip (s.link v).tail) :
    ∃ h : Fin s.faces.length, h = cy.face i ∧
      faceVertices (s.faces.get h) = {v.val,a.val,b.val} ∧
      ({a,b} : Finset (Fin 16)) =
        {twoCoreInnerSite ρ s n hn i,twoCoreInnerSite ρ s n hn (next i)} := by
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
  obtain ⟨j,hj,hset⟩ := twoCore_BII_row_is_selected ρ s n hn cy h v a b
    hv ha hb hne hface
  have hguard : (cy.cycle.support j).val = v.val := by
    have hm : (cy.cycle.support j).val ∈ faceVertices (s.faces.get (cy.face j)) := by
      rw [cy.face_eq j]
      simp
    have hshape : faceVertices (s.faces.get (cy.face j)) = {v.val,a.val,b.val} := by
      simpa [←hj] using hface
    rw [hshape] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have hs : (cy.cycle.support j).val < s.B :=
      lt_of_lt_of_le (cy.cycle.support j).isLt (le_of_eq cy.boundary_eq)
    rcases hm with h | h | h
    · exact h
    · omega
    · omega
  have hji : j = i := hsupport (Fin.ext (hguard.trans hvGuard))
  subst j
  exact ⟨h,hj,hface,hset⟩

end
end DiskCovering.N16.Lower.Classification
