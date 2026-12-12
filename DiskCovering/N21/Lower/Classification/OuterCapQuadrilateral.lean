module

public import DiskCovering.N21.Lower.Classification.OuterCapEar

@[expose] public section

/-! The four-owner cap is filled by exactly one of the two genuine
quadrilateral triangulations.  The faces are extracted from the unique
actual F₂ filling, with no convex-quadrilateral hypothesis. -/

namespace DiskCovering.N21.Lower.Classification

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients Geometry.UnitDiskVoronoi.VoronoiWalkChains
open scoped BigOperators
noncomputable section

namespace OuterCapGeometry

theorem nonzero_edge_has_face {n : ℕ} {c : Fin n→Point}
    (z : VoronoiFace c→ZMod 2) (e : Edge c) (he : edgeCoefficient z e≠0) :
    ∃ f,touch f e ∧ z f≠0 := by
  classical
  by_contra! hall
  apply he
  unfold edgeCoefficient
  apply Finset.sum_eq_zero
  intro f _
  by_cases hf : touch f e
  · rw [hall f hf,zero_mul]
  · simp [faceBoundary,hf]

theorem zero_edge_has_second_nonzero {n : ℕ} {c : Fin n→Point}
    (z : VoronoiFace c→ZMod 2) (e : Edge c) (he : edgeCoefficient z e=0)
    (f : VoronoiFace c) (hf : touch f e) (hfn : z f≠0) :
    ∃ g,g≠f ∧ touch g e ∧ z g≠0 := by
  classical
  by_contra! hall
  have hsum : edgeCoefficient z e=z f := by
    unfold edgeCoefficient
    rw [Finset.sum_eq_single f]
    · simp [faceBoundary,hf]
    · intro g _ hgf
      by_cases hg : touch g e
      · rw [hall g hgf hg,zero_mul]
      · simp [faceBoundary,hg]
    · simp
  exact hfn (hsum.symm.trans he)

/-- A label present on one edge and absent from another proves that the
two actual edge subtypes are different. -/
theorem edge_ne_of_member {n : ℕ} {c : Fin n→Point}
    (e d : Edge c) (v : Fin n) (he : v∈e.val) (hd : v∉d.val) : e≠d := by
  intro h
  exact hd (h ▸ he)

end OuterCapGeometry

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

set_option maxHeartbeats 800000 in
include C in
/-- Four distinct original outer labels in a genuine closed four-edge
walk have one of the two actual two-face fillings. -/
theorem actual_outer_quadrilateral (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (a b c d : Fin D.m)
    (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (haB : a∈D.boundaryOwners) (hbB : b∈D.boundaryOwners)
    (hcB : c∈D.boundaryOwners) (hdB : d∈D.boundaryOwners)
    (habE : VoronoiAdjacent D.center a b)
    (hbcE : VoronoiAdjacent D.center b c)
    (hcdE : VoronoiAdjacent D.center c d)
    (hdaE : VoronoiAdjacent D.center d a) :
    (∃ f g : D.Face,f.val={a,b,c} ∧ g.val={a,c,d}) ∨
    (∃ f g : D.Face,f.val={a,b,d} ∧ g.val={b,c,d}) := by
  classical
  let Q : Finset (Fin D.m) := {a,b,c,d}
  let p : (siteGraph D.center).Walk a a :=
    .cons habE (.cons hbcE (.cons hcdE (.cons hdaE .nil)))
  have hQ : Q⊆D.boundaryOwners := by
    intro v hv
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hQcard : Q.card=4 := by simp [Q,hab,hac,had,hbc,hbd,hcd]
  have hp : ∀ v∈p.support,v∈Q := by
    intro v hv
    change v ∈ [a,b,c,d,a] at hv
    simp only [List.mem_cons] at hv
    simp only [Q,Finset.mem_insert,Finset.mem_singleton]
    tauto
  obtain ⟨z,hfill,hz,_⟩ := C.exists_outer_four_label_filling hR hB Q hQ (by omega) p hp
  let eab : Edge D.center := edgeOfAdjacent habE
  have hab_bc : eab≠edgeOfAdjacent hbcE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ a
    (by simp [eab,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hab,hac])
  have hab_cd : eab≠edgeOfAdjacent hcdE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ a
    (by simp [eab,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hac,had])
  have hab_da : eab≠edgeOfAdjacent hdaE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ b
    (by simp [eab,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hab.symm,hbd])
  have heab : edgeCoefficient z eab=1 := by
    rw [edgeCoefficient_of_filling z (walkChain p) hfill]
    simp [p,walkChain,atom,eab,hab_bc,hab_cd,hab_da]
  obtain ⟨f,hfe,hfn⟩ := DiskCovering.N21.Lower.Classification.OuterCapGeometry.nonzero_edge_has_face z eab (by rw [heab]; norm_num)
  have haf : a∈f.val := hfe (by simp [eab,edgeOfAdjacent])
  have hbf : b∈f.val := hfe (by simp [eab,edgeOfAdjacent])
  obtain ⟨x,hxf,hxa,hxb⟩ := face_exists_third_label f a b
  have hx : x=c ∨ x=d := by
    have hxQ := hz f hfn hxf
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hxQ
    rcases hxQ with he | he | he | he
    · exact (hxa he).elim
    · exact (hxb he).elim
    · exact Or.inl he
    · exact Or.inr he
  rcases hx with hxc | hxd
  · subst x
    have hf : f.val={a,b,c} := DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members f hab hac hbc haf hbf hxf
    have hacE : VoronoiAdjacent D.center a c :=
      ⟨hac,D.witness f,D.witness_nearest f haf,D.witness_nearest f hxf⟩
    let eac : Edge D.center := edgeOfAdjacent hacE
    have hac_ab : eac≠edgeOfAdjacent habE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ c
      (by simp [eac,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hac.symm,hbc.symm])
    have hac_bc : eac≠edgeOfAdjacent hbcE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ a
      (by simp [eac,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hab,hac])
    have hac_cd : eac≠edgeOfAdjacent hcdE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ a
      (by simp [eac,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hac,had])
    have hac_da : eac≠edgeOfAdjacent hdaE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ c
      (by simp [eac,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hac.symm,hcd])
    have heac : edgeCoefficient z eac=0 := by
      rw [edgeCoefficient_of_filling z (walkChain p) hfill]
      simp [p,walkChain,atom,eac,hac_ab,hac_bc,hac_cd,hac_da]
    have hfac : touch f eac := by
      simp [touch,eac,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff,haf,hxf]
    obtain ⟨g,hgf,hge,hgn⟩ := DiskCovering.N21.Lower.Classification.OuterCapGeometry.zero_edge_has_second_nonzero z eac heac f hfac hfn
    have hag : a∈g.val := hge (by simp [eac,edgeOfAdjacent])
    have hcg : c∈g.val := hge (by simp [eac,edgeOfAdjacent])
    obtain ⟨y,hyg,hya,hyc⟩ := face_exists_third_label g a c
    have hy : y=b ∨ y=d := by
      have hyQ := hz g hgn hyg
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hyQ
      tauto
    rcases hy with hyb | hyd
    · subst y
      have hg : g.val={a,c,b} :=
        DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members g hac hab hbc.symm hag hcg hyg
      exfalso
      apply hgf
      apply Subtype.ext
      rw [hg,hf]
      ext v
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact or_congr Iff.rfl or_comm
    · subst y
      exact Or.inl ⟨f,g,hf,DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members g hac had hcd hag hcg hyg⟩
  · subst x
    have hf : f.val={a,b,d} := DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members f hab had hbd haf hbf hxf
    have hbdE : VoronoiAdjacent D.center b d :=
      ⟨hbd,D.witness f,D.witness_nearest f hbf,D.witness_nearest f hxf⟩
    let ebd : Edge D.center := edgeOfAdjacent hbdE
    have hbd_ab : ebd≠edgeOfAdjacent habE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ d
      (by simp [ebd,edgeOfAdjacent]) (by simp [edgeOfAdjacent,had.symm,hbd.symm])
    have hbd_bc : ebd≠edgeOfAdjacent hbcE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ d
      (by simp [ebd,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hbd.symm,hcd.symm])
    have hbd_cd : ebd≠edgeOfAdjacent hcdE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ b
      (by simp [ebd,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hbc,hbd])
    have hbd_da : ebd≠edgeOfAdjacent hdaE := DiskCovering.N21.Lower.Classification.OuterCapGeometry.edge_ne_of_member _ _ b
      (by simp [ebd,edgeOfAdjacent]) (by simp [edgeOfAdjacent,hab.symm,hbd])
    have hebd : edgeCoefficient z ebd=0 := by
      rw [edgeCoefficient_of_filling z (walkChain p) hfill]
      simp [p,walkChain,atom,ebd,hbd_ab,hbd_bc,hbd_cd,hbd_da]
    have hfbd : touch f ebd := by
      simp [touch,ebd,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff,hbf,hxf]
    obtain ⟨g,hgf,hge,hgn⟩ := DiskCovering.N21.Lower.Classification.OuterCapGeometry.zero_edge_has_second_nonzero z ebd hebd f hfbd hfn
    have hbg : b∈g.val := hge (by simp [ebd,edgeOfAdjacent])
    have hdg : d∈g.val := hge (by simp [ebd,edgeOfAdjacent])
    obtain ⟨y,hyg,hyb,hyd⟩ := face_exists_third_label g b d
    have hy : y=a ∨ y=c := by
      have hyQ := hz g hgn hyg
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hyQ
      tauto
    rcases hy with hya | hyc
    · subst y
      have hg : g.val={b,d,a} :=
        DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members g hbd hab.symm had.symm hbg hdg hyg
      exfalso
      apply hgf
      apply Subtype.ext
      rw [hg,hf]
      ext v
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · subst y
      have hg : g.val={b,c,d} :=
        DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members g hbc hbd hcd hbg hyg hdg
      exact Or.inr ⟨f,g,hf,hg⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
