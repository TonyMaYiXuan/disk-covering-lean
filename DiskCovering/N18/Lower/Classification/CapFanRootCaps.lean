module

public import DiskCovering.N18.Lower.Classification.PhysicalCapsActual
public import DiskCovering.N18.Lower.Classification.ActualMixedCycle

@[expose] public section

/-!
Rooting caps at the actual BBI faces avoids a separate maximal-pocket
construction.  A rooted cap is closed under BBB adjacency.  Every BBB
component must eventually meet a BBI face in the connected full face
graph, so the caps rooted at BBI faces contain every actual BBB triangle.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.FiniteComplex.FiniteLinkEuler
noncomputable section

variable {R : ℝ} (P : StrictInput R)

abbrev BBIFace := {f : MixedFace P // ¬IsBII P f.val}

theorem BBI_outer_pair_exists (f : BBIFace P) :
    ∃ i j : Fin P.boundary.count, i≠j ∧
      P.boundary.owner i∈f.val.val.val ∧ P.boundary.owner j∈f.val.val.val := by
  obtain ⟨v,⟨hvf,hvi⟩,hunique⟩ := mixed_BBI_inner_unique P f.val f.property
  obtain ⟨a,b,hab,hva,hvb,hface⟩ := (triangle P f.val.val).exists_other_two
    (graph P) (triangle_valid P f.val.val) v (by simpa only [vertices_eq] using hvf)
  have haf : a∈f.val.val.val := by rw [← vertices_eq,hface]; simp
  have hbf : b∈f.val.val.val := by rw [← vertices_eq,hface]; simp
  have ha : a∈P.diagram.toPreparedCover.boundaryOwners := by
    by_contra hn
    have he := hunique a ⟨haf,(inner_iff_not_outer P a).2 hn⟩
    exact hva.ne he.symm
  have hb : b∈P.diagram.toPreparedCover.boundaryOwners := by
    by_contra hn
    have he := hunique b ⟨hbf,(inner_iff_not_outer P b).2 hn⟩
    exact hvb.ne he.symm
  obtain ⟨i,hi⟩ := (P.boundary.owner_range a).1 ha
  obtain ⟨j,hj⟩ := (P.boundary.owner_range b).1 hb
  refine ⟨i,j,?_,by simpa only [hi] using haf,by simpa only [hj] using hbf⟩
  intro hij
  exact hab (hi.symm.trans ((congrArg P.boundary.owner hij).trans hj))

def BBIFace.owner0 (f : BBIFace P) : Fin P.boundary.count :=
  Classical.choose (BBI_outer_pair_exists P f)

def BBIFace.owner1 (f : BBIFace P) : Fin P.boundary.count :=
  Classical.choose (Classical.choose_spec (BBI_outer_pair_exists P f))

theorem BBIFace.owner_pair (f : BBIFace P) :
    f.owner0 P≠f.owner1 P ∧
      P.boundary.owner (f.owner0 P)∈f.val.val.val ∧
      P.boundary.owner (f.owner1 P)∈f.val.val.val :=
  Classical.choose_spec (Classical.choose_spec (BBI_outer_pair_exists P f))

def BBIFace.root (f : BBIFace P) : Sym2 (Vertex P) :=
  s(P.boundary.owner (f.owner0 P),P.boundary.owner (f.owner1 P))

theorem BBIFace.root_incident (f : BBIFace P) : incident P f.val.val (f.root P) := by
  have h := f.owner_pair P
  exact (pair_incident_iff P _ _ _).2
    ⟨P.boundary.owner_injective.ne h.1,h.2.1,h.2.2⟩

theorem BBIFace.not_BBB (f : BBIFace P) : ¬BBB P f.val.val := by
  obtain ⟨v,hvf,hv⟩ := f.val.property.1
  intro h
  exact (inner_iff_not_outer P v).1 hv (h hvf)

theorem BBIFace.root_unique (f : BBIFace P) (e : Sym2 (Vertex P))
    (he : incident P f.val.val e)
    (houter : ∀ v, v∈e → v∈P.diagram.toPreparedCover.boundaryOwners) : e=f.root P := by
  obtain ⟨v,⟨hvf,hvi⟩,hunique⟩ := mixed_BBI_inner_unique P f.val f.property
  have hp := f.owner_pair P
  have ho0 : P.boundary.owner (f.owner0 P)∈P.diagram.toPreparedCover.boundaryOwners :=
    (P.boundary.owner_range _).2 ⟨_,rfl⟩
  have ho1 : P.boundary.owner (f.owner1 P)∈P.diagram.toPreparedCover.boundaryOwners :=
    (P.boundary.owner_range _).2 ⟨_,rfl⟩
  have hface := (triangle P f.val.val).vertices_eq_three (graph P)
    (triangle_valid P f.val.val) (inner_outer_ne P hvi ho0) (inner_outer_ne P hvi ho1)
    (P.boundary.owner_injective.ne hp.1)
    (by simpa only [vertices_eq] using hvf)
    (by simpa only [vertices_eq] using hp.2.1)
    (by simpa only [vertices_eq] using hp.2.2)
  rw [vertices_eq] at hface
  obtain ⟨a,b⟩ := e
  have hm := (pair_incident_iff P f.val.val a b).1 he
  have han : a≠v := by
    intro h
    apply (inner_iff_not_outer P v).1 hvi
    rw [← h]
    exact houter a (by simp)
  have hbn : b≠v := by
    intro h
    apply (inner_iff_not_outer P v).1 hvi
    rw [← h]
    exact houter b (by simp)
  rw [hface] at hm
  have ha : a=P.boundary.owner (f.owner0 P) ∨ a=P.boundary.owner (f.owner1 P) := by
    simpa [han] using hm.2.1
  have hb : b=P.boundary.owner (f.owner0 P) ∨ b=P.boundary.owner (f.owner1 P) := by
    simpa [hbn] using hm.2.2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hm.1 rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hm.1 rfl)

/-- The algebraic part of a real cap attached to one BBI face.  It records
only the original coefficients and the actual edges on their boundary. -/
structure RootFilling (f : BBIFace P) where
  coeff : Face P → ZMod 2
  onlyBBB : ∀ g, coeff g≠0 → BBB P g
  boundary_isolation : ∀ e, rawBoundary P coeff e≠0 →
    boundaryEdge P e ∨ e=f.root P
  root_nonzero : ¬boundaryEdge P (f.root P) → rawBoundary P coeff (f.root P)=1

namespace RootFilling

variable {f : BBIFace P} (C : RootFilling P f)

theorem mixed_coefficient_zero (g : MixedFace P) : C.coeff g.val=0 := by
  by_contra hn
  have hBBB := C.onlyBBB g.val hn
  obtain ⟨v,hvf,hv⟩ := g.property.1
  exact (inner_iff_not_outer P v).1 hv (hBBB hvf)

theorem BBB_adjacent_coefficients {g h : Face P} (hg : BBB P g) (hh : BBB P h)
    {e : Sym2 (Vertex P)} (hge : incident P g e) (hhe : incident P h e) :
    C.coeff g=C.coeff h := by
  by_cases hgh : g=h
  · subst h
    rfl
  have hpair := incidentFaces_eq_pair (incident P) hgh hge hhe (incident_card_le_two P e)
  have hz : rawBoundary P C.coeff e=0 := by
    by_contra hn
    rcases C.boundary_isolation e hn with hboundary | hroot
    · have hc := (incidence_one_iff_boundary P e ⟨g,hge⟩).2 hboundary
      change (incidentFaces (incident P) e).card=1 at hc
      rw [hpair] at hc
      simp [hgh] at hc
    · have hfe : incident P f.val.val e := by rw [hroot]; exact f.root_incident P
      have hfmem : f.val.val∈incidentFaces (incident P) e := by simp [incidentFaces,hfe]
      rw [hpair] at hfmem
      rcases Finset.mem_insert.mp hfmem with hf | hf
      · exact f.not_BBB P (hf.symm ▸ hg)
      · have hf' := Finset.mem_singleton.mp hf
        exact f.not_BBB P (hf'.symm ▸ hh)
  exact coefficients_equal_across_uncut_edge (incident P) C.coeff hgh hge hhe
    (incident_card_le_two P e) hz

theorem BBB_at_root_selected (g : Face P) (hg : BBB P g)
    (hge : incident P g (f.root P)) : C.coeff g≠0 := by
  have hfg : f.val.val≠g := by rintro rfl; exact f.not_BBB P hg
  have hpair := incidentFaces_eq_pair (incident P) hfg (f.root_incident P) hge
    (incident_card_le_two P (f.root P))
  have hnoboundary : ¬boundaryEdge P (f.root P) := by
    intro hb
    have hc := (incidence_one_iff_boundary P (f.root P) ⟨g,hge⟩).2 hb
    change (incidentFaces (incident P) (f.root P)).card=1 at hc
    rw [hpair] at hc
    simp [hfg] at hc
  have h := C.root_nonzero hnoboundary
  rw [rawBoundary,boundary_pair (incident P) C.coeff hfg hpair,
    C.mixed_coefficient_zero P f.val,zero_add] at h
  rw [h]
  norm_num

end RootFilling

theorem mixed_of_BBB_adjacent {g h : Face P} (hg : BBB P g) (hh : ¬BBB P h)
    {e : Sym2 (Vertex P)} (hge : incident P g e) (hhe : incident P h e) :
    IsMixed P h ∧ ¬IsBII P h := by
  obtain ⟨a,b⟩ := e
  have hgm := (pair_incident_iff P g a b).1 hge
  have hhm := (pair_incident_iff P h a b).1 hhe
  have hao := hg hgm.2.1
  have hbo := hg hgm.2.2
  have hinner : ∃ v∈h.val, v∈P.innerSites := by
    by_contra! hn
    apply hh
    intro v hv
    by_contra hvo
    exact hn v hv ((inner_iff_not_outer P v).2 hvo)
  refine ⟨⟨hinner,a,hhm.2.1,hao⟩,?_⟩
  intro hBII
  have hu := mixed_BII_outer_unique P ⟨h,⟨hinner,a,hhm.2.1,hao⟩⟩ hBII
  obtain ⟨v,_,hv⟩ := hu
  exact hhm.1 ((hv a ⟨hhm.2.1,hao⟩).trans (hv b ⟨hhm.2.2,hbo⟩).symm)

/-- Every actual BBB face lies in one of the caps rooted at actual BBI
faces.  Global face connectivity supplies the existence of an attachment;
coefficient constancy supplies its complete BBB component. -/
theorem root_caps_cover_all_BBB (caps : ∀ f : BBIFace P, RootFilling P f)
    (D : P.OriginFace) : ∀ g : Face P, BBB P g → ∃ f : BBIFace P, (caps f).coeff g≠0 := by
  intro g hg
  by_contra! hnone
  let uncovered (q : Face P) : Prop := BBB P q ∧ ∀ f : BBIFace P, (caps f).coeff q=0
  have hgU : uncovered g := ⟨hg,hnone⟩
  have hstep : ∀ q r, (faceGraph P).Adj q r → uncovered q → uncovered r := by
    intro q r hqr hq
    obtain ⟨_,e,hqe,hre⟩ := hqr
    by_cases hr : BBB P r
    · refine ⟨hr,?_⟩
      intro f
      exact ((caps f).BBB_adjacent_coefficients P hq.1 hr hqe hre).symm.trans (hq.2 f)
    · have hm := mixed_of_BBB_adjacent P hq.1 hr hqe hre
      let f : BBIFace P := ⟨⟨r,hm.1⟩,hm.2⟩
      have heRoot : e=f.root P := f.root_unique P e hre
        (fun v hv => hq.1 (incident_endpoint P q hqe hv))
      have hselected := (caps f).BBB_at_root_selected P q hq.1 (by simpa only [heRoot] using hqe)
      exact False.elim (hselected (hq.2 f))
  obtain ⟨walk⟩ := (faceGraph_connected P).preconnected g D.face
  have htransport : ∀ {u v : Face P}, (faceGraph P).Walk u v → uncovered u → uncovered v := by
    intro u v path
    induction path with
    | nil => exact fun h => h
    | cons h p ih => exact fun hu => ih (hstep _ _ h hu)
  have hlast : uncovered D.face := htransport walk hgU
  let z := D.face.labels 0
  have hzface : z∈D.face.val := D.face.labels_mem 0
  have hzinner := D.inner z hzface
  exact (inner_iff_not_outer P z).1 hzinner (hlast.1 hzface)

end
end DiskCovering.N18.Lower.Classification.ActualDisk
