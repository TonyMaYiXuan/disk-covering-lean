module

public import DiskCovering.N27.Lower.Classification.FullBoundary
public import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.Geometry.FiniteComplex.FiniteIncidenceCycle

@[expose] public section

/-!
# The original mixed Voronoi incidence system

Objects are the actual OII/OOI faces and actual owner/nonowner edges. Each
face has exactly two mixed edges; each mixed edge has exactly two original
faces. Distinct original faces share at most one such edge. This constructs
the complete two-regular incidence system, including every physical face
and its original witness. Connectivity is not inferred from regularity.

In the phase parents `a = 0`, every mixed edge's nonowner endpoint is an
actual shell vertex. Thus every mixed face has only owner/shell labels;
there is no extra outer attachment or deep endpoint hidden by relabeling.
-/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

abbrev Face := {f : C.Face // (f.val∩C.owners).Nonempty ∧ (f.val\C.owners).Nonempty}

abbrev Edge := {p : Fin C.siteCount × Fin C.siteCount //
  p.1∈C.owners ∧ p.2∉C.owners ∧ VoronoiAdjacent C.centers p.1 p.2}

def incident (f : Face C) : Finset (Edge C) :=
  Finset.univ.filter fun e => e.val.1∈f.val.val ∧ e.val.2∈f.val.val

@[simp] theorem mem_incident (f : Face C) (e : Edge C) :
    e∈incident C f ↔ e.val.1∈f.val.val ∧ e.val.2∈f.val.val := by
  simp [incident]

theorem face_two (f : Face C) : (incident C f).card=2 := by
  let A := f.val.val∩C.owners
  let B := f.val.val\C.owners
  let encode : {e : Edge C // e∈incident C f} ≃ ↥A × ↥B := {
    toFun := fun e =>
      (⟨e.val.val.1,Finset.mem_inter.mpr
        ⟨((mem_incident C f e.val).mp e.property).1,e.val.property.1⟩⟩,
       ⟨e.val.val.2,Finset.mem_sdiff.mpr
        ⟨((mem_incident C f e.val).mp e.property).2,e.val.property.2.1⟩⟩)
    invFun := fun p =>
      let ha := Finset.mem_inter.mp p.1.property
      let hb := Finset.mem_sdiff.mp p.2.property
      let hne : p.1.val≠p.2.val := fun he => hb.2 (he ▸ ha.2)
      let e : Edge C := ⟨(p.1.val,p.2.val),ha.2,hb.2,
        C.face_adjacency f.val ha.1 hb.1 hne⟩
      ⟨e,(mem_incident C f e).mpr ⟨ha.1,hb.1⟩⟩
    left_inv := by intro e; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro p; apply Prod.ext <;> apply Subtype.ext <;> rfl }
  have hc := Fintype.card_congr encode
  simp only [Fintype.card_prod,Fintype.card_coe] at hc
  have hpA : 0<A.card := Finset.card_pos.mpr f.property.1
  have hpB : 0<B.card := Finset.card_pos.mpr f.property.2
  have hsum : A.card+B.card=3 := by
    have h := Finset.card_sdiff_add_card_inter f.val.val C.owners
    rw [f.val.card] at h
    change B.card+A.card=3 at h
    omega
  have hA : A.card=1 ∨ A.card=2 := by omega
  rcases hA with hA|hA
  · have hB : B.card=2 := by omega
    simpa only [hA,hB,one_mul] using hc
  · have hB : B.card=1 := by omega
    simpa only [hA,hB,mul_one] using hc

theorem not_owner_boundary (e : Edge C) :
    ({e.val.1,e.val.2} : Finset (Fin C.siteCount))∉C.ownerBoundaryPairs := by
  intro h
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
  have hmem : e.val.2∈({C.ownerCycle.owner p,
      C.ownerCycle.owner (C.ownerCycle.next p)} : Finset (Fin C.siteCount)) := by
    change e.val.2 ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C.ownerCycle) p
    rw [hp]
    simp
  have hm : e.val.2∈C.owners := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with he|he
    · rw [he]
      exact (C.ownerCycle_exact _).mpr ⟨p,rfl⟩
    · rw [he]
      exact (C.ownerCycle_exact _).mpr ⟨_,rfl⟩
  exact e.property.2.1 hm

theorem edge_two (e : Edge C) :
    (Finset.univ.filter fun f : Face C => e∈incident C f).card=2 := by
  let A := Finset.univ.filter fun f : Face C => e∈incident C f
  let B := Finset.univ.filter fun f : C.Face => s(e.val.1,e.val.2)∈f.linkTriangle.edges
  let encode : ↥A ≃ ↥B := {
    toFun := fun f => ⟨f.val.val,by
      have hf := (mem_incident C f.val e).mp (Finset.mem_filter.mp f.property).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (f.val.val.linkTriangle_edge _ _).mpr ⟨e.property.2.2.1,hf⟩⟩⟩
    invFun := fun f =>
      let hf := (f.val.linkTriangle_edge _ _).mp (Finset.mem_filter.mp f.property).2
      let fm : Face C := ⟨f.val,
        ⟨e.val.1,Finset.mem_inter.mpr ⟨hf.2.1,e.property.1⟩⟩,
        ⟨e.val.2,Finset.mem_sdiff.mpr ⟨hf.2.2,e.property.2.1⟩⟩⟩
      ⟨fm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_incident C fm e).mpr hf.2⟩⟩
    left_inv := by intro f; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro f; apply Subtype.ext; rfl }
  have hc := Fintype.card_congr encode
  simp only [Fintype.card_coe] at hc
  have hB := C.actualLink_pair_incidence e.val.1 e.val.2 e.property.2.2
  rw [ite_eq_right (not_owner_boundary C e)] at hB
  exact hc.trans hB

/-- Sharing two different original mixed edges would determine all three
physical vertices of both faces and hence the same original face. -/
theorem one_shared (f g : Face C) (hfg : f≠g)
    (e : Edge C) (hef : e∈incident C f) (heg : e∈incident C g)
    (d : Edge C) (hdf : d∈incident C f) (hdg : d∈incident C g) : e=d := by
  have hef' := (mem_incident C f e).mp hef
  have heg' := (mem_incident C g e).mp heg
  have hdf' := (mem_incident C f d).mp hdf
  have hdg' := (mem_incident C g d).mp hdg
  have howners : e.val.1=d.val.1 := by
    by_contra hne
    have hedi : d.val.1≠e.val.2 := fun hh => e.property.2.1 (hh ▸ d.property.1)
    have hvals : f.val.val=g.val.val := by
      rw [f.val.eq_three_members hne e.property.2.2.1 hedi
        hef'.1 hdf'.1 hef'.2,
        g.val.eq_three_members hne e.property.2.2.1 hedi
        heg'.1 hdg'.1 heg'.2]
    exact hfg (Subtype.ext (Subtype.ext hvals))
  have hinners : e.val.2=d.val.2 := by
    by_contra hne
    have hedo : e.val.1≠d.val.2 := fun hh => d.property.2.1 (hh ▸ e.property.1)
    have hvals : f.val.val=g.val.val := by
      rw [f.val.eq_three_members e.property.2.2.1 hedo hne
        hef'.1 hef'.2 hdf'.2,
        g.val.eq_three_members e.property.2.2.1 hedo hne
        heg'.1 heg'.2 hdg'.2]
    exact hfg (Subtype.ext (Subtype.ext hvals))
  exact Subtype.ext (Prod.ext howners hinners)

def system : DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System (Face C) (Edge C) where
  incident := incident C
  face_two := face_two C
  edge_two := edge_two C
  one_shared := one_shared C

/-- A separate connectivity proof can now use the shared complete-cycle
extraction. No component, closing edge, or original face is discarded. -/
theorem complete_cycle (hconn : (system C).graph.Connected) :
    Nonempty (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.Enumeration (system C).transpose.graph) :=
  (system C).edge_enumeration hconn

/-- With no outside attachments, every actual nonowner is in the original
central block. This follows from the actual set difference, not its picture. -/
theorem nonowner_mem_block (ha : C.outsideBlock.card=0)
    {v : Fin C.siteCount} (hv : v∉C.owners) : v∈C.block := by
  have he : C.outsideBlock=∅ := Finset.card_eq_zero.mp ha
  by_contra hnot
  have hm : v∈C.outsideBlock := Finset.mem_sdiff.mpr
    ⟨mem_interiorSites.mpr hv,hnot⟩
  rw [he] at hm
  exact Finset.notMem_empty v hm

theorem edge_inner_shell (ha : C.outsideBlock.card=0) (e : Edge C) :
    e.val.2∈C.interfaceShell := by
  have hb := nonowner_mem_block C ha e.property.2.1
  have hs : e.val.2∈DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites C.centers :=
    Finset.mem_filter.mpr ⟨mem_interiorSites.mpr e.property.2.1,
      e.val.1,e.property.1,e.property.2.2.symm⟩
  exact Finset.mem_inter.mpr ⟨hb,hs⟩

/-- Every nonowner vertex of a mixed original face is an actual shell
vertex. The OII and OOI cases remain distinct original faces. -/
theorem face_nonowner_shell (ha : C.outsideBlock.card=0) (f : Face C)
    {v : Fin C.siteCount} (hv : v∈f.val.val) (hvo : v∉C.owners) :
    v∈C.interfaceShell := by
  obtain ⟨o,ho⟩ := f.property.1
  have hop := Finset.mem_inter.mp ho
  have hne : o≠v := fun he => hvo (he ▸ hop.2)
  exact edge_inner_shell C ha
    ⟨(o,v),hop.2,hvo,C.face_adjacency f.val hop.1 hv hne⟩


end
end DiskCovering.N27.Lower.Residual.MixedIncidence
