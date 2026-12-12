module

public import DiskCovering.N15.Lower.Classification.ActualEars
public import DiskCovering.N15.Lower.Geometry.FiniteActiveCycle

@[expose] public section

/-!
The real outer cycle after removing exactly the actual isolated ear
middles.  An active edge is an original outer edge or the actual root of
one deleted ear.  Each active edge has exactly one BBI face, and every BBI
face is obtained this way.  No mixed-face table is an input.
-/

namespace DiskCovering.N15.Lower.Classification

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

namespace ActualBoundaryData

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def IsActiveOwner (b : Fin D.boundaryCount) : Prop := ¬ D.EarMiddle b

def nextActiveOwner (b : Fin D.boundaryCount) : Fin D.boundaryCount := by
  classical
  exact if D.EarMiddle (D.cycle.next b) then D.cycle.next (D.cycle.next b) else D.cycle.next b

def activeStep (b : Fin D.boundaryCount) : ℕ := by
  classical
  exact if D.EarMiddle (D.cycle.next b) then 2 else 1

def activeEdge (b : Fin D.boundaryCount) : Finset (Fin D.prepared.m) :=
  {D.cycle.owner b,D.cycle.owner (D.nextActiveOwner b)}

def ActiveBBEdge (e : Finset (Fin D.prepared.m)) : Prop :=
  e ∈ D.BBEdges ∧ ∀ b : Fin D.boundaryCount, D.cycle.owner b ∈ e → D.IsActiveOwner b

theorem nextActiveOwner_active (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (b : Fin D.boundaryCount) :
    D.IsActiveOwner (D.nextActiveOwner b) := by
  by_cases he : D.EarMiddle (D.cycle.next b)
  · simpa only [nextActiveOwner,ite_eq_left he,IsActiveOwner] using
      D.ear_not_next hρ hB (D.cycle.next b) he
  · simpa only [nextActiveOwner,ite_eq_right he,IsActiveOwner] using he

theorem nextActiveOwner_ne (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount) :
    D.nextActiveOwner b ≠ b := by
  have hB : 10 ≤ D.cycle.count := D.ten_le_boundaryCount hρ
  by_cases he : D.EarMiddle (D.cycle.next b)
  · simpa only [nextActiveOwner,ite_eq_left he] using D.cycle.next_next_ne_self (by omega) b
  · simpa only [nextActiveOwner,ite_eq_right he] using D.cycle.next_ne_self (by omega) b

theorem activeEdge_card (hρ : ρ < radiusMajorant) (b : Fin D.boundaryCount) :
    (D.activeEdge b).card = 2 := by
  have hn := D.cycle.owner_injective.ne (D.nextActiveOwner_ne hρ b)
  simp [activeEdge,hn.symm]

theorem activeEdge_is_BB (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (b : Fin D.boundaryCount) :
    D.activeEdge b ∈ D.BBEdges := by
  by_cases he : D.EarMiddle (D.cycle.next b)
  · have he' := he
    obtain ⟨f,hf⟩ := he
    have h11 := (D.BBB_is_unique_ear hρ hB f (EarMiddle.face_is_BBB D hf)).1
    have hroot := D.earRoot_is_chord h11 (D.cycle.next b) ⟨f,hf⟩
    have heq : D.activeEdge b = D.earRoot (D.cycle.next b) := by
      rw [D.earRoot_eq,D.boundaryPrev_next]
      simp only [activeEdge,nextActiveOwner,ite_eq_left he']
    rw [heq]
    exact (Finset.mem_sdiff.mp hroot).1
  · apply D.boundaryEdges_subset_BBEdges hρ
    apply Finset.mem_image.mpr
    exact ⟨b, Finset.mem_univ _, by
      simp only [activeEdge, nextActiveOwner, ite_eq_right he,
        DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]⟩

theorem activeEdge_active (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (b : Fin D.boundaryCount) (hb : D.IsActiveOwner b) : D.ActiveBBEdge (D.activeEdge b) := by
  refine ⟨D.activeEdge_is_BB hρ hB b,?_⟩
  intro a ha
  simp only [activeEdge,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with ha | ha
  · simpa only [D.cycle.owner_injective ha] using hb
  · simpa only [D.cycle.owner_injective ha] using D.nextActiveOwner_active hρ hB b

/-- Every BB edge whose endpoints survive is an edge of the skipped
original outer cycle.  Completeness follows from the complete chord/ear
bijection, not from a proposed ring table. -/
theorem activeBBEdge_is_activeEdge (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (e : Finset (Fin D.prepared.m)) (he : D.ActiveBBEdge e) :
    ∃ b : Fin D.boundaryCount, D.IsActiveOwner b ∧ e = D.activeEdge b := by
  by_cases hout : e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle)
  · obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hout
    have hactive := he.2 b (by rw [←hb]; simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
    have hnext := he.2 (D.cycle.next b) (by rw [←hb]; simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
    refine ⟨b,hactive,?_⟩
    rw [←hb]
    simp only [activeEdge, nextActiveOwner, ite_eq_right hnext,
      DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]
  · have hc : e ∈ D.outerChords := Finset.mem_sdiff.mpr ⟨he.1,hout⟩
    obtain ⟨a,ha,hea⟩ := D.every_outer_chord_is_ear hρ hB e hc
    let b := D.boundaryPrev a
    have hnext : D.cycle.next b = a := D.next_boundaryPrev a
    have hactive : D.IsActiveOwner b := he.2 b (by rw [hea,D.earRoot_eq]; simp [b])
    have hEar : D.EarMiddle (D.cycle.next b) := hnext.symm ▸ ha
    refine ⟨b,hactive,?_⟩
    rw [hea,D.earRoot_eq]
    simp only [activeEdge,nextActiveOwner,ite_eq_left hEar,hnext]
    rfl

abbrev BBIFace := {f : D.ActualFace // D.faceOuterCount f = 2}

def BBI_outerPair (f : D.BBIFace) : Finset (Fin D.prepared.m) :=
  f.val.val ∩ D.prepared.toPreparedCover.boundaryOwners

theorem BBI_outerPair_card (f : D.BBIFace) : (D.BBI_outerPair f).card = 2 := f.prop

theorem BBI_outerPair_is_BB (f : D.BBIFace) : D.BBI_outerPair f ∈ D.BBEdges := by
  exact Finset.mem_filter.mpr
    ⟨D.face_pair_is_actual_edge f.val _ (Finset.inter_subset_left)
      (D.BBI_outerPair_card f),Finset.inter_subset_right⟩

theorem BBI_owner_active (hρ : ρ < radiusMajorant)
    (f : D.BBIFace) (b : Fin D.boundaryCount) (hb : D.cycle.owner b ∈ f.val.val) :
    D.IsActiveOwner b := by
  intro he
  have hf := D.ear_only_face hρ b he f.val hb
  have hthree := EarMiddle.face_is_BBB D hf
  have htwo := f.prop
  omega

theorem BBI_outerPair_active (hρ : ρ < radiusMajorant) (f : D.BBIFace) :
    D.ActiveBBEdge (D.BBI_outerPair f) := by
  refine ⟨D.BBI_outerPair_is_BB f,?_⟩
  intro b hb
  exact D.BBI_owner_active hρ f b (Finset.mem_inter.mp hb).1

/-- Every BBI face has exactly one actual inner label. -/
theorem BBI_inner_existsUnique (f : D.BBIFace) :
    ∃! u : Fin D.prepared.m, D.IsInner u ∧ u ∈ f.val.val := by
  classical
  have hc : (f.val.val \ D.prepared.toPreparedCover.boundaryOwners).card = 1 := by
    have hh := Finset.card_sdiff_add_card_inter f.val.val
      D.prepared.toPreparedCover.boundaryOwners
    change (f.val.val \ D.prepared.toPreparedCover.boundaryOwners).card +
      D.faceOuterCount f.val = f.val.val.card at hh
    rw [f.prop,f.val.card] at hh
    omega
  have hh := Finset.card_eq_one_iff_existsUnique.mp hc
  simpa only [Finset.mem_sdiff,and_comm,IsInner] using hh

def BBI_inner (f : D.BBIFace) : Fin D.prepared.m := Classical.choose (D.BBI_inner_existsUnique f)

theorem BBI_inner_spec (f : D.BBIFace) :
    D.IsInner (D.BBI_inner f) ∧ D.BBI_inner f ∈ f.val.val :=
  (Classical.choose_spec (D.BBI_inner_existsUnique f)).1

theorem BBI_inner_unique (f : D.BBIFace) (u : Fin D.prepared.m)
    (hu : D.IsInner u) (huf : u ∈ f.val.val) : u = D.BBI_inner f :=
  (Classical.choose_spec (D.BBI_inner_existsUnique f)).2 u ⟨hu,huf⟩

def incidentFaces (e : Finset (Fin D.prepared.m)) : Finset D.ActualFace := by
  classical
  exact Finset.univ.filter (fun f => e ⊆ f.val)

theorem BB_incident_type (e : Finset (Fin D.prepared.m))
    (he : e ∈ D.BBEdges) (f : D.ActualFace) (hf : e ⊆ f.val) :
    D.faceOuterCount f = 2 ∨ D.faceOuterCount f = 3 := by
  have hep := Finset.mem_filter.mp he
  have hcard := ((mem_voronoiEdges_iff D.prepared.center e).mp hep.1).1
  have hlow : 2 ≤ D.faceOuterCount f := by
    rw [←hcard]
    exact Finset.card_le_card (Finset.subset_inter hf hep.2)
  have hhi := D.faceOuterCount_le_three f
  omega

/-- If both endpoints of a BBB pair survive deletion, the pair must be the
unique root of that triangle: its middle itself is a deleted ear. -/
theorem active_pair_in_BBB_is_root (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (e : Finset (Fin D.prepared.m)) (he : D.ActiveBBEdge e)
    (f : D.ActualFace) (hf : D.faceOuterCount f = 3) (hef : e ⊆ f.val) :
    ∃ b : Fin D.boundaryCount, f.val = D.earSites b ∧ e = D.earRoot b := by
  obtain ⟨h11,b,hb,_⟩ := D.BBB_is_unique_ear hρ hB f hf
  have hm : D.EarMiddle b := ⟨f,hb⟩
  have hsub : e ⊆ D.earRoot b := by
    intro u hu
    have huf : u ∈ D.earSites b := by rw [←hb]; exact hef hu
    rw [D.earSites_eq] at huf
    simp only [Finset.mem_insert,Finset.mem_singleton] at huf
    rw [D.earRoot_eq]
    rcases huf with rfl | hmid | rfl
    · simp
    · have hbm : D.cycle.owner b ∈ e := by rw [←hmid]; exact hu
      exact False.elim (he.2 b hbm hm)
    · simp
  have hc : e.card = 2 :=
    ((mem_voronoiEdges_iff D.prepared.center e).mp (Finset.mem_filter.mp he.1).1).1
  have hr : (D.earRoot b).card = 2 := by
    rw [earRoot,Finset.card_image_of_injective _ D.cycle.owner_injective]
    exact DiskCovering.N15.Lower.Classification.EarIndices.root_card h11 b
  exact ⟨b,hb,Finset.eq_of_subset_of_card_le hsub (by rw [hr,hc])⟩

/-- Among the real incident faces of an active edge, the BBB incidence is
zero for an original outer edge and one for an ear root. -/
theorem active_BBB_incidence (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (e : Finset (Fin D.prepared.m)) (he : D.ActiveBBEdge e) :
    ((D.incidentFaces e).filter (fun f => D.faceOuterCount f = 3)).card =
      if e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) then 0 else 1 := by
  classical
  by_cases hout : e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle)
  · simp only [hout,ite_true]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have h := Finset.mem_filter.mp hf
    have hef := (Finset.mem_filter.mp h.1).2
    obtain ⟨b,hfb,heb⟩ := D.active_pair_in_BBB_is_root hρ hB e he f h.2 hef
    have h11 := (D.BBB_is_unique_ear hρ hB f h.2).1
    apply D.earRoot_not_boundary h11 b
    simpa only [←heb] using hout
  · simp only [hout,ite_false]
    have hc : e ∈ D.outerChords := Finset.mem_sdiff.mpr ⟨he.1,hout⟩
    obtain ⟨b,⟨f,hfb⟩,heb⟩ := D.every_outer_chord_is_ear hρ hB e hc
    have hf3 := EarMiddle.face_is_BBB D hfb
    have h11 := (D.BBB_is_unique_ear hρ hB f hf3).1
    have hset : (D.incidentFaces e).filter (fun g => D.faceOuterCount g = 3) = {f} := by
      ext g
      constructor
      · intro hg
        have h := Finset.mem_filter.mp hg
        obtain ⟨a,hga,hea⟩ := D.active_pair_in_BBB_is_root hρ hB e he g h.2
          (Finset.mem_filter.mp h.1).2
        have hab : a = b := DiskCovering.N15.Lower.Classification.EarIndices.root_injective h11
          (D.owner_image_injective (hea.symm.trans heb))
        apply Finset.mem_singleton.mpr
        apply Subtype.ext
        rw [hga,hfb,hab]
      · intro hg
        have hg' := Finset.mem_singleton.mp hg
        subst g
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hf3⟩
        rw [heb,hfb]
        exact D.earRoot_subset_earSites b
    rw [hset,Finset.card_singleton]

/-- The surviving side of each active BB edge is one unique actual BBI
face.  This is obtained from complete one/two incidence, after subtracting
its actual ear face when present. -/
theorem activeBBEdge_unique_BBI (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (e : Finset (Fin D.prepared.m)) (he : D.ActiveBBEdge e) :
    ∃! f : D.ActualFace, D.faceOuterCount f = 2 ∧ e ⊆ f.val := by
  classical
  let S := D.incidentFaces e
  let S₂ := S.filter (fun f => D.faceOuterCount f = 2)
  let S₃ := S.filter (fun f => D.faceOuterCount f = 3)
  have hdisj : Disjoint S₂ S₃ := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have h₂ := (Finset.mem_filter.mp hf).2
    have h₃ := (Finset.mem_filter.mp hg).2
    omega
  have hunion : S₂ ∪ S₃ = S := by
    ext f
    simp only [S₂,S₃,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hf
      have htype := D.BB_incident_type e he.1 f (Finset.mem_filter.mp hf).2
      rcases htype with ht | ht
      · exact Or.inl ⟨hf,ht⟩
      · exact Or.inr ⟨hf,ht⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  have htotal : S.card = if e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) then 1 else 2 :=
    D.edge_face_incidence hρ e (Finset.mem_filter.mp he.1).1
  have hthree : S₃.card = if e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) then 0 else 1 :=
    D.active_BBB_incidence hρ hB e he
  have htwo : S₂.card = 1 := by
    by_cases hb : e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) <;>
      simp only [hb,ite_true,ite_false] at htotal hthree <;> omega
  have hu := Finset.card_eq_one_iff_existsUnique.mp htwo
  simpa only [S₂,S,incidentFaces,Finset.mem_filter,Finset.mem_univ,true_and,and_comm] using hu

def activeFace (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (b : Fin D.boundaryCount) (hb : D.IsActiveOwner b) : D.BBIFace :=
  ⟨Classical.choose (D.activeBBEdge_unique_BBI hρ hB (D.activeEdge b)
      (D.activeEdge_active hρ hB b hb)),
    (Classical.choose_spec (D.activeBBEdge_unique_BBI hρ hB (D.activeEdge b)
      (D.activeEdge_active hρ hB b hb))).1.1⟩

theorem activeFace_edge (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (b : Fin D.boundaryCount) (hb : D.IsActiveOwner b) :
    D.activeEdge b ⊆ (D.activeFace hρ hB b hb).val.val :=
  (Classical.choose_spec (D.activeBBEdge_unique_BBI hρ hB (D.activeEdge b)
    (D.activeEdge_active hρ hB b hb))).1.2

theorem activeFace_outerPair (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (b : Fin D.boundaryCount) (hb : D.IsActiveOwner b) :
    D.BBI_outerPair (D.activeFace hρ hB b hb) = D.activeEdge b := by
  apply (Finset.eq_of_subset_of_card_le
    (Finset.subset_inter (D.activeFace_edge hρ hB b hb)
      (Finset.mem_filter.mp (D.activeEdge_is_BB hρ hB b)).2) ?_).symm
  change (D.BBI_outerPair (D.activeFace hρ hB b hb)).card ≤ (D.activeEdge b).card
  rw [D.BBI_outerPair_card,D.activeEdge_card hρ]

/-- The complete BBI family is exactly the family of active-edge faces. -/
theorem every_BBI_is_activeFace (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (f : D.BBIFace) :
    ∃ b : Fin D.boundaryCount, ∃ hb : D.IsActiveOwner b,
      f = D.activeFace hρ hB b hb := by
  obtain ⟨b,hb,he⟩ := D.activeBBEdge_is_activeEdge hρ hB (D.BBI_outerPair f)
    (D.BBI_outerPair_active hρ f)
  have hsub : D.activeEdge b ⊆ f.val.val := by
    rw [←he]
    exact Finset.inter_subset_left
  refine ⟨b,hb,Subtype.ext ?_⟩
  exact (Classical.choose_spec (D.activeBBEdge_unique_BBI hρ hB (D.activeEdge b)
    (D.activeEdge_active hρ hB b hb))).2 f.val ⟨f.prop,hsub⟩

def activeInner (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (b : Fin D.boundaryCount) (hb : D.IsActiveOwner b) : Fin D.prepared.m :=
  D.BBI_inner (D.activeFace hρ hB b hb)

/-- The Boolean mask is evaluated from actual ear-face existence. -/
def earMask (b : Fin D.boundaryCount) : Bool := by
  classical
  exact decide (D.EarMiddle b)

@[simp] theorem earMask_true_iff (b : Fin D.boundaryCount) :
    D.earMask b = true ↔ D.EarMiddle b := by
  classical
  simp [earMask]

@[simp] theorem earMask_false_iff (b : Fin D.boundaryCount) :
    D.earMask b = false ↔ D.IsActiveOwner b := by
  classical
  simp [earMask,IsActiveOwner]

theorem earMask_valid (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) : DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.Valid D.earMask := by
  constructor
  · intro h10 b
    apply (D.earMask_false_iff b).mpr
    intro he
    obtain ⟨f,hf⟩ := he
    have hf3 := EarMiddle.face_is_BBB D hf
    have hmem := (D.mem_faceTypes 3 f).mpr hf3
    rw [(D.no_ears_or_chords_ten hρ h10).1] at hmem
    exact Finset.notMem_empty _ hmem
  · intro b hb
    apply (D.earMask_false_iff _).mpr
    have he := D.ear_not_next hρ hB b ((D.earMask_true_iff b).mp hb)
    simpa only [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle),IsActiveOwner] using he

def activeCount : ℕ := DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.count D.earMask

def activeOwnerIndex (i : Fin D.activeCount) : Fin D.boundaryCount :=
  DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.enum D.earMask i

def activeCircleStep (i : Fin D.activeCount) : ℕ := DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step D.earMask i

def activeCirclePrefix (i : Fin D.activeCount) : ℕ := DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.prefix D.earMask i

theorem activeCount_ge_six (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) : 6 ≤ D.activeCount :=
  DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.count_ge_six hB (D.earMask_valid hρ hB)

theorem activeOwnerIndex_injective (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) :
    Function.Injective D.activeOwnerIndex :=
  DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.enum_injective hB (D.earMask_valid hρ hB)

theorem activeOwnerIndex_range (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (b : Fin D.boundaryCount) :
    (∃ i : Fin D.activeCount,D.activeOwnerIndex i = b) ↔ D.IsActiveOwner b := by
  rw [←D.earMask_false_iff b]
  exact DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.enum_range hB (D.earMask_valid hρ hB) b

theorem activeOwnerIndex_active (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    D.IsActiveOwner (D.activeOwnerIndex i) :=
  (D.activeOwnerIndex_range hρ hB _).mp ⟨i,rfl⟩

theorem activeOwnerIndex_next (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    D.activeOwnerIndex (finRotate D.activeCount i) =
      D.nextActiveOwner (D.activeOwnerIndex i) := by
  have hn := DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.enum_next hB (D.earMask_valid hρ hB) i
  change D.activeOwnerIndex (finRotate D.activeCount i) =
    (finRotate D.boundaryCount)^[DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step D.earMask i] (D.activeOwnerIndex i) at hn
  rw [hn]
  by_cases he : D.EarMiddle (D.cycle.next (D.activeOwnerIndex i))
  · have hm : D.earMask (finRotate D.boundaryCount (D.activeOwnerIndex i)) = true := by
      apply (D.earMask_true_iff _).mpr
      simpa only [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)] using he
    have hs : DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step D.earMask i = 2 :=
      (DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step_eq_two_iff D.earMask i).mpr hm
    rw [hs]
    change finRotate D.boundaryCount (finRotate D.boundaryCount (D.activeOwnerIndex i)) =
      D.nextActiveOwner (D.activeOwnerIndex i)
    rw [nextActiveOwner,ite_eq_left he,(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle),(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]
  · have hm : D.earMask (finRotate D.boundaryCount (D.activeOwnerIndex i)) = false := by
      apply (D.earMask_false_iff _).mpr
      simpa only [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle),IsActiveOwner] using he
    have hs : DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step D.earMask i = 1 :=
      (DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step_eq_one_iff D.earMask i).mpr hm
    rw [hs]
    change finRotate D.boundaryCount (D.activeOwnerIndex i) =
      D.nextActiveOwner (D.activeOwnerIndex i)
    rw [nextActiveOwner,ite_eq_right he,(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]

theorem activeCircleStep_eq (i : Fin D.activeCount) :
    D.activeCircleStep i = D.activeStep (D.activeOwnerIndex i) := by
  classical
  by_cases he : D.EarMiddle (D.cycle.next (D.activeOwnerIndex i))
  · have hm : D.earMask (finRotate D.boundaryCount (D.activeOwnerIndex i)) = true := by
      apply (D.earMask_true_iff _).mpr
      simpa only [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)] using he
    have hs := (DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step_eq_two_iff D.earMask i).mpr hm
    change DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step D.earMask i = D.activeStep (D.activeOwnerIndex i)
    rw [hs,activeStep,ite_eq_left he]
  · have hm : D.earMask (finRotate D.boundaryCount (D.activeOwnerIndex i)) = false := by
      apply (D.earMask_false_iff _).mpr
      simpa only [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle),IsActiveOwner] using he
    have hs := (DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step_eq_one_iff D.earMask i).mpr hm
    change DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step D.earMask i = D.activeStep (D.activeOwnerIndex i)
    rw [hs,activeStep,ite_eq_right he]

theorem activeCircleStep_sum (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) :
    (∑ i : Fin D.activeCount,D.activeCircleStep i) = D.boundaryCount :=
  DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.sum_step hB (D.earMask_valid hρ hB)

theorem activeCircleStep_one_or_two (i : Fin D.activeCount) :
    D.activeCircleStep i = 1 ∨ D.activeCircleStep i = 2 :=
  DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.step_one_or_two D.earMask i

theorem activeOwnerIndex_prefix (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    (D.activeOwnerIndex i).val =
      ((D.activeOwnerIndex ⟨0,by have := D.activeCount_ge_six hρ hB; omega⟩).val +
        D.activeCirclePrefix i) % D.boundaryCount :=
  DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.enum_prefix hB (D.earMask_valid hρ hB)
    (by
      have hc : 6 ≤ DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.count D.earMask := D.activeCount_ge_six hρ hB
      omega) i

def activeCircleFace (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) : D.BBIFace :=
  D.activeFace hρ hB (D.activeOwnerIndex i) (D.activeOwnerIndex_active hρ hB i)

def activeCircleInner (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    Fin D.prepared.m := D.BBI_inner (D.activeCircleFace hρ hB i)

theorem activeCircleInner_isInner (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    D.IsInner (D.activeCircleInner hρ hB i) := (D.BBI_inner_spec _).1

theorem activeCircleFace_nodes (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    (D.activeCircleFace hρ hB i).val.val =
      {D.cycle.owner (D.activeOwnerIndex i),
       D.cycle.owner (D.activeOwnerIndex (finRotate D.activeCount i)),
       D.activeCircleInner hρ hB i} := by
  let f := D.activeCircleFace hρ hB i
  have hed := D.activeFace_edge hρ hB (D.activeOwnerIndex i)
    (D.activeOwnerIndex_active hρ hB i)
  have hi : D.cycle.owner (D.activeOwnerIndex i) ∈ f.val.val := hed (by simp [activeEdge])
  have hj : D.cycle.owner (D.activeOwnerIndex (finRotate D.activeCount i)) ∈ f.val.val := by
    rw [D.activeOwnerIndex_next hρ hB i]
    exact hed (by simp [activeEdge])
  have hinner := D.BBI_inner_spec f
  have hij : D.cycle.owner (D.activeOwnerIndex i) ≠
      D.cycle.owner (D.activeOwnerIndex (finRotate D.activeCount i)) := by
    rw [D.activeOwnerIndex_next hρ hB i]
    exact D.cycle.owner_injective.ne (D.nextActiveOwner_ne hρ _).symm
  have hiu : D.cycle.owner (D.activeOwnerIndex i) ≠ D.BBI_inner f := by
    intro he
    have hh := hinner.1
    rw [←he] at hh
    exact D.owner_not_inner _ hh
  have hju : D.cycle.owner (D.activeOwnerIndex (finRotate D.activeCount i)) ≠ D.BBI_inner f := by
    intro he
    have hh := hinner.1
    rw [←he] at hh
    exact D.owner_not_inner _ hh
  exact f.val.eq_three_members hij hiu hju hi hj hinner.2

theorem every_BBI_is_activeCircleFace (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (f : D.BBIFace) :
    ∃ i : Fin D.activeCount,f = D.activeCircleFace hρ hB i := by
  obtain ⟨b,hb,hf⟩ := D.every_BBI_is_activeFace hρ hB f
  obtain ⟨i,hi⟩ := (D.activeOwnerIndex_range hρ hB b).mpr hb
  refine ⟨i,?_⟩
  rw [hf]
  subst b
  rfl

private theorem rotate_twice_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  have hiter : ((finRotate n)^[2] i).val = (i.val+2)%n :=
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val 2 i
  have hnum : (i.val+2)%n = i.val := by
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hiter.symm.trans hv
  by_cases hi : i.val+2 < n
  · rw [Nat.mod_eq_of_lt hi] at hnum
    omega
  · have hge : n ≤ i.val+2 := by omega
    have hlt : i.val+2-n < n := by have := i.isLt; omega
    rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hlt] at hnum
    omega

private theorem ring_pairs_injective {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → Fin D.prepared.m) (hv : Function.Injective v) :
    Function.Injective (fun i => ({v i,v (finRotate n i)} : Finset (Fin D.prepared.m))) := by
  intro i j he
  have hs : s(v i,v (finRotate n i)) = s(v j,v (finRotate n j)) := by
    apply DiskCovering.Geometry.UnitDiskVoronoi.sym2SiteSet_injective
    simpa only [Sym2.toFinset_mk_eq] using he
  rcases Sym2.eq_iff.mp hs with ⟨hs,_⟩ | ⟨h₁,h₂⟩
  · exact hv hs
  · have hi : i = finRotate n j := hv h₁
    have hj : finRotate n i = j := hv h₂
    exact False.elim (rotate_twice_ne hn j (by rw [←hi,hj]))

theorem activeCircleFace_outerPair (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    D.BBI_outerPair (D.activeCircleFace hρ hB i) =
      {D.cycle.owner (D.activeOwnerIndex i),
       D.cycle.owner (D.activeOwnerIndex (finRotate D.activeCount i))} := by
  rw [activeCircleFace,D.activeFace_outerPair,D.activeOwnerIndex_next hρ hB i]
  rfl

theorem activeCircleFace_injective (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) :
    Function.Injective (D.activeCircleFace hρ hB) := by
  intro i j hij
  have he := congrArg (D.BBI_outerPair) hij
  rw [D.activeCircleFace_outerPair,D.activeCircleFace_outerPair] at he
  exact ring_pairs_injective D (by have := D.activeCount_ge_six hρ hB; omega)
    (fun i => D.cycle.owner (D.activeOwnerIndex i))
    (D.cycle.owner_injective.comp (D.activeOwnerIndex_injective hρ hB)) he

theorem activeCircle_prev_ne (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (i : Fin D.activeCount) :
    (finRotate D.activeCount).symm i ≠ i := by
  intro hi
  have hh : finRotate D.activeCount i = i := by
    have h := (finRotate D.activeCount).apply_symm_apply i
    rw [hi] at h
    exact h
  have hnext := D.activeOwnerIndex_next hρ hB i
  rw [hh] at hnext
  exact D.nextActiveOwner_ne hρ (D.activeOwnerIndex i) hnext.symm

/-- A BBI face containing an active owner is exactly the incoming or
outgoing active-edge face at that owner. -/
theorem BBI_at_active_owner (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (i : Fin D.activeCount) (f : D.BBIFace)
    (hf : D.cycle.owner (D.activeOwnerIndex i) ∈ f.val.val) :
    f = D.activeCircleFace hρ hB ((finRotate D.activeCount).symm i) ∨
      f = D.activeCircleFace hρ hB i := by
  obtain ⟨j,rfl⟩ := D.every_BBI_is_activeCircleFace hρ hB f
  rw [D.activeCircleFace_nodes] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with h | h | h
  · have hij := D.activeOwnerIndex_injective hρ hB (D.cycle.owner_injective h)
    exact Or.inr (by rw [hij])
  · have hij := D.activeOwnerIndex_injective hρ hB (D.cycle.owner_injective h)
    have hj : j = (finRotate D.activeCount).symm i := by
      rw [hij]
      exact ((finRotate D.activeCount).symm_apply_apply j).symm
    exact Or.inl (by rw [hj])
  · have hu := D.activeCircleInner_isInner hρ hB j
    rw [←h] at hu
    exact False.elim (D.owner_not_inner _ hu)

/-- A face containing one actual outer and one actual inner label has
exactly one or two outer labels. -/
theorem BI_face_type (f : D.ActualFace) (b : Fin D.boundaryCount)
    (u : Fin D.prepared.m) (hb : D.cycle.owner b ∈ f.val)
    (hu : D.IsInner u) (huf : u ∈ f.val) :
    D.faceOuterCount f = 1 ∨ D.faceOuterCount f = 2 := by
  have hmax := D.faceOuterCount_le_three f
  have hzero : D.faceOuterCount f ≠ 0 := by
    intro hz
    exact D.owner_not_inner b ((D.faceOuterCount_zero_iff f).mp hz _ hb)
  have hthree : D.faceOuterCount f ≠ 3 := by
    intro ht
    exact hu ((D.faceOuterCount_three_iff f).mp ht huf)
  omega

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
