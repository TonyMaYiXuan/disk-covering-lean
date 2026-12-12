module

public import DiskCovering.N23.Lower.Classification.EarBudget
public import DiskCovering.N23.Lower.Geometry.EarPortPrice
public import DiskCovering.Geometry.FiniteComplex.FiniteIncidenceCycle

@[expose] public section

/-! Actual paired incidences at the spokes of the deep site's star.
The opposite endpoints are original site labels, and the two faces at
each spoke are the two original Voronoi faces. No cyclic ear pattern is
supplied as an input. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.EarStar
open Root (U)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover)

abbrev Spoke := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center D.centralRoot.val
abbrev Port := Face D × Fin 2

def endpoint (f : Face D) (j : Fin 2) : Spoke D :=
  ⟨other f j, endpoint_neighbor D f j⟩

theorem endpoint_injective (f : Face D) : Function.Injective (endpoint D f) := by
  intro j k he
  have hv : other f j = other f k :=
    congrArg (Subtype.val : Spoke D → Fin D.m) he
  exact (other f).injective hv

def spokeIncidence (f : Face D) : Finset (Spoke D) := Finset.univ.image (endpoint D f)

theorem mem_spokeIncidence (f : Face D) (e : Spoke D) :
    e ∈ spokeIncidence D f ↔ e.val ∈ f.val.val := by
  constructor
  · intro he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact other_mem f j
  · intro he
    rw [face_eq f] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he | he | he
    · exact (e.property.1 he.symm).elim
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,Subtype.ext he.symm⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,Subtype.ext he.symm⟩

theorem endpoint_incident (f : Face D) (j : Fin 2) :
    endpoint D f j ∈ spokeIncidence D f :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

def spokeSystem : DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System (Face D) (Spoke D) where
  incident := spokeIncidence D
  face_two := by
    intro f
    rw [spokeIncidence,Finset.card_image_of_injective _ (endpoint_injective D f)]
    simp
  edge_two := by
    intro e
    let eqv : {f : Face D // e ∈ spokeIncidence D f} ≃
        {f : D.Face // D.centralRoot.val ∈ f.val ∧ e.val ∈ f.val} :=
      { toFun := fun f => ⟨f.val.val,f.val.property,(mem_spokeIncidence D _ _).mp f.property⟩
        invFun := fun f => ⟨⟨f.val,f.property.1⟩,(mem_spokeIncidence D _ _).mpr f.property.2⟩
        left_inv := by intro f; rfl
        right_inv := by intro f; rfl }
    have hc := Fintype.card_congr eqv
    have hh := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover
      (mem_interiorSites.mp D.centralRoot.property) e.property
    have hc' : (Finset.univ.filter fun f : Face D => e ∈ spokeIncidence D f).card =
        (Finset.univ.filter fun f : D.Face => D.centralRoot.val ∈ f.val ∧ e.val ∈ f.val).card := by
      simpa only [Fintype.card_subtype] using hc
    exact hc'.trans hh
  one_shared := by
    intro f g hfg e hef heg d hdf hdg
    by_contra hed
    have hev : e.val ≠ d.val := fun h => hed (Subtype.ext h)
    have hf := face_vertices_of_three D.normalizedCover f.val e.property.1
      d.property.1 hev f.property ((mem_spokeIncidence D f e).mp hef)
      ((mem_spokeIncidence D f d).mp hdf)
    have hg := face_vertices_of_three D.normalizedCover g.val e.property.1
      d.property.1 hev g.property ((mem_spokeIncidence D g e).mp heg)
      ((mem_spokeIncidence D g d).mp hdg)
    exact hfg (Subtype.ext (Subtype.ext (hf.trans hg.symm)))

theorem spokeSystem_transpose : (spokeSystem D).transpose.graph =
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink D.center D.centralRoot.val := by
  ext e d
  rw [DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System.transpose_adj,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_adj_iff]
  constructor
  · rintro ⟨hne,f,hef,hdf⟩
    exact ⟨hne,f.val,f.property,(mem_spokeIncidence D f e).mp hef,
      (mem_spokeIncidence D f d).mp hdf⟩
  · rintro ⟨hne,f,hroot,hef,hdf⟩
    exact ⟨hne,⟨f,hroot⟩,(mem_spokeIncidence D _ _).mpr hef,
      (mem_spokeIncidence D _ _).mpr hdf⟩

theorem spokeSystem_connected : (spokeSystem D).graph.Connected := by
  have hc : (spokeSystem D).transpose.graph.Connected := by
    rw [spokeSystem_transpose]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_connected D.normalizedCover
      (mem_interiorSites.mp D.centralRoot.property)
  have ht := (spokeSystem D).transpose.transpose_connected hc
  have he : (spokeSystem D).transpose.transpose.graph = (spokeSystem D).graph := by
    ext f g
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System.graph,DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System.transpose,
      Finset.mem_filter,Finset.mem_univ,true_and]
  exact he ▸ ht

def mateFace (f : Face D) (j : Fin 2) : Face D :=
  (spokeSystem D).other f ⟨endpoint D f j,endpoint_incident D f j⟩

theorem mateFace_spec (f : Face D) (j : Fin 2) :
    mateFace D f j ≠ f ∧ endpoint D f j ∈ spokeIncidence D (mateFace D f j) :=
  (spokeSystem D).other_spec f ⟨endpoint D f j,endpoint_incident D f j⟩

def mateIndex (f : Face D) (j : Fin 2) : Fin 2 :=
  Classical.choose (Finset.mem_image.mp (mateFace_spec D f j).2)

theorem mateIndex_endpoint (f : Face D) (j : Fin 2) :
    endpoint D (mateFace D f j) (mateIndex D f j) = endpoint D f j :=
  (Classical.choose_spec (Finset.mem_image.mp (mateFace_spec D f j).2)).2

def mateFun (p : Port D) : Port D := (mateFace D p.1 p.2,mateIndex D p.1 p.2)

theorem mateFun_endpoint (p : Port D) :
    endpoint D (mateFun D p).1 (mateFun D p).2 = endpoint D p.1 p.2 :=
  mateIndex_endpoint D p.1 p.2

theorem mateFun_face_ne (p : Port D) : (mateFun D p).1 ≠ p.1 :=
  (mateFace_spec D p.1 p.2).1

theorem mateFun_involutive : Function.Involutive (mateFun D) := by
  intro p
  have he := mateFun_endpoint D p
  have hf : (mateFun D (mateFun D p)).1 = p.1 := by
    apply ((spokeSystem D).other_unique (mateFun D p).1
      ⟨endpoint D (mateFun D p).1 (mateFun D p).2,endpoint_incident D _ _⟩
      p.1 (mateFun_face_ne D p).symm ?_).symm
    change endpoint D (mateFun D p).1 (mateFun D p).2 ∈ spokeIncidence D p.1
    rw [he]
    exact endpoint_incident D p.1 p.2
  apply Prod.ext hf
  have hh := (mateFun_endpoint D (mateFun D p)).trans he
  rw [hf] at hh
  exact endpoint_injective D p.1 hh

def mate : Port D ≃ Port D where
  toFun := mateFun D
  invFun := mateFun D
  left_inv := mateFun_involutive D
  right_inv := mateFun_involutive D

theorem mate_involutive : Function.Involutive (mate D) := mateFun_involutive D

theorem mate_endpoint (p : Port D) :
    other (mate D p).1 (mate D p).2 = other p.1 p.2 :=
  congrArg Subtype.val (mateFun_endpoint D p)

theorem mate_face_ne (p : Port D) : (mate D p).1 ≠ p.1 := mateFun_face_ne D p

theorem spokeSystem_adj (f g : Face D) :
    (spokeSystem D).graph.Adj f g ↔ ∃ j : Fin 2, (mate D (f,j)).1 = g := by
  constructor
  · rintro ⟨hne,e,hef,heg⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hef
    exact ⟨j,((spokeSystem D).other_unique f ⟨endpoint D f j,endpoint_incident D f j⟩
      g hne.symm heg).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(mate_face_ne D (f,j)).symm,endpoint D f j,endpoint_incident D f j,
      (mateFace_spec D f j).2⟩

theorem normal_portEdge (hz : D.centralDeep.card = 1)
    (f : Face D) (hf : normal D f) (j : Fin 2) :
    portEdge D hz f j = normalIndex D f hf := by
  let i := normalIndex D f hf
  have hn := normalIndex_normal D f hf
  have hm := other_mem f j
  rw [← normalIndex_face D f hf,normal_vertices D hn] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm.resolve_left (other_ne f j) with hp | hp
  · have hfwd : forward D f j := by
      change (D.centralRoot.val,other f j) ∈ directedEdges (positiveTriangle f.val)
      rw [hp,← normalIndex_face D f hf]
      exact (normal_spokes D hn).1
    have hi : endpointIndex D hz f j = normalIndex D f hf :=
      D.centralBoundary.vertex.injective ((endpointIndex_eq D hz f j).trans hp)
    simp only [portEdge,ite_eq_left hfwd,hi]
  · have hr : (other f j,D.centralRoot.val) ∈ directedEdges (positiveTriangle f.val) := by
      rw [hp,← normalIndex_face D f hf]
      exact (normal_spokes D hn).2
    have hfwd : ¬ forward D f j := fun h =>
      DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val hr h
    have hi : endpointIndex D hz f j = finRotate D.centralBoundary.size (normalIndex D f hf) :=
      D.centralBoundary.vertex.injective ((endpointIndex_eq D hz f j).trans hp)
    simp only [portEdge,ite_eq_right hfwd,hi,Equiv.symm_apply_apply]

def portArc (hz : D.centralDeep.card = 1) (p : Port D) : ℝ :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D hz p.1 p.2))

theorem portArc_mem (hz : D.centralDeep.card = 1) (p : Port D) :
    portArc D hz p ∈ physicalDomain U := D.physical_arc _

theorem normal_portArc (hz : D.centralDeep.card = 1) (f : Face D)
    (hf : normal D f) (j : Fin 2) :
    portArc D hz (f,j) = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D f hf)) := by
  unfold portArc
  rw [normal_portEdge D hz f hf j]

theorem normal_portArc_shared (hz : D.centralDeep.card = 1) (f : Face D)
    (hf : normal D f) (j : Fin 2) : portArc D hz (f,j) = portArc D hz (f,0) := by
  rw [normal_portArc D hz f hf j,normal_portArc D hz f hf 0]

def pairedArc (hz : D.centralDeep.card = 1) (p : Port D) : ℝ :=
  max (portArc D hz p) (portArc D hz (mate D p))

theorem pairedArc_mem (hz : D.centralDeep.card = 1) (p : Port D) :
    pairedArc D hz p ∈ physicalDomain U :=
  DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical (portArc_mem D hz p)
    (portArc_mem D hz (mate D p))

theorem paired_radius (hz : D.centralDeep.card = 1) (p : Port D) :
    U*(radialT U (pairedArc D hz p)-2) ≤ length (D.center (other p.1 p.2)) := by
  by_cases hh : portArc D hz p ≤ portArc D hz (mate D p)
  · rw [pairedArc,max_eq_right hh]
    have h := port_radius D hz (mate D p).1 (mate D p).2
    rw [mate_endpoint D p] at h
    exact h
  · rw [pairedArc,max_eq_left (le_of_not_ge hh)]
    exact port_radius D hz p.1 p.2

theorem paired_patch_capacity (hz : D.centralDeep.card = 1) (f : Face D) :
    edgeView D f ≤ (chordCapacity .J U (pairedArc D hz (f,0)) (edgePhase D f)+
      chordCapacity .J U (pairedArc D hz (f,1)) (edgePhase D f))/2 := by
  have hl : edgeLength (D.center (other f 0)) (D.center (other f 1)) ≤ 2*U := by
    have hh := D.face_edge_length f.val (other_mem f 0) (other_mem f 1)
    change length (vsub _ _) ≤ _
    linarith [D.rho_lt]
  exact viewShare_le_J (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (pairedArc_mem D hz (f,0))).2.2.1
    (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (pairedArc_mem D hz (f,1))).2.2.1 hl
    (paired_radius D hz (f,0)) (paired_radius D hz (f,1))

theorem forward_other (f : Face D) : forward D f 1 ↔ ¬ forward D f 0 := by
  constructor
  · intro h₁ h₀
    have hr := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover f.val) h₀
      (by simpa only [positiveTriangle_vertices] using other_mem f 1)
      (other_ne f 1) (other_distinct f).symm).2
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val hr h₁
  · intro h₀
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover f.val) (reverse_of_not_forward D f 0 h₀)
      (by simpa only [positiveTriangle_vertices] using other_mem f 1)
      (other_distinct f).symm (other_ne f 1)).1

theorem mate_forward (p : Port D) :
    forward D (mate D p).1 (mate D p).2 ↔ ¬ forward D p.1 p.2 := by
  constructor
  · intro hm hp
    apply mate_face_ne D p
    apply Subtype.ext
    exact directed_edge_unique D.normalizedCover _ _
      (D.centralRoot.val,other p.1 p.2)
      (by unfold forward at hm; rwa [mate_endpoint D p] at hm) hp
  · intro hp
    by_contra hm
    apply mate_face_ne D p
    apply Subtype.ext
    have hrm := reverse_of_not_forward D (mate D p).1 (mate D p).2 hm
    rw [mate_endpoint D p] at hrm
    exact directed_edge_unique D.normalizedCover _ _ (other p.1 p.2,D.centralRoot.val)
      hrm (reverse_of_not_forward D p.1 p.2 hp)

def portSign (p : Port D) : ℝ := if forward D p.1 p.2 then 1 else -1

theorem portSign_face (f : Face D) : (∑ j : Fin 2, portSign D (f,j)) = 0 := by
  simp only [Fin.sum_univ_two,portSign]
  rw [forward_other]
  by_cases h : forward D f 0 <;> simp [h]

theorem portSign_flip (p : Port D) : portSign D (mate D p) = -portSign D p := by
  simp only [portSign,mate_forward]
  by_cases h : forward D p.1 p.2 <;> simp [h]

theorem portSign_ne (p : Port D) : portSign D p ≠ 0 := by
  unfold portSign
  split_ifs <;> norm_num

theorem mixed_nonempty (hn : Nonempty (NormalFace D)) (hp : Nonempty (PatchFace D)) :
    (DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D) (normal D)).Nonempty := by
  obtain ⟨f⟩ := hn
  obtain ⟨g⟩ := hp
  by_contra hempty
  have he : DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D) (normal D) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hempty
  have closed {a b : Face D} (hab : (spokeSystem D).graph.Adj a b)
      (ha : normal D a) : normal D b := by
    obtain ⟨j,hj⟩ := (spokeSystem_adj D a b).mp hab
    by_contra hb
    have hmem : (a,j) ∈ DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D) (normal D) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,ha,by simpa only [hj] using hb⟩
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem
  have walk_closed : ∀ {a b : Face D}, (spokeSystem D).graph.Walk a b →
      normal D a → normal D b := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a b c hab w ih => exact fun ha => ih (closed hab ha)
  obtain ⟨w⟩ := (spokeSystem_connected D).preconnected f.val g.val
  exact g.property (walk_closed w f.property)

theorem mixed_count_two (hn : Nonempty (NormalFace D)) (hp : Nonempty (PatchFace D)) :
    2 ≤ (DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D) (normal D)).card :=
  DiskCovering.N23.Lower.Geometry.EarPortPrice.two_le_mixed (mate D) (mate_involutive D) (normal D)
    (portSign D) (portSign_face D) (portSign_flip D) (portSign_ne D) (mixed_nonempty D hn hp)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.EarStar
