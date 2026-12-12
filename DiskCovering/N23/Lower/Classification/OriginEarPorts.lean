module

public import DiskCovering.N23.Lower.Classification.OriginEarBudget
public import DiskCovering.N23.Lower.Geometry.EarPortPrice
public import DiskCovering.Geometry.FiniteComplex.FiniteIncidenceCycle

@[expose] public section

/-! Actual paired spoke incidences for an arbitrary positive origin
carrier. This is the parameterized version of the single-deep port
construction; other deep labels are permitted outside this actual star. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

abbrev Spoke (S : OriginStar D) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center S.site
abbrev Port (S : OriginStar D) := Face D S × Fin 2

def endpoint (S : OriginStar D) (f : Face D S) (j : Fin 2) : Spoke D S :=
  ⟨other f j, endpoint_neighbor D S f j⟩

theorem endpoint_injective (S : OriginStar D) (f : Face D S) : Function.Injective (endpoint D S f) := by
  intro j k he
  exact (other f).injective (congrArg (fun e : Spoke D S => e.val) he)

def spokeIncidence (S : OriginStar D) (f : Face D S) : Finset (Spoke D S) := Finset.univ.image (endpoint D S f)

theorem mem_spokeIncidence (S : OriginStar D) (f : Face D S) (e : Spoke D S) :
    e ∈ spokeIncidence D S f ↔ e.val ∈ f.val.val := by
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

theorem endpoint_incident (S : OriginStar D) (f : Face D S) (j : Fin 2) :
    endpoint D S f j ∈ spokeIncidence D S f :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

def spokeSystem (S : OriginStar D) : DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System (Face D S) (Spoke D S) where
  incident := spokeIncidence D S
  face_two := by
    intro f
    rw [spokeIncidence,Finset.card_image_of_injective _ (endpoint_injective D S f)]
    simp
  edge_two := by
    intro e
    let eqv : {f : Face D S // e ∈ spokeIncidence D S f} ≃
        {f : D.Face // S.site ∈ f.val ∧ e.val ∈ f.val} :=
      { toFun := fun f => ⟨f.val.val,f.val.property,(mem_spokeIncidence D S _ _).mp f.property⟩
        invFun := fun f => ⟨⟨f.val,f.property.1⟩,(mem_spokeIncidence D S _ _).mpr f.property.2⟩
        left_inv := by intro f; rfl
        right_inv := by intro f; rfl }
    have hc := Fintype.card_congr eqv
    have hh := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover
      (mem_interiorSites.mp S.interior) e.property
    have hc' : (Finset.univ.filter fun f : Face D S => e ∈ spokeIncidence D S f).card =
        (Finset.univ.filter fun f : D.Face => S.site ∈ f.val ∧ e.val ∈ f.val).card := by
      simpa only [Fintype.card_subtype] using hc
    exact hc'.trans hh
  one_shared := by
    intro f g hfg e hef heg d hdf hdg
    by_contra hed
    have hev : e.val ≠ d.val := fun h => hed (Subtype.ext h)
    have hf := face_vertices_of_three D.normalizedCover f.val e.property.1
      d.property.1 hev f.property ((mem_spokeIncidence D S f e).mp hef)
      ((mem_spokeIncidence D S f d).mp hdf)
    have hg := face_vertices_of_three D.normalizedCover g.val e.property.1
      d.property.1 hev g.property ((mem_spokeIncidence D S g e).mp heg)
      ((mem_spokeIncidence D S g d).mp hdg)
    exact hfg (Subtype.ext (Subtype.ext (hf.trans hg.symm)))

theorem spokeSystem_transpose (S : OriginStar D) : (spokeSystem D S).transpose.graph =
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink D.center S.site := by
  ext e d
  rw [DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System.transpose_adj,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_adj_iff]
  constructor
  · rintro ⟨hne,f,hef,hdf⟩
    exact ⟨hne,f.val,f.property,(mem_spokeIncidence D S f e).mp hef,
      (mem_spokeIncidence D S f d).mp hdf⟩
  · rintro ⟨hne,f,hroot,hef,hdf⟩
    exact ⟨hne,⟨f,hroot⟩,(mem_spokeIncidence D S _ _).mpr hef,
      (mem_spokeIncidence D S _ _).mpr hdf⟩

theorem spokeSystem_connected (S : OriginStar D) : (spokeSystem D S).graph.Connected := by
  have hc : (spokeSystem D S).transpose.graph.Connected := by
    rw [spokeSystem_transpose]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_connected D.normalizedCover
      (mem_interiorSites.mp S.interior)
  have ht := (spokeSystem D S).transpose.transpose_connected hc
  have he : (spokeSystem D S).transpose.transpose.graph = (spokeSystem D S).graph := by
    ext f g
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System.graph,DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System.transpose,
      Finset.mem_filter,Finset.mem_univ,true_and]
  exact he ▸ ht

def mateFace (S : OriginStar D) (f : Face D S) (j : Fin 2) : Face D S :=
  (spokeSystem D S).other f ⟨endpoint D S f j,endpoint_incident D S f j⟩

theorem mateFace_spec (S : OriginStar D) (f : Face D S) (j : Fin 2) :
    mateFace D S f j ≠ f ∧ endpoint D S f j ∈ spokeIncidence D S (mateFace D S f j) :=
  (spokeSystem D S).other_spec f ⟨endpoint D S f j,endpoint_incident D S f j⟩

def mateIndex (S : OriginStar D) (f : Face D S) (j : Fin 2) : Fin 2 :=
  Classical.choose (Finset.mem_image.mp (mateFace_spec D S f j).2)

theorem mateIndex_endpoint (S : OriginStar D) (f : Face D S) (j : Fin 2) :
    endpoint D S (mateFace D S f j) (mateIndex D S f j) = endpoint D S f j :=
  (Classical.choose_spec (Finset.mem_image.mp (mateFace_spec D S f j).2)).2

def mateFun (S : OriginStar D) (p : Port D S) : Port D S := (mateFace D S p.1 p.2,mateIndex D S p.1 p.2)

theorem mateFun_endpoint (S : OriginStar D) (p : Port D S) :
    endpoint D S (mateFun D S p).1 (mateFun D S p).2 = endpoint D S p.1 p.2 :=
  mateIndex_endpoint D S p.1 p.2

theorem mateFun_face_ne (S : OriginStar D) (p : Port D S) : (mateFun D S p).1 ≠ p.1 :=
  (mateFace_spec D S p.1 p.2).1

theorem mateFun_involutive (S : OriginStar D) : Function.Involutive (mateFun D S) := by
  intro p
  have he := mateFun_endpoint D S p
  have hf : (mateFun D S (mateFun D S p)).1 = p.1 := by
    apply ((spokeSystem D S).other_unique (mateFun D S p).1
      ⟨endpoint D S (mateFun D S p).1 (mateFun D S p).2,endpoint_incident D S _ _⟩
      p.1 (mateFun_face_ne D S p).symm ?_).symm
    change endpoint D S (mateFun D S p).1 (mateFun D S p).2 ∈ spokeIncidence D S p.1
    rw [he]
    exact endpoint_incident D S p.1 p.2
  apply Prod.ext hf
  have hh := (mateFun_endpoint D S (mateFun D S p)).trans he
  rw [hf] at hh
  exact endpoint_injective D S p.1 hh

def mate (S : OriginStar D) : Port D S ≃ Port D S where
  toFun := mateFun D S
  invFun := mateFun D S
  left_inv := mateFun_involutive D S
  right_inv := mateFun_involutive D S

theorem mate_involutive (S : OriginStar D) : Function.Involutive (mate D S) := mateFun_involutive D S

theorem mate_endpoint (S : OriginStar D) (p : Port D S) :
    other (mate D S p).1 (mate D S p).2 = other p.1 p.2 :=
  congrArg Subtype.val (mateFun_endpoint D S p)

theorem mate_face_ne (S : OriginStar D) (p : Port D S) : (mate D S p).1 ≠ p.1 := mateFun_face_ne D S p

theorem spokeSystem_adj (S : OriginStar D) (f g : Face D S) :
    (spokeSystem D S).graph.Adj f g ↔ ∃ j : Fin 2, (mate D S (f,j)).1 = g := by
  constructor
  · rintro ⟨hne,e,hef,heg⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hef
    exact ⟨j,((spokeSystem D S).other_unique f ⟨endpoint D S f j,endpoint_incident D S f j⟩
      g hne.symm heg).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(mate_face_ne D S (f,j)).symm,endpoint D S f j,endpoint_incident D S f j,
      (mateFace_spec D S f j).2⟩

theorem normal_portEdge (S : OriginStar D) (hz : ShellNeighbors D S)
    (f : Face D S) (hf : normal D S f) (j : Fin 2) :
    portEdge D S hz f j = normalIndex D S f hf := by
  let i := normalIndex D S f hf
  have hn := normalIndex_normal D S f hf
  have hm := other_mem f j
  rw [← normalIndex_face D S f hf,normal_vertices D S hn] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm.resolve_left (other_ne f j) with hp | hp
  · have hfwd : forward D S f j := by
      change (S.site,other f j) ∈ directedEdges (positiveTriangle f.val)
      rw [hp,← normalIndex_face D S f hf]
      exact (normal_spokes D S hn).1
    have hi : endpointIndex D S hz f j = normalIndex D S f hf :=
      D.centralBoundary.vertex.injective ((endpointIndex_eq D S hz f j).trans hp)
    simp only [portEdge,ite_eq_left hfwd,hi]
  · have hr : (other f j,S.site) ∈ directedEdges (positiveTriangle f.val) := by
      rw [hp,← normalIndex_face D S f hf]
      exact (normal_spokes D S hn).2
    have hfwd : ¬ forward D S f j := fun h =>
      DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val hr h
    have hi : endpointIndex D S hz f j = finRotate D.centralBoundary.size (normalIndex D S f hf) :=
      D.centralBoundary.vertex.injective ((endpointIndex_eq D S hz f j).trans hp)
    simp only [portEdge,ite_eq_right hfwd,hi,Equiv.symm_apply_apply]

def portArc (S : OriginStar D) (hz : ShellNeighbors D S) (p : Port D S) : ℝ :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz p.1 p.2))

theorem portArc_mem (S : OriginStar D) (hz : ShellNeighbors D S) (p : Port D S) :
    portArc D S hz p ∈ physicalDomain U := D.physical_arc _

theorem normal_portArc (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S)
    (hf : normal D S f) (j : Fin 2) :
    portArc D S hz (f,j) = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D S f hf)) := by
  unfold portArc
  rw [normal_portEdge D S hz f hf j]

theorem normal_portArc_shared (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S)
    (hf : normal D S f) (j : Fin 2) : portArc D S hz (f,j) = portArc D S hz (f,0) := by
  rw [normal_portArc D S hz f hf j,normal_portArc D S hz f hf 0]

def pairedArc (S : OriginStar D) (hz : ShellNeighbors D S) (p : Port D S) : ℝ :=
  max (portArc D S hz p) (portArc D S hz (mate D S p))

theorem pairedArc_mem (S : OriginStar D) (hz : ShellNeighbors D S) (p : Port D S) :
    pairedArc D S hz p ∈ physicalDomain U :=
  DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical (portArc_mem D S hz p)
    (portArc_mem D S hz (mate D S p))

theorem paired_radius (S : OriginStar D) (hz : ShellNeighbors D S) (p : Port D S) :
    U*(radialT U (pairedArc D S hz p)-2) ≤ length (D.center (other p.1 p.2)) := by
  by_cases hh : portArc D S hz p ≤ portArc D S hz (mate D S p)
  · rw [pairedArc,max_eq_right hh]
    have h := port_radius D S hz (mate D S p).1 (mate D S p).2
    rw [mate_endpoint D S p] at h
    exact h
  · rw [pairedArc,max_eq_left (le_of_not_ge hh)]
    exact port_radius D S hz p.1 p.2

theorem paired_patch_capacity (S : OriginStar D) (hz : ShellNeighbors D S) (f : Face D S) :
    edgeView D S f ≤ (chordCapacity .J U (pairedArc D S hz (f,0)) (edgePhase D S f)+
      chordCapacity .J U (pairedArc D S hz (f,1)) (edgePhase D S f))/2 := by
  have hl : edgeLength (D.center (other f 0)) (D.center (other f 1)) ≤ 2*U := by
    have hh := D.face_edge_length f.val (other_mem f 0) (other_mem f 1)
    change length (vsub _ _) ≤ _
    linarith [D.rho_lt]
  exact viewShare_le_J (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (pairedArc_mem D S hz (f,0))).2.2.1
    (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial (pairedArc_mem D S hz (f,1))).2.2.1 hl
    (paired_radius D S hz (f,0)) (paired_radius D S hz (f,1))

theorem forward_other (S : OriginStar D) (f : Face D S) : forward D S f 1 ↔ ¬ forward D S f 0 := by
  constructor
  · intro h₁ h₀
    have hr := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover f.val) h₀
      (by simpa only [positiveTriangle_vertices] using other_mem f 1)
      (other_ne f 1) (other_distinct f).symm).2
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f.val hr h₁
  · intro h₀
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
      (positiveTriangle_valid D.normalizedCover f.val) (reverse_of_not_forward D S f 0 h₀)
      (by simpa only [positiveTriangle_vertices] using other_mem f 1)
      (other_distinct f).symm (other_ne f 1)).1

theorem mate_forward (S : OriginStar D) (p : Port D S) :
    forward D S (mate D S p).1 (mate D S p).2 ↔ ¬ forward D S p.1 p.2 := by
  constructor
  · intro hm hp
    apply mate_face_ne D S p
    apply Subtype.ext
    unfold forward at hm
    rw [mate_endpoint D S p] at hm
    exact directed_edge_unique D.normalizedCover _ _ (S.site,other p.1 p.2) hm hp
  · intro hp
    by_contra hm
    apply mate_face_ne D S p
    apply Subtype.ext
    have hrm := reverse_of_not_forward D S (mate D S p).1 (mate D S p).2 hm
    rw [mate_endpoint D S p] at hrm
    exact directed_edge_unique D.normalizedCover _ _ (other p.1 p.2,S.site)
      hrm (reverse_of_not_forward D S p.1 p.2 hp)

def portSign (S : OriginStar D) (p : Port D S) : ℝ := if forward D S p.1 p.2 then 1 else -1

theorem portSign_face (S : OriginStar D) (f : Face D S) : (∑ j : Fin 2, portSign D S (f,j)) = 0 := by
  simp only [Fin.sum_univ_two,portSign]
  rw [forward_other]
  by_cases h : forward D S f 0 <;> simp [h]

theorem portSign_flip (S : OriginStar D) (p : Port D S) : portSign D S (mate D S p) = -portSign D S p := by
  simp only [portSign,mate_forward]
  by_cases h : forward D S p.1 p.2 <;> simp [h]

theorem portSign_ne (S : OriginStar D) (p : Port D S) : portSign D S p ≠ 0 := by
  unfold portSign
  split_ifs <;> norm_num

theorem mixed_nonempty (S : OriginStar D) (hn : Nonempty (NormalFace D S)) (hp : Nonempty (PatchFace D S)) :
    (DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D S) (normal D S)).Nonempty := by
  obtain ⟨f⟩ := hn
  obtain ⟨g⟩ := hp
  by_contra hempty
  have he : DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D S) (normal D S) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hempty
  have closed {a b : Face D S} (hab : (spokeSystem D S).graph.Adj a b)
      (ha : normal D S a) : normal D S b := by
    obtain ⟨j,hj⟩ := (spokeSystem_adj D S a b).mp hab
    by_contra hb
    have hmem : (a,j) ∈ DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D S) (normal D S) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,ha,by simpa only [hj] using hb⟩
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem
  have walk_closed : ∀ {a b : Face D S}, (spokeSystem D S).graph.Walk a b →
      normal D S a → normal D S b := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a b c hab w ih => exact fun ha => ih (closed hab ha)
  obtain ⟨w⟩ := (spokeSystem_connected D S).preconnected f.val g.val
  exact g.property (walk_closed w f.property)

theorem mixed_count_two (S : OriginStar D) (hn : Nonempty (NormalFace D S)) (hp : Nonempty (PatchFace D S)) :
    2 ≤ (DiskCovering.N23.Lower.Geometry.EarPortPrice.mixed (mate D S) (normal D S)).card :=
  DiskCovering.N23.Lower.Geometry.EarPortPrice.two_le_mixed (mate D S) (mate_involutive D S) (normal D S)
    (portSign D S) (portSign_face D S) (portSign_flip D S) (portSign_ne D S) (mixed_nonempty D S hn hp)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
