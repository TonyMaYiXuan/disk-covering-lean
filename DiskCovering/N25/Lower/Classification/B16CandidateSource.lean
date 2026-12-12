module

public import DiskCovering.N25.Lower.Geometry.RadialLensGeometry
public import DiskCovering.N25.Lower.Geometry.BoundaryNeighborTurn
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
public import DiskCovering.Geometry.Rod.OwnerFaceRod
public import DiskCovering.Geometry.Basic.OrderedBoundaryAnchors
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
public import DiskCovering.N25.Lower.B16.SupportEnvelope
public import DiskCovering.N25.Lower.Residual.CentralSevenCapacity
public import DiskCovering.N25.Lower.Classification.EightHubSource
public import DiskCovering.N25.Lower.Classification.BoundarySupport
public import DiskCovering.N25.Lower.Classification.CapacityGeometry
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.N25.Lower.Classification.CentralBoundary
public import DiskCovering.N25.Lower.Classification.CentralWinding
public import DiskCovering.N25.Lower.Classification.Preparation
public import DiskCovering.N25.Lower.Candidate.Input

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.B16CandidateSource
open DiskCovering.Geometry.Basic (PreparedRadialCover dot length length_nonneg)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

abbrev Vertex (anchors sites faces : Nat) :=
  DiskCovering.Geometry.Rod.OwnerFaceRod.Vertex (Fin anchors) (Fin sites) (Fin faces)

/-- The original labels refer to one prepared cover. Both rods at a switch
use its actual cycle, and all rods of a face use that face's one witness.
The numbering can be chosen by the case's classification. -/
structure Labeling {ρ : ℝ} (C : PreparedRadialCover 25 ρ) (anchors sites faces : Nat) where
  cycle : DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle C.center
  anchorIndex : Fin anchors ↪ Fin cycle.count
  siteIndex : Fin sites ↪ Fin C.m
  face : Fin faces → VoronoiFace C.center

namespace Labeling

variable {ρ : ℝ} {C : PreparedRadialCover 25 ρ} {anchors sites faces : Nat}
  (L : Labeling C anchors sites faces)

noncomputable def point : Vertex anchors sites faces → Point
  | .anchor anchor => L.cycle.switch (L.anchorIndex anchor)
  | .center site => C.center (L.siteIndex site)
  | .face face => (L.face face).witness

abbrev Edge (anchors sites faces : Nat) := Vertex anchors sites faces × Vertex anchors sites faces

/-- Prove this disjunction on each original rod row. If the row orders its
endpoints, use the corresponding orientation in the original lookup. -/
def owns (anchor : Fin anchors) (site : Fin sites) : Prop :=
  L.siteIndex site = L.cycle.owner (L.anchorIndex anchor) ∨
  L.siteIndex site = L.cycle.owner (L.cycle.next (L.anchorIndex anchor))

def Incidence (edge : Edge anchors sites faces) : Prop :=
  DiskCovering.Geometry.Rod.OwnerFaceRod.Incidence L.owns
    (fun face site => L.siteIndex site ∈ (L.face face).val) edge.1 edge.2

theorem rod_sq_le {e : Edge anchors sites faces} (h : L.Incidence e) :
    sqDist (L.point e.1) (L.point e.2) ≤ ρ ^ 2 := by
  apply DiskCovering.Geometry.Rod.OwnerFaceRod.bound L.point sqDist sqDist_swap (r := ρ ^ 2) ?_ ?_ h
  · intro anchor site owner
    rcases owner with binding | binding
    · simpa only [point, binding] using ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods L.cycle) C.cover (L.anchorIndex anchor)).1
    · simpa only [point, binding] using ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods L.cycle) C.cover (L.anchorIndex anchor)).2
  · intro face site member
    exact (DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (L.face face)) C.cover C.general_position.no_three member

theorem rows_sq_le {rows : Nat} (rodAt : Fin rows → Edge anchors sites faces)
    (incidence : ∀ i, L.Incidence (rodAt i)) (i : Fin rows) :
    sqDist (L.point (rodAt i).1) (L.point (rodAt i).2) ≤ ρ ^ 2 :=
  L.rod_sq_le (incidence i)

end Labeling

abbrev Node := Vertex 16 25 32

def decode (v : DiskCovering.N25.Lower.Candidate.Vertex) : Node :=
  if ha : v.val < 16 then .anchor ⟨v.val, ha⟩
  else if hs : v.val < 41 then .center ⟨v.val - 16, by omega⟩
  else .face ⟨v.val - 41, by have := v.isLt; omega⟩

def faceRow (j : Fin 32) := DiskCovering.N25.Lower.Candidate.rawFaces[j.val]?.getD (25, 25, 25)

def RawIncidence : Node → Node → Prop
  | .anchor i, .center s => s.val = i.val ∨ s.val = (i.val+1)%16
  | .face j, .center s =>
    s.val = (faceRow j).1 ∨ s.val = (faceRow j).2.1 ∨ s.val = (faceRow j).2.2
  | _, _ => False

instance (u v : Node) : Decidable (RawIncidence u v) := by
  cases u <;> cases v <;> dsimp [RawIncidence] <;> infer_instance

theorem edge_incidence : ∀ e : DiskCovering.N25.Lower.Candidate.Edge,
    RawIncidence (decode (DiskCovering.N25.Lower.Candidate.edges e).1) (decode (DiskCovering.N25.Lower.Candidate.edges e).2) := by
  decide +kernel

def index16 {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16) :
    Fin 16 ↪ Fin C.boundary.count where
  toFun := Fin.cast hB.symm
  inj' := by intro i j h; exact Fin.ext (congrArg (fun k : Fin C.boundary.count => k.val) h)

def reindex (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) : Node → Node
  | .anchor i => .anchor ⟨m.index i.val, m.index_lt i.val⟩
  | .center s => .center s
  | .face j => .face j

def original {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16)
    (site : Fin 25 ↪ Fin C.m) (face : Fin 32 → VoronoiFace C.center) :
    Labeling C.toPreparedRadialCover 16 25 32 :=
  ⟨C.boundary, index16 C hB, site, face⟩

/-- Combinatorial input on one actual diagram, stable under a cyclic shift or reversal.
Only two site equalities at each switch and three memberships per face are needed. -/
structure Diagram {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16) where
  phase : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16
  site : Fin 25 ↪ Fin C.m
  face : Fin 32 → VoronoiFace C.center
  switch_sites : ∀ (i : Fin 16) (s : Fin 25), RawIncidence (.anchor i) (.center s) →
    (original C hB site face).owns ⟨phase.index i.val, phase.index_lt i.val⟩ s
  face_sites : ∀ (j : Fin 32) (s : Fin 25), RawIncidence (.face j) (.center s) →
    site s ∈ (face j).val

/-- A canonical outer site indexes the successor owner when the switch order
is reversed. The same cyclic phase is used for all sixteen switches. -/
def ownerCode (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (s : Fin 16) : Fin 16 :=
  ⟨(m.index s.val + (if m.reversed then 1 else 0)) % 16, by omega⟩

private theorem ownerCode_injective (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) :
    Function.Injective (ownerCode m) := by
  intro i j he
  have hv := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  have hm := m.shift.isLt
  apply Fin.ext
  cases hr : m.reversed <;> simp [ownerCode, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr] at hv <;> omega

private theorem ownerCode_incidence (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (i j : Fin 16)
    (h : j.val = i.val ∨ j.val = (i.val+1)%16) :
    (ownerCode m j).val = m.index i.val ∨
      (ownerCode m j).val = (m.index i.val+1)%16 := by
  have hi := i.isLt
  have hj := j.isLt
  have hm := m.shift.isLt
  rcases h with h | h <;>
    cases hr : m.reversed <;>
    simp only [ownerCode, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr, Bool.false_eq_true,
      ite_false, ite_true, Fin.val_mk] <;> omega

noncomputable def actualSiteRaw {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16)
    (coreOrder : Fin 9 ≃ Fin 9) (s : Fin 25) : Fin C.m :=
  if hs : s.val<16 then C.boundary.owner (index16 C hB (ownerCode m ⟨s.val,hs⟩))
  else DiskCovering.N25.Lower.Classification.B16CoreActual.label C C.centralBoundary hB (coreOrder ⟨s.val-16,by have := s.isLt; omega⟩)

private theorem outer_ne_core {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16)
    (i : Fin C.boundary.count) (j : Fin 9) :
    C.boundary.owner i ≠ DiskCovering.N25.Lower.Classification.B16CoreActual.label C C.centralBoundary hB j := by
  have hm := DiskCovering.N25.Lower.Classification.B16CoreActual.label_mem C C.centralBoundary hB j
  rw [DiskCovering.N25.Lower.Classification.B16CoreActual.central_eq_interior C hB] at hm
  have houter := (C.boundary.owner_range (C.boundary.owner i)).2 ⟨i,rfl⟩
  intro he
  exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hm) (he ▸ houter)

/-- The sixteen original outer sites and nine original central sites form
an injective labeling even when the two cycles have independent starting points. -/
noncomputable def actualSites {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (coreOrder : Fin 9 ≃ Fin 9) : Fin 25 ↪ Fin C.m where
  toFun := actualSiteRaw C hB m coreOrder
  inj' := by
    intro i j he
    by_cases hi : i.val<16
    · by_cases hj : j.val<16
      · simp only [actualSiteRaw, dite_eq_left hi, dite_eq_left hj] at he
        have ha := (ownerCode_injective m) ((index16 C hB).injective (C.boundary.owner_injective he))
        exact Fin.ext (congrArg (fun k : Fin 16 => k.val) ha)
      · simp only [actualSiteRaw, dite_eq_left hi, dite_eq_right hj] at he
        exact False.elim (outer_ne_core C hB _ _ he)
    · by_cases hj : j.val<16
      · simp only [actualSiteRaw, dite_eq_right hi, dite_eq_left hj] at he
        exact False.elim (outer_ne_core C hB _ _ he.symm)
      · simp only [actualSiteRaw, dite_eq_right hi, dite_eq_right hj] at he
        have ha := coreOrder.injective ((DiskCovering.N25.Lower.Classification.B16CoreActual.label C C.centralBoundary hB).injective he)
        have hv := congrArg Fin.val ha
        apply Fin.ext
        change i.val-16=j.val-16 at hv
        omega

theorem actualSwitchOwner {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (coreOrder : Fin 9 ≃ Fin 9)
    (i : Fin 16) (s : Fin 25) (h : RawIncidence (.anchor i) (.center s)) :
    actualSites C hB m coreOrder s =
      C.boundary.owner (index16 C hB ⟨m.index i.val,m.index_lt i.val⟩) ∨
    actualSites C hB m coreOrder s =
      C.boundary.owner (C.boundary.next (index16 C hB ⟨m.index i.val,m.index_lt i.val⟩)) := by
  change s.val = i.val ∨ s.val = (i.val+1)%16 at h
  have hs : s.val<16 := by have := i.isLt; omega
  let k : Fin 16 := ⟨s.val,hs⟩
  have hk : k.val=i.val ∨ k.val=(i.val+1)%16 := h
  change actualSiteRaw C hB m coreOrder s = C.boundary.owner _ ∨
    actualSiteRaw C hB m coreOrder s = C.boundary.owner (C.boundary.next _)
  rw [actualSiteRaw, dite_eq_left hs]
  rcases ownerCode_incidence m i k hk with hfirst | hsecond
  · left
    apply congrArg C.boundary.owner
    exact Fin.ext hfirst
  · right
    apply congrArg C.boundary.owner
    apply Fin.ext
    change (ownerCode m k).val=(m.index i.val+1)%C.boundary.count
    rw [hB]
    exact hsecond

/-- The remaining combinatorial input is the actual three-site membership
at the thirty-two original faces. The site embedding and both switch rods
are obtained from the two original cycles. -/
noncomputable def ofFaceRows {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (coreOrder : Fin 9 ≃ Fin 9)
    (rows : ∀ j : Fin 32, ∃ f : VoronoiFace C.center, ∀ s : Fin 25,
      RawIncidence (.face j) (.center s) → actualSites C hB m coreOrder s ∈ f.val) :
    Diagram C hB where
  phase := m
  site := actualSites C hB m coreOrder
  face j := Classical.choose (rows j)
  face_sites j := Classical.choose_spec (rows j)
  switch_sites i s h := actualSwitchOwner C hB m coreOrder i s h

def UniformFaceRows {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16) : Prop :=
  ∃ (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (coreOrder : Fin 9 ≃ Fin 9),
    ∀ j : Fin 32, ∃ f : VoronoiFace C.center, ∀ s : Fin 25,
      RawIncidence (.face j) (.center s) → actualSites C hB m coreOrder s ∈ f.val

def innerCode (j : Fin 32) : Finset Nat :=
  {(faceRow j).1-16, (faceRow j).2.1-16, (faceRow j).2.2-16}

private theorem innerRowsChecked : ∀ j : Fin 32, j.val%4=3 →
    innerCode j ∈ DiskCovering.N25.Lower.Classification.B16CoreModel.cliqueFaces ∅ (Finset.range 8) ∧
    ∀ s : Fin 25, RawIncidence (.face j) (.center s) → 16≤s.val ∧ s.val-16∈innerCode j := by
  decide +kernel

/-- Each of the eight hub faces in the frozen candidate is an original face
as soon as the actual central hub has all eight neighbors. -/
theorem originalInnerRow {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (hK : (DiskCovering.N25.Lower.Classification.B16CoreActual.neighbors C C.centralBoundary hB).card=8)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (j : Fin 32) (hj : j.val%4=3) :
    ∃ f : VoronoiFace C.center, ∀ s : Fin 25, RawIncidence (.face j) (.center s) →
      actualSites C hB m (Equiv.refl _) s ∈ f.val := by
  classical
  have hw := DiskCovering.N25.Lower.Classification.B16CoreActual.actual_wheel C C.centralBoundary hB hK
  have hcode := innerRowsChecked j hj
  have hreal : innerCode j ∈ DiskCovering.N25.Lower.Classification.B16CoreActual.actualFaces C C.centralBoundary hB := by
    rw [DiskCovering.N25.Lower.Classification.B16CoreActual.actualFaces_eq_cliques,hw.1,hw.2]
    exact hcode.1
  have hF := DiskCovering.N25.Lower.Classification.B16CoreActual.actual_face_transport C C.centralBoundary hB hreal
  refine ⟨⟨_,(Finset.mem_filter.mp hF).1⟩,?_⟩
  intro s hs
  have hk := hcode.2 s hs
  let v : Fin 9 := ⟨s.val-16,by have := s.isLt; omega⟩
  change actualSiteRaw C hB m (Equiv.refl _) s ∈
    DiskCovering.N25.Lower.Classification.B16CoreActual.transport C C.centralBoundary hB (innerCode j)
  rw [actualSiteRaw, dite_eq_right (Nat.not_lt.mpr hk.1)]
  exact (DiskCovering.N25.Lower.Classification.B16CoreActual.mem_transport C C.centralBoundary hB v (innerCode j)).mpr hk.2

/-- A canonical uniform annulus need only supply its twenty-four exterior
face incidences. Its eight central face witnesses come from the actual core. -/
def UniformOuterRows {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16) : Prop :=
  (DiskCovering.N25.Lower.Classification.B16CoreActual.neighbors C C.centralBoundary hB).card=8 ∧
    ∃ m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16, ∀ j : Fin 32, j.val%4≠3 →
      ∃ f : VoronoiFace C.center, ∀ s : Fin 25, RawIncidence (.face j) (.center s) →
        actualSites C hB m (Equiv.refl _) s ∈ f.val

theorem uniformFaces_of_outer {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (h : UniformOuterRows C hB) : UniformFaceRows C hB := by
  obtain ⟨hK,m,outer⟩ := h
  refine ⟨m,Equiv.refl _,?_⟩
  intro j
  by_cases hj : j.val%4=3
  · exact originalInnerRow C hB hK m j hj
  · exact outer j hj

def shellSite (i : Fin 8) : Fin 25 := ⟨16+i.val,by have := i.isLt; omega⟩

def nextShell (i : Fin 8) : Fin 8 := ⟨(i.val+1)%8,by omega⟩

def supportSite (i : Fin 8) : Fin 25 := ⟨(2*(i.val+1))%16,by omega⟩

def supportEdge (j : Fin 32) : Fin 8 := ⟨(j.val/4+7)%8,by omega⟩

noncomputable def sourceIndex {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (i : Fin 8) : Fin C.centralBoundary.size :=
  Fin.cast (DiskCovering.N25.Lower.Classification.B16CoreActual.boundary_size C C.centralBoundary hB).symm i

private theorem sourceIndex_next {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (i : Fin 8) : sourceIndex C hB (nextShell i) =
      finRotate C.centralBoundary.size (sourceIndex C hB i) := by
  apply Fin.ext
  simp only [sourceIndex, nextShell, Fin.val_cast,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, DiskCovering.N25.Lower.Classification.B16CoreActual.boundary_size C C.centralBoundary hB]

private theorem actualShell {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (i : Fin 8) :
    actualSites C hB m (Equiv.refl _) (shellSite i) =
      C.centralBoundary.vertex (sourceIndex C hB i) := by
  have hn : ¬(shellSite i).val<16 := by change ¬16+i.val<16; omega
  change actualSiteRaw C hB m (Equiv.refl _) (shellSite i) = _
  rw [actualSiteRaw, dite_eq_right hn]
  have he : (⟨(shellSite i).val-16,by have := i.isLt; change 16+i.val-16<9; omega⟩ :
      Fin 9) = DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex i := by
    apply Fin.ext
    change 16+i.val-16=i.val
    omega
  change DiskCovering.N25.Lower.Classification.B16CoreActual.label C C.centralBoundary hB ⟨(shellSite i).val-16,_⟩ = _
  rw [he,DiskCovering.N25.Lower.Classification.B16CoreActual.label_shell]; rfl

private theorem supportRowsChecked : ∀ j : Fin 32, j.val%4=2 →
    ∀ s : Fin 25, RawIncidence (.face j) (.center s) →
      s=shellSite (supportEdge j) ∨ s=shellSite (nextShell (supportEdge j)) ∨
        s=supportSite (supportEdge j) := by
  decide +kernel

/-- The exterior face of each original shell edge is already specified by
the central boundary data. Only its supporter has to match the fan indexing. -/
theorem originalSupportRow {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16)
    (support : ∀ i, actualSites C hB m (Equiv.refl _) (supportSite i) =
      C.centralBoundary.support (sourceIndex C hB i)) (j : Fin 32) (hj : j.val%4=2) :
    ∃ f : VoronoiFace C.center, ∀ s : Fin 25, RawIncidence (.face j) (.center s) →
      actualSites C hB m (Equiv.refl _) s ∈ f.val := by
  classical
  refine ⟨C.centralBoundary.outsideFace (sourceIndex C hB (supportEdge j)),?_⟩
  intro s hs
  rw [C.centralBoundary.outside_vertices]
  rcases supportRowsChecked j hj s hs with h | h | h
  · rw [h,actualShell]
    simp
  · rw [h,actualShell,sourceIndex_next]
    simp
  · rw [h,support]
    simp

def UniformFanRows {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) : Prop :=
  (DiskCovering.N25.Lower.Classification.B16CoreActual.neighbors C C.centralBoundary hB).card=8 ∧
    ∃ m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16, (∀ i,
      actualSites C hB m (Equiv.refl _) (supportSite i) =
        C.centralBoundary.support (sourceIndex C hB i)) ∧
      ∀ j : Fin 32, j.val%4<2 → ∃ f : VoronoiFace C.center, ∀ s : Fin 25,
        RawIncidence (.face j) (.center s) → actualSites C hB m (Equiv.refl _) s ∈ f.val

theorem uniformOuter_of_fans {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (h : UniformFanRows C hB) : UniformOuterRows C hB := by
  obtain ⟨hK,m,support,fan⟩ := h
  refine ⟨hK,m,?_⟩
  intro j hj
  by_cases hs : j.val%4=2
  · exact originalSupportRow C hB m support j hs
  · exact fan j (by omega)

def previousShell (i : Fin 8) : Fin 8 := ⟨(i.val+7)%8,by omega⟩

private theorem next_previous (i : Fin 8) : nextShell (previousShell i)=i := by
  apply Fin.ext
  change ((i.val+7)%8+1)%8=i.val
  have := i.isLt
  omega

def middleSite (i : Fin 8) : Fin 25 := ⟨2*i.val+1,by have := i.isLt; omega⟩

def fanShell (j : Fin 32) : Fin 8 := ⟨j.val/4,by have := j.isLt; omega⟩

def fanPair (j : Fin 32) : Fin 25 × Fin 25 :=
  if j.val%4=0 then (supportSite (previousShell (fanShell j)),middleSite (fanShell j))
  else (middleSite (fanShell j),supportSite (fanShell j))

private theorem fanRowsChecked : ∀ j : Fin 32, j.val%4<2 →
    (fanPair j).1.val<16 ∧ (fanPair j).2.val=((fanPair j).1.val+1)%16 ∧
    (fanPair j).1≠(fanPair j).2 ∧
    ∀ s : Fin 25, RawIncidence (.face j) (.center s) →
      s=(fanPair j).1 ∨ s=(fanPair j).2 ∨ s=shellSite (fanShell j) := by
  decide +kernel

/-- In the uniform annulus, one middle-owner spoke at each shell vertex
forces both adjacent OOS faces by the original no-separating-triangle theorem. -/
def UniformAdjacency {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) : Prop :=
  (DiskCovering.N25.Lower.Classification.B16CoreActual.neighbors C C.centralBoundary hB).card=8 ∧
    ∃ m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16, (∀ i,
      actualSites C hB m (Equiv.refl _) (supportSite i) =
        C.centralBoundary.support (sourceIndex C hB i)) ∧
      ∀ i, VoronoiAdjacent C.center (actualSites C hB m (Equiv.refl _) (middleSite i))
        (actualSites C hB m (Equiv.refl _) (shellSite i))

/-- Advance in the actual outer cycle in the chosen orientation. The
backward formula is used on distances at most sixteen. -/
def moveOwner (reversed : Bool) (o : Fin 16) (step : Nat) : Fin 16 :=
  ⟨if reversed then (o.val+32-step)%16 else (o.val+step)%16, by split <;> omega⟩

def phaseAt (o : Fin 16) (reversed : Bool) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16 :=
  ⟨if reversed then ⟨(o.val+15)%16,by omega⟩ else o,reversed⟩

private theorem phase_ownerCode (o j : Fin 16) (reversed : Bool) :
    ownerCode (phaseAt o reversed) j=moveOwner reversed o j.val := by
  apply Fin.ext
  have ho := o.isLt
  have hj := j.isLt
  cases reversed <;> simp only [phaseAt,ownerCode,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,
    moveOwner,Bool.false_eq_true,ite_false,ite_true,Fin.val_mk] <;> omega

private theorem actualOuterPhase {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (o : Fin 16) (reversed : Bool) (s : Fin 25) (hs : s.val<16) :
    actualSites C hB (phaseAt o reversed) (Equiv.refl _) s =
      C.boundary.owner (index16 C hB (moveOwner reversed o s.val)) := by
  change actualSiteRaw C hB (phaseAt o reversed) (Equiv.refl _) s = _
  rw [actualSiteRaw,dite_eq_left hs,phase_ownerCode]

/-- The left end of sector i is the original owner of the preceding OSS face. -/
noncomputable def previousSupport {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=16) (i : Fin 8) : Fin 16 :=
  Fin.cast hB (C.centralSupporter C.centralBoundary (sourceIndex C hB (previousShell i)))

private theorem previous_next (i : Fin 8) : previousShell (nextShell i)=i := by
  apply Fin.ext
  change ((i.val+1)%8+7)%8=i.val
  have := i.isLt
  omega

private theorem owner_previousSupport_next {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=16) (i : Fin 8) :
    C.boundary.owner (index16 C hB (previousSupport C hB (nextShell i))) =
      C.centralBoundary.support (sourceIndex C hB i) := by
  rw [previousSupport,previous_next]
  exact C.centralSupporter_owner C.centralBoundary (sourceIndex C hB i)

/-- A ring in which each actual sector consumes two boundary steps, and the
intervening owner is joined to the actual shell site. This uses original owner
indices and the original shell boundary. It supplies no candidate phase. -/
def UniformTwoSteps {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) : Prop :=
  (DiskCovering.N25.Lower.Classification.B16CoreActual.neighbors C C.centralBoundary hB).card=8 ∧
    ∃ reversed : Bool, (∀ i : Fin 8, previousSupport C hB (nextShell i) =
      moveOwner reversed (previousSupport C hB i) 2) ∧
      ∀ i : Fin 8, VoronoiAdjacent C.center
        (C.boundary.owner (index16 C hB (moveOwner reversed (previousSupport C hB i) 1)))
        (C.centralBoundary.vertex (sourceIndex C hB i))

private theorem two_step_lift (q : Fin 8 → Fin 16) (rev : Bool)
    (step : ∀ i, q (nextShell i)=moveOwner rev (q i) 2) (i : Fin 8) :
    q i=moveOwner rev (q 0) (2*i.val) := by
  refine Fin.induction ?_ ?_ i
  · apply Fin.ext
    have hb := (q 0).isLt
    cases rev <;> simp only [moveOwner,Fin.val_zero,Fin.val_mk,Bool.false_eq_true,
      ite_true,ite_false] <;> omega
  · intro j ih
    have hj := j.isLt
    have hen : nextShell j.castSucc=j.succ := by
      apply Fin.ext
      change (j.val+1)%8=j.val+1
      exact Nat.mod_eq_of_lt (by omega)
    rw [←hen,step,ih]
    apply Fin.ext
    have hb := (q 0).isLt
    cases rev <;>
      simp only [moveOwner,nextShell,Fin.val_mk,Fin.val_castSucc,ite_true,ite_false,
        Bool.false_eq_true] <;> omega

theorem uniformAdjacency_of_twoSteps {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=16) (h : UniformTwoSteps C hB) : UniformAdjacency C hB := by
  obtain ⟨hK,rev,step,mid⟩ := h
  let q := previousSupport C hB
  have walk (i : Fin 8) : q i=moveOwner rev (q 0) (2*i.val) :=
    two_step_lift q rev step i
  refine ⟨hK,phaseAt (q 0) rev,?_,?_⟩
  · intro i
    rw [actualOuterPhase C hB (q 0) rev (supportSite i) (by change (2*(i.val+1))%16<16; omega)]
    have hh : moveOwner rev (q 0) (supportSite i).val=q (nextShell i) := by
      rw [walk (nextShell i)]
      apply Fin.ext
      have hi := i.isLt
      have hb := (q 0).isLt
      cases rev <;> simp only [moveOwner,nextShell,supportSite,ite_true,ite_false,
        Bool.false_eq_true,Fin.val_mk] <;> omega
    rw [hh]
    exact owner_previousSupport_next C hB i
  · intro i
    have hi := i.isLt
    rw [actualOuterPhase C hB (q 0) rev (middleSite i) (by change 2*i.val+1<16; omega),
      actualShell]
    have hh : moveOwner rev (q 0) (middleSite i).val=moveOwner rev (q i) 1 := by
      rw [walk i]
      apply Fin.ext
      have hb := (q 0).isLt
      cases rev <;> simp only [moveOwner,middleSite,ite_true,ite_false,
        Bool.false_eq_true,Fin.val_mk] <;> omega
    rw [hh]
    exact mid i

theorem uniformFans_of_adjacency {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)
    (h : UniformAdjacency C hB) : UniformFanRows C hB := by
  classical
  obtain ⟨hK,m,support,middle⟩ := h
  refine ⟨hK,m,support,?_⟩
  let S := actualSites C hB m (Equiv.refl (Fin 9))
  have hleft (i : Fin 8) : VoronoiAdjacent C.center (S (supportSite i)) (S (shellSite i)) := by
    change VoronoiAdjacent C.center (actualSites _ _ _ _ _) (actualSites _ _ _ _ _)
    rw [support,actualShell]
    exact C.central_support_left_adj C.centralBoundary (sourceIndex C hB i)
  have hright (i : Fin 8) : VoronoiAdjacent C.center (S (supportSite i))
      (S (shellSite (nextShell i))) := by
    change VoronoiAdjacent C.center (actualSites _ _ _ _ _) (actualSites _ _ _ _ _)
    rw [support,actualShell,sourceIndex_next]
    exact C.central_support_right_adj C.centralBoundary (sourceIndex C hB i)
  intro j hj
  let i := fanShell j
  let a := (fanPair j).1
  let b := (fanPair j).2
  obtain ⟨ha,hb,hab,hrow⟩ := fanRowsChecked j hj
  let k : Fin 16 := ⟨a.val,ha⟩
  let idx := index16 C hB (⟨m.index k.val,m.index_lt k.val⟩ : Fin 16)
  have cell (s : Fin 25) (h : s.val=k.val ∨ s.val=(k.val+1)%16) :
      VoronoiCell C.center (S s) (C.boundary.switch idx) := by
    rcases actualSwitchOwner C hB m (Equiv.refl _) k s h with he | he
    · change VoronoiCell C.center (actualSites _ _ _ _ _) _
      rw [he]
      exact (C.boundary.switch_cells idx).1
    · change VoronoiCell C.center (actualSites _ _ _ _ _) _
      rw [he]
      exact (C.boundary.switch_cells idx).2
  have hOO : VoronoiAdjacent C.center (S a) (S b) :=
    ⟨fun he => hab (S.injective he), C.boundary.switch idx,
      cell a (Or.inl rfl), cell b (Or.inr hb)⟩
  have hside : VoronoiAdjacent C.center (S a) (S (shellSite i)) ∧
      VoronoiAdjacent C.center (S b) (S (shellSite i)) := by
    by_cases hj0 : j.val%4=0
    · have hp := hright (previousShell i)
      rw [next_previous] at hp
      simpa only [a,b,fanPair,hj0,ite_eq_left, i] using And.intro hp (middle i)
    · simpa only [a,b,fanPair,ite_eq_right hj0,i] using And.intro (middle i) (hleft i)
  have realFace := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    C.normalizedCover C.private_points hOO hside.2 hside.1.symm
  refine ⟨⟨{S a,S b,S (shellSite i)},realFace⟩,?_⟩
  intro s hs
  change S s∈({S a,S b,S (shellSite i)} : Finset (Fin C.m))
  rcases hrow s hs with ha' | hb' | hi'
  · rw [ha']
    exact Finset.mem_insert_self _ _
  · rw [hb']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rw [hi']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- One dihedral frame transports the entire frozen core catalogue row to
the actual central faces. Its reversal also transports the outside edge. -/
structure CatalogPlacement {ρ : ℝ} (C : Prepared25 ρ) {count : Nat}
    (hB : C.boundary.count=count) (frame : DiskCovering.N25.Lower.Classification.EightHub.Source C count := by exact .sixteen hB) where
  row : Fin DiskCovering.N25.Lower.Classification.B16CoreData.actual.size
  shift : Fin 8
  reversed : Bool
  binding : (DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual row).image
    (fun f => f.image (DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex shift.val reversed)) =
      frame.faces

theorem catalogPlacement_of_source {ρ : ℝ} (C : Prepared25 ρ) {n : Nat}
    (hB : C.boundary.count=n) (source : DiskCovering.N25.Lower.Classification.EightHub.Source C n) :
    Nonempty (CatalogPlacement C hB source) := by
  obtain ⟨row,shift,hs,rev,_,h⟩ := source.catalog
  exact ⟨⟨row,⟨shift,Finset.mem_range.mp hs⟩,rev,h⟩⟩

theorem catalogPlacement_nonempty {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=16) : Nonempty (CatalogPlacement C hB) :=
  catalogPlacement_of_source C hB (.sixteen hB)

namespace CatalogPlacement

open scoped BigOperators

variable {ρ : ℝ} {C : Prepared25 ρ} {count : Nat} {hB : C.boundary.count=count}
  {frame : DiskCovering.N25.Lower.Classification.EightHub.Source C count} (P : CatalogPlacement C hB frame)

private theorem index_next {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {frame : DiskCovering.N25.Lower.Classification.EightHub.Source C n}
    (i : Fin 8) : frame.index (nextShell i)=finRotate C.centralBoundary.size (frame.index i) := by
  apply Fin.ext
  simp only [EightHub.Source.index,nextShell,Fin.val_cast,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,frame.size]

def imageVertex (i : Fin 9) : Fin 9 :=
  ⟨DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex P.shift.val P.reversed i.val,by
    have hi := i.isLt
    by_cases h : i.val<8
    · cases hr : P.reversed <;> simp [DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,h] <;> omega
    · simpa only [DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,ite_eq_right h] using hi⟩

def shellIndex (i : Fin 8) : Fin 8 :=
  ⟨DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex P.shift.val P.reversed i.val,by
    cases hr : P.reversed <;> simp [DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,i.isLt] <;> omega⟩

private theorem shellIndex_val (i : Fin 8) :
    (P.shellIndex i).val =
      if P.reversed then (P.shift.val+8-i.val)%8 else (P.shift.val+i.val)%8 := by
  change DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex _ _ _ = _
  rw [DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,ite_eq_left i.isLt]

def edgeStart (i : Fin 8) : Fin 8 :=
  if P.reversed then P.shellIndex (nextShell i) else P.shellIndex i

private theorem reverse_next (hr : P.reversed=true) (i : Fin 8) :
    nextShell (P.shellIndex (nextShell i))=P.shellIndex i := by
  apply Fin.ext
  have hs := P.shift.isLt
  have hi := i.isLt
  change ((P.shellIndex (nextShell i)).val+1)%8 = (P.shellIndex i).val
  rw [P.shellIndex_val,P.shellIndex_val]
  simp only [hr,ite_true,nextShell,Fin.val_mk]
  omega

private theorem forward_next (hr : P.reversed=false) (i : Fin 8) :
    nextShell (P.shellIndex i)=P.shellIndex (nextShell i) := by
  apply Fin.ext
  have hs := P.shift.isLt
  have hi := i.isLt
  change ((P.shellIndex i).val+1)%8 = (P.shellIndex (nextShell i)).val
  rw [P.shellIndex_val,P.shellIndex_val]
  simp only [hr,Bool.false_eq_true,ite_false,nextShell,Fin.val_mk]
  omega

noncomputable def site (i : Fin 9) : Fin C.m :=
  frame.label (P.imageVertex i)

noncomputable def shell (i : Fin 8) : Fin C.m :=
  C.centralBoundary.vertex (frame.index (P.shellIndex i))

theorem site_shell (i : Fin 8) : P.site (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex i)=P.shell i := by
  change frame.label
    (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (P.shellIndex i))=_
  exact frame.label_shell _

/-- All three physical labels in one catalogue row share this very original face. -/
theorem originalFace (f : Finset Nat) (hf : f∈DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row) :
    ∃ F : VoronoiFace C.center, F.val⊆C.centralBlock ∧ ∀ v : Fin 9, v.val∈f → P.site v∈F.val := by
  classical
  let t := DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex P.shift.val P.reversed
  have hreal : f.image t ∈ frame.faces := by
    rw [←P.binding]
    exact Finset.mem_image.mpr ⟨f,hf,rfl⟩
  obtain ⟨F,hF,members⟩ := frame.original hreal
  refine ⟨F,hF,?_⟩
  intro v hv
  apply members (P.imageVertex v)
  exact Finset.mem_image.mpr ⟨v.val,hv,rfl⟩

noncomputable def ownerIndex (i : Fin 8) : Fin C.boundary.count :=
  C.centralSupporter C.centralBoundary (frame.index (P.edgeStart i))

noncomputable def outside (i : Fin 8) : VoronoiFace C.center :=
  C.centralBoundary.outsideFace (frame.index (P.edgeStart i))

/-- This is the mask of the original supporters in the very same dihedral
frame. Equal adjacent owners correspond to one shared responsibility arc. -/
noncomputable def repeats : Finset (Fin 8) :=
  Finset.univ.filter (fun i => P.ownerIndex (previousShell i)=P.ownerIndex i)

theorem mem_repeats (i : Fin 8) :
    i∈P.repeats ↔ C.boundary.owner (P.ownerIndex (previousShell i)) =
      C.boundary.owner (P.ownerIndex i) := by
  simp only [repeats,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨congrArg C.boundary.owner,fun h => C.boundary.owner_injective h⟩

theorem outside_vertices (i : Fin 8) :
    (P.outside i).val =
      {P.shell i,P.shell (nextShell i),C.boundary.owner (P.ownerIndex i)} := by
  rw [outside,C.centralBoundary.outside_vertices,ownerIndex,C.centralSupporter_owner]
  rw [←index_next (frame:=frame)]
  cases hr : P.reversed with
  | false =>
    simp only [edgeStart,hr,Bool.false_eq_true,ite_false,P.forward_next hr,shell]
  | true =>
    simp only [edgeStart,hr,ite_true,P.reverse_next hr,shell]
    exact Finset.insert_comm _ _ _

theorem originalRods (i : Fin 8) :
    sqDist (P.outside i).witness (C.center (P.shell i)) ≤ ρ^2 ∧
    sqDist (P.outside i).witness (C.center (P.shell (nextShell i))) ≤ ρ^2 ∧
    sqDist (P.outside i).witness (C.center (C.boundary.owner (P.ownerIndex i))) ≤ ρ^2 := by
  have rod (v : Fin C.m) (hv : v∈(P.outside i).val) :=
    (DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) C.cover C.general_position.no_three hv
  exact ⟨rod _ (by rw [P.outside_vertices]; simp),
    rod _ (by rw [P.outside_vertices]; simp),rod _ (by rw [P.outside_vertices]; simp)⟩

/-- Both signed halfsteps are evaluated at the same OSS witness, including
when the chosen catalogue frame reverses the actual shell order. -/
theorem halfsteps_eq (i : Fin 8) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (P.outside i).witness +
      DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell (nextShell i))) =
        DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))) := by
  exact DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_turn_add C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.ownerIndex i) (P.outside i)
    (by rw [P.outside_vertices]; simp) _ _
    (by rw [P.outside_vertices]; simp) (by rw [P.outside_vertices]; simp)

theorem halfstep_cap (i : Fin 8) {v : Fin C.m} (hv : v∈(P.outside i).val) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center v)| ≤
      DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i))/2 := by
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  exact DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_half_F C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.ownerIndex i)
    (P.outside i) (by rw [P.outside_vertices]; simp) v hv

private theorem shell_far (i : Fin 8) {v : Fin C.m} (hv : v∈(P.outside i).val) :
    Residual.Capacity.upper < length (C.center v) := by
  let U := Residual.Capacity.upper
  let a := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i)
  have hphys := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) (P.ownerIndex i)
  have ht : 3<DiskCovering.Energy.SupportCapacity.radialT U a :=
    (DiskCovering.Energy.SupportCapacity.radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq hphys).2.2.2.2
  have hlow : U*(DiskCovering.Energy.SupportCapacity.radialT U a-2)≤length (C.center v) :=
    DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_center_radial C.boundary
      (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
      (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp) v hv
  change U<_
  nlinarith only [hlow,mul_pos (show 0<U from Residual.Capacity.upper_pos)
    (show 0<DiskCovering.Energy.SupportCapacity.radialT U a-3 by linarith)]

private theorem reverse_turn (i : Fin 8) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))) =
      -DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell (nextShell i))) (C.center (P.shell i)) := by
  have member₁ : P.shell i∈(P.outside i).val := by rw [P.outside_vertices]; simp
  have member₂ : P.shell (nextShell i)∈(P.outside i).val := by rw [P.outside_vertices]; simp
  exact DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_common_witness Residual.Capacity.upper_pos.le
    (P.shell_far i member₁) (P.shell_far i member₂)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) C.general_position.no_three member₁)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) C.general_position.no_three member₂)

private theorem edgeStart_injective : Function.Injective P.edgeStart := by
  intro i j he
  have hv := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  have hs := P.shift.isLt
  apply Fin.ext
  cases hr : P.reversed <;>
    simp only [edgeStart,P.shellIndex_val,hr,Bool.false_eq_true,ite_false,ite_true,
      nextShell] at hv <;> omega

/-- The signed halfsteps in every transported row wind exactly once. -/
theorem winding_one :
    (∑ i : Fin 8, (if P.reversed then (-1:ℝ) else 1) *
      (DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (P.outside i).witness +
        DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell (nextShell i)))))=1 := by
  let raw := fun j : Fin C.centralBoundary.size =>
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (C.centralBoundary.vertex j))
      (C.center (C.centralBoundary.vertex (finRotate C.centralBoundary.size j)))
  let σ : Fin 8 ≃ Fin 8 := Equiv.ofBijective P.edgeStart
    ⟨P.edgeStart_injective,Finite.surjective_of_injective P.edgeStart_injective⟩
  let e : Fin 8 ≃ Fin C.centralBoundary.size :=
    σ.trans (finCongr (frame.size).symm)
  calc
    _ = ∑ i : Fin 8, raw (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [P.halfsteps_eq]
      change _ = raw (frame.index (P.edgeStart i))
      dsimp only [raw]
      rw [←index_next (frame:=frame)]
      cases hr : P.reversed with
      | false =>
        simp only [hr,Bool.false_eq_true,ite_false,one_mul,edgeStart,P.forward_next hr,shell]
      | true =>
        have ha := P.reverse_turn i
        simp only [hr,ite_true,neg_one_mul,edgeStart,P.reverse_next hr]
        change -DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))) =
          DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell (nextShell i))) (C.center (P.shell i))
        linarith
    _ = ∑ j : Fin C.centralBoundary.size, raw j := Equiv.sum_comp e raw
    _ = 1 := C.centralBoundary_turn_one

private theorem bypass_is_chord (i : Fin 8) :
    P.imageVertex (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (previousShell i)) ≠
      P.imageVertex (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (nextShell i)) ∧
    ¬DiskCovering.N25.Lower.Classification.B16CoreModel.rimEdge (P.imageVertex (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (previousShell i)))
      (P.imageVertex (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (nextShell i))) := by
  have hi := i.isLt
  have hs := P.shift.isLt
  let a := previousShell i
  let b := nextShell i
  have project (v : Fin 8) : (P.imageVertex (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex v)).val =
      (P.shellIndex v).val := rfl
  constructor
  · intro he
    have hv : (P.shellIndex a).val = (P.shellIndex b).val :=
      congrArg (fun v : Fin 9 => v.val) he
    cases h : P.reversed <;>
      simp only [P.shellIndex_val,h,Bool.false_eq_true,ite_true,ite_false,
        a,b,previousShell,nextShell] at hv <;> omega
  · rintro ⟨_,_,he⟩
    rw [project,project] at he
    cases h : P.reversed <;>
      simp only [P.shellIndex_val,h,Bool.false_eq_true,ite_true,ite_false,
        previousShell,nextShell] at he <;> omega

/-- A common exterior supporter of the two adjacent rim edges cannot also
touch both ends of the bypass chord. Its three-cycle would give a third
face on the chord in addition to the two original central faces. -/
theorem repeated_bypass_impossible (i : Fin 8) (hr : i∈P.repeats)
    (f : Finset Nat) (hf : f∈DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row)
    (hl : (previousShell i).val∈f) (hh : (nextShell i).val∈f) : False := by
  classical
  let a := P.imageVertex (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (previousShell i))
  let b := P.imageVertex (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (nextShell i))
  let A := frame.label a
  let B := frame.label b
  let O := C.boundary.owner (P.ownerIndex i)
  have eA : P.shell (previousShell i)=A := (P.site_shell _).symm
  have eB : P.shell (nextShell i)=B := (P.site_shell _).symm
  have hs := (P.mem_repeats i).mp hr
  obtain ⟨F,central,inside⟩ := P.originalFace f hf
  have fa : A∈F.val := inside (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (previousShell i)) hl
  have fb : B∈F.val := inside (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (nextShell i)) hh
  have neAB : A≠B :=
    (frame.label).injective.ne (P.bypass_is_chord i).1
  have adjacent (w : VoronoiFace C.center) {u v : Fin C.m}
      (hne : u≠v) (hu : u∈w.val) (hv : v∈w.val) : VoronoiAdjacent C.center u v :=
    ⟨hne,w.witness,w.witness_mem C.general_position.no_three u hu,
      w.witness_mem C.general_position.no_three v hv⟩
  have oa : VoronoiAdjacent C.center O A := by
    apply adjacent (P.outside (previousShell i)) (frame.owner_ne _ a)
    · rw [P.outside_vertices,hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rw [P.outside_vertices,eA]
      exact Finset.mem_insert_self _ _
  have ob : VoronoiAdjacent C.center O B := by
    apply adjacent (P.outside i) (frame.owner_ne _ b)
    · rw [P.outside_vertices]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rw [P.outside_vertices,eB]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have tri := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    C.normalizedCover C.private_points (adjacent F neAB fa fb) ob.symm oa
  let outside : VoronoiFace C.center := ⟨{A,B,O},tri⟩
  let I := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces C.center C.centralBlock A B
  let T := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces C.center Finset.univ A B
  have hc : I.card=2 := by
    change (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces C.center C.centralBlock A B).card=2
    rw [DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card C.normalizedCover neAB
      ⟨F,DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨central,fa,fb⟩⟩]
    apply ite_eq_right
    intro h
    exact (P.bypass_is_chord i).2 ((frame.pullback_rim a b).mp h)
  have hO : O∉C.centralBlock := EightHub.Source.owner_out (C:=C) (P.ownerIndex i)
  have hOtrue : O∈outside.val := by simp [outside]
  have hI : outside∉I := fun h => hO ((DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mp h).1 hOtrue)
  have hT : insert outside I ⊆ T := by
    intro g hg
    rcases Finset.mem_insert.mp hg with he | hg
    · subst g
      exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
        ⟨Finset.subset_univ _,by simp [outside],by simp [outside]⟩
    · exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
        ⟨Finset.subset_univ _,(DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mp hg).2⟩
  have hle := Finset.card_le_card hT
  rw [Finset.card_insert_of_notMem hI,hc] at hle
  have hup : T.card≤2 := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two C.normalizedCover Finset.univ neAB
  omega

section CoarseTurns

open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity

private theorem maxArc_le_bound :
    maxArc Residual.Capacity.upper ≤ (768676:ℝ)/10000000 := by
  have h := Residual.CentralSevenCapacity.maxArc_le
  norm_num [Residual.CapacityWheel.arcCap,DiskCovering.N25.Lower.Classification.AngularCaps.cap] at h ⊢
  exact h

/-- All forty proposed prices are genuine bounds for the whole closed
physical arc interval of the original coverage. -/
theorem envelope_line (i : Fin 40) {a : ℝ}
    (ha : a ∈ physicalDomain Residual.Capacity.upper) :
    basicCapacity (B16.SupportEnvelope.Block000.atIndex i).kind Residual.Capacity.upper a ≤
      ((B16.SupportEnvelope.Block000.atIndex i).intercept : ℝ) -
        ((B16.SupportEnvelope.Block000.atIndex i).price : ℝ)*a := by
  apply DiskCovering.Energy.SupportCapacity.TangentCertificate.sound (B16.SupportEnvelope.Block000.atIndex_checked i)
    Residual.Capacity.upper_sq ?_ ha
  have h := maxArc_le_bound
  norm_num [Residual.Capacity.upper,DiskCovering.N25.Lower.Classification.AngularCaps.upper] at h ⊢
  exact h

private theorem F_coarse (a : ℝ) (ha : a∈physicalDomain Residual.Capacity.upper) :
    F Residual.Capacity.upper a ≤ 19/125 := by
  calc
    _ ≤ ((75789/500000 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)*a := envelope_line 0 ha
    _ ≤ _ := by norm_num

private theorem C_coarse (a : ℝ) (ha : a∈physicalDomain Residual.Capacity.upper) :
    DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper a ≤ 37/100 := by
  calc
    _ ≤ ((369227/1000000 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)*a := envelope_line 16 ha
    _ ≤ _ := by norm_num

theorem arc_physical (i : Fin 8) :
    (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i)∈physicalDomain Residual.Capacity.upper :=
  (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C)
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) (P.ownerIndex i)

noncomputable def A (i : Fin 8) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (P.outside i).witness

noncomputable def B (i : Fin 8) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell (nextShell i)))

private theorem caps (i : Fin 8) : |P.A i|≤19/250 ∧ |P.B i|≤19/250 := by
  have hF := F_coarse _ (P.arc_physical i)
  have ha := P.halfstep_cap i (v:=P.shell i) (by rw [P.outside_vertices]; simp)
  have hb := P.halfstep_cap i (v:=P.shell (nextShell i)) (by rw [P.outside_vertices]; simp)
  have he : |P.A i|=|DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell i))| := by
    rw [A,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
  rw [he]
  change _ ∧ |DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell (nextShell i)))|≤_
  constructor <;> linarith

private theorem face_add (i j k : Fin 8)
    (f : {s // s∈DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row})
    (hi : i.val∈f.val) (hj : j.val∈f.val) (hk : k.val∈f.val) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell j)) +
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell j)) (C.center (P.shell k)) =
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell k)) := by
  obtain ⟨F,_,hF⟩ := P.originalFace f.val f.property
  have positive (t : Fin 8) (ht : t.val∈f.val) : 0<dot F.witness (C.center (P.shell t)) := by
    have m := hF (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex t) ht
    rw [P.site_shell] at m
    exact DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk Residual.Capacity.upper_pos.le
      (P.shell_far t (v:=P.shell t) (by rw [P.outside_vertices]; simp))
      ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod F) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) C.general_position.no_three m)
  exact DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane (positive i hi) (positive j hj) (positive k hk)

def offset (i : Fin 8) (j : Nat) : Fin 8 := ⟨(i.val+j)%8,Nat.mod_lt _ (by decide)⟩

private theorem next_offset (i : Fin 8) (j : Nat) :
    nextShell (offset i j)=offset i (j+1) := by
  apply Fin.ext
  change ((i.val+j)%8+1)%8=(i.val+(j+1))%8
  omega

private theorem next_seven (i : Fin 8) : nextShell (offset i 7)=offset i 0 := by
  apply Fin.ext
  change ((i.val+7)%8+1)%8=(i.val+0)%8
  omega

def localTriangle (s : Fin 8) (x y z : ℕ) : Prop :=
  {(offset s x).val,(offset s y).val,(offset s z).val}∈
    DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row

def LongPocket : Prop := ∃ s : Fin 8,
  (P.localTriangle s 0 1 2 ∧ P.localTriangle s 0 2 3) ∨
  (P.localTriangle s 1 2 3 ∧ P.localTriangle s 0 1 3) ∨
  (P.localTriangle s 0 1 2 ∧ P.localTriangle s 2 3 4 ∧ P.localTriangle s 0 2 4)

noncomputable def side (s : Fin 8) (j k : ℕ) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell (offset s j))) (C.center (P.shell (offset s k)))

private theorem triangle_side {s : Fin 8} {x y z : ℕ} (h : P.localTriangle s x y z) :
    P.side s x y + P.side s y z=P.side s x z := by
  exact P.face_add _ _ _
    ⟨{(offset s x).val,(offset s y).val,(offset s z).val},h⟩
    (by simp) (by simp) (by simp)

private theorem side_next (s : Fin 8) (j : ℕ) :
    P.A (offset s j)+P.B (offset s j)=P.side s j (j+1) := by
  change _ = DiskCovering.Geometry.Basic.SignedAngle.turn _ _
  rw [←next_offset]
  exact P.halfsteps_eq _

theorem shell_injective : Function.Injective P.shell := by
  intro i j he
  have hv := congrArg Fin.val (C.centralBoundary.vertex.injective he)
  have hi := i.isLt
  have hj := j.isLt
  have hs := P.shift.isLt
  apply Fin.ext
  cases hr : P.reversed <;>
    simp only [EightHub.Source.index,shellIndex,DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,hr,hi,hj,
      Fin.val_cast,ite_eq_left,Bool.false_eq_true,ite_false] at hv <;> omega

private theorem triangle_edge {s : Fin 8} {x y z : ℕ} (h : P.localTriangle s x y z)
    (hne : offset s x≠offset s z) :
    VoronoiAdjacent C.center (P.shell (offset s x)) (P.shell (offset s z)) := by
  obtain ⟨F,_,hF⟩ := P.originalFace _ h
  have mem (k : Fin 8) (hk : k.val∈
      ({(offset s x).val,(offset s y).val,(offset s z).val} : Finset Nat)) : P.shell k∈F.val := by
    have hh := hF (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex k) hk
    rwa [P.site_shell] at hh
  exact ⟨P.shell_injective.ne hne,F.witness,F.witness_mem C.general_position.no_three _
    (mem _ (by simp)),F.witness_mem C.general_position.no_three _ (mem _ (by simp))⟩

private theorem chord_span {i j : Fin 8}
    (h : VoronoiAdjacent C.center (P.shell (nextShell i)) (P.shell j)) :
    |P.B i + DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell (nextShell i))) (C.center (P.shell j)) +
      P.A j| ≤ 37/100 := by
  have m₁ : C.boundary.owner (P.ownerIndex i)∈(P.outside i).val := by rw [P.outside_vertices]; simp
  have m₂ : C.boundary.owner (P.ownerIndex j)∈(P.outside j).val := by rw [P.outside_vertices]; simp
  have p₁ : P.shell (nextShell i)∈(P.outside i).val := by rw [P.outside_vertices]; simp
  have p₂ : P.shell j∈(P.outside j).val := by rw [P.outside_vertices]; simp
  have ht := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_witness_chord_turn C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ _ _ _ m₁ m₂ _ _ p₁ p₂ h
  have hc := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_witness_chord_C C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ _ _ _ m₁ m₂ _ _ p₁ p₂ h
  rw [B,A,ht,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  change DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare _ _ ≤ _
  linarith [C_coarse _ (P.arc_physical i),C_coarse _ (P.arc_physical j)]

private theorem normalized_upper (b : Bool) {x k : ℝ} (h : |x|≤k) :
    (if b then (-1:ℝ) else 1)*x≤k := by
  obtain ⟨hl,hh⟩ := abs_le.mp h
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] <;> linarith

private theorem sum_rotated (s : Fin 8) :
    (∑ j : Fin 8, (if P.reversed then (-1:ℝ) else 1)*
      (P.A (offset s j.val)+P.B (offset s j.val)))=1 := by
  let g := fun j : Fin 8 => offset s j.val
  have hi : Function.Injective g := by
    intro i j h
    have hv := congrArg Fin.val h
    change (s.val+i.val)%8=(s.val+j.val)%8 at hv
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  let e : Fin 8 ≃ Fin 8 := Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩
  have he := Equiv.sum_comp e (fun k => (if P.reversed then (-1:ℝ) else 1)*(P.A k+P.B k))
  exact he.trans P.winding_one

private theorem shortcut_three (s : Fin 8)
    (edge : VoronoiAdjacent C.center (P.shell (offset s 0)) (P.shell (offset s 3)))
    (fold : P.side s 0 1 + P.side s 1 2 + P.side s 2 3 = P.side s 0 3) : False := by
  let e : ℝ := if P.reversed then -1 else 1
  let a := fun j : ℕ => e*P.A (offset s j)
  let b := fun j : ℕ => e*P.B (offset s j)
  have total : (∑ j : Fin 8, (a j.val+b j.val))=1 := by
    simpa only [a,b,e,mul_add] using P.sum_rotated s
  have ac (j : ℕ) : a j≤19/250 := normalized_upper P.reversed (P.caps (offset s j)).1
  have bc (j : ℕ) : b j≤19/250 := normalized_upper P.reversed (P.caps (offset s j)).2
  have he : VoronoiAdjacent C.center (P.shell (nextShell (offset s 7)))
      (P.shell (offset s 3)) := by rwa [next_seven]
  have hc := P.chord_span he
  rw [next_seven] at hc
  change |P.B (offset s 7)+P.side s 0 3+P.A (offset s 3)|≤_ at hc
  rw [←fold,←P.side_next s 0,←P.side_next s 1,←P.side_next s 2] at hc
  have low : b 7 + a 0+b 0 + a 1+b 1 + a 2+b 2 + a 3 ≤ 37/100 := by
    have hh := normalized_upper P.reversed hc
    dsimp only [a,b,e]
    simp only [mul_add] at hh
    linarith only [hh]
  norm_num [Fin.sum_univ_succ] at total
  linarith only [total,low,bc 3,ac 4,bc 4,ac 5,bc 5,ac 6,bc 6,ac 7]

private theorem shortcut_four (s : Fin 8)
    (edge : VoronoiAdjacent C.center (P.shell (offset s 0)) (P.shell (offset s 4)))
    (fold : P.side s 0 1 + P.side s 1 2 + P.side s 2 3 + P.side s 3 4 = P.side s 0 4) : False := by
  let e : ℝ := if P.reversed then -1 else 1
  let a := fun j : ℕ => e*P.A (offset s j)
  let b := fun j : ℕ => e*P.B (offset s j)
  have total : (∑ j : Fin 8, (a j.val+b j.val))=1 := by
    simpa only [a,b,e,mul_add] using P.sum_rotated s
  have ac (j : ℕ) : a j≤19/250 := normalized_upper P.reversed (P.caps (offset s j)).1
  have bc (j : ℕ) : b j≤19/250 := normalized_upper P.reversed (P.caps (offset s j)).2
  have he : VoronoiAdjacent C.center (P.shell (nextShell (offset s 7)))
      (P.shell (offset s 4)) := by rwa [next_seven]
  have hc := P.chord_span he
  rw [next_seven] at hc
  change |P.B (offset s 7)+P.side s 0 4+P.A (offset s 4)|≤_ at hc
  rw [←fold,←P.side_next s 0,←P.side_next s 1,←P.side_next s 2,←P.side_next s 3] at hc
  have low : b 7 + a 0+b 0 + a 1+b 1 + a 2+b 2 + a 3+b 3 + a 4 ≤ 37/100 := by
    have hh := normalized_upper P.reversed hc
    dsimp only [a,b,e]
    simp only [mul_add] at hh
    linarith only [hh]
  norm_num [Fin.sum_univ_succ] at total
  linarith only [total,low,bc 4,ac 5,bc 5,ac 6,bc 6,ac 7]

theorem long_pocket_impossible (h : P.LongPocket) : False := by
  obtain ⟨s,h⟩ := h
  have ne (k : ℕ) (hk : k=3 ∨ k=4) : offset s 0≠offset s k := by
    intro hh
    have hv := congrArg Fin.val hh
    change (s.val+0)%8=(s.val+k)%8 at hv
    rcases hk with rfl | rfl <;> omega
  rcases h with ⟨f,g⟩ | ⟨f,g⟩ | ⟨f,g,t⟩
  · apply P.shortcut_three s (P.triangle_edge g (ne 3 (Or.inl rfl)))
    linarith only [P.triangle_side f,P.triangle_side g]
  · apply P.shortcut_three s (P.triangle_edge g (ne 3 (Or.inl rfl)))
    linarith only [P.triangle_side f,P.triangle_side g]
  · apply P.shortcut_four s (P.triangle_edge t (ne 4 (Or.inr rfl)))
    linarith only [P.triangle_side f,P.triangle_side g,P.triangle_side t]

noncomputable def usedOwners : Finset (Fin C.boundary.count) :=
  Finset.univ.image P.ownerIndex

noncomputable def fiber (o : Fin C.boundary.count) : Finset (Fin 8) :=
  Finset.univ.filter fun i => P.ownerIndex i=o

private theorem mem_fiber {o : Fin C.boundary.count} {i : Fin 8} :
    i∈P.fiber o ↔ P.ownerIndex i=o := by simp [fiber]

private theorem owner_adj (i : Fin 8) {k : Fin 8} (hk : k=i ∨ k=nextShell i) :
    VoronoiAdjacent C.center (C.boundary.owner (P.ownerIndex i)) (P.shell k) := by
  have hn : C.boundary.owner (P.ownerIndex i) ≠ P.shell k := by
    rw [←P.site_shell k]
    exact frame.owner_ne _ _
  have ho : C.boundary.owner (P.ownerIndex i)∈(P.outside i).val := by
    rw [P.outside_vertices]; simp
  have hp : P.shell k∈(P.outside i).val := by
    rw [P.outside_vertices]
    rcases hk with rfl | rfl <;> simp
  exact ⟨hn,(P.outside i).witness,
    (P.outside i).witness_mem C.general_position.no_three _ ho,
    (P.outside i).witness_mem C.general_position.no_three _ hp⟩

private theorem next_ne (i : Fin 8) : i≠nextShell i := by
  intro h
  have hh := congrArg Fin.val h
  change i.val=(i.val+1)%8 at hh
  have := i.isLt
  omega

private theorem edges_touch {i j : Fin 8} (h : P.ownerIndex i=P.ownerIndex j) :
    i=j ∨ i=nextShell j ∨ nextShell i=j := by
  classical
  by_contra hn
  push Not at hn
  let N := C.centralShell.filter (VoronoiAdjacent C.center (C.boundary.owner (P.ownerIndex i)))
  have hq := C.block_outer_neighbor_quota C.centralCutData
    ((C.boundary.owner_range (C.boundary.owner (P.ownerIndex i))).2 ⟨_,rfl⟩)
  change N.card+5≤C.centralShell.card at hq
  rw [frame.shell_card] at hq
  have side (j : Fin 8) (hj : P.ownerIndex i=P.ownerIndex j) (t : Fin 8)
      (ht : t=j ∨ t=nextShell j) : P.shell t ∈ N :=
    Finset.mem_filter.mpr ⟨C.centralBoundary.vertex_mem _,by rw [hj]; exact P.owner_adj j ht⟩
  let I : Finset (Fin 8) := {i,nextShell i,j,nextShell j}
  have sub : I.image P.shell ⊆ N := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with ht | ht | ht | ht
    · exact side i rfl _ (Or.inl ht)
    · exact side i rfl _ (Or.inr ht)
    · exact side j h _ (Or.inl ht)
    · exact side j h _ (Or.inr ht)
  have hnn : nextShell i≠nextShell j := by
    intro hh
    have hv := congrArg Fin.val hh
    apply hn.1
    apply Fin.ext
    change (i.val+1)%8=(j.val+1)%8 at hv
    have := i.isLt
    have := j.isLt
    omega
  have hc : I.card=4 := by
    simp [I,Finset.card_insert_of_notMem,next_ne,hn.1,hn.2.1,hn.2.2,hnn]
  have hl := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ P.shell_injective,hc] at hl
  omega

/-- An actual owner has either one shell edge or two consecutive shell edges.
This uses the actual outer-neighbor quota on the eight original shell sites. -/
theorem fiber_shape {o : Fin C.boundary.count} (ho : o∈P.usedOwners) :
    ∃ i : Fin 8, P.fiber o={i} ∨ P.fiber o={i,nextShell i} := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ho
  by_cases single : ∀ j∈P.fiber o,j=i
  · refine ⟨i,Or.inl ?_⟩
    ext j
    constructor
    · intro hj
      exact Finset.mem_singleton.mpr (single j hj)
    · intro hj
      rw [Finset.mem_singleton.mp hj]
      exact P.mem_fiber.mpr hi
  push Not at single
  obtain ⟨j,hj,hji⟩ := single
  have hj' := P.mem_fiber.mp hj
  obtain ⟨a,ha,hb⟩ : ∃ a, P.ownerIndex a=o ∧ P.ownerIndex (nextShell a)=o := by
    rcases P.edges_touch (hi.trans hj'.symm) with he | he | he
    · exact (hji he.symm).elim
    · exact ⟨j,hj',he ▸ hi⟩
    · exact ⟨i,hi,he.symm ▸ hj'⟩
  refine ⟨a,Or.inr ?_⟩
  ext k
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hk
    have hk' := P.mem_fiber.mp hk
    have h1 := P.edges_touch (hk'.trans ha.symm)
    have h2 := P.edges_touch (hk'.trans hb.symm)
    simp only [Fin.ext_iff,nextShell,Fin.val_mk] at h1 h2 ⊢
    have := a.isLt
    have := k.isLt
    omega
  · rintro (rfl | rfl)
    · exact P.mem_fiber.mpr ha
    · exact P.mem_fiber.mpr hb

noncomputable def orientedEdge (i : Fin 8) : ℝ :=
  (if P.reversed then (-1:ℝ) else 1)*(P.A i+P.B i)

private theorem one_edge_price (i : Fin 8) :
    P.orientedEdge i ≤ 160314/1000000-(42/100)*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i) := by
  let a := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i)
  have hF : F Residual.Capacity.upper a ≤
      ((80157/500000 : ℚ):ℝ)-((21/50 : ℚ):ℝ)*a := envelope_line 2 (P.arc_physical i)
  have ha := P.halfstep_cap i (v:=P.shell i) (by rw [P.outside_vertices]; simp)
  have hb := P.halfstep_cap i (v:=P.shell (nextShell i)) (by rw [P.outside_vertices]; simp)
  have he : |P.A i|=|DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell i))| := by
    rw [A,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
  rw [←he] at ha
  change |P.B i| ≤ F Residual.Capacity.upper a / 2 at hb
  change |P.A i| ≤ F Residual.Capacity.upper a / 2 at ha
  have hsum := (abs_add_le (P.A i) (P.B i)).trans (add_le_add ha hb)
  have h := normalized_upper P.reversed hsum
  change _≤160314/1000000-42/100*a
  change P.orientedEdge i≤_ at h
  norm_num at hF
  linarith

private theorem two_edge_price (i : Fin 8) (h : P.ownerIndex i=P.ownerIndex (nextShell i)) :
    P.orientedEdge i+P.orientedEdge (nextShell i) ≤
      224494/1000000-(42/100)*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i) := by
  let a := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i)
  have hG : G Residual.Capacity.upper a ≤
      ((112247/500000 : ℚ):ℝ)-((21/50 : ℚ):ℝ)*a := envelope_line 34 (P.arc_physical i)
  have a₀ := P.owner_adj i (Or.inl rfl)
  have a₁ := P.owner_adj i (Or.inr rfl)
  have a₂ := P.owner_adj (nextShell i) (Or.inr rfl)
  rw [←h] at a₂
  have hsum := DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry.boundary_neighbors_turn_add C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ _ _ _ a₀ a₁ a₂
  have hc := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_neighbors_G C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ _ _ a₀ a₂
  have hh : |(P.A i+P.B i)+(P.A (nextShell i)+P.B (nextShell i))|≤G Residual.Capacity.upper a := by
    rw [show P.A i+P.B i=_ from P.halfsteps_eq i,
      show P.A (nextShell i)+P.B (nextShell i)=_ from P.halfsteps_eq (nextShell i),
      hsum,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact hc
  have ht := normalized_upper P.reversed hh
  rw [mul_add] at ht
  change P.orientedEdge i+P.orientedEdge (nextShell i)≤_ at ht
  norm_num at hG
  change _≤224494/1000000-42/100*a
  linarith

private theorem sum_fibers (v : Fin 8 → ℝ) :
    (∑ o∈P.usedOwners,∑ i∈P.fiber o,v i)=∑ i,v i := by
  classical
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hmem : P.ownerIndex i∈P.usedOwners := Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp [hmem]

set_option maxHeartbeats 600000 in
/-- At least seven different original boundary arcs are used by the eight
actual shell edges. The price is affine in the cardinality of each true fiber. -/
theorem owner_count : 7≤P.usedOwners.card := by
  classical
  let A₀ : ℝ := (768676:ℝ)/10000000
  have pointwise (o) (ho : o∈P.usedOwners) :
      (∑ i∈P.fiber o,P.orientedEdge i)+(42/100)*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) o ≤
        (64180/1000000)*(P.fiber o).card+96134/1000000 := by
    obtain ⟨i,hi | hi⟩ := P.fiber_shape ho
    · have hm : i∈P.fiber o := by rw [hi]; simp
      have h := P.one_edge_price i
      rw [P.mem_fiber.mp hm] at h
      rw [hi]
      simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,mul_one]
      linarith
    · have hm : i∈P.fiber o := by rw [hi]; simp
      have hn : nextShell i∈P.fiber o := by rw [hi]; simp
      have h := P.two_edge_price i ((P.mem_fiber.mp hm).trans (P.mem_fiber.mp hn).symm)
      rw [P.mem_fiber.mp hm] at h
      rw [hi,Finset.sum_pair (next_ne i),Finset.card_pair (next_ne i)]
      norm_num
      linarith
  have sumPoints := Finset.sum_le_sum pointwise
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    P.sum_fibers] at sumPoints
  have hc : (∑ o∈P.usedOwners,((P.fiber o).card : ℝ))=8 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, Nat.cast_ofNat] using P.sum_fibers (fun _ => (1:ℝ))
  have hw : (∑ i,P.orientedEdge i)=1 := P.winding_one
  rw [hw,hc,Finset.sum_const,nsmul_eq_mul] at sumPoints
  have ha := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower C.boundary P.usedOwners (A:=A₀)) (fun i _ => by
    have hp := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C)
      (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) i
    exact hp.2.trans maxArc_le_bound)
  have hmax : C.boundary.count≤16 := hB.symm ▸ frame.count_le
  have hcount : (C.boundary.count : ℝ)≤16 := by exact_mod_cast hmax
  by_contra hn
  have h6 : P.usedOwners.card≤6 := by omega
  have h6r : (P.usedOwners.card : ℝ)≤6 := by exact_mod_cast h6
  dsimp only [A₀] at ha
  norm_num at ha
  linarith only [sumPoints, ha, hcount, h6r]

private theorem previous_next (i : Fin 8) : previousShell (nextShell i)=i := by
  apply Fin.ext
  have := i.isLt
  change ((i.val+1)%8+7)%8=i.val
  omega

private theorem previous_distinct (i : Fin 8) :
    previousShell i≠i ∧ previousShell i≠nextShell i := by
  have := i.isLt
  constructor <;> intro h
  · have hv : (i.val+7)%8=i.val := congrArg Fin.val h
    omega
  · have hv : (i.val+7)%8=(i.val+1)%8 := congrArg Fin.val h
    omega

private theorem repeat_index (i : Fin 8) :
    i∈P.repeats ↔ P.ownerIndex (previousShell i)=P.ownerIndex i := by simp [repeats]

set_option maxHeartbeats 600000 in
/-- Precisely one marked shell vertex is lost for every merged pair of
edge supporters. The counting identity is on the original physical fibers. -/
theorem repeats_add_used : P.repeats.card+P.usedOwners.card=8 := by
  classical
  let mark : Fin 8 → ℝ := fun i => if i∈P.repeats then 1 else 0
  have localSum (o) (ho : o∈P.usedOwners) :
      (∑ j∈P.fiber o,mark j)+1=((P.fiber o).card : ℝ) := by
    obtain ⟨i,hs⟩ := P.fiber_shape ho
    have hm : i∈P.fiber o := by rcases hs with H | H <;> rw [H] <;> simp
    have hr : i∉P.repeats := by
      intro hi
      have hh : previousShell i∈P.fiber o :=
        P.mem_fiber.mpr (((P.repeat_index i).mp hi).trans (P.mem_fiber.mp hm))
      rcases hs with H | H
      · rw [H,Finset.mem_singleton] at hh
        exact (previous_distinct i).1 hh
      · rw [H,Finset.mem_insert,Finset.mem_singleton] at hh
        exact hh.elim (previous_distinct i).1 (previous_distinct i).2
    rcases hs with H | H
    · simp [H,mark,hr]
    · have hn : nextShell i∈P.fiber o := by rw [H]; simp
      have hnrep : nextShell i∈P.repeats := by
        apply (P.repeat_index _).mpr
        rw [previous_next]
        exact (P.mem_fiber.mp hm).trans (P.mem_fiber.mp hn).symm
      norm_num [H,mark,hr,hnrep,Finset.sum_pair (next_ne i),Finset.card_pair (next_ne i)]
  have all := Finset.sum_congr (s₁:=P.usedOwners) rfl localSum
  have hc : (∑ o∈P.usedOwners,((P.fiber o).card : ℝ))=8 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, Nat.cast_ofNat] using P.sum_fibers (fun _ => (1:ℝ))
  have marks : (∑ i:Fin 8,mark i)=(P.repeats.card : ℝ) := by
    change (∑ i:Fin 8,if i∈P.repeats then (1:ℝ) else 0)=_
    rw [←Finset.sum_filter]
    simp
  rw [hc,Finset.sum_add_distrib,P.sum_fibers,marks] at all
  have hreal : (P.repeats.card : ℝ)+(P.usedOwners.card : ℝ)=8 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using all
  exact_mod_cast hreal

/-- A pair of different shell edges has one owner only across their
common marked vertex. This identifies every repeated arc in the LP. -/
theorem owner_eq_iff (i j : Fin 8) :
    P.ownerIndex i=P.ownerIndex j ↔ i=j ∨
      (j=nextShell i ∧ j∈P.repeats) ∨ (i=nextShell j ∧ i∈P.repeats) := by
  constructor
  · intro h
    rcases P.edges_touch h with he | he | he
    · exact Or.inl he
    · right; right
      refine ⟨he,(P.repeat_index _).mpr ?_⟩
      have hp : previousShell i=j := by rw [he,previous_next]
      rw [hp]
      exact h.symm
    · right; left
      refine ⟨he.symm,(P.repeat_index _).mpr ?_⟩
      have hp : previousShell j=i := by rw [←he,previous_next]
      rw [hp]
      exact h
  · rintro (rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · rfl
    · simpa only [previous_next] using (P.repeat_index _).mp h
    · simpa only [previous_next] using ((P.repeat_index _).mp h).symm

/-- Only the all-distinct and one-adjacent-pair masks survive on the
actual cycle. All remaining coordinate rows can read this same mask. -/
theorem mask_alternatives : P.repeats=∅ ∨ ∃ i : Fin 8,P.repeats={i} := by
  have h := P.repeats_add_used
  have hu := P.owner_count
  by_cases he : P.repeats.card=0
  · exact Or.inl (Finset.card_eq_zero.mp he)
  · exact Or.inr (Finset.card_eq_one.mp (show P.repeats.card=1 by omega))

/-- Shell labels change by one common dihedral map. The hub is fixed. -/
def move (s : Fin 8) (b : Bool) (i : Fin 8) : Fin 8 :=
  ⟨DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex s.val b i.val,by
    rw [DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,ite_eq_left i.isLt]
    split <;> exact Nat.mod_lt _ (by decide)⟩

private theorem turn_comp (s t : Fin 8) (b c : Bool) (v : Nat) :
    DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex s.val b (DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex t.val c v)=
      DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex (move s b t).val (b != c) v := by
  by_cases hv : v<8
  · have hs := s.isLt
    have ht := t.isLt
    cases b <;> cases c <;>
      simp [DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,move,hv,ht,Nat.mod_lt _ (by decide : 0<8)] <;> omega
  · simp only [DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,ite_eq_right hv]

def Stabilizes (r : Fin DiskCovering.N25.Lower.Classification.B16CoreData.actual.size) (s : Fin 8) (b : Bool) : Prop :=
  (DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual r).image
    (fun f => f.image (DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex s.val b)) =
      DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual r

instance (r : Fin DiskCovering.N25.Lower.Classification.B16CoreData.actual.size) (s : Fin 8) (b : Bool) : Decidable (Stabilizes r s b) := by
  dsimp only [Stabilizes]
  infer_instance

/-- Change the ordering of the same physical shell by a certified symmetry of
its finite face table. All new face witnesses come from the original cover. -/
def reframe (s : Fin 8) (b : Bool) (h : Stabilizes P.row s b) : CatalogPlacement C hB frame where
  row := P.row
  shift := move P.shift P.reversed s
  reversed := P.reversed != b
  binding := by
    let t := DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex s.val b
    let u := DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex P.shift.val P.reversed
    have h₀ : (DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row).image
        (fun f => f.image t)=DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row := h
    have hs := congrArg (fun F : Finset (Finset Nat) => F.image (fun f => f.image u)) h₀
    calc
      _ = (DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row).image
          (fun f => f.image (fun v => u (t v))) := by
            congr 1
            funext f
            congr 1
            funext v
            exact (turn_comp P.shift s P.reversed b v).symm
      _ = ((DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row).image
          (fun f => f.image t)).image (fun f => f.image u) := by
            rw [Finset.image_image]
            congr 1
            funext f
            exact (Finset.image_image (s := f) (f := t) (g := u)).symm
      _ = _ := hs.trans P.binding

private theorem edge_reframe (s : Fin 8) (b : Bool) (h : Stabilizes P.row s b) (i : Fin 8) :
    (P.reframe s b h).edgeStart i=P.edgeStart (if b then move s b (nextShell i) else move s b i) := by
  apply Fin.ext
  have hs := s.isLt
  have ht := P.shift.isLt
  have hi := i.isLt
  cases hr : P.reversed <;> cases b <;>
    simp [reframe,edgeStart,shellIndex,move,nextShell,DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,hr,hs,hi,
      Nat.mod_lt _ (by decide : 0<8)] <;> omega

private theorem owner_reframe (s : Fin 8) (b : Bool) (h : Stabilizes P.row s b) (i : Fin 8) :
    (P.reframe s b h).ownerIndex i=P.ownerIndex (if b then move s b (nextShell i) else move s b i) := by
  simp only [ownerIndex,P.edge_reframe]

private theorem move_prev (s i : Fin 8) :
    move s false (previousShell i)=previousShell (move s false i) := by
  apply Fin.ext
  have := s.isLt
  have := i.isLt
  simp [move,previousShell,DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,i.isLt,Nat.mod_lt _ (by decide : 0<8)]
  omega

private theorem move_next (s i : Fin 8) :
    move s true (nextShell i)=previousShell (move s true i) := by
  apply Fin.ext
  have := s.isLt
  have := i.isLt
  simp [move,previousShell,nextShell,DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,i.isLt,Nat.mod_lt _ (by decide : 0<8)]
  omega

theorem repeat_reframe (s : Fin 8) (b : Bool) (h : Stabilizes P.row s b) (i : Fin 8) :
    i∈(P.reframe s b h).repeats ↔ move s b i∈P.repeats := by
  rw [(P.reframe s b h).repeat_index,P.repeat_index,P.owner_reframe,P.owner_reframe]
  cases b
  · simp only [Bool.false_eq_true,ite_false,move_prev]
  · simp only [ite_true,next_previous,move_next]
    exact eq_comm

private theorem move_injective (s : Fin 8) (b : Bool) : Function.Injective (move s b) := by
  intro i j he
  have hv := congrArg Fin.val he
  have hs := s.isLt
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  cases b <;> simp [move,DiskCovering.N25.Lower.Classification.B16CoreModel.turnVertex,hi,hj] at hv <;> omega

/-- A marked shell vertex, including the empty mark, transports once. Both
incident edge owners are reversed together in a reflected catalogue frame. -/
theorem mask_reframe (s : Fin 8) (b : Bool) (h : Stabilizes P.row s b)
    (m : Option (Fin 8)) (hm : P.repeats=(m.map (move s b)).toList.toFinset) :
    (P.reframe s b h).repeats=m.toList.toFinset := by
  ext i
  rw [P.repeat_reframe,hm]
  cases m with
  | none => simp
  | some j => simp [(move_injective s b).eq_iff]

noncomputable def representatives : Finset (Fin 8) := Finset.univ \ P.repeats

theorem representatives_injective :
    Set.InjOn P.ownerIndex ↑P.representatives := by
  classical
  intro i hi j hj he
  rcases (P.owner_eq_iff i j).mp he with h | ⟨_,h⟩ | ⟨_,h⟩
  · exact h
  · exact ((Finset.mem_sdiff.mp hj).2 h).elim
  · exact ((Finset.mem_sdiff.mp hi).2 h).elim

theorem representative_image : P.representatives.image P.ownerIndex=P.usedOwners := by
  classical
  apply Finset.Subset.antisymm
  · intro o ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro o ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    by_cases hi : i∈P.repeats
    · have hp : previousShell i∉P.repeats := by
        intro hr
        rcases P.mask_alternatives with empty | ⟨j,one⟩
        · simp [empty] at hi
        · have hi' : i=j := Finset.mem_singleton.mp (one ▸ hi)
          have hp' : previousShell i=j := Finset.mem_singleton.mp (one ▸ hr)
          exact (previous_distinct i).1 (hp'.trans hi'.symm)
      exact Finset.mem_image.mpr ⟨previousShell i,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hp⟩,(P.repeat_index i).mp hi⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

/-- This is row zero of every halfstep certificate. The exact same
physical edge representatives are used in the singleton or the double case. -/
theorem original_arc_budget :
    1-((C.boundary.count : ℝ)-(P.representatives.card : ℝ))*(768676/10000000) ≤
      ∑ i∈P.representatives,(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i) := by
  classical
  have h := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower C.boundary P.usedOwners (A:=(768676/10000000:ℝ))) (fun i _ => by
    have hp := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C)
      (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) i
    exact hp.2.trans maxArc_le_bound)
  rw [←P.representative_image,Finset.card_image_iff.mpr P.representatives_injective,
    Finset.sum_image P.representatives_injective] at h
  exact h

theorem representative_arc_budget :
    1-(16-(P.representatives.card : ℝ))*(768676/10000000) ≤
      ∑ i∈P.representatives,(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i) := by
  have hmax : C.boundary.count≤16 := hB.symm ▸ frame.count_le
  have hb : (C.boundary.count : ℝ)≤16 := by exact_mod_cast hmax
  linarith only [P.original_arc_budget,hb]

noncomputable def arc (i : Fin 8) : ℝ := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i)
noncomputable def orientation : ℝ := if P.reversed then -1 else 1
noncomputable def X (i : Fin 8) : ℝ := P.orientation*P.A i
noncomputable def Y (i : Fin 8) : ℝ := P.orientation*P.B i

private theorem abs_oriented (x : ℝ) : |P.orientation*x|=|x| := by
  cases h : P.reversed <;> simp [orientation,h]

theorem half_caps (i : Fin 8) :
    |P.X i|≤F Residual.Capacity.upper (P.arc i)/2 ∧
      |P.Y i|≤F Residual.Capacity.upper (P.arc i)/2 := by
  have ha := P.halfstep_cap i (v:=P.shell i) (by rw [P.outside_vertices]; simp)
  have hb := P.halfstep_cap i (v:=P.shell (nextShell i)) (by rw [P.outside_vertices]; simp)
  have he : |P.A i|=|DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell i))| := by
    rw [A,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
  rw [X,Y,P.abs_oriented,P.abs_oriented,he]
  exact ⟨ha,hb⟩

theorem xy_winding : (∑ i : Fin 8, (P.X i+P.Y i))=1 := by
  simpa only [X,Y,orientation,A,B,←mul_add] using P.winding_one

theorem arc_box (i : Fin 8) : 0≤P.arc i ∧ P.arc i≤768676/10000000 :=
  ⟨(P.arc_physical i).1,(P.arc_physical i).2.trans maxArc_le_bound⟩

def Ear (i : Fin 8) : Prop :=
  {i.val,(nextShell i).val,(nextShell (nextShell i)).val}∈
    DiskCovering.N25.Lower.Classification.B16CoreModel.catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual P.row

def incident (i : Fin 8) (before : Bool) : Fin 8 :=
  if before then previousShell i else i

noncomputable def incoming (i : Fin 8) (before : Bool) : ℝ :=
  if before then P.Y (previousShell i) else -P.X i

noncomputable def earPath (i : Fin 8) : ℝ :=
  P.X i+P.Y i+(P.X (nextShell i)+P.Y (nextShell i))

private theorem incident_side (i : Fin 8) (b : Bool) :
    i=incident i b ∨ i=nextShell (incident i b) := by
  cases b <;> simp [incident,next_previous]

private theorem incident_mem (i : Fin 8) (b : Bool) :
    P.shell i∈(P.outside (incident i b)).val := by
  rw [P.outside_vertices]
  rcases incident_side i b with hi | hi <;> simp [←hi]

private theorem witness_far (i : Fin 8) : Residual.Capacity.upper < length (P.outside i).witness := by
  have ht := (radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (P.arc_physical i)).2.2.2.2
  have hw := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_witness_radial C.boundary
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
    (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp)
  nlinarith only [hw,mul_pos Residual.Capacity.upper_pos (show 0<
    radialT Residual.Capacity.upper ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i))-2 by linarith)]

private theorem rod_reverse (i : Fin 8) (v : Fin C.m) (hv : v∈(P.outside i).val) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center v) (P.outside i).witness =
      -DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center v) :=
  DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_common_witness Residual.Capacity.upper_pos.le
    (P.shell_far i hv) (P.witness_far i)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) C.general_position.no_three hv)
    (by simp [sqDist]; positivity)

private theorem incoming_eq (i : Fin 8) (b : Bool) :
    P.incoming i b = P.orientation*
      DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside (incident i b)).witness (C.center (P.shell i)) := by
  cases b with
  | false =>
    simp only [incoming,incident,Bool.false_eq_true,ite_false,X,A]
    rw [P.rod_reverse i (P.shell i) (by rw [P.outside_vertices]; simp)]
    ring
  | true => simp only [incoming,incident,ite_true,Y,B,next_previous]

private theorem outgoing_eq (i : Fin 8) (b : Bool) :
    -P.incoming i b = P.orientation*
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (P.outside (incident i b)).witness := by
  rw [P.incoming_eq,P.rod_reverse _ _ (P.incident_mem i b)]
  ring

private theorem ear_path_eq (i : Fin 8) (he : P.Ear i) :
    P.earPath i=P.orientation*DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i))
      (C.center (P.shell (nextShell (nextShell i)))) := by
  have ht := P.face_add i (nextShell i) (nextShell (nextShell i))
    ⟨{i.val,(nextShell i).val,(nextShell (nextShell i)).val},he⟩
    (by simp) (by simp) (by simp)
  change P.orientation*P.A i+P.orientation*P.B i+
    (P.orientation*P.A (nextShell i)+P.orientation*P.B (nextShell i))=_
  rw [←mul_add,←mul_add,←mul_add,
    show P.A i+P.B i=_ from P.halfsteps_eq i,
    show P.A (nextShell i)+P.B (nextShell i)=_ from P.halfsteps_eq (nextShell i),ht]

private theorem ear_edge (i : Fin 8) (he : P.Ear i) :
    VoronoiAdjacent C.center (P.shell i) (P.shell (nextShell (nextShell i))) := by
  obtain ⟨F,_,hF⟩ := P.originalFace _ he
  have hn : i≠nextShell (nextShell i) := by
    have := i.isLt
    intro h
    have hv : i.val=((i.val+1)%8+1)%8 := congrArg Fin.val h
    omega
  have m₁ := hF (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex i) (by simp [DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex])
  have m₂ := hF (DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex (nextShell (nextShell i)))
    (by simp [DiskCovering.N25.Lower.Classification.B16CoreModel.shellVertex])
  rw [P.site_shell] at m₁ m₂
  exact ⟨P.shell_injective.ne hn,F.witness,
    F.witness_mem C.general_position.no_three _ m₁,F.witness_mem C.general_position.no_three _ m₂⟩

/-- Keep both original arc choices on each side of a genuine short ear. -/
theorem ear_caps (i : Fin 8) (he : P.Ear i) (l r : Bool) :
    let j := nextShell (nextShell i)
    let a := P.arc (incident i l)
    let b := P.arc (incident j r)
    |P.earPath i|≤(H Residual.Capacity.upper a+H Residual.Capacity.upper b)/2 ∧
    |P.incoming i l+P.earPath i-P.incoming j r|≤
      (DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper a+DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper b)/2 := by
  let j := nextShell (nextShell i)
  let f := P.outside (incident i l)
  let g := P.outside (incident j r)
  let u := P.ownerIndex (incident i l)
  let v := P.ownerIndex (incident j r)
  have hu : C.boundary.owner u∈f.val := by dsimp only [f,u]; rw [P.outside_vertices]; simp
  have hv : C.boundary.owner v∈g.val := by dsimp only [g,v]; rw [P.outside_vertices]; simp
  have hi : P.shell i∈f.val := P.incident_mem i l
  have hj : P.shell j∈g.val := P.incident_mem j r
  have edge := P.ear_edge i he
  have hH := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_chord_basic_H C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v _ _
    (P.owner_adj _ (incident_side i l)) (P.owner_adj _ (incident_side j r)) edge
  have hC := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_witness_chord_C C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v f g hu hv _ _ hi hj edge
  have path := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_witness_chord_turn C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v f g hu hv _ _ hi hj edge
  constructor
  · rw [P.ear_path_eq i he,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact hH
  · change |P.incoming i l+P.earPath i-P.incoming j r|≤_
    rw [sub_eq_add_neg,P.incoming_eq,P.ear_path_eq i he,P.outgoing_eq,
      ←mul_add,←mul_add,path,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact hC

theorem repeated_caps (i : Fin 8) (hr : i∈P.repeats) :
    |P.X (previousShell i)+P.Y (previousShell i)+(P.X i+P.Y i)| ≤
        G Residual.Capacity.upper (P.arc i) ∧
    |P.Y (previousShell i)+P.X i| ≤ D Residual.Capacity.upper (P.arc i) := by
  let j := previousShell i
  have howner : P.ownerIndex j=P.ownerIndex i := (P.repeat_index i).mp hr
  have hnext : nextShell j=i := next_previous i
  have adj₀ := P.owner_adj j (Or.inl rfl)
  rw [howner] at adj₀
  have adj₁ := P.owner_adj i (Or.inl rfl)
  have adj₂ := P.owner_adj i (Or.inr rfl)
  have gsum := DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry.boundary_neighbors_turn_add C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ _ _ _ adj₀ adj₁ adj₂
  have gcap := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_neighbors_G C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ _ _ adj₀ adj₂
  have mem₁ : C.boundary.owner (P.ownerIndex i)∈(P.outside j).val := by
    rw [P.outside_vertices,howner]; simp
  have mem₂ : C.boundary.owner (P.ownerIndex i)∈(P.outside i).val := by rw [P.outside_vertices]; simp
  have w₁ := (P.outside j).witness_mem C.general_position.no_three _ mem₁
  have w₂ := (P.outside i).witness_mem C.general_position.no_three _ mem₂
  have dcap := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_cell_D C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ w₁ w₂
  have pos₁ := DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk Residual.Capacity.upper_pos.le (P.witness_far j)
    (show sqDist (C.center (C.boundary.owner (P.ownerIndex i))) (P.outside j).witness≤
      Residual.Capacity.upper^2 by
      rw [sqDist_swap]
      exact cell_distance_le (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) w₁)
  have pos₂ := DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk Residual.Capacity.upper_pos.le (P.witness_far i)
    (show sqDist (C.center (C.boundary.owner (P.ownerIndex i))) (P.outside i).witness≤
      Residual.Capacity.upper^2 by
      rw [sqDist_swap]
      exact cell_distance_le (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) w₂)
  have mid := DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry.boundary_neighbor_dot_pos C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ adj₁
  constructor
  · change |P.orientation*P.A j+P.orientation*P.B j+(P.orientation*P.A i+P.orientation*P.B i)|≤_
    rw [←mul_add,←mul_add,←mul_add,
      show P.A j+P.B j=_ from P.halfsteps_eq j,
      show P.A i+P.B i=_ from P.halfsteps_eq i,
      hnext,gsum,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact gcap
  · change |P.orientation*P.B j+P.orientation*P.A i|≤_
    rw [←mul_add,P.abs_oriented,B,A,hnext,DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane pos₁ mid pos₂,
      DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact dcap

abbrev priceRow := B16.SupportEnvelope.Block000.atIndex

theorem cap_price (k : Fin 40) (j : Fin 8) (kind : BasicKind)
    (hk : (priceRow k).kind=kind) :
    basicCapacity kind Residual.Capacity.upper (P.arc j) ≤
      ((priceRow k).intercept : ℝ)-((priceRow k).price : ℝ)*P.arc j := by
  rw [←hk]
  exact envelope_line k (P.arc_physical j)

theorem half_price (k : Fin 40) (hk : (priceRow k).kind=.F)
    (i : Fin 8) (first : Bool) :
    (if first then P.X i else P.Y i)+((priceRow k).price : ℝ)/2*P.arc i ≤
      ((priceRow k).intercept : ℝ)/2 := by
  have hc := P.cap_price k i .F hk
  change F Residual.Capacity.upper (P.arc i) ≤ _ at hc
  obtain ⟨hx,hy⟩ := P.half_caps i
  have ax := le_abs_self (P.X i)
  have ay := le_abs_self (P.Y i)
  cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith

theorem dual_price (k : Fin 40) (i : Fin 8) (hi : i∈P.repeats) (full : Bool)
    (hk : (priceRow k).kind=(if full then .G else .D)) :
    (if full then P.X (previousShell i)+P.Y (previousShell i)+(P.X i+P.Y i)
      else P.Y (previousShell i)+P.X i)+((priceRow k).price : ℝ)*P.arc i ≤
      ((priceRow k).intercept : ℝ) := by
  obtain ⟨hg,hd⟩ := P.repeated_caps i hi
  cases full with
  | true =>
    simp only [ite_true] at hk ⊢
    have hc := P.cap_price k i .G hk
    change G Residual.Capacity.upper (P.arc i)≤_ at hc
    linarith [(le_abs_self _).trans hg]
  | false =>
    simp only [Bool.false_eq_true,ite_false] at hk ⊢
    have hc := P.cap_price k i .D hk
    change D Residual.Capacity.upper (P.arc i)≤_ at hc
    linarith [(le_abs_self _).trans hd]

theorem short_price (k : Fin 40) (i : Fin 8) (he : P.Ear i) (l r witness : Bool)
    (hk : (priceRow k).kind=(if witness then .C else .H)) :
    let j := nextShell (nextShell i)
    (if witness then P.incoming i l+P.earPath i-P.incoming j r else P.earPath i)+
      ((priceRow k).price : ℝ)/2*(P.arc (incident i l)+P.arc (incident j r)) ≤
      ((priceRow k).intercept : ℝ) := by
  let j := nextShell (nextShell i)
  obtain ⟨hH,hC⟩ := P.ear_caps i he l r
  cases witness with
  | true =>
    simp only [ite_true] at hk ⊢
    have cl := P.cap_price k (incident i l) .C hk
    have cr := P.cap_price k (incident j r) .C hk
    change DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper _≤_ at cl cr
    linarith [(le_abs_self _).trans hC]
  | false =>
    simp only [Bool.false_eq_true,ite_false] at hk ⊢
    have cl := P.cap_price k (incident i l) .H hk
    have cr := P.cap_price k (incident j r) .H hk
    change H Residual.Capacity.upper _≤_ at cl cr
    linarith [(le_abs_self _).trans hH]

theorem half_box (i : Fin 8) :
    -(1/12)≤P.X i ∧ P.X i≤1/12 ∧ -(1/12)≤P.Y i ∧ P.Y i≤1/12 := by
  obtain ⟨a,b⟩ := P.half_caps i
  have ha := abs_le.mp a
  have hb := abs_le.mp b
  have hc := F_coarse _ (P.arc_physical i)
  change F Residual.Capacity.upper (P.arc i)≤_ at hc
  exact ⟨by linarith only [ha.1,hc],by linarith only [ha.2,hc],
    by linarith only [hb.1,hc],by linarith only [hb.2,hc]⟩

theorem original_all_budget (hm : P.repeats=∅) :
    1-((C.boundary.count : ℝ)-8)*(768676/10000000)≤∑ i,P.arc i := by
  simpa [representatives,hm,arc] using P.original_arc_budget

theorem original_double_budget (d : Fin 8) (hm : P.repeats={d}) :
    1-((C.boundary.count : ℝ)-7)*(768676/10000000)≤(∑ i,P.arc i)-P.arc d := by
  classical
  have he : P.representatives=Finset.univ.erase d := by
    ext i
    simp [representatives,hm,ne_comm]
  have h := P.original_arc_budget
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h
  change _≤∑ i∈Finset.univ.erase d,P.arc i at h
  have hs := Finset.sum_erase_add Finset.univ P.arc (Finset.mem_univ d)
  norm_num at h
  linarith

theorem all_arc_budget (hm : P.repeats=∅) :
    1-8*(768676/10000000)≤∑ i,P.arc i := by
  have h := P.representative_arc_budget
  norm_num [representatives,hm,arc] at h ⊢
  exact h

theorem double_arc_budget (d : Fin 8) (hm : P.repeats={d}) :
    1-9*(768676/10000000)≤(∑ i,P.arc i)-P.arc d := by
  classical
  have he : P.representatives=Finset.univ.erase d := by
    ext i
    simp [representatives,hm,ne_comm]
  have h := P.representative_arc_budget
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h
  change _≤∑ i∈Finset.univ.erase d,P.arc i at h
  have hs := Finset.sum_erase_add Finset.univ P.arc (Finset.mem_univ d)
  norm_num at h
  linarith

theorem double_arc_eq (d : Fin 8) (hm : P.repeats={d}) :
    P.arc d=P.arc (previousShell d) := by
  have h := (P.repeat_index d).mp (show d∈P.repeats by rw [hm]; simp)
  exact congrArg (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) h.symm

/-- Only the listed actual triangular ears are required by a basic
angular certificate. Other faces and the outer annulus are unrestricted. -/
def Profile (ears : List (Fin 8)) (double : Option (Fin 8)) : Prop :=
  (∀ i∈ears,P.Ear i) ∧ P.repeats=match double with
    | none => ∅
    | some d => {d}

noncomputable def endpointRadius (i : Fin 8) : ℝ := length (C.center (P.shell i))/Residual.Capacity.upper

noncomputable def endpointHalf (i : Fin 8) (before : Bool) : ℝ :=
  if before then P.Y (previousShell i) else P.X i

theorem endpoint_facts (i : Fin 8) (b : Bool) :
    let a := P.arc (incident i b)
    let g := |P.endpointHalf i b|
    DiskCovering.N25.Lower.Energy.RadialLens.Physical Residual.Capacity.upper a g ∧
      DiskCovering.N25.Lower.Energy.RadialLens.obstruction Residual.Capacity.upper a g≤P.endpointRadius i ∧
      1<P.endpointRadius i ∧ g≤F Residual.Capacity.upper a/2 ∧ g≤1/12 := by
  let edge := incident i b
  have h := DiskCovering.N25.Lower.Geometry.RadialLensGeometry.outside_face_absolute C.boundary C.normalizedCover
    (DiskCovering.N25.Lower.Classification.CapacityGeometry.radius_lt_half C) (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.ownerIndex edge) (P.outside edge)
    (by rw [P.outside_vertices]; simp) (P.shell i) (P.incident_mem i b)
  have he : |P.endpointHalf i b|=DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare
      (P.outside edge).witness (C.center (P.shell i)) := by
    have eq : |P.endpointHalf i b|=|P.incoming i b| := by
      cases b <;> simp [incoming,endpointHalf]
    rw [eq,P.incoming_eq,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    rfl
  rw [←he] at h
  have pos := P.shell_far edge (P.incident_mem i b)
  have hs : 1<P.endpointRadius i := (lt_div_iff₀ Residual.Capacity.upper_pos).mpr (by simpa using pos)
  have hx := P.halfstep_cap edge (P.incident_mem i b)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hx
  change DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare (P.outside edge).witness (C.center (P.shell i))≤_ at hx
  rw [←he] at hx
  have cap := F_coarse _ (P.arc_physical edge)
  exact ⟨h.1,h.2,hs,hx,by linarith⟩

theorem ear_endpoint_turn (i : Fin 8) (h : P.Ear i) :
    let j := nextShell (nextShell i)
    |P.earPath i|≤(Real.arcsin (1/P.endpointRadius i)/Real.pi+
      Real.arcsin (1/P.endpointRadius j)/Real.pi)/2 := by
  let j := nextShell (nextShell i)
  let u := Residual.Capacity.upper
  let p := C.center (P.shell i)
  let q := C.center (P.shell j)
  have ha : u<length p := P.shell_far i (v:=P.shell i) (by rw [P.outside_vertices]; simp)
  have hb : u<length q := P.shell_far j (v:=P.shell j) (by rw [P.outside_vertices]; simp)
  have hu : 0<u := Residual.Capacity.upper_pos
  obtain ⟨_,w,hp,hq⟩ := P.ear_edge i h
  have len : DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q≤2*u :=
    DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk hu.le
      (cell_distance_le (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) hp)
      (cell_distance_le (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) hq)
  have turn := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.angle_le_of_asymmetric_lower (hu.trans ha) (hu.trans hb)
    le_rfl le_rfl (show DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q/2≤length p by linarith)
    (show DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q/2≤length q by linarith)
  have bound (s : ℝ) (hs : 0<s) : Real.arcsin ((DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q/2)/s) ≤
      Real.arcsin (1/(s/u)) := by
    apply Real.arcsin_le_arcsin
    have he : (1:ℝ)/(s/u)=u/s := by field_simp [hu.ne',hs.ne']
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have t := turn.trans (add_le_add (bound _ (hu.trans ha)) (bound _ (hu.trans hb)))
  rw [P.ear_path_eq i h,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  change DiskCovering.Geometry.Basic.VectorAngle.angle p q/(2*Real.pi) ≤
    (Real.arcsin (1/(length p/u))/Real.pi+Real.arcsin (1/(length q/u))/Real.pi)/2
  have ht := div_le_div_of_nonneg_right t (show 0≤2*Real.pi by positivity)
  simpa only [add_div,div_div,mul_comm Real.pi (2:ℝ)] using ht

noncomputable def earHalf (i : Fin 8) : ℝ :=
  DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.normalizedLength Residual.Capacity.upper (C.center (P.shell i))
    (C.center (P.shell (nextShell (nextShell i))))/2

/-- Keep the measured length of the original ear root chord in both
endpoint capacities. Convexity in the length is used independently at
the two true radial distances. -/
theorem ear_half_actual (i : Fin 8) (he : P.Ear i) :
    let j:=nextShell (nextShell i)
    P.earHalf i∈Set.Icc (0:ℝ) 1 ∧ |P.earPath i|≤P.earHalf i*
      ((Real.arcsin (1/P.endpointRadius i)/Real.pi+Real.arcsin (1/P.endpointRadius j)/Real.pi)/2) := by
  let j:=nextShell (nextShell i)
  let u:=Residual.Capacity.upper
  let p:=C.center (P.shell i)
  let q:=C.center (P.shell j)
  let L:=DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q
  let x:=P.earHalf i
  have hu : 0<u := Residual.Capacity.upper_pos
  have ha : u<length p := P.shell_far i (v:=P.shell i) (by rw [P.outside_vertices]; simp)
  have hb : u<length q := P.shell_far j (v:=P.shell j) (by rw [P.outside_vertices]; simp)
  obtain ⟨_,w,hp,hq⟩ := P.ear_edge i he
  have len : L≤2*u := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk hu.le
    (cell_distance_le (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) hp) (cell_distance_le (DiskCovering.N25.Lower.Classification.CapacityGeometry.cover_upper C) hq)
  have hL : 0≤L := length_nonneg _
  have xe : x=L/u/2 := rfl
  have hx : x∈Set.Icc (0:ℝ) 1 := by
    rw [xe]
    exact ⟨by positivity,by have := (div_le_iff₀ hu).mpr (by linarith only [len] : L≤2*u); linarith⟩
  have t := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.angle_le_of_asymmetric_lower (hu.trans ha) (hu.trans hb)
    le_rfl le_rfl (show L/2≤length p by linarith only [len,ha]) (show L/2≤length q by linarith only [len,hb])
  have endpoint (s : ℝ) (hs : u<s) :
      Real.arcsin ((L/2)/s)/Real.pi≤x*(Real.arcsin (1/(s/u))/Real.pi) := by
    have h1 : 1<s/u := (lt_div_iff₀ hu).mpr (by simpa using hs)
    have h := lengthJ_le_chord (T:=s/u+2) (by linarith only [h1])
      (ℓ:=2*x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simp only [lengthCapacity,profile,add_sub_cancel_right,show 2*x/2=x by ring] at h
    have prod : x/(s/u)=(L/2)/s := by rw [xe]; field_simp [hu.ne',(hu.trans hs).ne']
    rwa [prod] at h
  refine ⟨hx,?_⟩
  rw [P.ear_path_eq i he,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  have ht:=div_le_div_of_nonneg_right t Real.pi_pos.le
  rw [add_div] at ht
  change DiskCovering.Geometry.Basic.VectorAngle.angle p q/(2*Real.pi)≤x*((Real.arcsin (1/(length p/u))/Real.pi+
    Real.arcsin (1/(length q/u))/Real.pi)/2)
  have lhs : DiskCovering.Geometry.Basic.VectorAngle.angle p q/(2*Real.pi)=DiskCovering.Geometry.Basic.VectorAngle.angle p q/Real.pi/2 := by ring
  rw [lhs]
  nlinarith only [ht,endpoint _ ha,endpoint _ hb]

end CoarseTurns

end CatalogPlacement

namespace Diagram

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
  (D : Diagram C hB)

theorem incidence {u v : Node} (h : RawIncidence u v) :
    (original C hB D.site D.face).Incidence (reindex D.phase u, reindex D.phase v) := by
  cases u <;> cases v <;> simp only [RawIncidence] at h
  all_goals first | exact D.switch_sites _ _ h | exact D.face_sites _ _ h

end Diagram

end DiskCovering.N25.Lower.Classification.B16CandidateSource
