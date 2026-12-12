module

public import DiskCovering.N27.Lower.Residual.OwnerArcFilling
public import DiskCovering.N27.Lower.Residual.OwnerArcData

@[expose] public section

/-!
# Physical consequences of the short owner-arc filling

The finite arc coordinates are transported through the original injective
owner map.  In particular, a strict interior owner of a filled short arc
has no actual nonowner neighbor: its complete physical link carries
coefficient one, while every selected face belongs to the owner-only
short-side filling.
-/
namespace DiskCovering.N27.Lower.Residual.OwnerArcFilling
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

theorem owner_pair_eq_iff (a b u v : Fin C.ownerCycle.count) :
    s(C.ownerCycle.owner a,C.ownerCycle.owner b)=s(C.ownerCycle.owner u,C.ownerCycle.owner v) ↔
      s(a,b)=s(u,v) := by
  simp only [Sym2.eq_iff,C.ownerCycle.owner_injective.eq_iff]

theorem pair_indicator_eval (a b u v : Fin C.ownerCycle.count)
    (hadj : (actualLinkSkeleton C.centers).Adj (C.ownerCycle.owner a) (C.ownerCycle.owner b))
    (e : ActualEdge C.centers)
    (he : e.val=s(C.ownerCycle.owner u,C.ownerCycle.owner v)) :
    C.edgeIndicator (C.actualPairEdge (C.ownerCycle.owner a) (C.ownerCycle.owner b) hadj) e=
      if s(a,b)=s(u,v) then 1 else 0 := by
  have hiff : C.actualPairEdge (C.ownerCycle.owner a) (C.ownerCycle.owner b) hadj=e ↔
      s(a,b)=s(u,v) := by
    constructor
    · intro h
      have hp := congrArg Subtype.val h
      change s(C.ownerCycle.owner a,C.ownerCycle.owner b)=e.val at hp
      rw [he] at hp
      exact (owner_pair_eq_iff C a b u v).mp hp
    · intro h
      apply Subtype.ext
      change s(C.ownerCycle.owner a,C.ownerCycle.owner b)=e.val
      rw [he]
      exact (owner_pair_eq_iff C a b u v).mpr h
  simp only [Classification.ActualCompetitor.edgeIndicator,hiff]

theorem pathChain_eval (start u v : Fin C.ownerCycle.count) (length : ℕ)
    (e : ActualEdge C.centers)
    (he : e.val=s(C.ownerCycle.owner u,C.ownerCycle.owner v)) :
    pathChain C start length e=DiskCovering.N27.Lower.Residual.OwnerArcData.pathCoefficient start u v length := by
  induction length with
  | zero => rfl
  | succ length ih =>
      change pathChain C start length e+C.edgeIndicator (stepEdge C start length) e=
        DiskCovering.N27.Lower.Residual.OwnerArcData.pathCoefficient start u v length+
          if s(DiskCovering.N27.Lower.Residual.OwnerArcData.point start length,DiskCovering.N27.Lower.Residual.OwnerArcData.point start (length+1))=s(u,v)
            then 1 else 0
      rw [ih]
      congr 1
      exact pair_indicator_eval C (index C start length) (index C start (length+1)) u v
        (step_adjacent C start length) e he

theorem closedChain_eval (start : Fin C.ownerCycle.count) (length : ℕ)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (u v : Fin C.ownerCycle.count) (e : ActualEdge C.centers)
    (he : e.val=s(C.ownerCycle.owner u,C.ownerCycle.owner v)) :
    closedChain C start length chord e=DiskCovering.N27.Lower.Residual.OwnerArcData.coefficient start length u v := by
  change pathChain C start length e+C.edgeIndicator
      (C.actualPairEdge (site C start 0) (site C start length) chord) e=_
  rw [pathChain_eval C start u v length e he]
  dsimp only [site]
  rw [pair_indicator_eval C (index C start 0) (index C start length) u v chord e he]
  rfl

theorem arc_site_injective (hB : C.ownerCycle.count≤18)
    (start : Fin C.ownerCycle.count) {length : ℕ} (hl : length≤4)
    (hlt : length<C.ownerCycle.count) :
    Function.Injective (fun j : Fin (length+1) => site C start j.val) := by
  intro i j he
  exact DiskCovering.N27.Lower.Residual.OwnerArcData.point_injective hB hl hlt start
    (C.ownerCycle.owner_injective he)

theorem step_chain_one (hB : C.ownerCycle.count≤18)
    (start : Fin C.ownerCycle.count) {length : ℕ} (hl : length≤4)
    (hlower : 2≤length) (hlt : length<C.ownerCycle.count)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (j : Fin length) : closedChain C start length chord (stepEdge C start j.val)=1 := by
  rw [closedChain_eval C start length chord (index C start j.val)
    (index C start (j.val+1)) (stepEdge C start j.val) rfl]
  let u : Fin (length+1) := ⟨j.val,by omega⟩
  let v : Fin (length+1) := ⟨j.val+1,by omega⟩
  have huv : u≠v := by intro h; have he := congrArg Fin.val h; dsimp [u,v] at he; omega
  have hring : ringPair u v := by
    left
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact Nat.mod_eq_of_lt v.isLt
  exact (DiskCovering.N27.Lower.Residual.OwnerArcData.coefficient_ring hB hl hlower hlt start u v huv).trans
    (ite_eq_left hring)

theorem stepEdge_boundary (start : Fin C.ownerCycle.count) (j : ℕ) :
    (stepEdge C start j).val.toFinset∈C.ownerBoundaryPairs := by
  apply Finset.mem_image.mpr
  refine ⟨index C start j,Finset.mem_univ _,?_⟩
  simp only [stepEdge,Classification.ActualCompetitor.actualPairEdge,Sym2.toFinset_mk_eq,site,index_succ,
    DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]

theorem pathChain_zero_nonboundary (start : Fin C.ownerCycle.count) (length : ℕ)
    (e : ActualEdge C.centers) (hn : e.val.toFinset∉C.ownerBoundaryPairs) :
    pathChain C start length e=0 := by
  induction length with
  | zero => rfl
  | succ length ih =>
      have hne : stepEdge C start length≠e := by
        intro he
        exact hn (he ▸ stepEdge_boundary C start length)
      change pathChain C start length e+C.edgeIndicator (stepEdge C start length) e=0
      rw [ih]
      simp only [Classification.ActualCompetitor.edgeIndicator,hne,ite_false,add_zero]

theorem interior_chain_zero_nonboundary (hB : C.ownerCycle.count≤18)
    (start : Fin C.ownerCycle.count) {length j : ℕ} (hl : length≤4)
    (hlt : length<C.ownerCycle.count) (hj0 : 0<j) (hjl : j<length)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (e : ActualEdge C.centers) (he : site C start j∈e.val)
    (hn : e.val.toFinset∉C.ownerBoundaryPairs) :
    closedChain C start length chord e=0 := by
  have hinj := arc_site_injective C hB start hl hlt
  have hne₀ : site C start j≠site C start 0 := by
    intro h
    have hi : (⟨j,by omega⟩ : Fin (length+1))=⟨0,by omega⟩ := hinj h
    have hv := congrArg Fin.val hi
    dsimp only at hv
    omega
  have hneL : site C start j≠site C start length := by
    intro h
    have hi : (⟨j,by omega⟩ : Fin (length+1))=⟨length,by omega⟩ := hinj h
    have hv := congrArg Fin.val hi
    dsimp only at hv
    omega
  have hout : site C start j∉
      (C.actualPairEdge (site C start 0) (site C start length) chord).val := by
    simp only [Classification.ActualCompetitor.actualPairEdge,Sym2.mem_iff,not_or]
    exact ⟨hne₀,hneL⟩
  change pathChain C start length e+C.edgeIndicator _ e=0
  rw [pathChain_zero_nonboundary C start length e hn,
    C.edgeIndicator_zero_of_avoids _ e hout he,add_zero]

/-- Every actual face through a strict intermediate owner is selected
by the short-side filling.  Boundary-pair uniqueness allows the full
actual link to be used without deleting either original boundary edge. -/
theorem interior_face_coeff_one (hB : C.ownerCycle.count≤18)
    (start : Fin C.ownerCycle.count) {length j : ℕ} (hl : length≤4)
    (hlower : 2≤length) (hlt : length<C.ownerCycle.count)
    (hj0 : 0<j) (hjl : j<length)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (f : C.Face) (hjf : site C start j∈f.val) :
    (filling C start length chord).coeff f=1 := by
  let F := filling C start length chord
  let g := C.actualLink_boundaryFace (index C start j)
  have hjg : site C start j∈g.val := by
    have hp := (g.linkTriangle_edge (site C start j) (site C start (j+1))).mp
      (by simpa only [site,index_succ] using
        C.actualLink_boundaryFace_incident (index C start j))
    exact hp.2.1
  have hconstant := F.coeff_constant_at_except_boundary (site C start j)
    (fun a hadj hn => interior_chain_zero_nonboundary C hB start hl hlt hj0 hjl chord
      (C.actualPairEdge (site C start j) a hadj)
      (by simp [Classification.ActualCompetitor.actualPairEdge])
      (by simpa only [Classification.ActualCompetitor.actualPairEdge,Sym2.toFinset_mk_eq] using hn))
    f g hjf hjg
  have hg : F.coeff g=1 := by
    rw [F.boundaryFace_coeff (index C start j)]
    change closedChain C start length chord
      (C.actualPairEdge (site C start j)
        (C.ownerCycle.owner (C.ownerCycle.next (index C start j)))
          (C.ownerCycle_step_adjacent (index C start j)))=1
    have hedge : C.actualPairEdge (site C start j)
        (C.ownerCycle.owner (C.ownerCycle.next (index C start j)))
          (C.ownerCycle_step_adjacent (index C start j))=stepEdge C start j := by
      apply Subtype.ext
      simp only [Classification.ActualCompetitor.actualPairEdge,stepEdge,site,index_succ]
    rw [hedge]
    exact step_chain_one C hB start hl hlower hlt chord ⟨j,hjl⟩
  exact hconstant.trans hg

/-- An actual short-side filling with owner-only support isolates each
strict intermediate owner from every actual nonowner. -/
theorem interior_no_nonowner_of_filling (hB : C.ownerCycle.count≤18)
    (start : Fin C.ownerCycle.count) {length j : ℕ} (hl : length≤4)
    (hlower : 2≤length) (hlt : length<C.ownerCycle.count)
    (hj0 : 0<j) (hjl : j<length)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (hfill : ∀ f∈(filling C start length chord).faces,f.val⊆C.owners)
    {v : Fin C.siteCount} (hv : v∉C.owners) :
    ¬VoronoiAdjacent C.centers (site C start j) v := by
  intro hadj
  obtain ⟨f,hjf,hvf⟩ := C.actualLink_edge_has_face _ _ hadj
  simp only [Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hjf hvf
  have hf := interior_face_coeff_one C hB start hl hlower hlt hj0 hjl chord f hjf
  have hmem : f∈(filling C start length chord).faces :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hf]; exact one_ne_zero⟩
  exact hv (hfill f hmem hvf)

theorem interior_no_nonowner (hB : C.ownerCycle.count≤18)
    (ha : C.outsideBlock.card=0) (start : Fin C.ownerCycle.count)
    {length j : ℕ} (hl : length≤4) (hlower : 2≤length)
    (hlt : length<C.ownerCycle.count) (hj0 : 0<j) (hjl : j<length)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (hcount : length+1<(supporters C).card)
    {v : Fin C.siteCount} (hv : v∉C.owners) :
    ¬VoronoiAdjacent C.centers (site C start j) v := by
  apply interior_no_nonowner_of_filling C hB start hl hlower hlt hj0 hjl chord ?_ hv
  intro f hf
  exact (supported_on_arc C ha start length chord hcount f hf).trans
    (vertices_owners C start length)

theorem interior_not_support (hB : C.ownerCycle.count≤18)
    (ha : C.outsideBlock.card=0) (start : Fin C.ownerCycle.count)
    {length j : ℕ} (hl : length≤4) (hlower : 2≤length)
    (hlt : length<C.ownerCycle.count) (hj0 : 0<j) (hjl : j<length)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (hcount : length+1<(supporters C).card) (q : Fin C.actualBoundary.size) :
    C.actualBoundary.support q≠site C start j := by
  intro he
  let v := C.actualBoundary.vertex q
  have hv : v∉C.owners := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem q)).1)
  let f := C.actualBoundary.outsideFace q
  have hoF : C.actualBoundary.support q∈f.val := by rw [C.actualBoundary.outside_vertices]; simp
  have hvF : v∈f.val := by rw [C.actualBoundary.outside_vertices]; simp [v]
  have hne : C.actualBoundary.support q≠v := fun h =>
    hv (h ▸ C.actualBoundary.support_outer q)
  have hadj := C.face_adjacency f hoF hvF hne
  rw [he] at hadj
  exact interior_no_nonowner C hB ha start hl hlower hlt hj0 hjl chord hcount hv hadj


end
end DiskCovering.N27.Lower.Residual.OwnerArcFilling
