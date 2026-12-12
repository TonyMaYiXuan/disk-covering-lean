module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence
public import DiskCovering.Geometry.CentralPatch.CentralBarrier

@[expose] public section

/-!
Local propagation of face-chain coefficients through the actual convex
cell frontier.  A zero boundary chain at a site forces all incident face
coefficients to vanish as soon as one incident face is zero or that cell
meets the unit circle.  This is the concrete no-leak mechanism for induced
interior patches; no outer-link or planar-complex assumption is used.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.Basic (sqNorm unitDisk_iff vsmul)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open Rod.TwoLayerBoundaryCount CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section

def edgeCoefficient {n : ℕ} {c : Fin n → Point}
    (a : VoronoiFace c → ZMod 2) (e : Edge c) : ZMod 2 :=
  ∑ f, a f*faceBoundary f e

theorem edgeCoefficient_eq_filter {n : ℕ} {c : Fin n → Point}
    (a : VoronoiFace c → ZMod 2) (e : Edge c) :
    edgeCoefficient a e=∑ f∈Finset.univ.filter (fun f=>touch f e), a f := by
  simp [edgeCoefficient,faceBoundary,Finset.sum_filter]

theorem edgeCoefficient_of_filling {n : ℕ} {c : Fin n → Point}
    (a : VoronoiFace c → ZMod 2) (cycle : Edge c → ZMod 2)
    (hfill : (∑ f, a f • faceBoundary f)=cycle) (e : Edge c) :
    edgeCoefficient a e=cycle e := by
  have he := congrFun hfill e
  simpa [edgeCoefficient,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he

theorem touching_faces_card_le_two {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (e : Edge c) :
    (Finset.univ.filter (fun f : VoronoiFace c=>touch f e)).card≤2 := by
  let T : Finset (VoronoiFace c) := Finset.univ.filter (fun f=>touch f e)
  have himage : T.image Subtype.val=voronoiPairFaces c e.src e.dst := by
    ext s
    constructor
    · intro hs
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr
        ⟨f.prop,(touch_iff f e).mp (Finset.mem_filter.mp hf).2⟩
    · intro hs
      have hh := Finset.mem_filter.mp hs
      let f : VoronoiFace c := ⟨s,hh.1⟩
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(touch_iff f e).mpr hh.2⟩,rfl⟩
  have hc : (T.image Subtype.val).card=T.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  change T.card≤2
  rw [←hc,himage]
  exact voronoiPairFaces_card_le_two c h.distinct h.no_three_collinear
    h.no_four_cocircular h.no_boundary_circumcenter e.src_ne_dst

/-- At an edge with zero total coefficient, a nonzero incident face forces
every other incident face to be nonzero.  At most two actual faces meet it. -/
theorem nonzero_across_edge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (a : VoronoiFace c → ZMod 2) (e : Edge c)
    (he : edgeCoefficient a e=0) {f g : VoronoiFace c}
    (hf : touch f e) (hg : touch g e) (hfn : a f≠0) : a g≠0 := by
  by_cases hfg : f=g
  · simpa only [hfg] using hfn
  let T : Finset (VoronoiFace c) := Finset.univ.filter (fun f=>touch f e)
  have hsub : ({f,g} : Finset (VoronoiFace c))⊆T := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    · have hk' := Finset.mem_singleton.mp hk
      subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
  have hT : T={f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    have hle : T.card ≤ 2 := touching_faces_card_le_two h e
    simpa only [Finset.card_pair hfg] using hle
  rw [edgeCoefficient_eq_filter,show Finset.univ.filter (fun f=>touch f e)=T from rfl,hT]
    at he
  intro hg0
  exact hfn (by simpa [hfg,hg0] using he)

theorem boundary_edge_face_zero {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (a : VoronoiFace c → ZMod 2) (e : Edge c)
    (he : edgeCoefficient a e=0) {p : Point} (hp : sqNorm p=1)
    (hps : VoronoiCell c e.src p) (hpd : VoronoiCell c e.dst p)
    (f : VoronoiFace c) (hf : touch f e) : a f=0 := by
  have hfunique (g : VoronoiFace c) (hg : touch g e) : g=f := by
    have hfm := (touch_iff f e).mp hf
    have hgm := (touch_iff g e).mp hg
    exact Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique h e.src_ne_dst hp hps hpd
      g f hgm.1 hgm.2 hfm.1 hfm.2
  have hT : Finset.univ.filter (fun g : VoronoiFace c=>touch g e)={f} := by
    ext g
    constructor
    · intro hg
      exact Finset.mem_singleton.mpr (hfunique g (Finset.mem_filter.mp hg).2)
    · intro hg
      have heq := Finset.mem_singleton.mp hg
      subst g
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
  rw [edgeCoefficient_eq_filter,hT,Finset.sum_singleton] at he
  exact he

theorem unit_cell_frontier {n : ℕ} {c : Fin n → Point} {v : Fin n} {p : Point}
    (hp : sqNorm p=1) (hc : VoronoiCell c v p) :
    p∈frontier {q : Point | VoronoiCell c v q} := by
  refine ⟨?_,?_⟩
  · rw [(voronoiCell_isClosed c v).closure_eq]
    exact hc
  · intro hint
    let ray : ℝ → Point := fun t=>vsmul (1+t) p
    let U : Set ℝ := ray ⁻¹' interior {q : Point | VoronoiCell c v q}
    have hray : Continuous ray := by
      dsimp [ray,vsmul]
      fun_prop
    have hU : IsOpen U := isOpen_interior.preimage hray
    have h0 : (0 : ℝ)∈U := by simpa [U,ray,vsmul] using hint
    obtain ⟨t,ht,_,htU⟩ :=
      Circle.CircleArcConvexity.exists_right_mem_open hU h0 (by norm_num : (0 : ℝ)<1)
    have htInt : ray t ∈ interior {q : Point | VoronoiCell c v q} := htU
    have htcell : ray t ∈ {q : Point | VoronoiCell c v q} := interior_subset htInt
    have htle := (unitDisk_iff _).mp htcell.1
    have hsq : sqNorm (ray t)=(1+t)^2 := by
      calc
        _=(1+t)^2*sqNorm p := by dsimp [ray,vsmul,sqNorm]; ring
        _=_ := by rw [hp,mul_one]
    rw [hsq] at htle
    nlinarith only [htle,ht,sq_nonneg t]

def redNeighbor {n : ℕ} {c : Fin n → Point}
    (a : VoronoiFace c → ZMod 2) (v : Fin n) (j : Neighbor c v) : Prop :=
  ∃ f : VoronoiFace c, v∈f.val ∧ j.val∈f.val ∧ a f≠0

/-- A zero point of the real cell frontier propagates to every incident
face.  The zero point is either a unit point or a shared edge with no
nonzero face coefficient. -/
theorem incident_faces_zero_of_frontier_seed {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (a : VoronoiFace c → ZMod 2) (v : Fin n)
    (hzero : ∀ e : Edge c, v∈e.val → edgeCoefficient a e=0)
    (hseed : ∃ p∈frontier {q : Point | VoronoiCell c v q},
      sqNorm p=1 ∨ ∃ j : Neighbor c v,
        VoronoiCell c j.val p ∧ ¬redNeighbor a v j) :
    ∀ f : VoronoiFace c, v∈f.val → a f=0 := by
  classical
  let Piece : Neighbor c v → Set Point := fun j=>
    {p | VoronoiCell c v p ∧ VoronoiCell c j.val p}
  let UnitPart : Set Point := {p | VoronoiCell c v p ∧ sqNorm p=1}
  let A : Set Point := ⋃ j, if redNeighbor a v j then Piece j else ∅
  let B : Set Point := UnitPart ∪ ⋃ j, if redNeighbor a v j then ∅ else Piece j
  have hPiece (j : Neighbor c v) : IsClosed (Piece j) :=
    (voronoiCell_isClosed c v).inter (voronoiCell_isClosed c j.val)
  have hUnit : IsClosed UnitPart := (voronoiCell_isClosed c v).inter
    (isClosed_eq (by fun_prop [sqNorm]) continuous_const)
  have hA : IsClosed A := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : redNeighbor a v j <;> simp [hj,hPiece]
  have hB : IsClosed B := by
    apply hUnit.union
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hj : redNeighbor a v j <;> simp [hj,hPiece]
  have hcell {p : Point} (hp : p∈frontier {q : Point | VoronoiCell c v q}) :
      VoronoiCell c v p := by
    have hh := hp.1
    rwa [(voronoiCell_isClosed c v).closure_eq] at hh
  have hcover : frontier {q : Point | VoronoiCell c v q}⊆A∪B := by
    intro p hp
    have hpv := hcell hp
    rcases DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_unit_or_neighbor hp with hu | ⟨j,hj,hpj⟩
    · exact Or.inr (Or.inl ⟨hpv,hu⟩)
    · let j' : Neighbor c v := ⟨j,DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj⟩
      by_cases hr : redNeighbor a v j'
      · exact Or.inl (Set.mem_iUnion.mpr ⟨j',by simp [hr,Piece,j',hpv,hpj]⟩)
      · exact Or.inr (Or.inr
          (Set.mem_iUnion.mpr ⟨j',by simp [hr,Piece,j',hpv,hpj]⟩))
  have hBne : (frontier {q : Point | VoronoiCell c v q}∩B).Nonempty := by
    obtain ⟨p,hp,hs⟩ := hseed
    refine ⟨p,hp,?_⟩
    rcases hs with hu | ⟨j,hpj,hj⟩
    · exact Or.inl ⟨hcell hp,hu⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,by simp [hj,Piece,hcell hp,hpj]⟩)
  have hnotUnit {j : Neighbor c v} (hj : redNeighbor a v j)
      {p : Point} (hpv : VoronoiCell c v p) (hpj : VoronoiCell c j.val p)
      (hp : sqNorm p=1) : False := by
    obtain ⟨f,hvf,hjf,hfn⟩ := hj
    let e : Edge c := edgeOfAdjacent j.property
    have hve : v∈e.val := by simp [e,edgeOfAdjacent]
    have hf : touch f e := by
      simp [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff,hvf,hjf]
    have hc (i : Fin n) (hi : i∈e.val) : VoronoiCell c i p := by
      have hi' : i=v ∨ i=j.val := by simpa [e,edgeOfAdjacent] using hi
      rcases hi' with rfl | rfl <;> assumption
    exact hfn (boundary_edge_face_zero h a e (hzero e hve) hp
      (hc _ (e.labels_mem 0)) (hc _ (e.labels_mem 1)) f hf)
  have hinter : ∀ p, p∈A → p∈B → False := by
    intro p hpA hpB
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hpA
    by_cases hrj : redNeighbor a v j
    · have hpj : VoronoiCell c v p ∧ VoronoiCell c j.val p := by
        simpa [hrj,Piece] using hj
      rcases hpB with hpU | hpB
      · exact hnotUnit hrj hpj.1 hpj.2 hpU.2
      · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hpB
        by_cases hrk : redNeighbor a v k
        · simp [hrk] at hk
        · have hpk : VoronoiCell c v p ∧ VoronoiCell c k.val p := by
            simpa [hrk,Piece] using hk
          have hjk : j.val≠k.val := by
            intro he
            have he' : j=k := Subtype.ext he
            exact hrk (he' ▸ hrj)
          obtain ⟨g,hg,_⟩ := triple_voronoi_tie_mem_faces c h.no_three_collinear
            j.property.1 hjk k.property.1 hpj.1 hpj.2 hpk.2
          obtain ⟨f,hvf,hjf,hfn⟩ := hrj
          let e : Edge c := edgeOfAdjacent j.property
          have hve : v∈e.val := by simp [e,edgeOfAdjacent]
          have hf : touch f e := by
            simp [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff,hvf,hjf]
          have hge : touch g e := by simp [touch,e,edgeOfAdjacent,hg]
          have hgn := nonzero_across_edge h a e (hzero e hve) hf hge hfn
          exact hrk ⟨g,by rw [hg]; simp,by rw [hg]; simp,hgn⟩
    · simp [hrj] at hj
  intro f hvf
  by_contra hfn
  obtain ⟨j,hjf,hjv,_⟩ := face_exists_third_label f v v
  have hpv := f.witness_mem h.no_three_collinear v hvf
  have hpj := f.witness_mem h.no_three_collinear j hjf
  let j' : Neighbor c v := ⟨j,⟨hjv.symm,f.witness,hpv,hpj⟩⟩
  have hrj : redNeighbor a v j' := ⟨f,hvf,hjf,hfn⟩
  have hAne : (frontier {q : Point | VoronoiCell c v q}∩A).Nonempty :=
    ⟨f.witness,shared_point_frontier h hjv.symm hpv hpj,
      Set.mem_iUnion.mpr ⟨j',by simp [hrj,Piece,j',hpv,hpj]⟩⟩
  obtain ⟨p,_,hpA,hpB⟩ := (isPreconnected_closed_iff.mp (cell_frontier_connected h v).2)
    A B hA hB hcover hAne hBne
  exact hinter p hpA hpB

/-- Boundary sites are connected to the actual unit-circle zero seed. -/
theorem boundary_site_faces_zero {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (a : VoronoiFace c → ZMod 2) (v : Fin n)
    (hv : v∈unitBoundaryCells c)
    (hzero : ∀ e : Edge c, v∈e.val → edgeCoefficient a e=0) :
    ∀ f : VoronoiFace c, v∈f.val → a f=0 := by
  obtain ⟨p,hp,hpc⟩ := (Finset.mem_filter.mp hv).2
  exact incident_faces_zero_of_frontier_seed h a v hzero
    ⟨p,unit_cell_frontier hp hpc,Or.inl hp⟩

/-- Any one zero incident face is a zero seed for the whole actual link.
No connectedness assumption about an abstract face link is inserted. -/
theorem incident_faces_zero_of_one_zero {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (a : VoronoiFace c → ZMod 2) (v : Fin n)
    (hzero : ∀ e : Edge c, v∈e.val → edgeCoefficient a e=0)
    (f : VoronoiFace c) (hvf : v∈f.val) (hf0 : a f=0) :
    ∀ g : VoronoiFace c, v∈g.val → a g=0 := by
  obtain ⟨j,hjf,hjv,_⟩ := face_exists_third_label f v v
  have hpv := f.witness_mem h.no_three_collinear v hvf
  have hpj := f.witness_mem h.no_three_collinear j hjf
  let j' : Neighbor c v := ⟨j,⟨hjv.symm,f.witness,hpv,hpj⟩⟩
  have hnotred : ¬redNeighbor a v j' := by
    rintro ⟨g,hvg,hjg,hgn⟩
    let e : Edge c := edgeOfAdjacent j'.property
    have hve : v∈e.val := by simp [e,edgeOfAdjacent]
    have hft : touch f e := by
      simp [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff,j',hvf,hjf]
    have hgt : touch g e := by
      simpa [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hvg hjg
    exact (nonzero_across_edge h a e (hzero e hve) hgt hft hgn) hf0
  exact incident_faces_zero_of_frontier_seed h a v hzero
    ⟨f.witness,shared_point_frontier h hjv.symm hpv hpj,
      Or.inr ⟨j',hpj,hnotred⟩⟩

/-- A chain supported on an interior patch containing every deep site has
no filling face outside that patch.  Each outside interior label is an
actual shell label, and its original edge to a boundary label transports
the zero seed from the unit circle. -/
theorem filling_does_not_leave_patch {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n))
    (hQI : Q⊆interiorSites c) (hdeep : deepSites c⊆Q)
    (cycle : Edge c → ZMod 2)
    (hsupport : ∀ e : Edge c, ¬e.val⊆Q → cycle e=0)
    (a : VoronoiFace c → ZMod 2) (hfill : (∑ f, a f • faceBoundary f)=cycle) :
    ∀ f : VoronoiFace c, ¬f.val⊆Q → a f=0 := by
  have hzero (v : Fin n) (hv : v∉Q) (e : Edge c) (hve : v∈e.val) :
      edgeCoefficient a e=0 := by
    rw [edgeCoefficient_of_filling a cycle hfill]
    exact hsupport e (fun he=>hv (he hve))
  have hboundary (v : Fin n) (hv : v∈unitBoundaryCells c) :
      ∀ f : VoronoiFace c, v∈f.val → a f=0 := by
    have hvout : v∉Q := fun hh=>(mem_interiorSites.mp (hQI hh)) hv
    exact boundary_site_faces_zero h a v hv (hzero v hvout)
  intro f hf
  have hex : ∃ v∈f.val, v∉Q := by
    by_contra! hn
    exact hf hn
  obtain ⟨v,hvf,hvout⟩ := hex
  by_cases hvO : v∈unitBoundaryCells c
  · exact hboundary v hvO f hvf
  · have hvI : v∈interiorSites c := mem_interiorSites.mpr hvO
    have hvS : v∈shellSites c := by
      by_contra hvnot
      exact hvout (hdeep (Finset.mem_sdiff.mpr ⟨hvI,hvnot⟩))
    obtain ⟨o,ho,hvo⟩ := (Finset.mem_filter.mp hvS).2
    obtain ⟨g,hvg,hog⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face h hvO
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hvo)
    have hg0 := hboundary o ho g hog
    exact incident_faces_zero_of_one_zero h a v (hzero v hvout) g hvg hg0 f hvf

/-- Every closed chain on the actual central patch is filled by actual
faces of that same patch.  Existence and support are both conclusions. -/
theorem exists_patch_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n))
    (hQI : Q⊆interiorSites c) (hdeep : deepSites c⊆Q)
    (cycle : Edge c → ZMod 2)
    (hcycle : (FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src VoronoiCycleFilling.Edge.dst).mulVecLin cycle=0)
    (hsupport : ∀ e : Edge c, ¬e.val⊆Q → cycle e=0) :
    ∃ a : VoronoiFace c → ZMod 2,
      (∑ f, a f • faceBoundary f)=cycle ∧
      ∀ f : VoronoiFace c, ¬f.val⊆Q → a f=0 := by
  obtain ⟨a,ha,_⟩ := existsUnique_actual_filling h cycle hcycle
  exact ⟨a,ha,filling_does_not_leave_patch h Q hQI hdeep cycle hsupport a ha⟩


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
