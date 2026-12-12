module

public import DiskCovering.N24.Lower.B14.SupportCircle
import DiskCovering.N24.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
public import DiskCovering.Geometry.FiniteComplex.FinitePolygonFilling
public import DiskCovering.Geometry.CentralPatch.ShortPocketModTwo
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

@[expose] public section

namespace DiskCovering.N24.Lower.Geometry.GuardPocket
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

structure Frame where
  root : InteriorVertex D.center
  rim : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data D.center (originalBlock root)
  unique_deep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center = {root.val}
  all_interior : originalBlock root = interiorSites D.center
  guardCount : ℕ
  six_le : 6≤guardCount
  unused : ∀ S : Finset (Fin D.m), S.card<guardCount → ∃ i,rim.support i∉S

variable (C : Frame D)
def sides (f : D.Face) := directedEdges (positiveTriangle f)

/-- A cycle using fewer than seven original owners cannot cut through a
shell star. One untouched guard seeds a zero star at the unit circle. The
seven original SSO faces then propagate that zero around the actual rim. -/
theorem shell_zero {S : Finset (Fin D.m)} (few : S.card<C.guardCount) (outer : S⊆unitBoundaryCells D.center)
    {cycle : Edge D.center→ZMod 2} (inside : ∀ e : Edge D.center,¬e.val⊆S → cycle e=0)
    {a : D.Face→ZMod 2} (fill : (∑ f,a f • faceBoundary f)=cycle) :
    ∀ (i : Fin C.rim.size) (f : D.Face),C.rim.vertex i∈f.val → a f=0 := by
  have outside (v : Fin D.m) (h : v∉S) (e : Edge D.center) (m : v∈e.val) :
      edgeCoefficient a e=0 := by
    rw [edgeCoefficient_of_filling a cycle fill]
    exact inside e (fun sub=>h (sub m))
  have off (i : Fin C.rim.size) : C.rim.vertex i∉S :=
    fun m=>(mem_interiorSites.mp (originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem i)).1))
      (outer m)
  let zero (i : Fin C.rim.size) := ∀ f : D.Face,C.rim.vertex i∈f.val → a f=0
  obtain ⟨i,miss⟩:=C.unused S few
  have seed : zero i := by
    let f:=C.rim.outsideFace i
    have guard : C.rim.support i∈f.val := by change _∈(C.rim.outsideFace i).val;rw [C.rim.outside_vertices];simp
    have shell : C.rim.vertex i∈f.val := by change _∈(C.rim.outsideFace i).val;rw [C.rim.outside_vertices];simp
    have hf:=boundary_site_faces_zero D.normalizedCover a _ (C.rim.support_outer i)
      (outside _ miss) f guard
    exact incident_faces_zero_of_one_zero D.normalizedCover a _ (outside _ (off i)) f shell hf
  have next (j : Fin C.rim.size) (z : zero j) : zero (finRotate C.rim.size j) := by
    let f:=C.rim.outsideFace j
    have left : C.rim.vertex j∈f.val := by change _∈(C.rim.outsideFace j).val;rw [C.rim.outside_vertices];simp
    have right : C.rim.vertex (finRotate C.rim.size j)∈f.val := by
      change _∈(C.rim.outsideFace j).val;rw [C.rim.outside_vertices];simp
    exact incident_faces_zero_of_one_zero D.normalizedCover a _ (outside _ (off _)) f right (z f left)
  have orbit (k : ℕ) : zero ((finRotate C.rim.size)^[k] i) := by
    induction k with
    | zero => exact seed
    | succ k ih => rw [Function.iterate_succ_apply'];exact next _ ih
  intro j
  let k:=j.val+C.rim.size-i.val
  have e : (finRotate C.rim.size)^[k] i=j := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    have equal : i.val+k=j.val+C.rim.size := by have:=i.isLt;dsimp [k];omega
    rw [equal,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]
  exact e ▸ orbit k

/-- The filling of a closed cycle on a short set of owners has only actual
three-owner faces, all three vertices belonging to that set. -/
theorem supported {S : Finset (Fin D.m)} (few : S.card<C.guardCount) (outer : S⊆unitBoundaryCells D.center)
    {cycle : Edge D.center→ZMod 2} (inside : ∀ e : Edge D.center,¬e.val⊆S → cycle e=0)
    {a : D.Face→ZMod 2} (fill : (∑ f,a f • faceBoundary f)=cycle)
    (f : D.Face) (nonzero : a f≠0) : f.val⊆S := by
  have shell:=shell_zero D C few outer inside fill
  have guard (v : Fin D.m) (hv : v∈unitBoundaryCells D.center) (vm : v∈f.val) : v∈S := by
    by_contra off
    apply nonzero
    apply boundary_site_faces_zero D.normalizedCover a v hv _ f vm
    intro e he
    rw [edgeCoefficient_of_filling a cycle fill]
    exact inside e (fun sub=>off (sub he))
  have interior (v : Fin D.m) (iv : v∈interiorSites D.center) (vm : v∈f.val) : v=C.root.val := by
    by_contra ne
    have dep : v∉DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center := by rw [C.unique_deep];simp [ne]
    have shellsite : v∈DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := by
      by_contra no;exact dep (Finset.mem_sdiff.mpr ⟨iv,no⟩)
    have m : v∈Finset.univ.image C.rim.vertex := by
      rw [C.rim.vertex_image];exact Finset.mem_inter.mpr ⟨C.all_interior.symm ▸ iv,shellsite⟩
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m
    exact nonzero (shell i f vm)
  intro v vf
  by_cases own : v∈unitBoundaryCells D.center
  · exact guard v own vf
  · have root:=interior v (mem_interiorSites.mpr own) vf
    have deep : v∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center := by rw [C.unique_deep,root];simp
    have sub := DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root (C.all_interior.symm ▸ (Finset.mem_sdiff.mp deep).1)
      (Finset.mem_sdiff.mp deep).2 f vf
    have tiny : f.val⊆{C.root.val} := by
      intro x hx
      apply Finset.mem_singleton.mpr
      exact interior x (originalBlock_subset C.root (sub hx)) hx
    have impossible := Finset.card_le_card tiny
    rw [f.card,Finset.card_singleton] at impossible
    omega

theorem exists_filling {S : Finset (Fin D.m)} (few : S.card<C.guardCount) (outer : S⊆unitBoundaryCells D.center)
    (cycle : Edge D.center→ZMod 2)
    (closed : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle=0)
    (inside : ∀ e : Edge D.center,¬e.val⊆S → cycle e=0) :
    ∃ a : D.Face→ZMod 2,(∑ f,a f • faceBoundary f)=cycle ∧ ∀ f,a f≠0 → f.val⊆S := by
  obtain ⟨a,fill,_⟩:=existsUnique_actual_filling D.normalizedCover cycle closed
  exact ⟨a,fill,supported D C few outer inside fill⟩

def atom (e : Edge D.center) : Edge D.center→ZMod 2 := fun q=>if q=e then 1 else 0
private def endpoint (x : Fin D.m) : Fin D.m→ZMod 2 := fun v=>if v=x then 1 else 0

private theorem incidence_atom {x y : Fin D.m} (adj : VoronoiAdjacent D.center x y) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (atom D (edgeOfAdjacent adj)) =
      endpoint D x+endpoint D y := by
  funext v
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  have H : (∑ e : Edge D.center,DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst v e*
      atom D (edgeOfAdjacent adj) e)=DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst v (edgeOfAdjacent adj) := by
    simp [atom]
  rw [H,incidence_entry]
  by_cases ex : v=x
  · subst v;simp [endpoint,edgeOfAdjacent,adj.1]
  by_cases ey : v=y
  · subst v;simp [endpoint,edgeOfAdjacent,adj.1.symm]
  · simp [endpoint,edgeOfAdjacent,ex,ey]

def site (i : Fin D.B) (k : ℕ) := D.boundary.owner (D.boundary.next^[k] i)

theorem boundary_adj (i : Fin D.B) (k : ℕ) :
    VoronoiAdjacent D.center (site D i k) (site D i (k+1)) := by
  let j:=D.boundary.next^[k] i
  change VoronoiAdjacent D.center (D.boundary.owner j) (D.boundary.owner (D.boundary.next^[k+1] i))
  rw [Function.iterate_succ_apply']
  exact ⟨D.boundary.neighbor_labels_ne (by have H:=D.boundary.seven_le_count D.normalizedCover D.rho_half;omega) j,
    D.boundary.switch j,D.boundary.switch_cells j⟩

def vertices (i : Fin D.B) (k : ℕ) := (Finset.range (k+1)).image (site D i)

def arc (i : Fin D.B) : ℕ→Edge D.center→ZMod 2
  | 0=>0
  | k+1=>arc i k+atom D (edgeOfAdjacent (boundary_adj D i k))

private theorem arc_boundary (i : Fin D.B) (k : ℕ) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (arc D i k) =
      endpoint D (site D i 0)+endpoint D (site D i k) := by
  induction k with
  | zero => funext v;simp [arc,endpoint]
  | succ k ih =>
    rw [arc,map_add,ih,incidence_atom]
    funext v
    simp only [Pi.add_apply]
    calc
      _=(endpoint D (site D i 0) v+endpoint D (site D i (k+1)) v)+
          (endpoint D (site D i k) v+endpoint D (site D i k) v) := by ring
      _=_ := by rw [DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data.add_self,add_zero]

def pocket (i : Fin D.B) (k : ℕ) (chord : VoronoiAdjacent D.center (site D i 0) (site D i k)) :=
  arc D i k+atom D (edgeOfAdjacent chord)

private theorem arc_support (i : Fin D.B) (k : ℕ) (e : Edge D.center)
    (outside : ¬e.val⊆vertices D i k) : arc D i k e=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have sub : vertices D i k⊆vertices D i (k+1) :=
      Finset.image_subset_image (Finset.range_mono (by omega))
    have old:=ih (fun es=>outside (es.trans sub))
    have ne : e≠edgeOfAdjacent (boundary_adj D i k) := by
      rintro rfl
      apply outside
      apply Finset.insert_subset _ (Finset.singleton_subset_iff.mpr _)
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    simp [arc,old,atom,ne]

include C in
/-- The given physical chord closes the forward owner arc. Its mod-two
filling uses only actual faces whose vertices lie in those at most five
original labels. This also covers arcs crossing the chosen origin. -/
theorem actual_filling (i : Fin D.B) (k : ℕ) (short : k≤4)
    (chord : VoronoiAdjacent D.center (site D i 0) (site D i k)) :
    ∃ a : D.Face→ZMod 2,(∑ f,a f • faceBoundary f)=pocket D i k chord ∧
      ∀ f,a f≠0 → f.val⊆vertices D i k := by
  apply exists_filling D C (S:=vertices D i k)
  · have bound : (vertices D i k).card≤(Finset.range (k+1)).card := Finset.card_image_le
    rw [Finset.card_range] at bound; have := C.six_le; omega
  · intro v hv
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
    exact D.boundary.owner_boundary _
  · rw [pocket,map_add,arc_boundary,incidence_atom]
    funext v
    simp only [Pi.add_apply,Pi.zero_apply,DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data.add_self]
  · intro e he
    have ne : e≠edgeOfAdjacent chord := by
      rintro rfl
      apply he
      apply Finset.insert_subset _ (Finset.singleton_subset_iff.mpr _)
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    simp only [pocket,Pi.add_apply,arc_support D i k e he,atom,ite_eq_right ne,add_zero]


theorem step_val (i : Fin D.B) (k : ℕ) :
    (D.boundary.next^[k] i).val=(i.val+k)%D.B := by
  have E : D.boundary.next=(finRotate D.B : Fin D.B→Fin D.B) := funext (DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)
  rw [E,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]

private theorem index_inj (hb : D.B=15 ∨ D.B=16) (i : Fin D.B) {j k : ℕ} (hj : j≤4) (hk : k≤4)
    (eq : site D i j=site D i k) : j=k := by
  have same:=congrArg Fin.val (D.owner_injective eq)
  change (D.boundary.next^[j] i).val=(D.boundary.next^[k] i).val at same
  rw [step_val,step_val] at same
  let x := i.val
  have bound : x < D.B := i.isLt
  change (x + j) % D.B = (x + k) % D.B at same
  rcases hb with h | h <;> rw [h] at same bound <;> omega

private theorem arc_at_start (hb : D.B=15 ∨ D.B=16) (i : Fin D.B) (e : Edge D.center)
    (touches : site D i 0∈e.val) {k : ℕ} (hk : 1≤k) (lim : k≤4) :
    arc D i k e=atom D (edgeOfAdjacent (boundary_adj D i 0)) e := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases kz : k=0
    · subst k;simp [arc]
    · have ne : e≠edgeOfAdjacent (boundary_adj D i k) := by
        rintro rfl
        change site D i 0∈({site D i k,site D i (k+1)} : Finset (Fin D.m)) at touches
        rcases Finset.mem_insert.mp touches with l|r
        · have H:=index_inj D hb i (by omega) (by omega) l;omega
        · have H:=index_inj D hb i (by omega) lim (Finset.mem_singleton.mp r);omega
      rw [arc,Pi.add_apply,show atom D (edgeOfAdjacent (boundary_adj D i k)) e=0 from ite_eq_right ne,add_zero]
      exact ih (by omega) (by omega)

private def selected (a : D.Face→ZMod 2) := Finset.univ.filter (fun f=>a f≠0)

private theorem unmatched_nonzero (a : D.Face→ZMod 2) {x y : Fin D.m}
    (bd : (x,y)∈DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (selected D a) (sides D))
    (adj : VoronoiAdjacent D.center x y) : edgeCoefficient a (edgeOfAdjacent adj)≠0 := by
  obtain ⟨edge,norev⟩:=Finset.mem_filter.mp bd
  obtain ⟨f,selectedf,df⟩:=Finset.mem_biUnion.mp edge
  have n:= (Finset.mem_filter.mp selectedf).2
  have iff (g : D.Face) : touch g (edgeOfAdjacent adj) ↔ x∈g.val ∧ y∈g.val := by
    simp [touch,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  obtain ⟨_,_,xf,yf,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover f df
  rw [edgeCoefficient_eq_filter,Finset.sum_eq_single_of_mem f
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(iff f).mpr ⟨xf,yf⟩⟩)]
  · exact n
  · intro g gm ne
    by_contra nonzero
    obtain ⟨xg,yg⟩:=(iff g).mp (Finset.mem_filter.mp gm).2
    have direction:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center) (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle g)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover g) x y).mpr
      ⟨adj.1,by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices];exact xg,
        by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices];exact yg⟩
    rcases direction with same|reverse
    · exact ne (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover g f _ same df)
    · exact norev (Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero⟩,reverse⟩)

include C in
/-- A retained shell face cannot carry the backwards chord of the short owner
pocket. The first exterior edge leaves the start, so balance forces an incoming
edge there. The only other boundary edge of the filling at the start is the
chord, and its selected face has only owners. -/
theorem no_backward (hb : D.B=15 ∨ D.B=16) (i : Fin D.B) (k : ℕ) (two : 2≤k) (short : k≤4)
    (f : D.Face) (shell : ∃ v∈f.val,v∉unitBoundaryCells D.center)
    (reverse : (site D i k,site D i 0)∈sides D f) : False := by
  let x:=site D i 0
  let y:=site D i 1
  let z:=site D i k
  let E:=sides D
  obtain ⟨_,_,zf,xf,zx,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover f reverse
  let chord : VoronoiAdjacent D.center x z :=
    ⟨zx.symm,D.witness f,D.witness_nearest f xf,D.witness_nearest f zf⟩
  let first:=boundary_adj D i 0
  obtain ⟨a,fill,support⟩:=actual_filling D C i k short chord
  let F:=selected D a
  let B:=DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges F E
  have outer (v : Fin D.m) (m : v∈vertices D i k) : v∈unitBoundaryCells D.center := by
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m
    exact D.boundary.owner_boundary _
  have fzero : a f=0 := by
    by_contra nz
    obtain ⟨v,mem,interior⟩:=shell
    exact interior (outer v (support f nz mem))
  have neq_chord : edgeOfAdjacent first≠edgeOfAdjacent chord := by
    intro eq
    have ym : y∈(edgeOfAdjacent chord).val := eq ▸ (by
      change y∈({x,y}:Finset (Fin D.m));simp)
    change y∈({x,z}:Finset (Fin D.m)) at ym
    rcases Finset.mem_insert.mp ym with eq|eq
    · exact first.1 eq.symm
    · have val:=index_inj D hb i (by decide : 1≤4) short (Finset.mem_singleton.mp eq);omega
  have start_first : x∈(edgeOfAdjacent first).val := by change x∈({x,y}:Finset (Fin D.m));simp
  have first_one : edgeCoefficient a (edgeOfAdjacent first)=1 := by
    rw [edgeCoefficient_of_filling a _ fill]
    simp only [pocket,Pi.add_apply,arc_at_start D hb i _ start_first (by omega : 1≤k) short,
      atom,ite_true,ite_eq_right neq_chord,add_zero]
  have full : (x,y)∈DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) E := by
    rw [show DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) E=
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary from DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer
        D.boundary D.normalizedCover D.rho_half]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have nofull := (Finset.mem_filter.mp full).2
  have xy : (x,y)∈B := by
    have nonempty : ∃ g : D.Face,touch g (edgeOfAdjacent first) ∧ a g≠0 := by
      by_contra! none
      have Z : edgeCoefficient a (edgeOfAdjacent first)=0 := by
        rw [edgeCoefficient_eq_filter]
        exact Finset.sum_eq_zero (fun g hg=>none g (Finset.mem_filter.mp hg).2)
      rw [Z] at first_one;exact zero_ne_one first_one
    obtain ⟨g,inc,nz⟩:=nonempty
    have xg : x∈g.val := inc start_first
    have yg : y∈g.val := inc (by change y∈({x,y}:Finset (Fin D.m));simp)
    have dir : (x,y)∈E g := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half i g xg yg
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩,dir⟩,?_⟩
    intro rev
    obtain ⟨t,_,tr⟩:=Finset.mem_biUnion.mp rev
    exact nofull (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,tr⟩)
  have balanced:=DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges_balanced F E
    (fun g _=>DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.positive_edges_balanced D.normalizedCover g)
    (fun g _ t _ e eg et=>DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover g t e eg et)
  have outpos : 0<(DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.outgoing B x).card :=
    Finset.card_pos.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨xy,rfl⟩⟩
  have ipos : 0<(DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.incoming B x).card := (balanced x) ▸ outpos
  obtain ⟨⟨w,v⟩,wm⟩:=Finset.card_pos.mp ipos
  obtain ⟨wx,rfl⟩:=Finset.mem_filter.mp wm
  obtain ⟨g,gs,dir⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp wx).1
  obtain ⟨_,_,wg,xg,wn,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover g dir
  let adj : VoronoiAdjacent D.center w x := ⟨wn,D.witness g,D.witness_nearest g wg,D.witness_nearest g xg⟩
  have nz:=unmatched_nonzero D a wx adj
  rw [edgeCoefficient_of_filling a _ fill] at nz
  have start : x∈(edgeOfAdjacent adj).val := by change x∈({w,x}:Finset (Fin D.m));simp
  have either : edgeOfAdjacent adj=edgeOfAdjacent first ∨ edgeOfAdjacent adj=edgeOfAdjacent chord := by
    by_contra! both
    apply nz
    simp only [pocket,Pi.add_apply,arc_at_start D hb i _ start (by omega : 1≤k) short,
      atom,ite_eq_right both.1,ite_eq_right both.2,add_zero]
  have member : w∈(edgeOfAdjacent adj).val := by change w∈({w,x}:Finset (Fin D.m));simp
  rcases either with eq|eq
  · rw [eq] at member
    change w∈({x,y}:Finset (Fin D.m)) at member
    have wy : w=y := Finset.mem_singleton.mp ((Finset.mem_insert.mp member).resolve_left wn)
    rw [wy] at dir
    exact nofull (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,dir⟩)
  · rw [eq] at member
    change w∈({x,z}:Finset (Fin D.m)) at member
    have wz : w=z := Finset.mem_singleton.mp ((Finset.mem_insert.mp member).resolve_left wn)
    rw [wz] at dir
    have same:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover g f _ dir reverse
    exact (Finset.mem_filter.mp gs).2 (by rw [same];exact fzero)

/-- A two-step chord cuts off the three original owners of the actual ear. -/
theorem two_face (i : Fin D.B)
    (chord : VoronoiAdjacent D.center (site D i 0) (site D i 2)) :
    ∃ f : D.Face,f.val={site D i 0,site D i 1,site D i 2} := by
  have count := D.boundary.seven_le_count D.normalizedCover D.rho_half
  have enough : 4≤D.boundary.count := by omega
  obtain ⟨ear,_,_,owners,_,_⟩:=DiskCovering.Geometry.CentralPatch.ShortPocketModTwo.original_ear_fill D.boundary
    D.normalizedCover D.rho_half D.normalizedCover D.prepared.private_points enough i chord.symm
  exact ⟨ear,owners⟩

end
end DiskCovering.N24.Lower.Geometry.GuardPocket
