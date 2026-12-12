module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Physical
public import DiskCovering.N30.Lower.Classification.ShortCapsInterior

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.N30.Lower.Classification.ShortSeparator hiding Bridge no_jump short_span endpoint_angle
open DiskCovering.N30.Lower.Classification.ShortCaps hiding capChain capFaces cap_edge cap_closed unique_filling coefficients capRim cap_rim_support arc_on_cap
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure Cut (i j : Fin D.B) extends Chain D i j where
  p_inside : p∈D.interiorSites
  s_inside : s∈D.interiorSites

def capChain {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) : Edge D.center→ZMod 2 :=
  arcChain D i k + atom (edgeOfAdjacent P.right.symm) + atom (edgeOfAdjacent P.middle.symm) + atom (edgeOfAdjacent P.left.symm)

theorem cap_closed {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (capChain D P)=0 := by
  simp only [capChain,map_add,arc_incidence,incidence_atom]
  funext v
  change (((_+_)+(_+_))+(_+_))+(_+_)=(0:ZMod 2)
  rw [cancel_middle,cancel_middle,cancel_middle,zmodTwo_add_self]

theorem unique_filling {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) :
    ∃! a : D.Face→ZMod 2,(∑ f,a f • faceBoundary f)=capChain D P :=
  existsUnique_actual_filling D.normalizedCover _ (cap_closed D P)

def coefficients {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) : D.Face→ZMod 2 :=
  Classical.choose (unique_filling D P).exists

def capFaces {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) : Finset D.Face :=
  Finset.univ.filter fun f=>coefficients D P f≠0

theorem cap_edge {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) (e : Edge D.center) :
    edgeCoefficient (coefficients D P) e=capChain D P e :=
  edgeCoefficient_of_filling _ _ (Classical.choose_spec (unique_filling D P).exists) e

def capRim {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) :=
  boundaryEdges (capFaces D P) (fun f=>directedEdges (positiveTriangle f))

theorem outer_not_inner {x : Fin D.m} (hx : x∈D.interiorSites) (t : Fin D.B) : x∉(outerRod D t).val := by
  intro h
  rcases Finset.mem_insert.mp h with u|v
  · exact nonowner_ne D hx _ u
  · exact nonowner_ne D hx _ (Finset.mem_singleton.mp v)

theorem outer_zero {i : Fin D.B} {k : ℕ} {x : Fin D.m} (hx : x∈D.interiorSites) {e : Edge D.center} (xe : x∈e.val) :
    arcChain D i k e=0 := by
  have ne (t : ℕ) : e≠outerRod D (path D i t):=fun eq=>outer_not_inner D hx _ (eq ▸ xe)
  simp [arcChain,Finset.sum_apply,atom,ne]

theorem cap_outer_value {i : Fin D.B} {k : ℕ} (hk : k≤D.B)
    (P : Cut D i (path D i k)) (t : Fin D.B) :
    capChain D P (outerRod D t)=if t∈steps D i k then 1 else 0 := by
  have bad {x : Fin D.m} (hx : x∈D.interiorSites) {e : Edge D.center} (xe : x∈e.val) :
      outerRod D t≠e:=fun eq=>outer_not_inner D hx t (eq.symm ▸ xe)
  have hl : outerRod D t≠edgeOfAdjacent P.left.symm:=bad P.p_inside (by simp [edgeOfAdjacent])
  have hm : outerRod D t≠edgeOfAdjacent P.middle.symm:=bad P.s_inside (by simp [edgeOfAdjacent])
  have hr : outerRod D t≠edgeOfAdjacent P.right.symm:=bad P.s_inside (by simp [edgeOfAdjacent])
  simp [capChain,arc_value D i hk,atom,hl,hm,hr,(outerRod_injective D).eq_iff]

/-- The original outer face on every short-arc edge belongs to the selected cap filling. -/
theorem arc_on_cap {i : Fin D.B} {k : ℕ} (hk : k ≤ D.B)
    (P : Cut D i (path D i k)) {t : Fin D.B} (ht : t ∈ steps D i k) :
    outerPair D t ∈ capRim D P := by
  let e := outerRod D t
  let a := D.boundary.owner t
  let b := D.boundary.owner (D.boundary.next t)
  obtain ⟨f,hf⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half t
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover f hf
  have htf : touch f e := by
    change ({a,b} : Finset (Fin D.m)) ⊆ f.val
    exact Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
  have hsing : (Finset.univ.filter (fun g : D.Face => touch g e)) = {f} := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hg
      apply DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover hab
        (D.boundary.switch_unit t) (D.boundary.switch_cells t).1 (D.boundary.switch_cells t).2
      · exact hg (by simp [e,outerRod,edgeOfAdjacent])
      · exact hg (by simp [e,outerRod,edgeOfAdjacent])
      · exact ha
      · exact hb
    · rintro rfl
      exact htf
  have hcoef := cap_edge D P e
  rw [edgeCoefficient_eq_filter,hsing,Finset.sum_singleton,cap_outer_value D hk P t,ite_eq_left ht] at hcoef
  have hfmem : f ∈ capFaces D P := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by rw [hcoef]; decide⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨f,hfmem,hf⟩,?_⟩
  intro he
  obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp (all_outer D t)).2
    (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hg⟩)

/-- An unpaired directed cap edge has nonzero F₂ coefficient in the geometric two-rod cycle. -/
private theorem rim_nonzero {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    {a b : Fin D.m} (hrim : (a,b)∈capRim D P) :
    ∃ h : VoronoiAdjacent D.center a b, capChain D P (edgeOfAdjacent h) ≠ 0 := by
  obtain ⟨hdir,hrev⟩ := Finset.mem_filter.mp hrim
  obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp hdir
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover f hfe
  let h : VoronoiAdjacent D.center a b := ⟨hab,f.witness,
    f.witness_mem D.normalizedCover.no_three_collinear a ha,
    f.witness_mem D.normalizedCover.no_three_collinear b hb⟩
  let e := edgeOfAdjacent h
  let F := Finset.univ.filter (fun g : D.Face => touch g e)
  have hfin : f∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩⟩
  have heq : (∑ g∈F,coefficients D P g) = coefficients D P f := by
    apply Finset.sum_eq_single_of_mem f hfin
    intro g hg hgf
    by_contra hnon
    have hgcap : g∈capFaces D P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnon⟩
    have hge := (Finset.mem_filter.mp hg).2
    have hga : a∈g.val := hge (by simp [e,edgeOfAdjacent])
    have hgb : b∈g.val := hge (by simp [e,edgeOfAdjacent])
    have hh := (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover g) a b).mpr
      ⟨hab,positiveTriangle_vertices g ▸ hga,positiveTriangle_vertices g ▸ hgb⟩
    rcases hh with hh | hh
    · exact hgf (directed_edge_unique D.normalizedCover g f (a,b) hh hfe)
    · exact hrev (Finset.mem_biUnion.mpr ⟨g,hgcap,hh⟩)
  refine ⟨h,?_⟩
  rw [← cap_edge D P,edgeCoefficient_eq_filter]
  change (∑ g∈F,coefficients D P g) ≠ 0
  rw [heq]
  exact (Finset.mem_filter.mp hf).2

private theorem other_rim {i : Fin D.B} {k : ℕ} (hk : k≤D.B) (P : Cut D i (path D i k))
    {a b : Fin D.m} (h : (a,b)∈capRim D P) (outside : (a,b)∉(steps D i k).image (outerPair D)) :
    ((a,b)=(P.p,D.boundary.owner i) ∨ (a,b)=(D.boundary.owner i,P.p)) ∨
    ((a,b)=(P.s,P.p) ∨ (a,b)=(P.p,P.s)) ∨
    ((a,b)=(D.boundary.owner (path D i k),P.s) ∨ (a,b)=(P.s,D.boundary.owner (path D i k))) := by
  obtain ⟨e,he⟩:=rim_nonzero D P h
  by_cases hl : edgeOfAdjacent e=edgeOfAdjacent P.left.symm
  · exact Or.inl (unordered_pair D e.1 (congrArg Subtype.val hl))
  by_cases hm : edgeOfAdjacent e=edgeOfAdjacent P.middle.symm
  · exact Or.inr (Or.inl (unordered_pair D e.1 (congrArg Subtype.val hm)))
  by_cases hr : edgeOfAdjacent e=edgeOfAdjacent P.right.symm
  · exact Or.inr (Or.inr (unordered_pair D e.1 (congrArg Subtype.val hr)))
  simp only [capChain, Pi.add_apply, atom, ite_eq_right hr, ite_eq_right hl,
    ite_eq_right hm, add_zero, arc_value D i hk] at he
  obtain ⟨t,ht,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero he
  have eq : edgeOfAdjacent e=outerRod D t:=by by_contra no; exact ne (ite_eq_right no)
  rcases unordered_pair D e.1 (congrArg Subtype.val eq) with yes|rev
  · exact (outside (Finset.mem_image.mpr ⟨t,ht,yes.symm⟩)).elim
  · obtain ⟨f,_,hf⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
    have hf' : (outerPair D t).swap ∈ directedEdges (positiveTriangle f) := by
      change (D.boundary.owner (D.boundary.next t), D.boundary.owner t) ∈ _
      rw [←rev]
      exact hf
    exact ((Finset.mem_filter.mp (all_outer D t)).2
      (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, hf'⟩)).elim

theorem stokes {i : Fin D.B} {k : ℕ} (hk : k≤D.B) (P : Cut D i (path D i k))
    (w : Fin D.m × Fin D.m→ℝ) (skew : ∀ a b,w (a,b)+w (b,a)=0)
    (L : w (D.boundary.owner i,P.p)=0) (M : w (P.p,P.s)=0) (Rr : w (P.s,D.boundary.owner (path D i k))=0) :
    (∑ f∈capFaces D P, ∑ e∈directedEdges (positiveTriangle f),w e)=∑ t∈steps D i k,w (outerPair D t) := by
  let T:=(steps D i k).image (outerPair D)
  have sub : T⊆capRim D P:=by
    intro e he; obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp he; exact arc_on_cap D hk P ht
  have z (e : Fin D.m × Fin D.m) (he : e∈capRim D P) (ne : e∉T) : w e=0:=by
    obtain ⟨a,b⟩:=e
    rcases other_rim D hk P he ne with (eq|eq)|(eq|eq)|(eq|eq)
    all_goals rw [eq]
    all_goals first | assumption | linarith only [L,skew (D.boundary.owner i) P.p] |
      linarith only [M,skew P.p P.s] | linarith only [Rr,skew P.s (D.boundary.owner (path D i k))]
  calc
    _ = ∑ e∈capRim D P,w e:=sum_faces_eq_boundary _ _ w
      (fun f _ g _ e hf hg=>directed_edge_unique D.normalizedCover f g e hf hg) (fun e _=>skew e.1 e.2)
    _ = ∑ e∈T,w e:=(Finset.sum_subset sub z).symm
    _ = _:=Finset.sum_image (outerPair_injective D).injOn

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
