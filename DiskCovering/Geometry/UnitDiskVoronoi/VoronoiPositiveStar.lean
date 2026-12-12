module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiSpokeBudget



@[expose] public section

/-!
The actual complete interior star has angle exactly 2π.  A positive
successor is obtained at each real neighbour from the two faces of its
interior edge.  The two faces cannot orient that edge in the same direction.
A finite positive successor cycle uses distinct original faces, so its
angle sum is at least 2π and is bounded by the full nonnegative face sum.
It is unnecessary to assume or prove that the chosen cycle spans the star.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open DiskCovering.Geometry.Basic (cross vsub)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Basic.VectorAngle
open FiniteComplex.FiniteLinkEuler Function
open scoped BigOperators Classical
noncomputable section

theorem triangle_out_unique {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {t : Triangle V} (ht : t.Valid G)
    {z a b : V} (ha : (z,a)∈directedEdges t) (hb : (z,b)∈directedEdges t) : a=b := by
  have hab:=ht.1.ne
  have hbc:=ht.2.1.ne
  have hca:=ht.2.2.ne
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at ha hb
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases hb with ⟨he,hb⟩ | ⟨he,hb⟩ | ⟨he,hb⟩
  all_goals simp_all

theorem faceAngle_eq_of_vertices {n : ℕ} {c : Fin n→Point} {z a b : Fin n}
    (f : IncidentFace c z) (_ha : a≠z) (_hb : b≠z) (_hab : a≠b)
    (hf : f.val.val={z,a,b}) :
    faceAngle f=angle (vsub (c a) (c z)) (vsub (c b) (c z)) := by
  have h₀ : other f 0=a ∨ other f 0=b := by
    have hm:=other_mem f 0
    rw [hf] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.resolve_left (other_ne f 0)
  have h₁ : other f 1=a ∨ other f 1=b := by
    have hm:=other_mem f 1
    rw [hf] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.resolve_left (other_ne f 1)
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact False.elim (other_distinct f (h₀.trans h₁.symm))
  · simp only [faceAngle,ray₀,ray₁,h₀,h₁]
  · simp only [faceAngle,ray₀,ray₁,h₀,h₁,angle_symm]
  · exact False.elim (other_distinct f (h₀.trans h₁.symm))

theorem outgoing_face {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z∉unitBoundaryCells c)
    (v : Neighbor c z) :
    ∃ f : VoronoiFace c,(z,v.val)∈directedEdges (positiveTriangle f) := by
  obtain ⟨f,hfz,hfv⟩:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face h hz
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr v.property)
  have hf := (directed_or_swap_iff (siteGraph c) (positiveTriangle f)
    (positiveTriangle_valid h f) z v.val).mpr
      ⟨v.property.1,by simpa only [positiveTriangle_vertices] using hfz,
        by simpa only [positiveTriangle_vertices] using hfv⟩
  rcases hf with hf | hf
  · exact ⟨f,hf⟩
  · obtain ⟨g,hgf,hgz,hgv⟩:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face h hz
      f hfz hfv v.property.1
    have hg := (directed_or_swap_iff (siteGraph c) (positiveTriangle g)
      (positiveTriangle_valid h g) z v.val).mpr
        ⟨v.property.1,by simpa only [positiveTriangle_vertices] using hgz,
          by simpa only [positiveTriangle_vertices] using hgv⟩
    rcases hg with hg | hg
    · exact ⟨g,hg⟩
    · exact False.elim (hgf (directed_edge_unique h g f (v.val,z) hg hf))

structure Step {n : ℕ} (c : Fin n→Point) (z : Fin n) (v : Neighbor c z) where
  next : Neighbor c z
  face : IncidentFace c z
  radial_edge : (z,v.val)∈directedEdges (positiveTriangle face.val)
  complete_faces : face.val.val={z,v.val,next.val}
  positive : 0<cross (vsub (c v.val) (c z)) (vsub (c next.val) (c z))
  angle_eq : faceAngle face=angle (vsub (c v.val) (c z)) (vsub (c next.val) (c z))

theorem exists_step {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z∉unitBoundaryCells c)
    (v : Neighbor c z) : Nonempty (Step c z v) := by
  obtain ⟨f,hf⟩:=outgoing_face h hz v
  obtain ⟨d,hdf,hzf,hvf,hzv,hvd,hzd,hpos⟩:=directed_edge_owners h f hf
  let w : Neighbor c z:=⟨d,hzd,f.witness,
    f.witness_mem h.no_three_collinear z hzf,
    f.witness_mem h.no_three_collinear d hdf⟩
  let ff : IncidentFace c z:=⟨f,hzf⟩
  have heq : ff.val.val={z,v.val,w.val} :=
    face_vertices_of_three h f hzv hzd hvd hzf hvf hdf
  refine ⟨⟨w,ff,hf,heq,?_,?_⟩⟩
  · exact hpos
  · exact faceAngle_eq_of_vertices ff hzv.symm hzd.symm hvd heq

def step {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z∉unitBoundaryCells c)
    (v : Neighbor c z) : Step c z v := Classical.choice (exists_step h hz v)

theorem step_face_injective {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z∉unitBoundaryCells c) :
    Function.Injective (fun v : Neighbor c z => (step h hz v).face) := by
  intro a b hab
  apply Subtype.ext
  have hb : (z,b.val)∈directedEdges (positiveTriangle (step h hz a).face.val) := by
    dsimp only at hab
    rw [hab]
    exact (step h hz b).radial_edge
  exact triangle_out_unique (positiveTriangle_valid h (step h hz a).face.val)
    (step h hz a).radial_edge hb

theorem angle_sum_ge_two_pi {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z∉unitBoundaryCells c) :
    2*Real.pi≤∑ f : IncidentFace c z,faceAngle f := by
  let N:=Neighbor c z
  obtain ⟨xs,_,hlen,_,_,_⟩:=exists_ordered_internal_link h hz
  have hxs : xs≠[] := by intro he; simp [he] at hlen
  let : Nonempty N:=⟨xs.head hxs⟩
  let next : N→N:=fun v => (step h hz v).next
  obtain ⟨x,hx⟩:=FiniteComplex.FiniteDirectedCycles.finite_successor_has_periodic_point next
  let k:=minimalPeriod next x
  have hk : 0<k := minimalPeriod_pos_of_mem_periodicPts hx
  let q : Fin k→N:=fun i => next^[i.val] x
  have hq : Function.Injective q := by
    intro i j hij
    apply Fin.ext
    exact iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij
  let face : Fin k→IncidentFace c z:=fun i => (step h hz (q i)).face
  have hf : Function.Injective face := (step_face_injective h hz).comp hq
  let u : ℕ→Point:=fun m => vsub (c (next^[m] x).val) (c z)
  have hclose : u k=u 0 := by
    have he : next^[k] x=x := iterate_minimalPeriod
    simp [u,he]
  have hcross : ∀ i,i<k→0<cross (u i) (u (i+1)) := by
    intro i hi
    simpa only [u,iterate_succ_apply',next] using (step h hz (next^[i] x)).positive
  have hcycle:=Rod.PositiveCycle.angle_sum_ge_two_pi hk u hclose hcross
  have htotal : Rod.PositiveCycle.total u k=∑ i : Fin k,faceAngle (face i) := by
    symm
    calc
      _ = ∑ i : Fin k,angle (u i.val) (u (i.val+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [face,q,u,iterate_succ_apply',next] using (step h hz (q i)).angle_eq
      _ = _ := Fin.sum_univ_eq_sum_range (fun i => angle (u i) (u (i+1))) k
  have hsub : (∑ i : Fin k,faceAngle (face i))≤∑ f : IncidentFace c z,faceAngle f := by
    rw [←Finset.sum_image hf.injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro f hf hnot
    exact (angle_mem_Icc (ray₀ f) (ray₁ f)).1
  rw [htotal] at hcycle
  exact hcycle.trans hsub

theorem angle_sum_eq_two_pi {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z∉unitBoundaryCells c) :
    (∑ f : IncidentFace c z,faceAngle f)=2*Real.pi :=
  le_antisymm (angle_budget h z) (angle_sum_ge_two_pi h hz)

/-- The original complete-star spoke resource with no angle-sum input. -/
theorem spoke_budget {n : ℕ} {c : Fin n→Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (hz : z∉unitBoundaryCells c) :
    (∑ j : Neighbor c z,Basic.TriangleChordAngles.phase U (c z) (c j.val))≤
      ((Fintype.card (IncidentFace c z):ℝ)-2)/2 :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiSpokeBudget.spoke_budget_of_angle_lower h hU hrU hz (angle_sum_ge_two_pi h hz)


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
