module

public import DiskCovering.N29.Lower.B18.FanGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch diskEdges dist_le_length_sub normalized_edges ownerShell positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (mem_neighbors neighbors shell)
open Geometry.Rod (orient)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Set
open scoped BigOperators Classical
noncomputable section

/-- Closed-limit star area for a fixed original family of labelled faces.
This keeps the separate physical coordinates of the centre and both
endpoints; the actual degree is read from the frozen weak-edge set. -/
theorem original_ten_area {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (x : Fin n) (a b : Fin m→Fin n)
    (interior : x∉positiveOwners d) (degree : (neighbors D.labels.1 x).card=10)
    (faces : ∀ i,({x,a i,b i}:Finset (Fin n))∈D.labels.1)
    (nodup : Function.Injective (fun i => ({x,a i,b i}:Finset (Fin n)))) :
    (∑ i,|orient (d x) (d (a i)) (d (b i))|)≤2*(266/25)*r^2 := by
  let X := {z : (Fin n→Point) × ℝ |
    (∑ i,|orient (z.1 x) (z.1 (a i)) (z.1 (b i))|)≤2*(266/25)*z.2^2}
  have closed : IsClosed X := isClosed_le (by fun_prop [orient,cross,Geometry.Basic.vsub]) (by fun_prop)
  change (d,r)∈X
  apply closed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨ε,h₀,hε,e,C,ha,hρ,hF,_⟩ := D.incidences.recurs (δ/4) (by positivity)
  refine ⟨(e,r+2*ε),?_,?_⟩
  · let f (i : Fin m) : IncidentFace e x :=
      ⟨⟨{x,a i,b i},by rw [hF]; exact faces i⟩,by simp⟩
    have inj : Function.Injective f := fun i j h => nodup (congrArg (fun z : IncidentFace e x => z.val.val) h)
    have size : Fintype.card (IncidentFace e x)=10 := by
      rw [incident_card_eq_neighbor_card ha.normalized (by simpa only [ha.boundary_labels] using interior),←degree]
      congr 1; ext i
      rw [Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors,mem_neighbors,←hF,normalized_edges C ha.normalized hρ]
      exact (pair_mem_voronoiEdges_iff e x i).symm
    have faceValue (i : Fin m) : |orient (e x) (e (a i)) (e (b i))|=DiskCovering.N29.Lower.Classification.FifteenStar.flux e (f i).val := by
      let t := positiveTriangle (f i).val
      have ht := positiveTriangle_valid ha.normalized (f i).val
      have hv : t.vertices={x,a i,b i} := positiveTriangle_vertices (f i).val
      have hs := DiskCovering.N29.Lower.Classification.FifteenStar.reorder e (hv ▸ (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] : t.a∈t.vertices))
        (hv ▸ (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] : t.b∈t.vertices))
        (hv ▸ (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] : t.c∈t.vertices)) ht.1.1 ht.2.1.1 ht.2.2.1
      rw [DiskCovering.N29.Lower.Classification.FifteenStar.flux_orientation ha.normalized]
      apply (sq_eq_sq₀ (abs_nonneg _) (positiveTriangle_positive ha.normalized (f i).val).le).mp
      rw [sq_abs]; exact hs.symm
    change (∑ i,|orient (e x) (e (a i)) (e (b i))|)≤2*(266/25)*(r+2*ε)^2
    simp_rw [faceValue]
    calc
      _ = ∑ z ∈ Finset.univ.image f,DiskCovering.N29.Lower.Classification.FifteenStar.flux e z.val := (Finset.sum_image inj.injOn).symm
      _ ≤ ∑ z : IncidentFace e x,DiskCovering.N29.Lower.Classification.FifteenStar.flux e z.val :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => by
          rw [DiskCovering.N29.Lower.Classification.FifteenStar.flux_orientation ha.normalized]; exact (positiveTriangle_positive ha.normalized z.val).le)
      _ ≤ _ := ten_face_area ha.normalized size
  · rw [Prod.dist_eq,max_lt_iff]
    refine ⟨(dist_pi_lt_iff hδ).mpr (fun i => (dist_le_length_sub _ _).trans_lt (by linarith [ha.moved i])),?_⟩
    change dist r (r+2*ε)<δ
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith

/-- The cyclic cross-sum is bounded by the absolute areas of these same
triangles, irrespective of negative signed shell increments. -/
theorem original_ten_flux {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (x : Fin n) (v : Fin m→Fin n)
    (interior : x∉positiveOwners d) (degree : (neighbors D.labels.1 x).card=10)
    (faces : ∀ i,({x,v i,v (finRotate m i)}:Finset (Fin n))∈D.labels.1)
    (nodup : Function.Injective (fun i => ({x,v i,v (finRotate m i)}:Finset (Fin n)))) :
    (∑ i,cross (d (v i)) (d (v (finRotate m i))))≤2*(266/25)*r^2 := by
  have he (i : Fin m) : orient (d x) (d (v i)) (d (v (finRotate m i))) =
      cross (d (v i)) (d (v (finRotate m i))) + cross (d x) (d (v i))-cross (d x) (d (v (finRotate m i))) := by
    dsimp [orient,cross,Geometry.Basic.vsub]; ring
  have rot := Equiv.sum_comp (finRotate m) (fun i => cross (d x) (d (v i)))
  have total : (∑ i,orient (d x) (d (v i)) (d (v (finRotate m i)))) =
      ∑ i,cross (d (v i)) (d (v (finRotate m i))) := by
    simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,rot,add_sub_cancel_right]
  rw [← total]
  exact (Finset.sum_le_sum (fun _ _ => le_abs_self _)).trans
    (original_ten_area D x v (fun i => v (finRotate m i)) interior degree faces nodup)

open Geometry.Rod.TwoLayerBoundaryCount

/-- A maximum-degree original ten-star needs no extra face enumeration
or area assumption. All shell vertices and the successor are those of P. -/
theorem ten_star_flux {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10)
    {x : Fin n} (hx : x∈Q \ shell Q (positiveOwners d) D.labels.1)
    (degree : (neighbors D.labels.1 x).card=10) :
    (∑ i,cross (d (P.vertices i)) (d (P.vertices (finRotate P.size i))))≤2*(266/25)*r^2 := by
  obtain ⟨j,hj,_,star⟩ := ten_star D A L W hu hn hb P hs
  have same : x=j := Finset.mem_singleton.mp (hj ▸ hx)
  subst j
  have hx' := Finset.mem_sdiff.mp hx
  have xv (i : Fin P.size) : P.vertices i≠x := by
    intro h
    apply hx'.2
    rw [←h]
    change P.vertices i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←P.vertex_set]
    exact Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)
  apply original_ten_flux D x P.vertices (Finset.disjoint_left.mp A.nonowners hx'.1) degree
  · intro i
    exact (Finset.mem_filter.mp ((star degree).2.1 ▸
      Finset.mem_image_of_mem (insideFace P x) (Finset.mem_univ i))).1
  · exact insideFace_injective P hs xv

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
