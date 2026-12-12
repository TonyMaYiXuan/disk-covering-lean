module

public import DiskCovering.N30.Lower.B17.K11.Star.Polygon
public import DiskCovering.N30.Lower.B16.StarFaceGeometry

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.Basic.VectorAngle Function Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {c : Fin n→Point} {r : ℝ} (h : NormalizedCover c r)
variable {z : Fin n} (hz : z∉unitBoundaryCells c)

structure Circuit (c : Fin n→Point) (z : Fin n) where
  size : ℕ
  vertex : Fin size→Neighbor c z
  faces : Fin size ≃ IncidentFace c z
  corners : ∀i,(faces i).val.val={z,(vertex i).val,(vertex (finRotate size i)).val}
  positive : ∀i,0<orient (c z) (c (vertex i).val) (c (vertex (finRotate size i)).val)

include h hz in
theorem full_cycle : Nonempty (Circuit c z):=by
  let N:=Neighbor c z
  obtain ⟨xs,_,len,_,_,_⟩:=exists_ordered_internal_link h hz
  have nonempty : xs≠[]:=by intro e;simp [e] at len
  let : Nonempty N := ⟨xs.head nonempty⟩
  let next : N→N:=fun v=>(step h hz v).next
  obtain ⟨x,hx⟩:=Geometry.FiniteComplex.FiniteDirectedCycles.finite_successor_has_periodic_point next
  let m:=minimalPeriod next x
  have pos : 0<m:=minimalPeriod_pos_of_mem_periodicPts hx
  let v (i : Fin m) : N:=next^[i.val] x
  have distinct : Function.Injective v:=fun i j e=>Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt e)
  have successor (i : Fin m) : v (finRotate m i)=next (v i):=by
    change next^[(finRotate m i).val] x=_
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    calc next^[(i.val+1)%m] x=next^[i.val+1] x:=iterate_mod_minimalPeriod_eq
         _=next (v i):=iterate_succ_apply' _ _ _
  let f (i : Fin m):=(step h hz (v i)).face
  have inj : Function.Injective f:=(step_face_injective h hz).comp distinct
  let u (t : ℕ):=vsub (c (next^[t] x).val) (c z)
  have close : u m=u 0:=by
    have periodic : next^[m] x=x:=by simp [m]
    simp [u,periodic]
  have crossPos : ∀i,i<m→0<cross (u i) (u (i+1)):=by
    intro i _
    simpa only [u,iterate_succ_apply',next] using (step h hz (next^[i] x)).positive
  have total : (∑i : Fin m,faceAngle (f i))=Geometry.Rod.PositiveCycle.total u m:=by
    calc _=∑i : Fin m,angle (u i.val) (u (i.val+1)):=by
           apply Finset.sum_congr rfl
           intro i _
           simpa only [f,v,u,iterate_succ_apply',next] using (step h hz (v i)).angle_eq
         _ = _ := by
           unfold Geometry.Rod.PositiveCycle.total
           exact Fin.sum_univ_eq_sum_range (fun j => angle (u j) (u (j + 1))) m
  have sum : 2*Real.pi≤∑i : Fin m,faceAngle (f i):=total.symm ▸ Geometry.Rod.PositiveCycle.angle_sum_ge_two_pi pos u close crossPos
  have onto : Function.Surjective f:=by
    intro a
    by_contra miss
    have no : a∉Finset.univ.image f:=fun e=>by obtain ⟨j,_,eq⟩:=Finset.mem_image.mp e;exact miss ⟨j,eq⟩
    have positive (t : IncidentFace c z) : 0<faceAngle t:=(angle_pos_lt_pi_of_cross_ne (face_cross_ne h t)).1
    have lower:=Finset.sum_lt_sum_of_subset (f:=faceAngle) (Finset.subset_univ (Finset.univ.image f))
      (Finset.mem_univ a) no (positive a) (fun j _ _=>(positive j).le)
    rw [Finset.sum_image inj.injOn,angle_sum_eq_two_pi h hz] at lower
    exact (not_lt_of_ge sum) lower
  refine ⟨⟨m,v,Equiv.ofBijective f ⟨inj,onto⟩,?_,?_⟩⟩
  · intro i
    change (f i).val.val={z,(v i).val,(v (finRotate m i)).val}
    rw [successor];exact (step h hz (v i)).complete_faces
  · intro i
    rw [successor];exact (step h hz (v i)).positive

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar
open Geometry.Basic (cross length_sq sqNorm vsub)
open Geometry.Rod (orient orient_second)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open K11.Star.ElevenLow
open Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.Basic.VectorAngle Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {c : Fin n→Point} {r : ℝ} {z : Fin n}

private theorem opposite {a b : Fin n} (f : IncidentFace c z) (corners : f.val.val={z,a,b}) :
    oppositeLength f^2=sqDist (c a) (c b):=by
  have other {i : Fin 2} : Geometry.UnitDiskVoronoi.VoronoiStarBudget.other f i=a ∨ Geometry.UnitDiskVoronoi.VoronoiStarBudget.other f i=b:=by
    have e:=other_mem f i;rw [corners] at e
    simpa only [Finset.mem_insert,Finset.mem_singleton,other_ne f i,false_or] using e
  rcases other (i:=0) with h|h <;> rcases other (i:=1) with e|e
  · exact ((other_distinct f) (h.trans e.symm)).elim
  · simp only [oppositeLength, length_sq, h, e, sqNorm, vsub, sqDist]
  · rw [oppositeLength,length_sq,h,e]
    unfold sqNorm vsub sqDist
    ring
  · exact ((other_distinct f) (h.trans e.symm)).elim

private theorem on_cycle (C : Circuit c z) (k : Key) (size : C.size=degree k) (U : ℝ) (positive : 0<U) :
    (∑f : IncidentFace c z,area f.val U)≤
      ((coefficient k:ℝ)/100000)*(∑f : IncidentFace c z,oppositeLength f^2)/U^2:=by
  let q (i : Fin C.size):=vsub (c (C.vertex i).val) (c z)
  have period (m : ℕ) (hm : m=degree k) (v : Fin m→Point) :
      (∑i,cross (v i) (v (finRotate _ i)))/2≤
      ((coefficient k:ℝ)/100000)*∑i,sqDist (v i) (v (finRotate _ i)):=by
    subst m;exact polygon k v
  have geometric:=period _ size q
  have one (i : Fin C.size) :
      area (C.faces i).val U*U^2=cross (q i) (q (finRotate _ i))/2:=by
    let a:=(C.vertex i).val;let b:=(C.vertex (finRotate _ i)).val
    have za : z≠a:=(C.vertex i).property.1
    have zb : z≠b:=(C.vertex (finRotate _ i)).property.1
    have ab : a≠b:=by
      intro same
      have hp : 0<orient (c z) (c a) (c b):=C.positive i
      rw [same, orient_second] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    have corners : (C.faces i).val.val={z,a,b}:=C.corners i
    rw [named_area (C.faces i).property (show a∈(C.faces i).val.val by rw [corners];simp)
      (show b∈(C.faces i).val.val by rw [corners];simp) za zb ab,abs_of_pos (C.positive i)]
    change orient (c z) (c a) (c b)/(2*U^2)*U^2=orient (c z) (c a) (c b)/2
    field_simp [positive.ne']
  have side (i : Fin C.size) : sqDist (q i) (q (finRotate _ i))=oppositeLength (C.faces i)^2:=by
    rw [opposite (C.faces i) (C.corners i)];dsimp [q,sqDist,vsub];ring
  rw [←C.faces.sum_comp (fun f=>area f.val U),←C.faces.sum_comp (fun f=>oppositeLength f^2)]
  apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
  rw [Finset.sum_mul];simp_rw [one];rw [←Finset.sum_div];simp_rw [side] at geometric
  exact geometric

/-- The opposite-edge squares and the areas come from the same complete
Voronoi star, numbered with the positive cyclic successor of its true faces. -/
theorem physical (h : NormalizedCover c r) (hz : z∉unitBoundaryCells c) (k : Key)
    (card : (neighbors c z).card=degree k) (U : ℝ) (positive : 0<U) :
    (∑f : IncidentFace c z,area f.val U)≤
      ((coefficient k:ℝ)/100000)*(∑f : IncidentFace c z,oppositeLength f^2)/U^2:=by
  obtain ⟨C⟩:=full_cycle h hz
  have len:=Fintype.card_congr C.faces
  rw [Fintype.card_fin,incident_card_eq_neighbor_card h hz,card] at len
  exact on_cycle C k len U positive

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar
