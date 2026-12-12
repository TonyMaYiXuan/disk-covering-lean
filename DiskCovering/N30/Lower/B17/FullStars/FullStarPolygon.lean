module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar
public import DiskCovering.Energy.Schur.SharedSchurKernel
meta import DiskCovering.Energy.Schur.SharedSchurKernel
meta import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxStar

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon
open Geometry.Basic (cross length_sq sqNorm vsub)
open Geometry.Rod (orient orient_second)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.Basic.VectorAngle Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.StarFaceGeometry Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

abbrev Key:=Fin 10
def degree (k : Key):ℕ:=4+k.val
def coefficient (k : Key):ℕ:=
  [25001,34410,43302,51914,60356,68687,76943,85143,93302,101429].getD k.val 0

def zero (k : Key) : Fin (degree k):=⟨0,by unfold degree;omega⟩
def edge (k : Key) (i : Fin (degree k)) : Terms (degree k) :=
  [((coefficient k:ℚ),.rod i (finRotate _ i)),(-50000,.cross i (finRotate _ i))]
def form (k : Key) : Terms (degree k) :=
  [(100000,.norm (zero k))]++(List.finRange (degree k)).flatMap (edge k)

theorem checked : (List.finRange 10).all (fun k=>check (form k))=true := by native_decide

noncomputable section

/-- The opposite side squares control the area of a closed polygon for every
degree from four through thirteen in the eleven-shell price tables. -/
theorem polygon (k : Key) (v : Fin (degree k)→Point) :
    (∑i,cross (v i) (v (finRotate _ i)))/2≤
      ((coefficient k:ℝ)/100000)*∑i,sqDist (v i) (v (finRotate _ i)):=by
  let o:=zero k
  let z (i : Fin (degree k)):=vsub (v i) (v o)
  let a (i : Fin (degree k)):=cross (v i) (v (finRotate _ i))
  let b (i : Fin (degree k)):=cross (v o) (v i)
  let d (i : Fin (degree k)):=sqDist (v i) (v (finRotate _ i))
  let amount (i : Fin (degree k)):=(coefficient k:ℝ)*d i-50000*(a i+b i-b (finRotate _ i))
  have segment (i : Fin (degree k)) : eval z (edge k i)=amount i:=by
    simp only [edge,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_natCast,Rat.cast_neg,Rat.cast_ofNat,amount,z,d,a,b,vsub,sqDist,cross]
    ring
  have line (xs : List (Fin (degree k))) : eval z (xs.flatMap (edge k))=(xs.map amount).sum:=by
    induction xs with
    | nil=>rfl
    | cons i xs ih=>simp only [List.flatMap_cons,Energy.Schur.SharedSchurKernel.eval_append,segment,ih,List.map_cons,List.sum_cons]
  have centre : sqNorm (z (zero k))=0:=by simp [z,o,vsub,sqNorm]
  have paid:=check_sound (form k) (List.all_eq_true.mp checked k (List.mem_finRange _)) z
  rw [form,Energy.Schur.SharedSchurKernel.eval_append,line,←List.ofFn_eq_map,List.sum_ofFn] at paid
  simp only [eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,centre,mul_zero,zero_add,amount,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,Equiv.sum_comp (finRotate (degree k)) b,add_sub_cancel_right] at paid
  change (∑i,a i)/2≤((coefficient k:ℝ)/100000)*∑i,d i
  linarith only [paid]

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

private theorem on_cycle (C : DeepGeometry.Flux.DeepFluxStar.Circuit c z) (k : Key) (size : C.size=degree k) (U : ℝ) (positive : 0<U) :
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
  obtain ⟨C⟩:=DeepGeometry.Flux.DeepFluxStar.full_cycle h hz
  have len:=Fintype.card_congr C.faces
  rw [Fintype.card_fin,incident_card_eq_neighbor_card h hz,card] at len
  exact on_cycle C k len U positive

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon
