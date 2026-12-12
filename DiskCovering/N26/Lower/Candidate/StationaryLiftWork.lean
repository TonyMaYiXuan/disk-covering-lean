module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftTangents

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift
open DiskCovering.N26.Root (centersAt anchorsAt)
open Root (coordinates_spec)
open Geometry.Basic (dot sqNorm vsub)
open Root.Tape
open scoped BigOperators
noncomputable section

def pairWork (z : Root.Variables) (s : Fin 16) (v : Center → Point) : ℝ :=
  ∑ k, pairShares z s k * dot (vsub (centersAt z (ownersOfPair s k)) (anchorsAt z (anchorOfPair s)))
    (v (ownersOfPair s k))

def tripleWork (z : Root.Variables) (s : Interior) (v : Center → Point) : ℝ :=
  ∑ k, tripleShares z s k * dot (vsub (tripleCenters z s k) (innerAt z s)) (v (ownersOfTriple s k))

def repWork (z : Root.Variables) (v : Center → Point) : Orbit → ℝ :=
  ![pairWork z 0 v,pairWork z 2 v,pairWork z 3 v,pairWork z 4 v,
    tripleWork z 0 v,tripleWork z 1 v,tripleWork z 2 v,tripleWork z 3 v,tripleWork z 16 v]

private theorem dot_velocity {a b u v : Point} (h : 2*dot (vsub a b) (vsub u v) = 0) :
    dot (vsub a b) u = dot (vsub a b) v := by dsimp [dot,vsub] at h ⊢; linarith

theorem tangent_pair (s : Fin 4) (j : Fin 2) :
    pairWork Root.coordinates (basePair s) (centerD Root.coordinates j) = 0 := by
  let z := Root.coordinates
  let l := basePair s
  let q := anchorOfPair l
  let v := anchorD z j q
  have aq : PathD z j (fun y => anchorsAt y q) v := anchorD_sound z coordinates_spec.1 j q
  have rn : along (fun y => sqNorm (anchorsAt y q)) z (axis j) 0 :=
    along_congr_box (fun x hx => (pair_radius_on_box x hx s).1) (along.const z (axis j) 1)
  have rn' := (along.plus (along.square aq.1) (along.square aq.2)).unique rn
  have ht : dot (anchorsAt z q) v = 0 := by dsimp [dot]; linarith
  have hrow (k : Fin 2) :
      dot (vsub (centersAt z (ownersOfPair l k)) (anchorsAt z q)) (centerD z j (ownersOfPair l k)) =
      dot (vsub (centersAt z (ownersOfPair l k)) (anchorsAt z q)) v := by
    have c := centerD_sound z coordinates_spec.1 j (ownersOfPair l k)
    have hc := path_dist c aq
    have hzero : along (fun y => sqDist (centersAt y (ownersOfPair l k)) (anchorsAt y q)) z (axis j) 0 :=
      along_congr_box (fun x hx => (pair_radius_on_box x hx s).2 k) (time_constant j)
    exact dot_velocity (hc.unique hzero)
  change ∑ k, pairShares z l k * dot (vsub (centersAt z (ownersOfPair l k)) (anchorsAt z q))
    (centerD z j (ownersOfPair l k)) = 0
  simp_rw [hrow]
  exact pair_witness_work z l v (pair_radius_on_box z coordinates_spec.1 s).1
    (pair_transverse_actual z coordinates_spec.1 l) ht

theorem tangent_triple (s : Fin 5) (j : Fin 2) :
    tripleWork Root.coordinates (baseTriple s) (centerD Root.coordinates j) = 0 := by
  let z := Root.coordinates
  let l := baseTriple s
  obtain ⟨v,hv⟩ := inner_motion l j
  have hrow (k : Fin 3) :
      dot (vsub (tripleCenters z l k) (innerAt z l)) (centerD z j (ownersOfTriple l k)) =
      dot (vsub (tripleCenters z l k) (innerAt z l)) v := by
    have c := centerD_sound z coordinates_spec.1 j (ownersOfTriple l k)
    have hc := path_dist c hv
    have hzero : along (fun y => sqDist (tripleCenters y l k) (innerAt y l)) z (axis j) 0 :=
      along_congr_box (fun x hx => triple_radius_on_box x hx s k) (radial_constant s j)
    exact dot_velocity (hc.unique hzero)
  change ∑ k, tripleShares z l k * dot (vsub (tripleCenters z l k) (innerAt z l))
    (centerD z j (ownersOfTriple l k)) = 0
  simp_rw [hrow]
  exact triple_witness_work z l v (triple_nondegenerate z coordinates_spec.1 l)

theorem tangent_rep (s : Orbit) (j : Fin 2) :
    repWork Root.coordinates (centerD Root.coordinates j) s = 0 := by
  fin_cases s
  · exact tangent_pair 0 j
  · exact tangent_pair 1 j
  · exact tangent_pair 2 j
  · exact tangent_pair 3 j
  · exact tangent_triple 0 j
  · exact tangent_triple 1 j
  · exact tangent_triple 2 j
  · exact tangent_triple 3 j
  · exact tangent_triple 4 j

end
end DiskCovering.N26.Lower.Candidate.StationaryLift
