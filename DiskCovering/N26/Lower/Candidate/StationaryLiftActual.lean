module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftShares

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift
open DiskCovering.N26.Root (reflectX reflectY antipode centersAt anchorsAt)
open Root (coordinates_spec)
open Geometry.Basic (dot vsub)
open scoped BigOperators
noncomputable section

def pull (g : Fin 4) (u : Center → Point) (i : Center) : Point :=
  Upper.act g (u (Upper.perm g i))

def average (u : Center → Point) (i : Center) : Point :=
  ((∑ g, (pull g u i).1)/4,(∑ g, (pull g u i).2)/4)

theorem pair_work_relabel (z : Root.Variables) (hz : z ∈ Root.box) (j : Fin 16) (u : Center → Point) :
    pairWork z j u = pairWork z (basePair (seedPair j)) (pull (movePair j) u) := by
  let t := basePair (seedPair j)
  let f (k : Fin 2) := pairShares z t k * dot (vsub (centersAt z (ownersOfPair t k))
    (anchorsAt z (anchorOfPair t))) (pull (movePair j) u (ownersOfPair t k))
  calc
    _ = ∑ k, f (slotPair j k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pair_share_transport z hz j k,pair_centers z j k,pair_anchors z j,act_sub,act_dot,p_sites j k]
      rfl
    _ = _ := (pEquiv j).sum_comp f

theorem triple_work_relabel (z : Root.Variables) (hz : z ∈ Root.box) (j : Interior) (u : Center → Point) :
    tripleWork z j u = tripleWork z (baseTriple (seedTri j)) (pull (moveTri j) u) := by
  let t := baseTriple (seedTri j)
  let f (k : Fin 3) := tripleShares z t k * dot (vsub (tripleCenters z t k) (innerAt z t))
    (pull (moveTri j) u (ownersOfTriple t k))
  calc
    _ = ∑ k, f (slotTri j k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [tri_share_transport z hz j k,tri_centers z j k,tri_witness z hz j,act_sub,act_dot,t_sites j k]
      rfl
    _ = _ := (tEquiv j).sum_comp f

set_option maxHeartbeats 2000000 in
theorem average_section (u : Center → Point) : sectionVelocity (extract (average u)) = average u := by
  funext i
  fin_cases i <;> apply Prod.ext <;>
    simp [sectionVelocity,extract,average,pull,Upper.act,Upper.perm,Upper.horizontal,Upper.vertical,
      reflectX,reflectY,antipode,Fin.sum_univ_succ] <;> ring

private theorem average_dot (x : Point) (u : Center → Point) (i : Center) :
    dot x (average u i) = (∑ g, dot x (pull g u i))/4 := by
  simp [dot,average,Fin.sum_univ_succ]
  ring

private theorem average_pair (z : Root.Variables) (j : Fin 16) (u : Center → Point) :
    pairWork z j (average u) = (∑ g, pairWork z j (pull g u))/4 := by
  simp only [pairWork,average_dot,Fin.sum_univ_succ]
  simp
  ring

private theorem average_triple (z : Root.Variables) (j : Interior) (u : Center → Point) :
    tripleWork z j (average u) = (∑ g, tripleWork z j (pull g u))/4 := by
  simp only [tripleWork,average_dot,Fin.sum_univ_succ]
  simp
  ring

theorem average_rep (z : Root.Variables) (j : Orbit) (u : Center → Point) :
    repWork z (average u) j = (∑ g, repWork z (pull g u) j)/4 := by
  fin_cases j
  · exact average_pair z 0 u
  · exact average_pair z 2 u
  · exact average_pair z 3 u
  · exact average_pair z 4 u
  · exact average_triple z 0 u
  · exact average_triple z 1 u
  · exact average_triple z 2 u
  · exact average_triple z 3 u
  · exact average_triple z 16 u

def pOrbit (s : Fin 4) : Orbit := Fin.castAdd 5 s
def tOrbit (s : Fin 5) : Orbit := Fin.natAdd 4 s

theorem p_orbit : ∀ j : Fin 16, contactOrbit (Fin.castAdd 20 j) = pOrbit (seedPair j) := by decide +kernel
theorem t_orbit : ∀ j : Interior, contactOrbit (Fin.natAdd 16 j) = tOrbit (seedTri j) := by decide +kernel

theorem p_rep (z : Root.Variables) (s : Fin 4) (u : Center → Point) :
    repWork z u (pOrbit s) = pairWork z (basePair s) u := by fin_cases s <;> rfl
theorem t_rep (z : Root.Variables) (s : Fin 5) (u : Center → Point) :
    repWork z u (tOrbit s) = tripleWork z (baseTriple s) u := by fin_cases s <;> rfl

set_option maxHeartbeats 1500000 in
private theorem orbit_fold (μ : Orbit → ℝ) (f : Orbit → Fin 4 → ℝ) :
    (∑ j : Fin 16, μ (pOrbit (seedPair j))/4*f (pOrbit (seedPair j)) (movePair j)) +
    (∑ j : Interior, μ (tOrbit (seedTri j))/4*f (tOrbit (seedTri j)) (moveTri j)) =
    ∑ s, μ s * ((∑ g, f s g)/4) := by
  simp [pOrbit,tOrbit,seedPair,movePair,seedTri,moveTri,Fin.sum_univ_succ,Fin.castAdd,Fin.natAdd]
  ring

/-- Stationarity of the recovered positive contact measure for every physical
center velocity. The reflection average is a velocity in the thirteen-coordinate section. -/
theorem center_variation_zero (u : Center → Point) :
    centerVariation Root.coordinates multipliers u = 0 := by
  let z := Root.coordinates
  let μ := orbitWeights z
  let f (s : Orbit) (g : Fin 4) := repWork z (pull g u) s
  have pair (j : Fin 16) : multipliers (Fin.castAdd 20 j)*pairWork z j u =
      μ (pOrbit (seedPair j))/4*f (pOrbit (seedPair j)) (movePair j) := by
    rw [pair_work_relabel z coordinates_spec.1 j u]
    simp only [multipliers,p_orbit,f,p_rep,μ,z]
  have tri (j : Interior) : multipliers (Fin.natAdd 16 j)*tripleWork z j u =
      μ (tOrbit (seedTri j))/4*f (tOrbit (seedTri j)) (moveTri j) := by
    rw [triple_work_relabel z coordinates_spec.1 j u]
    simp only [multipliers,t_orbit,f,t_rep,μ,z]
  change (∑ j : Fin 16, multipliers (Fin.castAdd 20 j)*pairWork z j u) +
    (∑ j : Interior, multipliers (Fin.natAdd 16 j)*tripleWork z j u) = 0
  simp_rw [pair,tri]
  rw [orbit_fold]
  change (∑ s, μ s * ((∑ g, repWork z (pull g u) s)/4)) = 0
  simp_rw [←average_rep]
  rw [←average_section u]
  exact section_balanced _

theorem rotation_fixed_stationarity (u : Center → Point) (_ : (u 0).2 = 0) :
    centerVariation Root.coordinates multipliers u = 0 := center_variation_zero u

end
end DiskCovering.N26.Lower.Candidate.StationaryLift
