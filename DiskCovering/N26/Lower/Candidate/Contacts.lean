module

public import DiskCovering.N26.Lower.Candidate.VirtualWork
public import DiskCovering.N26.Upper.Main

@[expose] public section

namespace DiskCovering.N26.Candidate
open _root_.DiskCovering.Interval
noncomputable section

def seedOfTriple : Interior → Fin 9 :=
  ![0,1,2,3,2,3,0,1,0,1,2,3,2,3,0,1,4,4,4,4]
def symmetryOfTriple : Interior → Fin 4 :=
  ![0,0,0,0,2,2,2,2,3,3,3,3,1,1,1,1,0,2,3,1]

private theorem seed_small : ∀ j, (seedOfTriple j).val < 8 := by decide +kernel
private theorem tight_incidence : ∀ j k,
    let i := Upper.perm (symmetryOfTriple j) (ownersOfTriple j k)
    Upper.perm (symmetryOfTriple j) i = ownersOfTriple j k ∧ i ∈ Upper.seed (seedOfTriple j) :=
  by decide +kernel

private theorem owner_incidence : ∀ j k, ownersOfPair j k = Upper.owner (anchorOfPair j) ∨
    ownersOfPair j k = Upper.owner (Upper.next (anchorOfPair j)) := by decide +kernel

theorem all_pairs (x : Root.Variables) (hx : Root.IsRoot x) (j : Fin 16) (k : Fin 2) :
    sqDist (centersAt x (ownersOfPair j k)) (anchorsAt x (anchorOfPair j)) = x 2 := by
  have hh := (Upper.boundary_geometry_exact x hx.1 (Root.residual_eq_zero hx)).2 (anchorOfPair j)
  rw [Upper.dist_comm]
  rcases owner_incidence j k with h | h
  · rw [h]; exact hh.1
  · rw [h]; exact hh.2

private theorem orientation_check : ∀ j,
    Upper.pos (ownersOfTriple j 0).val (ownersOfTriple j 1).val (ownersOfTriple j 2).val = true ∨
    Upper.pos (ownersOfTriple j 0).val (ownersOfTriple j 2).val (ownersOfTriple j 1).val = true :=
  by decide +kernel

theorem triple_nondegenerate (x : Root.Variables) (hx : x ∈ Root.box) (j : Interior) :
    TripleNondegenerate x j := by
  rcases orientation_check j with h | h
  · have hh := Upper.pos_sound hx h
    simp only [Upper.vertex_center, orient] at hh
    exact ne_of_gt hh
  · have hh := Upper.pos_sound hx h
    simp only [Upper.vertex_center, orient] at hh
    intro hz
    change cross _ _ = 0 at hz
    dsimp only [tripleCenters, cross] at hz
    dsimp only [cross] at hh
    linarith

theorem triple_squared (x : Root.Variables) (hx : Root.IsRoot x) (j : Interior) :
    Root.circumSquared (tripleCenters x j 0) (tripleCenters x j 1)
      (tripleCenters x j 2) = x 2 := by
  let w := Upper.act (symmetryOfTriple j) (Upper.seedWitness x (seedOfTriple j))
  have each (k : Fin 3) : sqDist w (tripleCenters x j k) = x 2 := by
    let i := Upper.perm (symmetryOfTriple j) (ownersOfTriple j k)
    have hh := tight_incidence j k
    change sqDist (Upper.act _ _) (centersAt x (ownersOfTriple j k)) = x 2
    rw [← hh.1, Upper.perm_center, Upper.act_dist]
    exact Upper.seed_tight x hx.1 (Root.residual_eq_zero hx) _ (seed_small j) i hh.2
  have hn := triple_nondegenerate x hx.1 j
  have eqs := PerturbationCurve.circum_equidistant _ _ _ hn
  have hw : innerAt x j = w :=
    PerturbationCurve.equidistant_center_unique hn eqs
      ⟨(each 0).trans (each 1).symm,(each 0).trans (each 2).symm⟩
  have hr := circum_radius (tripleCenters x j 0) (tripleCenters x j 1) (tripleCenters x j 2) hn
  change sqDist (innerAt x j) (tripleCenters x j 0) = _ at hr
  rw [hw, each] at hr
  exact hr.symm

theorem all_contacts (x : Root.Variables) (hx : Root.IsRoot x) (e : Rod) :
    sqDist (rootNodes x (edge e).1) (rootNodes x (edge e).2) = x 2 :=
  root_contacts x (all_pairs x hx) (triple_nondegenerate x hx.1) (triple_squared x hx) e

end
end DiskCovering.N26.Candidate
