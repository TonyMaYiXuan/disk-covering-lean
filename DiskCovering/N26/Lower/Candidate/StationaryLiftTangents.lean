module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftTangentData
public import DiskCovering.N26.Lower.Candidate.Contacts
public import DiskCovering.N26.Lower.Candidate.Shares

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift
open DiskCovering.N26.Root (centersAt anchorsAt)
open Root (coordinates_spec)
open Geometry.Basic (PerturbationCurve circumcenter cross dot sqNorm vsub)
open Root.Tape
open scoped BigOperators Topology
noncomputable section

def basePair : Fin 4 → Fin 16 := ![0,2,3,4]
def baseTriple : Fin 5 → Interior := ![0,1,2,3,16]
def movingRadius (z : Root.Variables) (s : Fin 5) : ℝ :=
  if s = 2 then Root.residual z + z 2 else z 2

theorem pair_radius_on_box (z : Root.Variables) (hz : z ∈ Root.box) (s : Fin 4) :
    sqNorm (anchorsAt z (anchorOfPair (basePair s))) = 1 ∧
    ∀ k, sqDist (centersAt z (ownersOfPair (basePair s) k)) (anchorsAt z (anchorOfPair (basePair s))) = z 2 := by
  have h := (Upper.moving_quarter_facts z hz).1
  have each (q a b : Point) (hu : sqNorm q = 1) (h0 : sqDist q a = z 2) (h1 : sqDist q b = z 2) :
      sqNorm q = 1 ∧ ∀ k : Fin 2, sqDist (![a,b] k) q = z 2 := by
    refine ⟨hu,?_⟩; intro k; fin_cases k
    · exact (Upper.dist_comm _ _).trans h0
    · exact (Upper.dist_comm _ _).trans h1
  fin_cases s
  · simpa [basePair,anchorOfPair,ownersOfPair,anchorsAt,centersAt,Fin.forall_fin_two] using
      each _ _ _ h.unit0 h.e00 h.e01
  · simpa [basePair,anchorOfPair,ownersOfPair,anchorsAt,centersAt,Fin.forall_fin_two] using
      each _ _ _ h.unit1 h.e11 h.e12
  · simpa [basePair,anchorOfPair,ownersOfPair,anchorsAt,centersAt,Fin.forall_fin_two] using
      each _ _ _ h.unit2 h.e22 h.e23
  · simpa [basePair,anchorOfPair,ownersOfPair,anchorsAt,centersAt,Fin.forall_fin_two] using
      each _ _ _ h.unit3 h.e33 h.e34

def movingWitness (z : Root.Variables) : Fin 5 → Point := ![(Root.quarter z).w1,Upper.top1 z,
    Upper.circum (Root.quarter z).c3 (Root.quarter z).c4 (Root.quarter z).c18,
    (Root.quarter z).w3,Upper.top2 z]

theorem moving_witness (z : Root.Variables) (hz : z ∈ Root.box) (s : Fin 5) :
    innerAt z (baseTriple s) = movingWitness z s ∧ Upper.threeRods (movingWitness z s)
      (tripleCenters z (baseTriple s) 0) (tripleCenters z (baseTriple s) 1)
      (tripleCenters z (baseTriple s) 2) (movingRadius z s) := by
  have h := (Upper.moving_quarter_facts z hz).2
  let witness := movingWitness z
  have rods (l : Fin 5) : Upper.threeRods (witness l)
      (tripleCenters z (baseTriple l) 0) (tripleCenters z (baseTriple l) 1)
      (tripleCenters z (baseTriple l) 2) (movingRadius z l) := by
    fin_cases l
    · simpa [witness,movingWitness,tripleCenters,baseTriple,ownersOfTriple,centersAt,movingRadius] using h.w1217
    · simpa [witness,movingWitness,tripleCenters,baseTriple,ownersOfTriple,centersAt,movingRadius] using h.w11617
    · have free : Root.residual z + z 2 =
          Root.circumSquared (Root.quarter z).c3 (Root.quarter z).c4 (Root.quarter z).c18 := by
        unfold Root.residual; ring
      simpa [witness,movingWitness,tripleCenters,baseTriple,ownersOfTriple,centersAt,movingRadius,free] using h.w3418
    · simpa [witness,movingWitness,tripleCenters,baseTriple,ownersOfTriple,centersAt,movingRadius] using h.w31718
    · simpa [witness,movingWitness,tripleCenters,baseTriple,ownersOfTriple,centersAt,movingRadius] using h.w171824
  have hs := rods s
  have hd := triple_nondegenerate z hz (baseTriple s)
  have heq := Geometry.Basic.PerturbationCurve.circum_equidistant _ _ _ hd
  have hu : innerAt z (baseTriple s) = witness s :=
    Geometry.Basic.PerturbationCurve.equidistant_center_unique hd heq ⟨hs.1.trans hs.2.1.symm,hs.1.trans hs.2.2.symm⟩
  exact ⟨hu,hs⟩

theorem triple_radius_on_box (z : Root.Variables) (hz : z ∈ Root.box)
    (s : Fin 5) (k : Fin 3) :
    sqDist (tripleCenters z (baseTriple s) k) (innerAt z (baseTriple s)) = movingRadius z s := by
  obtain ⟨hu,hs⟩ := moving_witness z hz s
  rw [hu,Upper.dist_comm]
  fin_cases k
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

theorem root_neighborhood (i : Fin 3) :
    ∀ᶠ u in nhds (Root.coordinates i), Function.update Root.coordinates i u ∈ Root.box := by
  have h : |Root.coordinates i - Root.midpoint i| < Root.halfWidth :=
    (Root.Tape.coordinates_refined i).trans_lt (by norm_num [Root.Tape.refinedWidth,Root.halfWidth])
  have e : ∀ᶠ u in nhds (Root.coordinates i), |u - Root.midpoint i| < Root.halfWidth :=
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds h
  filter_upwards [e] with u hu j
  by_cases hji : j=i
  · subst j; simpa using hu.le
  · simpa [Function.update_of_ne hji] using coordinates_spec.1 j

theorem along_congr_box {f g : Fn} {j : Fin 3} {d : ℝ}
    (eq : ∀ z ∈ Root.box, f z = g z) (hg : along g Root.coordinates j d) :
    along f Root.coordinates j d := by
  apply HasDerivAt.congr_of_eventuallyEq hg
  filter_upwards [root_neighborhood j] with u hu
  exact eq _ hu

theorem path_dist {p q : Root.Variables → Point} {z : Root.Variables} {i : Fin 2}
    {u v : Point} (hp : PathD z i p u) (hq : PathD z i q v) :
    along (fun x => sqDist (p x) (q x)) z (axis i)
      (2*dot (vsub (p z) (q z)) (vsub u v)) := by
  apply along.changeValue (along.plus (along.square (along.minus hp.1 hq.1))
    (along.square (along.minus hp.2 hq.2)))
  dsimp [dot,vsub]; ring

theorem time_constant (j : Fin 2) : along (fun z => z 2) Root.coordinates (axis j) 0 := by
  fin_cases j <;> exact along.var Root.coordinates 2 _

theorem radial_constant (s : Fin 5) (j : Fin 2) :
    along (fun z => movingRadius z s) Root.coordinates (axis j) 0 := by
  have hmodel : model Root.coordinates = 0 :=
    (model_eq_system _ coordinates_spec.1).trans coordinates_spec.2
  have hr : along Root.residual Root.coordinates (axis j) 0 := by
    have wEq : w122 = Root.residual := funext value_eq
    rw [← wEq]
    fin_cases j
    · have h := congrFun hmodel (1 : Fin 3)
      simp only [model,Matrix.cons_val_one,Pi.zero_apply] at h
      exact along.changeValue (d122_0 _ coordinates_spec.1) h
    · have h := congrFun hmodel (2 : Fin 3)
      simp only [model,Matrix.cons_val_two,Pi.zero_apply] at h
      exact along.changeValue (d122_1 _ coordinates_spec.1) h
  by_cases h : s=2
  · simpa [movingRadius,h] using along.plus hr (time_constant j)
  · simpa [movingRadius,h] using time_constant j

private theorem smooth_circum (p : Fin 3 → ℝ → Point) {s : ℝ}
    (hs : ∀ k : Fin 3, DifferentiableAt ℝ (fun y => (p k y).1) s ∧
      DifferentiableAt ℝ (fun y => (p k y).2) s)
    (hn : cross (vsub (p 1 s) (p 0 s)) (vsub (p 2 s) (p 0 s)) ≠ 0) :
    DifferentiableAt ℝ (fun y => (circumcenter (p 0 y) (p 1 y) (p 2 y)).1) s ∧
    DifferentiableAt ℝ (fun y => (circumcenter (p 0 y) (p 1 y) (p 2 y)).2) s := by
  have ux := (hs 1).1.sub (hs 0).1
  have uy := (hs 1).2.sub (hs 0).2
  have vx := (hs 2).1.sub (hs 0).1
  have vy := (hs 2).2.sub (hs 0).2
  have un := (ux.pow 2).add (uy.pow 2)
  have vn := (vx.pow 2).add (vy.pow 2)
  have det := ((ux.mul vy).sub (uy.mul vx)).const_mul 2
  have hden : 2*cross (vsub (p 1 s) (p 0 s)) (vsub (p 2 s) (p 0 s)) ≠ 0 :=
    mul_ne_zero (by norm_num) hn
  exact ⟨(hs 0).1.add (((un.mul vy).sub (uy.mul vn)).div det hden),
    (hs 0).2.add (((ux.mul vn).sub (un.mul vx)).div det hden)⟩

theorem inner_motion (l : Interior) (j : Fin 2) :
    ∃ v, PathD Root.coordinates j (fun y => innerAt y l) v := by
  let z := Root.coordinates
  let p (k : Fin 3) (s : ℝ) := tripleCenters (Function.update z (axis j) s) l k
  have hs (k : Fin 3) : DifferentiableAt ℝ (fun s => (p k s).1) (z (axis j)) ∧
      DifferentiableAt ℝ (fun s => (p k s).2) (z (axis j)) :=
    ⟨(centerD_sound z coordinates_spec.1 j (ownersOfTriple l k)).1.differentiableAt,
     (centerD_sound z coordinates_spec.1 j (ownersOfTriple l k)).2.differentiableAt⟩
  have hn : cross (vsub (p 1 (z (axis j))) (p 0 (z (axis j))))
      (vsub (p 2 (z (axis j))) (p 0 (z (axis j)))) ≠ 0 := by
    simpa only [p,Function.update_eq_self,TripleNondegenerate] using triple_nondegenerate z coordinates_spec.1 l
  obtain ⟨hx,hy⟩ := smooth_circum p hs hn
  refine ⟨(deriv (fun y => (circumcenter (p 0 y) (p 1 y) (p 2 y)).1) (z (axis j)),
    deriv (fun y => (circumcenter (p 0 y) (p 1 y) (p 2 y)).2) (z (axis j))),?_⟩
  unfold PathD innerAt
  exact ⟨hx.hasDerivAt,hy.hasDerivAt⟩

end
end DiskCovering.N26.Lower.Candidate.StationaryLift
