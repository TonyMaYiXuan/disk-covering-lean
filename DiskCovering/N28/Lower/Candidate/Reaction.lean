module

public import DiskCovering.N28.Lower.Candidate.RootNetwork
public import DiskCovering.Energy.Graph.Stationarity
meta import DiskCovering.N28.Lower.Candidate.RootNetwork
meta import DiskCovering.Energy.Graph.Stationarity

@[expose] public section

/-! Reduce the 71 vector equilibrium equations to the 28 center equations.
All 27 free face witnesses and the 16 tangential boundary conditions follow
from the actual shares, and the scalar virial fixes total boundary reaction. -/
namespace DiskCovering.N28.Lower.Candidate.Reaction
open Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq sqNorm vadd vsmul vsub)
open Energy.Graph (divergence force_work_identity scalarDivergence weightedForce)
open Root Root.Expr
open scoped BigOperators

def arity (j : Fin 43) : Nat := if j.val < 16 then 2 else 3

def leg (j : Fin 43) (s : Fin 3) : Fin 113 :=
  if h : j.val < 16 then ⟨2*j.val + min s.val 1,by omega⟩
  else ⟨32+3*(j.val-16)+s.val,by omega⟩

def fiber (j : Fin 43) : Finset (Fin 113) :=
  Finset.univ.filter fun e => (rods e).1 = witnessLabel j

private theorem layout : ∀ j : Fin 43,
    (∀ e, (rods e).2 ≠ witnessLabel j) ∧
    (∀ s : Fin 3, s.val < arity j → contactOfRod (leg j s) = j ∧ slot (leg j s) = s.val) ∧
    (leg j 0 ≠ leg j 1) ∧
    (if j.val < 16 then fiber j = {leg j 0,leg j 1} ∧ Upper.isBoundary (contact j) = true
      else fiber j = {leg j 0,leg j 1,leg j 2} ∧
        leg j 0 ≠ leg j 2 ∧ leg j 1 ≠ leg j 2 ∧ Upper.isBoundary (contact j) = false) := by native_decide

def denExpr (ct : Contact) : Expr :=
  match ct with
  | .boundary a b => minus (determinant (witnessExpr ct) (centerExpr a))
      (determinant (witnessExpr ct) (centerExpr b))
  | .interior a b c => determinant (subPoint (centerExpr b) (centerExpr a))
      (subPoint (centerExpr c) (centerExpr a))

private theorem denominator_check : ∀ j : Fin 43,
    fits inputBox (.inv (denExpr (contact j))) ⟨-100000000,100000000⟩ = true := by native_decide

theorem denominator_ne_zero (j : Fin 43) : eval exactRoot (denExpr (contact j)) ≠ 0 :=
  (fits_sound exactRoot_isRoot.1 (denominator_check j)).1.2

noncomputable section

def stress := weightedForce rods criticalWeight criticalNodes
def force := divergence (fun e => (rods e).1) (fun e => (rods e).2) stress
def contactWeight (j : Fin 43) : ℝ := exactRoot (muIndex (orbit j))/(orbitSize (orbit j) : ℝ)
def witness (j : Fin 43) := pointAt exactRoot (witnessExpr (contact j))

private theorem force_leg (j : Fin 43) (s : Fin 3) (hs : s.val < arity j) :
    stress (leg j s) = vsmul (contactWeight j * eval exactRoot (shareExpr (contact j) s.val))
      (vsub (witness j) (centers (owner (contact j) s.val))) := by
  obtain ⟨hc,hk⟩ := (layout j).2.1 s hs
  simp [stress,weightedForce,criticalWeight,weightExpr,rod_incidence,hc,hk,
    node_witness,actual_centers,contactWeight,witness,divide,eval,div_eq_mul_inv]

private theorem component (j : Fin 43) (f : Fin 113 → ℝ) :
    scalarDivergence (fun e => (rods e).1) (fun e => (rods e).2) f (witnessLabel j) =
      ∑ e ∈ fiber j, f e := by
  simp [scalarDivergence,fiber,Finset.sum_filter,(layout j).1]

private theorem boundary_force (j : Fin 43) (hj : j.val < 16) :
    force (witnessLabel j) = vadd (stress (leg j 0)) (stress (leg j 1)) := by
  have hh := (layout j).2.2.2
  rw [ite_eq_left hj] at hh
  obtain ⟨hf,_⟩ := hh
  apply Prod.ext <;> simp [force,divergence,component,hf,vadd,(layout j).2.2.1]

private theorem inner_force (j : Fin 43) (hj : ¬j.val < 16) :
    force (witnessLabel j) =
      vadd (stress (leg j 0)) (vadd (stress (leg j 1)) (stress (leg j 2))) := by
  have hh := (layout j).2.2.2
  rw [ite_eq_right hj] at hh
  obtain ⟨hf,h02,h12,_⟩ := hh
  apply Prod.ext <;> simp [force,divergence,component,hf,vadd,(layout j).2.2.1,h02,h12]

/-- Barycentric shares put the actual free witness at its weighted centroid.
The signed determinant may have either orientation. -/
theorem free_witness (j : Fin 43) (hj : ¬j.val < 16) : force (witnessLabel j) = (0,0) := by
  have hh := (layout j).2.2.2
  rw [ite_eq_right hj] at hh
  rw [inner_force j hj,force_leg j 0 (by simp [arity,hj]),force_leg j 1 (by simp [arity,hj]),
      force_leg j 2 (by simp [arity,hj])]
  cases hc : contact j with
  | boundary a b => simp [hc,Upper.isBoundary] at hh
  | interior a b c =>
    let W := witness j
    let A := centers a
    let B := centers b
    let C := centers c
    let u := vsub B A
    let v := vsub C A
    let h := vsub W A
    let s := cross h v / cross u v
    let t := cross u h / cross u v
    have hd : cross u v ≠ 0 := by
      simpa [hc,denExpr,u,v,A,B,C,centers,centerAt] using denominator_ne_zero j
    have hs (k : Fin 3) : eval exactRoot (shareExpr (.interior a b c) k.val) =
        if k.val=0 then 1-s-t else if k.val=1 then s else t := by
      fin_cases k <;> simp [s,t,h,u,v,W,witness,hc,A,B,C,shareExpr,shareCoordinates,
        shareCoefficients,centerAt,eval]; ring
    rw [hs 0,hs 1,hs 2]
    simp only [owner]
    change vadd (vsmul (contactWeight j*(1-s-t)) (vsub W A))
      (vadd (vsmul (contactWeight j*s) (vsub W B)) (vsmul (contactWeight j*t) (vsub W C))) = (0,0)
    apply Prod.ext <;> dsimp only [vadd,vsmul,vsub,s,t,Prod.fst,Prod.snd]
    all_goals
      field_simp [hd]
      dsimp [cross,u,v,h,vsub]
      ring

theorem boundary_tangent (j : Fin 43) (hj : j.val < 16) :
    cross (witness j) (force (witnessLabel j)) = 0 := by
  have hh := (layout j).2.2.2
  rw [ite_eq_left hj] at hh
  rw [boundary_force j hj,force_leg j 0 (by simp [arity,hj]),force_leg j 1 (by simp [arity,hj])]
  cases hc : contact j with
  | interior a b c => simp [hc,Upper.isBoundary] at hh
  | boundary a b =>
    let W := witness j
    let A := centers a
    let B := centers b
    let s := -(cross W B)/(cross W A-cross W B)
    have hd : cross W A-cross W B ≠ 0 := by
      simpa [W,witness,hc,denExpr,A,B,centers,centerAt] using denominator_ne_zero j
    have hs (k : Fin 2) : eval exactRoot (shareExpr (.boundary a b) k.val) =
        if k.val=0 then s else 1-s := by
      fin_cases k <;> simp [s,W,witness,hc,A,B,shareExpr,shareCoordinates,shareCoefficients,
        centerAt,eval]; ring
    have hs₀ : eval exactRoot (shareExpr (.boundary a b) 0) = s := hs 0
    have hs₁ : eval exactRoot (shareExpr (.boundary a b) 1) = 1-s := hs 1
    change cross W (vadd (vsmul (contactWeight j*eval exactRoot (shareExpr (.boundary a b) 0))
      (vsub W A)) (vsmul (contactWeight j*eval exactRoot (shareExpr (.boundary a b) 1))
      (vsub W B))) = 0
    rw [hs₀,hs₁]
    have hs' : s * cross W A + (1-s) * cross W B = 0 := by
      dsimp only [s]
      field_simp [hd]
      ring
    calc
      _ = -(contactWeight j) * (s * cross W A + (1-s) * cross W B) := by
        dsimp only [cross,vadd,vsmul,vsub,Prod.fst,Prod.snd]
        ring
      _ = 0 := by rw [hs',mul_zero]

def reaction (v : Fin 71) : ℝ := if v ∈ boundaryNodes then dot (force v) (criticalNodes v) else 0

def CenterBalance : Prop := ∀ i : Fin 28, force (i.castLE (by decide)) = (0,0)

private theorem witness_from_vertex : ∀ v : Fin 71, 28 ≤ v.val →
    witnessLabel (contactAt v) = v ∧ (v ∈ boundaryNodes ↔ (contactAt v).val < 16) := by native_decide

theorem witness_radial (v : Fin 71) (hv : 28 ≤ v.val) :
    force v = vsmul (reaction v) (criticalNodes v) := by
  obtain ⟨he,hm⟩ := witness_from_vertex v hv
  by_cases hb : v ∈ boundaryNodes
  · have ht := boundary_tangent (contactAt v) (hm.mp hb)
    have hpoint : witness (contactAt v) = criticalNodes v :=
      (node_witness _).symm.trans (congrArg criticalNodes he)
    rw [hpoint,he] at ht
    have hu := critical_anchors_unit v hb
    dsimp [cross] at ht
    dsimp [sqNorm] at hu
    simp only [reaction,ite_eq_left hb]
    apply Prod.ext <;> dsimp [vsmul,dot]
    · linear_combination -(force v).1 * hu - (criticalNodes v).2 * ht
    · linear_combination -(force v).2 * hu + (criticalNodes v).1 * ht
  · have h := free_witness (contactAt v) (fun h => hb (hm.mpr h))
    rw [he] at h
    simpa [reaction,hb,vsmul] using h

theorem radial_force (hc : CenterBalance) (v : Fin 71) :
    force v = vsmul (reaction v) (criticalNodes v) := by
  by_cases hv : v.val < 28
  · let i : Fin 28 := ⟨v.val,hv⟩
    have h := hc i
    have hn : v ∉ boundaryNodes := by simp [boundaryNodes]; omega
    have hv' : i.castLE (by decide : 28 ≤ 71) = v := Fin.ext rfl
    simpa [hv',reaction,hn,vsmul] using h
  · exact witness_radial v (by omega)

theorem reaction_nonneg (v : Fin 71) : 0 ≤ reaction v := by
  by_cases hv : v ∈ boundaryNodes
  · rw [reaction,ite_eq_left hv]
    have h55 : 55 ≤ v.val := by simpa [boundaryNodes] using hv
    obtain ⟨he,hm⟩ := witness_from_vertex v (by omega)
    let j := contactAt v
    have hj : j.val < 16 := hm.mp hv
    have hlen : length (criticalNodes v) = 1 := by
      have hs := length_sq (criticalNodes v)
      rw [critical_anchors_unit v hv] at hs
      nlinarith only [hs,length_nonneg (criticalNodes v)]
    have hleg (s : Fin 2) : 0 ≤ dot (stress (leg j (s.castLE (by decide)))) (criticalNodes v) := by
      let k : Fin 3 := s.castLE (by decide)
      have hc := (layout j).2.1 k (by simp [arity,hj,k]; omega)
      have ht := rod_incidence (leg j k)
      rw [hc.1,he] at ht
      let i := owner (contact j) (slot (leg j k))
      have hu := critical_anchors_unit v hv
      have hh := dot_le_length_mul (criticalNodes (i.castLE (by decide))) (criticalNodes v)
      rw [hlen,mul_one] at hh
      have hb := critical_center_bound i
      have hdot : 0 ≤ dot (vsub (criticalNodes v) (criticalNodes (i.castLE (by decide)))) (criticalNodes v) := by
        dsimp [sqNorm] at hu
        dsimp [dot] at hh
        dsimp [vsub,dot]
        nlinarith only [hh,hu,hb]
      have hp := mul_nonneg (weight_positive (leg j k)).le hdot
      change 0 ≤ dot (weightedForce rods criticalWeight criticalNodes (leg j k)) (criticalNodes v)
      simp only [weightedForce,ht]
      dsimp [dot,vsmul] at hp ⊢
      change 0 ≤ _ at hp
      linarith
    have hf := boundary_force j hj
    rw [he] at hf
    rw [hf]
    have h0 := hleg 0
    have h1 := hleg 1
    dsimp [dot,vadd] at h0 h1 ⊢
    linarith
  · simp [reaction,hv]

theorem total_reaction (hc : CenterBalance) : ∑ v, reaction v = radius^2 := by
  have hv := force_work_identity (fun e => (rods e).1) (fun e => (rods e).2) stress criticalNodes
  change ∑ v, dot (force v) (criticalNodes v) =
    ∑ e, dot (stress e) (vsub (criticalNodes (rods e).1) (criticalNodes (rods e).2)) at hv
  have left (v : Fin 71) : dot (force v) (criticalNodes v) = reaction v := by
    by_cases h : v ∈ boundaryNodes
    · simp [reaction,h]
    · rw [radial_force hc]
      simp [reaction,h,vsmul,dot]
  have right (e : Fin 113) : dot (stress e) (vsub (criticalNodes (rods e).1) (criticalNodes (rods e).2)) =
      criticalWeight e * sqDist (criticalNodes (rods e).1) (criticalNodes (rods e).2) := by
    dsimp [stress,weightedForce,vsub,vsmul,dot,sqDist]
    ring
  simp_rw [left,right] at hv
  exact hv.trans root_energy

end
end DiskCovering.N28.Lower.Candidate.Reaction
