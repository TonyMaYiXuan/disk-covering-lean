module

public import DiskCovering.N28.Lower.Candidate.Reaction
meta import DiskCovering.N28.Lower.Candidate.Reaction

@[expose] public section

/-! Differentiate the source graph along each of the 28 D1 coordinates.
Contacts are followed through the same oriented chart in a two-sided
neighborhood of the root. Thus the 23 KKT partial derivatives really compute
the virtual work of the 113 physical rods. -/
namespace DiskCovering.N28.Lower.Candidate.VirtualWork
open Geometry.Basic (dot sqNorm)
open Geometry.Circle (mirror mirror_involutive sqDist_mirror sqNorm_mirror)
open Energy.Graph (weightedEnergy)
open Root Root.Expr Upper DiskCovering.N28.Lower.Candidate.Reaction
open scoped BigOperators Topology
noncomputable section

def chart (c : Contact) : Expr :=
  match c with
  | .boundary a b => discr (centerExpr a) (centerExpr b)
  | .interior a b c => areaExpr (centerExpr a) (centerExpr b) (centerExpr c)

def Valid (x : Vector) (c : Contact) : Prop :=
  if isBoundary c then 0 < eval x (chart c) else eval x (chart c) ≠ 0

def movingE (v : Fin 71) : EPoint :=
  if h : v.val < 28 then centerExpr ⟨v.val,h⟩ else contactWitness (contactAt v)

def X (j : Fin 28) (t : ℝ) := Function.update exactRoot (qIndex j) t
def atQ (j : Fin 28) := exactRoot (qIndex j)
def Z (j : Fin 28) (t : ℝ) (v : Fin 71) := pointAt (X j t) (movingE v)
def velocity (j : Fin 28) (v : Fin 71) : Point :=
  (eval exactRoot (partialE (qIndex j) (movingE v).1),
   eval exactRoot (partialE (qIndex j) (movingE v).2))

private theorem regularity :
    (∀ i : Fin 71, ((movingE i).1.bounds inputBox).isSome = true ∧
      ((movingE i).2.bounds inputBox).isSome = true) ∧
    (∀ k : Fin 23, let c := contact (representative k)
      ((chart c).bounds inputBox).isSome = true ∧ domainCheck c = true ∧
      ((level k).bounds inputBox).isSome = true) := by native_decide

private theorem labels :
    (∀ j : Fin 43, (¬(witnessLabel j).val < 28) ∧ contactAt (witnessLabel j) = j) ∧
    (∀ e : Fin 113, preimage (contactOfRod e) (owner (contact (contactOfRod e)) (slot e)) ∈
      members (contact (representative (orbit (contactOfRod e))))) ∧
    (∀ v ∈ boundaryNodes, isBoundary (contact (representative (orbit (contactAt v)))) = true) := by
  native_decide

@[simp] theorem X_at (j : Fin 28) : X j (atQ j) = exactRoot := by simp [X,atQ]

theorem Z_at (j : Fin 28) : Z j (atQ j) = criticalNodes := by
  funext v
  by_cases hv : v.val < 28
  · simp [Z,criticalNodes,vertexExpr,movingE,hv]
  · simpa [Z,criticalNodes,vertexExpr,movingE,hv] using
      (direct_witness_eq exactRoot_isRoot (contactAt v)).symm

theorem derivative (j : Fin 28) (v : Fin 71) :
    HasDerivAt (fun t => (Z j t v).1) (velocity j v).1 (atQ j) ∧
    HasDerivAt (fun t => (Z j t v).2) (velocity j v).2 (atQ j) :=
  ⟨partial_correct _ _ _ (regular_of_checked exactRoot_isRoot.1 (regularity.1 v).1),
   partial_correct _ _ _ (regular_of_checked exactRoot_isRoot.1 (regularity.1 v).2)⟩

private theorem locally_valid (j : Fin 28) (k : Fin 23) :
    ∀ᶠ t in 𝓝 (atQ j), Valid (X j t) (contact (representative k)) := by
  let c := contact (representative k)
  have hh := (regularity.2 k)
  have hd := (partial_correct exactRoot (qIndex j) (chart c)
    (regular_of_checked exactRoot_isRoot.1 hh.1)).continuousAt
  have hdc : ContinuousAt (fun t => eval (X j t) (chart c)) (atQ j) := hd
  change ∀ᶠ t in 𝓝 (atQ j), Valid (X j t) c
  have hchk : domainCheck c = true := hh.2.1
  cases he : c with
  | boundary a b =>
    simp only [he] at hchk hdc
    have hp : 0 < eval exactRoot (chart (.boundary a b)) := positive_sound exactRoot_isRoot.1 hchk
    exact continuousAt_const.eventually_lt hdc (by simpa using hp)
  | interior a b c =>
    simp only [he] at hchk hdc
    have hn : eval exactRoot (chart (.interior a b c)) ≠ 0 :=
      nonzero_sound exactRoot_isRoot.1 hchk
    exact hdc.eventually_ne (by simpa using hn)

theorem chart_geometry (x : Vector) (c : Contact) (ok : Valid x c) :
    (isBoundary c = true → sqNorm (pointAt x (witnessE c)) = 1) ∧
    ∀ p ∈ members c, sqDist (pointAt x (witnessE c)) (centerAt x p) = eval x (levelExpr c) := by
  rw [level_distance]
  cases c with
  | boundary a b =>
    have hg := boundary_geometry x (centerExpr a) (centerExpr b) ok
    refine ⟨fun _ => hg.1,?_⟩
    intro p hp
    rcases (by simpa [members] using hp : p=a ∨ p=b) with rfl | rfl
    · rfl
    · exact hg.2.symm
  | interior a b c =>
    have hg := circum_geometry x (centerExpr a) (centerExpr b) (centerExpr c) ok
    refine ⟨by simp [isBoundary],?_⟩
    intro p hp
    rcases (by simpa [members] using hp : p=a ∨ p=b ∨ p=c) with rfl | rfl | rfl
    · rfl
    · exact hg.1.symm
    · exact hg.2.symm

private theorem moving_rod (x : Vector) (e : Fin 113)
    (ok : Valid x (contact (representative (orbit (contactOfRod e))))) :
    sqDist (pointAt x (movingE (rods e).1)) (pointAt x (movingE (rods e).2)) =
      eval x (level (orbit (contactOfRod e))) := by
  let w := contactOfRod e
  let p := owner (contact w) (slot e)
  have hg := (chart_geometry x _ ok).2 (preimage w p) (labels.2.1 e)
  rw [rod_incidence]
  change sqDist (pointAt x (movingE (witnessLabel w)))
    (pointAt x (movingE (p.castLE (by decide : 28 ≤ 71)))) = _
  have hu : movingE (witnessLabel w) = contactWitness w := by simp [movingE,(labels.1 w).1,(labels.1 w).2]
  have hp : pointAt x (movingE (p.castLE (by decide))) = centerAt x p := by simp [movingE,centerAt,p.isLt]
  rw [hu,hp]
  by_cases he : w = representative (orbit w)
  · simpa only [contactWitness,preimage,ite_eq_left he,level] using hg
  · rw [contactWitness,ite_eq_right he,mirrorE_eval]
    rw [preimage,ite_eq_right he,reflected_center] at hg
    calc
      _ = sqDist (mirror (pointAt x (witnessE (contact (representative (orbit w))))))
          (mirror (mirror (centerAt x p))) := by rw [mirror_involutive]
      _ = _ := (sqDist_mirror _ _).trans hg

theorem rod_derivative (j : Fin 28) (e : Fin 113) :
    HasDerivAt (fun t => sqDist (Z j t (rods e).1) (Z j t (rods e).2))
      (eval exactRoot (partialE (qIndex j) (level (orbit (contactOfRod e))))) (atQ j) := by
  let k := orbit (contactOfRod e)
  have h := partial_correct exactRoot (qIndex j) (level k)
    (regular_of_checked exactRoot_isRoot.1 (regularity.2 k).2.2)
  apply h.congr_of_eventuallyEq
  filter_upwards [locally_valid j k] with t ht
  exact moving_rod _ _ ht

theorem total_work (j : Fin 28) : ∑ v, dot (force v) (velocity j v) = 0 := by
  have hg := Energy.Graph.Stationarity.weightedEnergy_hasDerivAt rods criticalWeight (Z j) (velocity j) (atQ j)
    (fun v => (derivative j v).1) (fun v => (derivative j v).2)
  rw [Z_at] at hg
  have hh := HasDerivAt.fun_sum (fun e (_ : e ∈ (Finset.univ : Finset (Fin 113))) =>
    (rod_derivative j e).const_mul (criticalWeight e))
  change HasDerivAt (fun t => weightedEnergy rods criticalWeight (Z j t))
    (∑ e, criticalWeight e * eval exactRoot (partialE (qIndex j) (level (orbit (contactOfRod e)))))
    (atQ j) at hh
  rw [weight_orbit_sum (fun k => eval exactRoot (partialE (qIndex j) (level k)))] at hh
  have hk := exactRoot_isRoot.stationary j
  simp_rw [stationary_derivative exactRoot_isRoot.1] at hk
  rw [hk] at hh
  have hh' := hg.unique hh
  change 2 * ∑ v, dot (force v) (velocity j v) = 0 at hh'
  linarith

theorem anchor_velocity (j : Fin 28) (v : Fin 71) (hv : v ∈ boundaryNodes) :
    dot (criticalNodes v) (velocity j v) = 0 := by
  have hl : 55 ≤ v.val := by simpa [boundaryNodes] using hv
  let w := contactAt v
  let k := orbit w
  have hnorm : (fun t => sqNorm (Z j t v)) =ᶠ[𝓝 (atQ j)] (fun _ => (1 : ℝ)) := by
    filter_upwards [locally_valid j k] with t ht
    have hu := (chart_geometry (X j t) _ ht).1 (labels.2.2 v hv)
    change sqNorm (pointAt (X j t) (movingE v)) = 1
    rw [movingE,dite_eq_right (by omega),contactWitness]
    change sqNorm (pointAt (X j t) (if w = representative k then _ else _)) = 1
    by_cases he : w = representative k
    · rw [ite_eq_left he]; exact hu
    · rw [ite_eq_right he,mirrorE_eval,sqNorm_mirror]; exact hu
  have h := (((derivative j v).1).pow 2).add (((derivative j v).2).pow 2)
  have hz : HasDerivAt (fun t => sqNorm (Z j t v)) 0 (atQ j) :=
    (hasDerivAt_const (atQ j) (1:ℝ)).congr_of_eventuallyEq hnorm
  have hh := h.unique hz
  rw [Z_at] at hh
  norm_num at hh
  dsimp [dot]
  nlinarith only [hh]

end
end DiskCovering.N28.Lower.Candidate.VirtualWork
