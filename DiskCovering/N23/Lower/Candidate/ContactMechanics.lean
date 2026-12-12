module

public import DiskCovering.N23.Lower.Candidate.Constraints
public import DiskCovering.Energy.Graph.Stationarity

@[expose] public section

/-! Direct mechanics of the actual face and boundary contacts. These
identities turn the root chart's 99 zero rod derivatives into left-null
vectors of a sparse contact Jacobian. No circumradius derivative oracle is
needed: the Jacobian is defined by the actual barycentric rod forces. -/
namespace DiskCovering.N23.Lower.Candidate.ContactMechanics
open Geometry.Basic (cross dot sqNorm vsub)
open scoped BigOperators
noncomputable section

def barycentric (a b c q : Point) : Fin 3 → ℝ :=
  let D := cross (vsub b a) (vsub c a)
  let β := cross (vsub q a) (vsub c a)/D
  let γ := cross (vsub b a) (vsub q a)/D
  ![1-β-γ,β,γ]

theorem barycentric_sum (a b c q : Point) : ∑ i, barycentric a b c q i = 1 := by
  simp [barycentric,Fin.sum_univ_succ]

theorem barycentric_balance (a b c q : Point)
    (hD : cross (vsub b a) (vsub c a) ≠ 0) :
    (∑ i : Fin 3, barycentric a b c q i*(vsub (![a,b,c] i) q).1) = 0 ∧
    (∑ i : Fin 3, barycentric a b c q i*(vsub (![a,b,c] i) q).2) = 0 := by
  dsimp [cross,vsub] at hD
  constructor <;> simp [barycentric,Fin.sum_univ_succ,cross,vsub]
  all_goals
    generalize hdet : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) = Δ at hD ⊢
    field_simp [hD]
    rw [← hdet]
    ring

def boundaryWeight (a b q : Point) : ℝ :=
  -dot b (Energy.Graph.Stationarity.tangent q)/dot (vsub a b) (Energy.Graph.Stationarity.tangent q)

def boundaryForce (a b q : Point) : Point :=
  let α := boundaryWeight a b q
  (α*(a.1-q.1)+(1-α)*(b.1-q.1),
   α*(a.2-q.2)+(1-α)*(b.2-q.2))

theorem boundary_tangent_balance (a b q : Point)
    (hD : dot (vsub a b) (Energy.Graph.Stationarity.tangent q) ≠ 0) :
    dot (boundaryForce a b q) (Energy.Graph.Stationarity.tangent q) = 0 := by
  dsimp [dot,vsub,Energy.Graph.Stationarity.tangent] at hD
  dsimp [boundaryForce,boundaryWeight,dot,vsub,Energy.Graph.Stationarity.tangent]
  generalize hden : (a.1-b.1)*(-q.2)+(a.2-b.2)*q.1 = Δ at hD ⊢
  field_simp [hD]
  rw [← hden]
  ring

theorem dot_decomposition (q F v : Point) :
    sqNorm q*dot F v = dot F q*dot q v+
      dot F (Energy.Graph.Stationarity.tangent q)*dot (Energy.Graph.Stationarity.tangent q) v := by
  dsimp [sqNorm,dot,Energy.Graph.Stationarity.tangent]
  ring

theorem boundary_velocity_balance (a b q v : Point)
    (hD : dot (vsub a b) (Energy.Graph.Stationarity.tangent q) ≠ 0)
    (hunit : sqNorm q = 1) (hunitDerivative : dot q v = 0) :
    dot (boundaryForce a b q) v = 0 := by
  have h := dot_decomposition q (boundaryForce a b q) v
  rw [hunit,hunitDerivative,boundary_tangent_balance a b q hD] at h
  simpa using h

/-- Discrete differentiation with a moving witness: the witness-velocity
term vanishes after combining the rods with their actual barycentric or
boundary weights. -/
theorem contact_work {I : Type*} [Fintype I]
    (α : I → ℝ) (rod velocity : I → Point) (qv : Point)
    (hrod : ∀ i, dot (rod i) (vsub (velocity i) qv) = 0)
    (hwitness : dot (∑ i, α i*(rod i).1,∑ i, α i*(rod i).2) qv = 0) :
    ∑ i, α i*dot (rod i) (velocity i) = 0 := by
  have hz : (∑ i, α i*dot (rod i) (vsub (velocity i) qv)) = 0 := by simp [hrod]
  have hid : (∑ i, α i*dot (rod i) (vsub (velocity i) qv)) =
      (∑ i, α i*dot (rod i) (velocity i))-
        dot (∑ i, α i*(rod i).1,∑ i, α i*(rod i).2) qv := by
    simp only [dot,vsub,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_mul]
    simp only [mul_assoc]
    ring
  rw [hid,hwitness,sub_zero] at hz
  exact hz

theorem face_work (a b c q av bv cv qv : Point)
    (hD : cross (vsub b a) (vsub c a) ≠ 0)
    (ha : dot (vsub a q) (vsub av qv) = 0)
    (hb : dot (vsub b q) (vsub bv qv) = 0)
    (hc : dot (vsub c q) (vsub cv qv) = 0) :
    ∑ i : Fin 3, barycentric a b c q i*
      dot (vsub (![a,b,c] i) q) (![av,bv,cv] i) = 0 := by
  apply contact_work (barycentric a b c q)
    (fun i => vsub (![a,b,c] i) q) ![av,bv,cv] qv
  · intro i
    fin_cases i <;> assumption
  · rw [(barycentric_balance a b c q hD).1,(barycentric_balance a b c q hD).2]
    simp [dot]

theorem boundary_work (a b q av bv qv : Point)
    (hD : dot (vsub a b) (Energy.Graph.Stationarity.tangent q) ≠ 0)
    (hunit : sqNorm q = 1) (hunitDerivative : dot q qv = 0)
    (ha : dot (vsub a q) (vsub av qv) = 0)
    (hb : dot (vsub b q) (vsub bv qv) = 0) :
    boundaryWeight a b q*dot (vsub a q) av+
      (1-boundaryWeight a b q)*dot (vsub b q) bv = 0 := by
  have hh := contact_work (I := Fin 2) ![boundaryWeight a b q,1-boundaryWeight a b q]
    (fun i => vsub (![a,b] i) q) ![av,bv] qv
    (by intro i; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_succ,vsub,boundaryForce] using
      boundary_velocity_balance a b q qv hD hunit hunitDerivative)
  simpa [Fin.sum_univ_succ] using hh

def faceOwner (f : Fin 23) : Fin 3 → Fin 23 :=
  let t := DiskCovering.N23.Lower.Candidate.Input.activeFaces[f.val]!
  ![t.1,t.2.1,t.2.2]
def boundaryOwner (b : Fin 15) : Fin 2 → Fin 23 :=
  ![DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[b.val]!,DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[(b.val+1)%15]!]

def facePrices (p q : Fin 23 → Point) (f : Fin 23) : Fin 3 → ℝ :=
  barycentric (p (faceOwner f 0)) (p (faceOwner f 1)) (p (faceOwner f 2)) (q f)
def outerPrices (p : Fin 23 → Point) (q : Fin 15 → Point) (b : Fin 15) : Fin 2 → ℝ :=
  let α := boundaryWeight (p (boundaryOwner b 0)) (p (boundaryOwner b 1)) (q b)
  ![α,1-α]

def faceGradient (p q : Fin 23 → Point) (f : Fin 23) (i : Fin 23) : Point :=
  (∑ j : Fin 3, if faceOwner f j = i then
      2*facePrices p q f j*(p i).1-2*facePrices p q f j*(q f).1 else 0,
   ∑ j : Fin 3, if faceOwner f j = i then
      2*facePrices p q f j*(p i).2-2*facePrices p q f j*(q f).2 else 0)
def outerGradient (p : Fin 23 → Point) (q : Fin 15 → Point) (b : Fin 15)
    (i : Fin 23) : Point :=
  (∑ j : Fin 2, if boundaryOwner b j = i then
      2*outerPrices p q b j*(p i).1-2*outerPrices p q b j*(q b).1 else 0,
   ∑ j : Fin 2, if boundaryOwner b j = i then
      2*outerPrices p q b j*(p i).2-2*outerPrices p q b j*(q b).2 else 0)

def gradient (p qf : Fin 23 → Point) (qb : Fin 15 → Point)
    (k : Fin 38) (i : Fin 23) : Point :=
  if h : k.val < 23 then faceGradient p qf ⟨k.val,h⟩ i
  else outerGradient p qb ⟨k.val-23,by omega⟩ i

def augmented (p qf : Fin 23 → Point) (qb : Fin 15 → Point)
    (i : Fin 46) (k : Fin 38) : ℝ :=
  if h : i.val < 45 then
    DiskCovering.N23.Lower.Candidate.Constraints.flatten (gradient p qf qb k) ⟨i.val,h⟩ else 1

theorem star_gradient_work {J : Type*} [Fintype J]
    (owner : J → Fin 23) (α : J → ℝ) (p : Fin 23 → Point)
    (q : Point) (velocity : Fin 23 → Point) :
    (∑ i : Fin 23, dot
      (∑ j, if owner j = i then 2*α j*(p i).1-2*α j*q.1 else 0,
       ∑ j, if owner j = i then 2*α j*(p i).2-2*α j*q.2 else 0) (velocity i)) =
      2*∑ j, α j*dot (vsub (p (owner j)) q) (velocity (owner j)) := by
  calc
    _ = ∑ i : Fin 23, ∑ j : J,
        if owner j = i then 2*α j*dot (vsub (p i) q) (velocity i) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [dot,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp [vsub]; ring
    _ = ∑ j : J, ∑ i : Fin 23,
        if owner j = i then 2*α j*dot (vsub (p i) q) (velocity i) else 0 :=
      Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem face_gradient_work (p q : Fin 23 → Point) (f : Fin 23)
    (velocity : Fin 23 → Point) :
    (∑ i, dot (faceGradient p q f i) (velocity i)) =
      2*∑ j, facePrices p q f j*
        dot (vsub (p (faceOwner f j)) (q f)) (velocity (faceOwner f j)) :=
  star_gradient_work (faceOwner f) (facePrices p q f) p (q f) velocity

theorem outer_gradient_work (p : Fin 23 → Point) (q : Fin 15 → Point)
    (b : Fin 15) (velocity : Fin 23 → Point) :
    (∑ i, dot (outerGradient p q b i) (velocity i)) =
      2*∑ j, outerPrices p q b j*
        dot (vsub (p (boundaryOwner b j)) (q b)) (velocity (boundaryOwner b j)) :=
  star_gradient_work (boundaryOwner b) (outerPrices p q b) p (q b) velocity

/-- Removing the rotational gauge does not remove a shape-velocity term:
the deleted y-coordinate is identically zero on the physical chart. -/
theorem flatten_dot (F velocity : Fin 23 → Point) (hv : (velocity 2).2 = 0) :
    (∑ j : Fin 45, DiskCovering.N23.Lower.Candidate.Constraints.flatten F j*DiskCovering.N23.Lower.Candidate.Constraints.flatten velocity j) =
      ∑ i : Fin 23, dot (F i) (velocity i) := by
  norm_num [DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,Fin.sum_univ_succ,dot,hv]
  ring

theorem augmented_tangent (p qf : Fin 23 → Point) (qb : Fin 15 → Point)
    (velocity : Fin 23 → Point) (hv : (velocity 2).2 = 0) (k : Fin 38) :
    (∑ i : Fin 46, augmented p qf qb i k*
      DiskCovering.N23.Lower.Candidate.Constraints.tangent (DiskCovering.N23.Lower.Candidate.Constraints.flatten velocity) i) =
      ∑ i : Fin 23, dot (gradient p qf qb k i) (velocity i) := by
  have hleft (i : Fin 45) :
      augmented p qf qb (Fin.castAdd 1 i) k*
        DiskCovering.N23.Lower.Candidate.Constraints.tangent (DiskCovering.N23.Lower.Candidate.Constraints.flatten velocity) (Fin.castAdd 1 i) =
      DiskCovering.N23.Lower.Candidate.Constraints.flatten (gradient p qf qb k) i*DiskCovering.N23.Lower.Candidate.Constraints.flatten velocity i := by
    simp only [augmented,DiskCovering.N23.Lower.Candidate.Constraints.tangent,Fin.val_castAdd,i.isLt,dite_true]
  have hright (i : Fin 1) :
      augmented p qf qb (Fin.natAdd 45 i) k*
        DiskCovering.N23.Lower.Candidate.Constraints.tangent (DiskCovering.N23.Lower.Candidate.Constraints.flatten velocity) (Fin.natAdd 45 i) = 0 := by
    fin_cases i
    norm_num [augmented,DiskCovering.N23.Lower.Candidate.Constraints.tangent]
  rw [Fin.sum_univ_add (a := 45) (b := 1)]
  simp only [hleft,hright,Finset.sum_const_zero,add_zero]
  exact flatten_dot (gradient p qf qb k) velocity hv

end
end DiskCovering.N23.Lower.Candidate.ContactMechanics
