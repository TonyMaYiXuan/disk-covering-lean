module

public import DiskCovering.N28.Configuration
public import DiskCovering.N28.Upper.Incidence
public import DiskCovering.N28.Lower.Candidate.Resistance
meta import DiskCovering.N28.Configuration
meta import DiskCovering.N28.Upper.Incidence
meta import DiskCovering.N28.Lower.Candidate.Resistance

@[expose] public section

/-! The 28 centers, 27 circumcenters and 16 oriented boundary witnesses
are evaluated at the single isolated KKT root. A rod's weight is its
contact-orbit multiplier divided by the orbit size, times its center's share. -/
namespace DiskCovering.N28.Lower.Candidate
open Root (upperRadius)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Energy.Graph (weightedEnergy)
open DiskCovering.N28.Root DiskCovering.N28.Root.Expr
open scoped BigOperators

def contactOfRod (e : Fin 113) : Fin 43 :=
  if h : e.val < 32 then ⟨e.val/2, by omega⟩ else ⟨16+(e.val-32)/3, by omega⟩

def slot (e : Fin 113) : Nat :=
  if e.val < 32 then e.val%2 else (e.val-32)%3

def owner (ct : Root.Contact) (s : Nat) : Fin 28 :=
  match ct with
  | .boundary a b => if s=0 then a else b
  | .interior a b c => if s=0 then a else if s=1 then b else c

def witnessLabel (j : Fin 43) : Fin 71 :=
  if h : j.val < 16 then ⟨55+j.val, by omega⟩ else ⟨28+(j.val-16), by omega⟩

theorem rod_incidence : ∀ e, rods e =
    (witnessLabel (contactOfRod e), (owner (contact (contactOfRod e)) (slot e)).castLE (by decide)) := by
  native_decide

abbrev witnessExpr := Upper.witnessE

def contactAt (v : Fin 71) : Fin 43 :=
  if h : v.val < 55 then ⟨16+(v.val-28),by omega⟩ else ⟨v.val-55,by omega⟩

def vertexExpr (v : Fin 71) : EPoint :=
  if h : v.val < 28 then centerExpr ⟨v.val,h⟩
  else witnessExpr (contact (contactAt v))

noncomputable def criticalNodes (v : Fin 71) : Point := pointAt exactRoot (vertexExpr v)

theorem actual_centers (i : Fin 28) : criticalNodes (i.castLE (by decide)) = centers i := by
  simp [criticalNodes,vertexExpr,centers,centerAt,i.isLt]

private theorem label_facts : (∀ j : Fin 43, (¬ ((witnessLabel j).val < 28)) ∧
    contactAt (witnessLabel j) = j) ∧
    (∀ v ∈ boundaryNodes, witnessLabel (contactAt v) = v ∧ Upper.isBoundary (contact (contactAt v)) = true) ∧
    (∀ e, owner (contact (contactOfRod e)) (slot e) ∈ Upper.members (contact (contactOfRod e))) := by
  native_decide

theorem node_witness (j : Fin 43) : criticalNodes (witnessLabel j) =
    pointAt exactRoot (Upper.witnessE (contact j)) := by
  simp only [criticalNodes,vertexExpr,dite_eq_right (label_facts.1 j).1,(label_facts.1 j).2,witnessExpr]

theorem critical_rods_tight (e : Fin 113) :
    sqDist (criticalNodes (rods e).1) (criticalNodes (rods e).2) = radius^2 := by
  rw [rod_incidence e]
  simpa only [node_witness,actual_centers,centers,radius] using
    Upper.direct_contact_rod exactRoot_isRoot (contactOfRod e) _ (label_facts.2.2 e)

theorem critical_anchors_unit (v : Fin 71) (hv : v ∈ boundaryNodes) :
    sqNorm (criticalNodes v) = 1 := by
  obtain ⟨he,hb⟩ := label_facts.2.1 v hv
  calc
    _ = sqNorm (criticalNodes (witnessLabel (contactAt v))) := by rw [he]
    _ = _ := by rw [node_witness,Upper.direct_witness_eq exactRoot_isRoot]; exact Upper.contact_unit exactRoot_isRoot _ hb

def shareCoordinates (ct : Root.Contact) : Expr × Expr :=
  let p := witnessExpr ct
  match ct with
  | .boundary a b =>
    let aa := determinant p (centerExpr a)
    let bb := determinant p (centerExpr b)
    (divide (negative bb) (minus aa bb), .lit 0)
  | .interior a b c =>
    let u := subPoint (centerExpr b) (centerExpr a)
    let v := subPoint (centerExpr c) (centerExpr a)
    let h := subPoint p (centerExpr a)
    (divide (determinant h v) (determinant u v), divide (determinant u h) (determinant u v))

/-- Boundary shares are α and 1−α. Interior shares are 1−α−β, α and β. -/
def shareCoefficients (ct : Root.Contact) (k : Nat) : Int × Int × Int :=
  match ct with
  | .boundary _ _ => if k=0 then (0,1,0) else (1,-1,0)
  | .interior _ _ _ => if k=0 then (1,-1,-1) else if k=1 then (0,1,0) else (0,0,1)

def shareExpr (ct : Root.Contact) (k : Nat) : Expr :=
  let point := shareCoordinates ct
  let c := shareCoefficients ct k
  plus (.lit c.1) (plus (prod (.lit c.2.1) point.1) (prod (.lit c.2.2) point.2))

def orbitSize (o : Fin 23) : Nat :=
  ((Finset.univ : Finset (Fin 43)).filter (fun j => orbit j = o)).card

def weightExpr (e : Fin 113) : Expr :=
  let j := contactOfRod e
  let o := orbit j
  let multiplier :=  divide (.coord (muIndex o)) (.lit (orbitSize o : ℚ))
  prod multiplier (shareExpr (contact j) (slot e))

noncomputable def criticalWeight (e : Fin 113) : ℝ := eval exactRoot (weightExpr e)

private def coeff (e : Fin 113) := shareCoefficients (contact (contactOfRod e)) (slot e)

private theorem share_sums : ∀ j : Fin 43,
    (∑ e : Fin 113, if contactOfRod e = j then (coeff e).1 else 0) = 1 ∧
    (∑ e : Fin 113, if contactOfRod e = j then (coeff e).2.1 else 0) = 0 ∧
    (∑ e : Fin 113, if contactOfRod e = j then (coeff e).2.2 else 0) = 0 := by native_decide

private theorem collect {E J : Type*} [Fintype E] [Fintype J] [DecidableEq J]
    (label : E → J) (factor : E → ℤ) (z : J → ℝ) :
    (∑ e, (factor e : ℝ)*z (label e)) =
      ∑ j, ((∑ e, if label e = j then factor e else 0 : ℤ) : ℝ)*z j := by
  calc
    _ = ∑ e, ∑ j, if label e = j then (factor e : ℝ)*z j else 0 := by simp
    _ = ∑ j, ∑ e, if label e = j then (factor e : ℝ)*z j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp_all

private noncomputable def orbitPart (k : Fin 23) : ℝ :=
  exactRoot (muIndex k) / (orbitSize k : ℝ)

private theorem count_orbits (k : Fin 23) :
    (∑ j : Fin 43, if orbit j = k then (1 : ℤ) else 0) = (orbitSize k : ℤ) ∧ 0 < orbitSize k := by
  have h : ∀ k : Fin 23, (∑ j : Fin 43, if orbit j = k then (1 : ℤ) else 0) = (orbitSize k : ℤ) ∧
      0 < orbitSize k := by native_decide
  exact h k

private theorem normalized_multipliers : ∑ k : Fin 23, exactRoot (muIndex k) = 1 := by
  have h := congrFun exactRoot_isRoot.2 (51 : Fin 52)
  change eval exactRoot (equation (51 : Fin 52)) = 0 at h
  have he : equation (51 : Fin 52) = normalization := by rfl
  rw [he] at h
  simp only [normalization,minus,eval_plus,eval_negative,eval,eval_sumE,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply] at h
  norm_num at h
  linarith only [h]

theorem weight_orbit_sum (f : Fin 23 → ℝ) :
    (∑ e : Fin 113, criticalWeight e * f (orbit (contactOfRod e))) =
    ∑ k : Fin 23, exactRoot (muIndex k) * f k := by
  let m := fun j : Fin 43 => orbitPart (orbit j) * f (orbit j)
  let x := fun j : Fin 43 => eval exactRoot (shareCoordinates (contact j)).1
  let y := fun j : Fin 43 => eval exactRoot (shareCoordinates (contact j)).2
  have hw (e : Fin 113) : criticalWeight e * f (orbit (contactOfRod e)) =
      ((coeff e).1 : ℝ)*m (contactOfRod e)
      + ((coeff e).2.1 : ℝ)*(m (contactOfRod e)*x (contactOfRod e))
      + ((coeff e).2.2 : ℝ)*(m (contactOfRod e)*y (contactOfRod e)) := by
    simp [criticalWeight,weightExpr,shareExpr,m,x,y,coeff,orbitPart,divide,
      eval,div_eq_mul_inv]; ring
  simp_rw [hw,Finset.sum_add_distrib]
  rw [collect contactOfRod (fun e => (coeff e).1) m,
      collect contactOfRod (fun e => (coeff e).2.1) (fun j => m j*x j),
      collect contactOfRod (fun e => (coeff e).2.2) (fun j => m j*y j)]
  simp only [fun j => (share_sums j).1,fun j => (share_sums j).2.1,
    fun j => (share_sums j).2.2,Int.cast_one,Int.cast_zero,one_mul,zero_mul,
    Finset.sum_const_zero,add_zero]
  have hh := collect orbit (fun _ => (1:ℤ)) (fun k => orbitPart k*f k)
  simp only [Int.cast_one,one_mul] at hh
  rw [show (∑ j, m j) = _ from hh]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨he,hp⟩ := count_orbits k
  rw [he]
  have hz : (orbitSize k : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [orbitPart,hz,div_eq_mul_inv,mul_left_comm,mul_comm]

/-- Each original contact carries exactly its prescribed fraction of the
orbit multiplier, even when the weight sum is tested against an orbit function. -/
theorem weight_sum : ∑ e : Fin 113, criticalWeight e = 1 := by
  simpa using (weight_orbit_sum (fun _ => 1)).trans (by simpa using normalized_multipliers)

theorem root_energy : weightedEnergy rods criticalWeight criticalNodes = radius^2 := by
  simp only [weightedEnergy,critical_rods_tight,← Finset.sum_mul,weight_sum,one_mul]

/-- Bound the *real* weight expressions on the root box by the conservative
prices that were used to find the 28 simple paths. -/
private theorem weights_checked : ∀ e : Fin 113,
    fits inputBox (weightExpr e) ⟨weightFloor e, 1⟩ = true := by native_decide

theorem weight_floor_le (e : Fin 113) : (weightFloor e : ℝ) ≤ criticalWeight e :=
  (fits_sound exactRoot_isRoot.1 (weights_checked e)).2.1

theorem weight_positive (e : Fin 113) : 0 < criticalWeight e :=
  (show (0:ℝ) < (weightFloor e : ℝ) by exact_mod_cast (route_bounds.1 e)).trans_le
    (weight_floor_le e)

private theorem center_disks_checked : ∀ i : Fin 28,
    fits inputBox (normSq (centerExpr i)) ⟨0,(189/200)^2⟩ = true := by native_decide

theorem critical_center_bound (i : Fin 28) : length (criticalNodes (i.castLE (by decide))) ≤ 189/200 := by
  have hh := (fits_sound exactRoot_isRoot.1 (center_disks_checked i)).2.2
  have he : eval exactRoot (normSq (centerExpr i)) = sqNorm (centers i) := by
    simp [normSq,square,sqNorm,centers,centerAt,pointAt,pow_two]
  rw [he] at hh
  rw [actual_centers]
  have h := length_sq (centers i)
  norm_num at hh
  nlinarith only [hh,h,length_nonneg (centers i)]

theorem candidate_cap_of_energy (z : Fin 71 → Point) (d : ℝ)
    (hd : d ≤ 800000*upperRadius*(upperRadius-radius))
    (hE : weightedEnergy rods criticalWeight (fun v => vsub (z v) (criticalNodes v)) ≤
      upperRadius^2-radius^2+radius^2*d)
    (hanchor : ∀ v ∈ boundaryNodes, length (vsub (z v) (criticalNodes v)) ≤ Real.sqrt d)
    (i : Fin 28) : length (z (i.castLE (by decide))) < 24/25 := by
  have hfloor : radiusFloor ≤ (rootLowerQ : ℝ) := by norm_num [radiusFloor,rootLowerQ]
  apply centers_inside_of_energy criticalNodes z criticalWeight
    (hfloor.trans radius_bracket.1.le) _ _ _ weight_floor_le critical_center_bound hanchor i
  · exact radius_lt_upperRadius.le
  · exact hd
  · exact hE

end DiskCovering.N28.Lower.Candidate
