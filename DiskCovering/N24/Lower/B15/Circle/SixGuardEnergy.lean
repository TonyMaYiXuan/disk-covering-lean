module

public import DiskCovering.N24.Lower.B15.OriginalWord
public import DiskCovering.N24.Lower.B15.Circle.SixGuardData
public import DiskCovering.N24.Lower.B15.Circle.GuardAngles
public import DiskCovering.N24.Lower.B15.Circle.SixGuardMultiplicity
meta import DiskCovering.N24.Lower.B15.OriginalWord
meta import DiskCovering.N24.Lower.B15.Circle.SixGuardData
meta import DiskCovering.N24.Lower.B15.Circle.SixGuardMultiplicity

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Graph.RoundedSchur DiskCovering.N24.Lower.B15.Circle.SixGuardRods
open scoped BigOperators

abbrev Mark := Fin 37
abbrev PairId := Fin 15
def value (m : Mark) (k : ℕ) := (DiskCovering.N24.Lower.B15.Circle.SixGuardData.words.getD (72*m.val+k) 0).toNat
def tag (m : Mark) : Core := ⟨value m 0 % 39,by omega⟩
def guard (m : Mark) (j : Port) : Fin 6 := ⟨value m (1+j.val)%6,by omega⟩
def mass (m : Mark) (e : Fin 48) := value m (9+e.val)
def stiff (m : Mark) (e : PairId) := value m (57+e.val)
def ends : PairId → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def pin (j : Fin 6) : Node := j.castLE (by decide)
def boundaryEdge (p : PairId) := (pin (ends p).1,pin (ends p).2)
def input (m : Mark) := net (edge (tag m) (guard m)) (mass m)
def eliminateOrder := ((List.range 25).map (·+6)).reverse
def accepted (m : Mark) : Bool :=
  match runIndices eliminateOrder (input m) with
  | none => false
  | some W => decide (∀ i j : Node,W i j = net boundaryEdge (stiff m) i j)
private theorem checks : ∀ m : Mark, accepted m = true ∧ WellFormed (input m) ∧
    ∑ e, mass m e ≤ massScale := by native_decide

noncomputable section

theorem bound (m : Mark) (z : Node → Point) {T : ℝ} (ht : 0≤T)
    (rods : ∀ e, sqDist (z (edge (tag m) (guard m) e).1) (z (edge (tag m) (guard m) e).2)≤T) :
    (∑ p, (stiff m p:ℝ)*sqDist (z (pin (ends p).1)) (z (pin (ends p).2))) ≤ (massScale:ℝ)*T := by
  obtain ⟨hc,hw,hm⟩ := checks m
  unfold accepted at hc
  cases h : runIndices eliminateOrder (input m) with
  | none => simp [h] at hc
  | some W =>
    simp only [h] at hc
    have eq : W = net boundaryEdge (stiff m) :=
      funext fun i => funext fun j => (of_decide_eq_true hc) i j
    have en := (runIndices_sound eliminateOrder (input m) W hw h).2 z
    rw [eq, input, cast_net, cast_net, networkEnergy_edgeNetwork, networkEnergy_edgeNetwork] at en
    refine en.trans ?_
    calc
      _ ≤ ∑ e,(mass m e:ℝ)*T := Finset.sum_le_sum (fun e _ =>
        mul_le_mul_of_nonneg_left (rods e) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [←Finset.sum_mul,←Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ht

def relabel (σ : Fin 6 ≃ Fin 6) (v : Node) : Node :=
  if h : v.val<6 then pin (σ ⟨v.val,h⟩) else v

private theorem fixed (σ : Fin 6 ≃ Fin 6) (v : V) : relabel σ (embed v) = embed v := by
  have h : ¬(embed v).val<6 := by unfold embed; split <;> dsimp <;> omega
  simp [relabel,h]

private theorem atPin (σ : Fin 6 ≃ Fin 6) (v : Fin 6) : relabel σ (pin v)=pin (σ v) := by
  simp [relabel,pin,v.isLt]

private theorem edges (σ : Fin 6 ≃ Fin 6) (i : Core) (g : Port → Fin 6) (e : Fin 48) :
    (relabel σ (edge i g e).1,relabel σ (edge i g e).2)=edge i (σ ∘ g) e := by
  by_cases h : e.val<24
  · simp only [edge,dite_eq_left h,fixed]
  · by_cases last : e.val%3=2
    · simp only [edge,dite_eq_right h,ite_eq_left last,fixed,Function.comp_apply]
      exact congrArg (fun v => (embed (anchor _), v)) (atPin σ _)
    · simp only [edge,dite_eq_right h,ite_eq_right last,fixed]

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)
variable (H : ActualLayer D C) (L : DiskCovering.N24.Lower.B15.Circle.CoreLabels.Labels D C) (i : Core) (a : Action)

structure Priced where
  physical : Realization D C H L i a
  double_guards : (Minimality.OriginalCapacity.repeated D C.rim).card=2
  multiplicity : ∀ j∈B14.SupportCircle.used D C.rim, (B14.SupportCircle.hits D C.rim j).card=
    if j∈Minimality.OriginalCapacity.repeated D C.rim then 2 else 1
  winding : (∑ j, DiskCovering.N24.Lower.B15.Circle.GuardAngles.step D C j)=1
  turn_nonneg : ∀ j,0≤DiskCovering.N24.Lower.B15.Circle.GuardAngles.step D C j
  turn_bound : ∀ j, |DiskCovering.N24.Lower.B15.Circle.GuardAngles.step D C j|≤(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)
  budget : ∀ (m : Mark) (σ : Fin 6 ≃ Fin 6), tag m=i → (σ ∘ guard m)=physical.guard →
    (∑ p, (stiff m p:ℝ)*sqDist (D.center (D.boundary.owner (physical.owners (σ (ends p).1))))
       (D.center (D.boundary.owner (physical.owners (σ (ends p).2))))) ≤ (massScale:ℝ)*D.rho^2

  radii : ∀ t, ∃ k : Radial.DirectPrice.Bin,
    (Radial.DirectPrice.low k:ℝ)≤(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (physical.owners t) ∧
    (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (physical.owners t)≤(Radial.DirectPrice.high k:ℝ) ∧
    1+(Radial.DirectPrice.tmin k:ℝ)≤DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.normRadius (physical.points (pin t)) ∧
    DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.normRadius (physical.points (pin t))≤DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.cut/comparisonRadius
  clipped : ∀ (m : Mark) (σ : Fin 6 ≃ Fin 6), tag m=i → (σ ∘ guard m)=physical.guard →
    (∑ p, (stiff m p:ℝ)*sqDist (DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.clip (physical.points (pin (σ (ends p).1))))
      (DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.clip (physical.points (pin (σ (ends p).2))))) ≤ (massScale:ℝ)

theorem actual (X : Realization D C H L i a) (hr : R≤comparisonRadius) (hb : D.B=15)
    (hk : (B14.SupportCircle.used D C.rim).card=6) : Nonempty (Priced D C H L i a) := by
  have hu:=D.rho_lt.le.trans hr
  have networks (m : Mark) (σ : Fin 6 ≃ Fin 6) (hi : tag m=i) (hg : (σ ∘ guard m)=X.guard)
      (e : Fin 48) : sqDist ((X.points ∘ relabel σ) (edge (tag m) (guard m) e).1)
        ((X.points ∘ relabel σ) (edge (tag m) (guard m) e).2)≤D.rho^2 := by
    have eq := edges σ (tag m) (guard m) e
    rw [hi,hg] at eq
    have a1 : relabel σ (edge i (guard m) e).1 = (edge i X.guard e).1 := congrArg Prod.fst eq
    have a2 : relabel σ (edge i (guard m) e).2 = (edge i X.guard e).2 := congrArg Prod.snd eq
    simp only [Function.comp_apply,hi]
    rw [a1,a2]
    exact X.rod_bound e
  obtain ⟨nr,multiplicity⟩ := DiskCovering.N24.Lower.B15.Circle.SixGuardMultiplicity.actual D C H hb hu hk
  refine ⟨⟨X,nr,multiplicity,DiskCovering.N24.Lower.B15.Circle.GuardAngles.winding D C hu,DiskCovering.N24.Lower.B15.OriginalWord.step_nonneg D C H hr hb,DiskCovering.N24.Lower.B15.Circle.GuardAngles.bounded D C hu,?_,?_,?_⟩⟩
  · intro m σ hi hg
    have b := bound m (X.points ∘ relabel σ) (sq_nonneg D.rho) (networks m σ hi hg)
    have pins (v : Fin 6) : X.points (relabel σ (pin v)) =
        D.center (D.boundary.owner (X.owners (σ v))) :=
      (congrArg X.points (atPin σ v)).trans (X.owners_at (σ v))
    simpa only [Function.comp_apply,pins] using b
  · intro t
    simpa only [pin,X.owners_at] using DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.actual D hu (X.owners t)
  · intro m σ hi hg
    have b := bound m (DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.clip ∘ X.points ∘ relabel σ) (by norm_num : (0:ℝ)≤1)
      (fun e => DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.rods D.radius_nonneg hu (networks m σ hi hg e))
    simpa only [Function.comp_apply,atPin,mul_one] using b

end
end DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy
