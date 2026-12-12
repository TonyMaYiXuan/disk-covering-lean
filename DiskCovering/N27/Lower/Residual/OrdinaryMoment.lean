module

public import DiskCovering.N27.Lower.Residual.OrdinaryEnergy
public import DiskCovering.N27.Lower.Energy.QuadraticHomogenization
public import DiskCovering.N27.Lower.Exact.Bundle00

@[expose] public section

/-! Full-domain moment duals for the same ordinary harmonic model.
The normalized simplex is derived from the actual nonnegative deficits
and their one strictly positive total mass. No LP optimum or numerical
stationarity is assumed. Every dual residual is paid exactly. -/
namespace DiskCovering.N27.Lower.Residual.OrdinaryEnergy
open Geometry.Basic (dot)
open scoped BigOperators
open DiskCovering.Exact.Interval

structure MomentCertificate (n rows : ℕ) where
  mass : Bounds
  inverseMass : Bounds
  massLower : DiskCovering.Exact.Interval.AffineBound.Certificate n rows
  massUpper : DiskCovering.Exact.Interval.AffineBound.Certificate n rows
  matrix : Fin n → Fin n → ℚ
  normalizedCap : ℚ
  dual : DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Certificate n

namespace MomentCertificate

def entryBounds {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) (i j : Fin n) : Bounds :=
  addBounds (pointBounds (d.matrix i j))
    (addBounds (scaleBounds c.inverseMass ((d.fullLinear i+d.fullLinear j)/2))
      (scaleBounds (mulBounds c.inverseMass c.inverseMass) (d.fullBase-target)))

def boundsCheck {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) : Bool := d.check && decide (
  (∀ i,0≤(d.system.box i).lo) ∧ 0<c.mass.lo ∧ CheckInv c.mass c.inverseMass ∧
  DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds 1) c.massLower=true ∧
  DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds (-1)) c.massUpper=true ∧
  c.mass.lo≤DiskCovering.Exact.Interval.AffineBound.value d.system c.massLower ∧
  -c.mass.hi≤DiskCovering.Exact.Interval.AffineBound.value d.system c.massUpper ∧
  (∀ i j,c.matrix i j≤(c.entryBounds d target i j).lo) ∧
  0≤c.normalizedCap ∧ (∀ i,(d.system.box i).hi≤c.normalizedCap*c.mass.lo))

def boundsCheckFast {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) : Bool :=
  let dMat := d.fastMatrix
  let dLin := Vector.ofFn d.fullLinear
  let cMat := DiskCovering.Exact.Certificate.FiniteTable.materialize c.matrix
  let tail := scaleBounds (mulBounds c.inverseMass c.inverseMass) (d.fullBase-target)
  d.check && decide (
    (∀ i, 0 ≤ (d.system.box i).lo) ∧ 0 < c.mass.lo ∧ CheckInv c.mass c.inverseMass ∧
    DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds 1) c.massLower = true ∧
    DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds (-1)) c.massUpper = true ∧
    c.mass.lo ≤ DiskCovering.Exact.Interval.AffineBound.value d.system c.massLower ∧
    -c.mass.hi ≤ DiskCovering.Exact.Interval.AffineBound.value d.system c.massUpper ∧
    (∀ i j, cMat.get i j ≤ (addBounds (pointBounds (dMat.get i j))
      (addBounds (scaleBounds c.inverseMass ((dLin.get i + dLin.get j)/2)) tail)).lo) ∧
    0 ≤ c.normalizedCap ∧ (∀ i, (d.system.box i).hi ≤ c.normalizedCap * c.mass.lo))

theorem boundsCheckFast_eq {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) :
    c.boundsCheckFast d target = c.boundsCheck d target := by
  unfold boundsCheckFast boundsCheck entryBounds
  dsimp only
  simp only [DiskCovering.N27.Lower.Residual.OrdinaryEnergy.Model.fastMatrix_get, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, DiskCovering.Exact.Certificate.FiniteTable.materialize_get]

@[csimp] theorem boundsCheck_eq_fast : @boundsCheck = @boundsCheckFast := by
  funext n e rows c d target
  exact (c.boundsCheckFast_eq d target).symm

def check {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) : Bool :=
  c.boundsCheck d target && c.dual.check c.matrix c.normalizedCap

theorem normalization {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) (checked : c.boundsCheck d target=true)
    (x : RVec n) (hx : d.system.Holds x) :
    Contains c.mass (∑ j,x j) ∧ 0<(∑ j,x j) ∧
      (∀ i,0≤x i/(∑ j,x j) ∧ x i/(∑ j,x j)≤(c.normalizedCap : ℝ)) ∧
      (∑ i,x i/(∑ j,x j))=1 := by
  have hh : d.check=true ∧ (
      (∀ i,0≤(d.system.box i).lo) ∧ 0<c.mass.lo ∧ CheckInv c.mass c.inverseMass ∧
      DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds 1) c.massLower=true ∧
      DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds (-1)) c.massUpper=true ∧
      c.mass.lo≤DiskCovering.Exact.Interval.AffineBound.value d.system c.massLower ∧
      -c.mass.hi≤DiskCovering.Exact.Interval.AffineBound.value d.system c.massUpper ∧
      (∀ i j,c.matrix i j≤(c.entryBounds d target i j).lo) ∧
      0≤c.normalizedCap ∧ (∀ i,(d.system.box i).hi≤c.normalizedCap*c.mass.lo)) := by
    simpa only [boundsCheck,Bool.and_eq_true,decide_eq_true_eq] using checked
  rcases hh with ⟨hd,hxlo,hm0,hinv,hml,hmu,hmlv,hmuv,hA,hH,hcap⟩
  have hx0 (i : Fin n) : 0≤x i :=
    (show (0 : ℝ)≤(d.system.box i).lo by exact_mod_cast hxlo i).trans (hx.1 i).1
  let D : ℝ := ∑ i,x i
  have hmass : Contains c.mass D := by
    have hm := DiskCovering.Exact.Interval.AffineBound.projection_bounds d.system (fun _ => 1)
      c.massLower c.massUpper c.mass.lo c.mass.hi hml hmu hmlv hmuv hx
    simpa only [Contains,D,DiskCovering.Exact.Interval.AffineBound.dot,Rat.cast_one,one_mul] using hm
  have hD : 0<D := (show (0 : ℝ)<c.mass.lo by exact_mod_cast hm0).trans_le hmass.1
  have hHR : (0 : ℝ)≤c.normalizedCap := by exact_mod_cast hH
  let y : Fin n → ℝ := fun i => x i/D
  have hy (i : Fin n) : 0≤y i ∧ y i≤(c.normalizedCap : ℝ) := by
    constructor
    · exact div_nonneg (hx0 i) hD.le
    · apply (div_le_iff₀ hD).2
      have hq : ((d.system.box i).hi : ℝ)≤(c.normalizedCap : ℝ)*(c.mass.lo : ℝ) := by
        exact_mod_cast hcap i
      exact ((hx.1 i).2.trans hq).trans (mul_le_mul_of_nonneg_left hmass.1 hHR)
  have hyMass : ∑ i,y i=1 := by
    simp only [y,← Finset.sum_div]
    exact div_self hD.ne'
  exact ⟨hmass,hD,hy,hyMass⟩

theorem sound_of_normalized {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) (checked : c.boundsCheck d target=true)
    (x : RVec n) (hx : d.system.Holds x)
    (hpositiveNormalized : 0<DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ))
      (fun i => x i/(∑ j,x j))) : (target : ℝ)<d.energy x := by
  have hh : d.check=true ∧ (
      (∀ i,0≤(d.system.box i).lo) ∧ 0<c.mass.lo ∧ CheckInv c.mass c.inverseMass ∧
      DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds 1) c.massLower=true ∧
      DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds (-1)) c.massUpper=true ∧
      c.mass.lo≤DiskCovering.Exact.Interval.AffineBound.value d.system c.massLower ∧
      -c.mass.hi≤DiskCovering.Exact.Interval.AffineBound.value d.system c.massUpper ∧
      (∀ i j,c.matrix i j≤(c.entryBounds d target i j).lo) ∧
      0≤c.normalizedCap ∧ (∀ i,(d.system.box i).hi≤c.normalizedCap*c.mass.lo)) := by
    simpa only [boundsCheck,Bool.and_eq_true,decide_eq_true_eq] using checked
  rcases hh with ⟨hd,hxlo,hm0,hinv,hml,hmu,hmlv,hmuv,hA,hH,hcap⟩
  have hx0 (i : Fin n) : 0≤x i :=
    (show (0 : ℝ)≤(d.system.box i).lo by exact_mod_cast hxlo i).trans (hx.1 i).1
  let D : ℝ := ∑ i,x i
  have hmass : Contains c.mass D := by
    have hm := DiskCovering.Exact.Interval.AffineBound.projection_bounds d.system (fun _ => 1)
      c.massLower c.massUpper c.mass.lo c.mass.hi hml hmu hmlv hmuv hx
    simpa only [Contains,D,DiskCovering.Exact.Interval.AffineBound.dot,Rat.cast_one,one_mul] using hm
  have hD : 0<D := (show (0 : ℝ)<c.mass.lo by exact_mod_cast hm0).trans_le hmass.1
  have hHR : (0 : ℝ)≤c.normalizedCap := by exact_mod_cast hH
  let y : Fin n → ℝ := fun i => x i/D
  have hy (i : Fin n) : 0≤y i ∧ y i≤(c.normalizedCap : ℝ) := by
    constructor
    · exact div_nonneg (hx0 i) hD.le
    · apply (div_le_iff₀ hD).2
      have hq : ((d.system.box i).hi : ℝ)≤(c.normalizedCap : ℝ)*(c.mass.lo : ℝ) := by
        exact_mod_cast hcap i
      exact ((hx.1 i).2.trans hq).trans (mul_le_mul_of_nonneg_left hmass.1 hHR)
  have hyMass : ∑ i,y i=1 := by
    simp only [y,← Finset.sum_div]
    exact div_self hD.ne'
  have hnormalized : 0<DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y := hpositiveNormalized
  have hrescale : DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) x=
      D^2*DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) y := by
    simp only [DiskCovering.Energy.Graph.GramDomination.quad,Finset.mul_sum,y]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hD.ne']
  have hpositive : 0<DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) x := by
    rw [hrescale]
    exact mul_pos (sq_pos_of_pos hD) hnormalized
  have hDi := DiskCovering.Exact.Interval.inv hinv hmass
  have hcoef (i j : Fin n) : (c.matrix i j : ℝ)≤
      (d.matrix i j : ℝ)+((d.fullLinear i : ℝ)+(d.fullLinear j : ℝ))/2*D⁻¹+
        ((d.fullBase : ℝ)-(target : ℝ))*(D⁻¹*D⁻¹) := by
    have hc := addBounds_contains (pointBounds_contains (d.matrix i j))
      (addBounds_contains
        (scaleBounds_contains hDi ((d.fullLinear i+d.fullLinear j)/2))
        (scaleBounds_contains (mulBounds_contains hDi hDi) (d.fullBase-target)))
    have hlo : (c.matrix i j : ℝ)≤(c.entryBounds d target i j).lo := by exact_mod_cast hA i j
    calc
      (c.matrix i j : ℝ) ≤ _ := hlo.trans hc.1
      _ = _ := by push_cast; ring
  have hquad := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin n))) =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoef i j) (hx0 i)) (hx0 j)))
  change DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) x≤
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (d.matrix i j : ℝ)+
      ((d.fullLinear i : ℝ)+(d.fullLinear j : ℝ))/2*D⁻¹+
      ((d.fullBase : ℝ)-(target : ℝ))*(D⁻¹*D⁻¹)) x at hquad
  rw [DiskCovering.N27.Lower.Energy.QuadraticHomogenization.homogenization _ _ x _ _ D hD.ne' rfl] at hquad
  have hlower := d.quadratic_lower hd x hx hx0
  change (d.fullBase : ℝ)+(∑ i,(d.fullLinear i : ℝ)*x i)+
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (d.matrix i j : ℝ)) x≤d.energy x at hlower
  linarith

theorem sound {n e rows : ℕ} (c : MomentCertificate n rows)
    (d : Model n e rows) (target : ℚ) (checked : c.check d target=true)
    (x : RVec n) (hx : d.system.Holds x) : (target : ℝ)<d.energy x := by
  have hc : c.boundsCheck d target=true ∧ c.dual.check c.matrix c.normalizedCap=true := by
    simpa only [check,Bool.and_eq_true] using checked
  have hn := c.normalization d target hc.1 x hx
  exact c.sound_of_normalized d target hc.1 x hx
    (c.dual.sound c.matrix c.normalizedCap hc.2 _ hn.2.2.1 hn.2.2.2)

end MomentCertificate

end DiskCovering.N27.Lower.Residual.OrdinaryEnergy
