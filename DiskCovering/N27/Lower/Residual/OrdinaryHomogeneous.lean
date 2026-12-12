module

public import DiskCovering.N27.Lower.Residual.OrdinaryEnergy
public import DiskCovering.N27.Lower.Energy.QuadraticHomogenization
public import DiskCovering.N27.Lower.Residual.OrdinaryMoment

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.OrdinaryEnergy
open Geometry.Basic (dot)
open scoped BigOperators
open DiskCovering.Exact.Interval

structure HomogeneousCertificate (n rank rows : ℕ) where
  mass : Bounds
  inverseMass : Bounds
  massLower : DiskCovering.Exact.Interval.AffineBound.Certificate n rows
  massUpper : DiskCovering.Exact.Interval.AffineBound.Certificate n rows
  matrix : Fin n → Fin n → ℚ
  factor : DiskCovering.Energy.Graph.GramDomination.Certificate n rank
  epsilon : ℚ

namespace HomogeneousCertificate

def gram {n r rows : ℕ} (c : HomogeneousCertificate n r rows) (i j : Fin n) : ℚ :=
  ∑ k, c.factor.pivot k*c.factor.factor k i*c.factor.factor k j

def entryBounds {n e r rows : ℕ} (c : HomogeneousCertificate n r rows)
    (d : Model n e rows) (target : ℚ) (i j : Fin n) : Bounds :=
  addBounds (pointBounds (d.matrix i j))
    (addBounds (scaleBounds c.inverseMass ((d.fullLinear i+d.fullLinear j)/2))
      (scaleBounds (mulBounds c.inverseMass c.inverseMass) (d.fullBase-target)))

def check {n e r rows : ℕ} (c : HomogeneousCertificate n r rows)
    (d : Model n e rows) (target : ℚ) : Bool :=
  d.check && decide ((∀ i, 0 ≤ (d.system.box i).lo) ∧ 0 < c.mass.lo ∧
    CheckInv c.mass c.inverseMass ∧
    DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds 1) c.massLower = true ∧
    DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds (-1)) c.massUpper = true ∧
    c.mass.lo ≤ DiskCovering.Exact.Interval.AffineBound.value d.system c.massLower ∧
    -c.mass.hi ≤ DiskCovering.Exact.Interval.AffineBound.value d.system c.massUpper ∧
    (∀ i j, c.matrix i j ≤ (c.entryBounds d target i j).lo) ∧
    0 < c.epsilon ∧ (∀ k, 0 ≤ c.factor.pivot k) ∧
    (∀ i j, c.gram i j+(if i=j then c.epsilon else 0) ≤ c.matrix i j))

def homogGramTerm {n r : ℕ} (fac : DiskCovering.Energy.Graph.GramDomination.Certificate n r)
    (i j : Fin n) (k : Fin r) : ℚ :=
  let fki := fac.factor k i
  if fki = 0 then 0
  else
    let fkj := fac.factor k j
    if fkj = 0 then 0
    else fac.pivot k * fki * fkj

private theorem homogGramTerm_eq {n r : ℕ} (fac : DiskCovering.Energy.Graph.GramDomination.Certificate n r)
    (i j : Fin n) (k : Fin r) :
    homogGramTerm fac i j k = fac.pivot k * fac.factor k i * fac.factor k j := by
  by_cases h1 : fac.factor k i = 0 <;> by_cases h2 : fac.factor k j = 0 <;>
    simp [homogGramTerm, h1, h2]

def gramBounds {n e r rows : ℕ} (c : HomogeneousCertificate n r rows)
    (d : Model n e rows) (target : ℚ) : Bool :=
  let dMat := d.fastMatrix
  let dLin := Vector.ofFn d.fullLinear
  let cMat := DiskCovering.Exact.Certificate.FiniteTable.materialize c.matrix
  let fac := DiskCovering.Energy.Graph.GramDomination.cacheCertificate c.factor
  let tail := scaleBounds (mulBounds c.inverseMass c.inverseMass) (d.fullBase - target)
  decide ((∀ i, 0 ≤ (d.system.box i).lo) ∧ 0 < c.mass.lo ∧
    CheckInv c.mass c.inverseMass ∧
    DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds 1) c.massLower = true ∧
    DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds (-1)) c.massUpper = true ∧
    c.mass.lo ≤ DiskCovering.Exact.Interval.AffineBound.value d.system c.massLower ∧
    -c.mass.hi ≤ DiskCovering.Exact.Interval.AffineBound.value d.system c.massUpper ∧
    (∀ i j, cMat.get i j ≤ (addBounds (pointBounds (dMat.get i j))
      (addBounds (scaleBounds c.inverseMass ((dLin.get i + dLin.get j)/2)) tail)).lo) ∧
    0 < c.epsilon ∧ (∀ k, 0 ≤ fac.pivot k) ∧
    (∀ i j, ((List.finRange r).map (homogGramTerm fac i j)).sum +
      (if i = j then c.epsilon else 0) ≤ cMat.get i j))
def checkFast {n e r rows : ℕ} (c : HomogeneousCertificate n r rows)
    (d : Model n e rows) (target : ℚ) : Bool :=
  d.check && c.gramBounds d target

theorem checkFast_eq {n e r rows : ℕ} (c : HomogeneousCertificate n r rows)
    (d : Model n e rows) (target : ℚ) :
    c.checkFast d target = c.check d target := by
  unfold checkFast gramBounds check entryBounds gram
  dsimp only
  simp only [DiskCovering.N27.Lower.Residual.OrdinaryEnergy.Model.fastMatrix_get, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, DiskCovering.Exact.Certificate.FiniteTable.materialize_get,
    DiskCovering.Energy.Graph.GramDomination.cacheCertificate_eq, ← Fin.sum_univ_def, homogGramTerm_eq]

@[csimp] theorem check_eq_fast : @check = @checkFast := by
  funext n e r rows c d target
  exact (c.checkFast_eq d target).symm

theorem positive {n r rows : ℕ} (c : HomogeneousCertificate n r rows)
    (he : 0 < c.epsilon) (hp : ∀ k, 0 ≤ c.factor.pivot k)
    (hc : ∀ i j, c.gram i j+(if i=j then c.epsilon else 0) ≤ c.matrix i j)
    (x : RVec n) (hx : ∀ i, 0 ≤ x i) (hm : 0 < ∑ i, x i) :
    0 < DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) x := by
  have hgram : 0 ≤ DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.gram i j : ℝ)) x := by
    apply DiskCovering.Energy.Graph.GramDomination.quad_nonneg_of_gram _
      (fun k i => (c.factor.factor k i : ℝ)) (fun k => (c.factor.pivot k : ℝ))
    · intro i j
      simp only [gram, Rat.cast_sum, Rat.cast_mul]
    · intro k
      exact_mod_cast hp k
  have hsq : 0 < ∑ i, (x i)^2 := by
    have hex : ∃ i, x i ≠ 0 := by
      by_contra hh
      push Not at hh
      have hz : (∑ i, x i) = 0 := by simp only [hh, Finset.sum_const_zero]
      linarith
    obtain ⟨i,hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hentry (i j : Fin n) :
      ((c.gram i j : ℝ)+(if i=j then (c.epsilon : ℝ) else 0))*x i*x j ≤
        (c.matrix i j : ℝ)*x i*x j := by
    have hh : (c.gram i j : ℝ)+(if i=j then (c.epsilon : ℝ) else 0) ≤ c.matrix i j := by
      have hq := hc i j
      by_cases hij : i = j <;> simp [hij] at hq ⊢ <;> exact_mod_cast hq
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (hx i)) (hx j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hentry i j))
  have hdiag : (∑ i, ∑ j, (if i=j then (c.epsilon : ℝ) else 0)*x i*x j) =
      (c.epsilon : ℝ)*∑ i, (x i)^2 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [add_mul, Finset.sum_add_distrib] at hsum
  rw [hdiag] at hsum
  have heR : (0 : ℝ) < c.epsilon := by exact_mod_cast he
  have hpos := mul_pos heR hsq
  change 0 < ∑ i, ∑ j, (c.matrix i j : ℝ)*x i*x j
  change 0 ≤ ∑ i, ∑ j, (c.gram i j : ℝ)*x i*x j at hgram
  linarith

theorem sound {n e r rows : ℕ} (c : HomogeneousCertificate n r rows)
    (d : Model n e rows) (target : ℚ) (h : c.check d target = true)
    (x : RVec n) (hx : d.system.Holds x) : (target : ℝ) < d.energy x := by
  have hh : d.check = true ∧ ((∀ i, 0 ≤ (d.system.box i).lo) ∧ 0 < c.mass.lo ∧
      CheckInv c.mass c.inverseMass ∧
      DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds 1) c.massLower = true ∧
      DiskCovering.Exact.Interval.AffineBound.check d.system (fun _ => pointBounds (-1)) c.massUpper = true ∧
      c.mass.lo ≤ DiskCovering.Exact.Interval.AffineBound.value d.system c.massLower ∧
      -c.mass.hi ≤ DiskCovering.Exact.Interval.AffineBound.value d.system c.massUpper ∧
      (∀ i j, c.matrix i j ≤ (c.entryBounds d target i j).lo) ∧
      0 < c.epsilon ∧ (∀ k, 0 ≤ c.factor.pivot k) ∧
      (∀ i j, c.gram i j+(if i=j then c.epsilon else 0) ≤ c.matrix i j)) := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
  rcases hh with ⟨hd,hxlo,hm0,hinv,hml,hmu,hmlv,hmuv,hA,he,hp,hres⟩
  have hx0 (i : Fin n) : 0 ≤ x i :=
    (show (0 : ℝ) ≤ (d.system.box i).lo by exact_mod_cast hxlo i).trans (hx.1 i).1
  let D : ℝ := ∑ i, x i
  have hmass : Contains c.mass D := by
    have hm := DiskCovering.Exact.Interval.AffineBound.projection_bounds d.system (fun _ => 1)
      c.massLower c.massUpper c.mass.lo c.mass.hi hml hmu hmlv hmuv hx
    simpa only [Contains, D, DiskCovering.Exact.Interval.AffineBound.dot, Rat.cast_one, one_mul] using hm
  have hD : 0 < D := (show (0 : ℝ) < c.mass.lo by exact_mod_cast hm0).trans_le hmass.1
  have hDi := DiskCovering.Exact.Interval.inv hinv hmass
  have hcoef (i j : Fin n) : (c.matrix i j : ℝ) ≤
      (d.matrix i j : ℝ)+((d.fullLinear i : ℝ)+(d.fullLinear j : ℝ))/2*D⁻¹+
        ((d.fullBase : ℝ)-(target : ℝ))*(D⁻¹*D⁻¹) := by
    have hc := addBounds_contains (pointBounds_contains (d.matrix i j))
      (addBounds_contains
        (scaleBounds_contains hDi ((d.fullLinear i+d.fullLinear j)/2))
        (scaleBounds_contains (mulBounds_contains hDi hDi) (d.fullBase-target)))
    have hlo : (c.matrix i j : ℝ) ≤ (c.entryBounds d target i j).lo := by exact_mod_cast hA i j
    calc
      (c.matrix i j : ℝ) ≤ _ := hlo.trans hc.1
      _ = _ := by push_cast; ring
  have hquad := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoef i j) (hx0 i)) (hx0 j)))
  change DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (c.matrix i j : ℝ)) x ≤
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (d.matrix i j : ℝ)+((d.fullLinear i : ℝ)+(d.fullLinear j : ℝ))/2*D⁻¹+
      ((d.fullBase : ℝ)-(target : ℝ))*(D⁻¹*D⁻¹)) x at hquad
  rw [DiskCovering.N27.Lower.Energy.QuadraticHomogenization.homogenization _ _ x _ _ D hD.ne' rfl] at hquad
  have hpositive := c.positive he hp hres x hx0 hD
  have hlower := d.quadratic_lower hd x hx hx0
  change (target : ℝ) < d.energy x
  change (d.fullBase : ℝ)+(∑ i, (d.fullLinear i : ℝ)*x i)+
    DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (d.matrix i j : ℝ)) x ≤ d.energy x at hlower
  linarith

end HomogeneousCertificate

inductive Evidence (n rows : ℕ) where
  | simplex (certificate : SimplexCertificate n rows)
  | homogeneous (rank : ℕ) (certificate : HomogeneousCertificate n rank rows)
  | moment (certificate : MomentCertificate n rows)

def Evidence.check {n e rows : ℕ} (c : Evidence n rows) (d : Model n e rows) (target : ℚ) : Bool :=
  match c with
  | .simplex cert => cert.check d target
  | .homogeneous _ cert => cert.check d target
  | .moment cert => cert.check d target

theorem Evidence.sound {n e rows : ℕ} (c : Evidence n rows) (d : Model n e rows) (target : ℚ)
    (h : c.check d target = true) (x : RVec n) (hx : d.system.Holds x) : (target : ℝ) < d.energy x := by
  cases c with
  | simplex cert => exact cert.sound d target h x hx
  | homogeneous rank cert => exact cert.sound d target h x hx
  | moment cert => exact cert.sound d target h x hx

end DiskCovering.N27.Lower.Residual.OrdinaryEnergy
