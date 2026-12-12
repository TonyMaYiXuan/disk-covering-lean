module

public import DiskCovering.N24.Lower.B14.AnchorObjective
public import DiskCovering.N24.Lower.B14.DirectedCover
public import DiskCovering.Energy.Schur.OrientedSectorTransferKernel

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget Energy.Schur.Exact.HermitianSchur
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators

structure ShellStress (n : ℕ) where
  base : Stress n
  rim : List (Fin n × Fin n)
  faceCount : ℕ
  price : ℚ

def rimAtoms {n : ℕ} (price : ℚ) (rim : List (Fin n × Fin n)) : Terms n :=
  Energy.Schur.OrientedSectorTransferKernel.areaTerms (price/2) rim

def ShellStress.terms {n : ℕ} (s : ShellStress n) : Terms n :=
  s.base.terms ++ rimAtoms s.price s.rim

def ShellStress.cost {n : ℕ} (s : ShellStress n) : ℚ :=
  s.base.cost comparisonQ + s.price*s.faceCount*(1299038106/1000000000)*comparisonQ^2

def ShellStress.check {n : ℕ} (s : ShellStress n) : Bool :=
  decide (0 ≤ s.price ∧ (∀ g ∈ s.base.rods,0 ≤ totalPrice g.prices) ∧
    (∀ e ∈ s.base.inner,0 ≤ e.2) ∧ (∀ e ∈ s.base.spans,0 ≤ e.price) ∧
    s.cost < energyFloor) && Energy.Schur.Exact.HermitianSchur.check s.terms

noncomputable section

theorem rimAtoms_eval {n : ℕ} (z : Fin n → Point) (price : ℚ) (rim : List (Fin n × Fin n)) :
    eval z (rimAtoms price rim) = (price:ℝ) *
      ((rim.map fun e => cross (z e.1) (z e.2)).sum/2) := by
  induction rim with
  | nil => simp [rimAtoms, Energy.Schur.OrientedSectorTransferKernel.areaTerms, eval]
  | cons e tail ih =>
    obtain ⟨i,j⟩ := e
    change (price/2:ℚ)*cross (z i) (z j) + eval z (rimAtoms price tail) = _
    rw [ih]
    simp only [List.map_cons,List.sum_cons]
    push_cast
    ring

/-- Accepted finite row on a specified simple central block with all ten
nonowners. Every pin and directed span uses the actual coordinates of D. -/
theorem ShellStress.sound {n k : ℕ} {R : ℝ} (s : ShellStress k) (accept : s.check = true)
    (D : RadialStrictVoronoiCover n R) (hb : D.B = 14) (hρ : D.rho ≤ comparisonRadius)
    (root : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex D.center)
    (hroot : root.val ∉ shellSites D.center) (hdeep : deepSites D.center ⊆ originalBlock root)
    (hn : (originalBlock root).card=10) (S : Data D.center (originalBlock root))
    (z : Fin k → Point) (v : Fin S.size → Fin k)
    (hsites : ∀ i,z (v i)=D.center (S.vertex i))
    (hrim : s.rim = List.ofFn (fun i => (v i,v (finRotate S.size i))))
    (hcount : s.faceCount = 18-S.size)
    (rods : ∀ g ∈ s.base.rods,DiskCovering.N24.Lower.B16.PinsOnCover D z g)
    (units : ∀ e ∈ s.base.units,∃ i,z e.1=D.boundary.switch i)
    (origin : ∀ e ∈ s.base.inner,∃ i,z e.1=D.center i ∧ sqNorm (D.center i) ≤ D.rho^2)
    (projections : ∀ a ∈ s.base.spans, (a.lower:ℝ) ≤ projection z a)
    (polygon : DiskCovering.N24.Lower.B16.OriginalPolygon D z s.base.polygon) : False := by
  obtain ⟨hc,hschur⟩ := Bool.and_eq_true_iff.mp accept
  obtain ⟨hp,hg,hi,hs,hcost⟩ : 0 ≤ s.price ∧ (∀ g ∈ s.base.rods,0 ≤ totalPrice g.prices) ∧
      (∀ e ∈ s.base.inner,0 ≤ e.2) ∧ (∀ a ∈ s.base.spans,0 ≤ a.price) ∧ s.cost < energyFloor :=
    of_decide_eq_true hc
  have hu : D.rho^2 ≤ (comparisonQ:ℝ)^2 :=
    sq_le_sq' (by change D.rho ≤ (comparisonQ:ℝ) at hρ; linarith [D.radius_nonneg]) hρ
  have base := physical_budget s.base (u := comparisonQ) hg hi hs z
    (fun g gm => by
      obtain ⟨r,hr,eq⟩ := DiskCovering.N24.Lower.B16.pins_have_one_radius D z g (rods g gm)
      exact ⟨r,hr.trans hu,eq⟩)
    (fun e he => by obtain ⟨i,eq⟩ := units e he; rw [eq]; exact D.boundary.switch_unit _)
    (fun e he => by obtain ⟨i,eq,hbnd⟩ := origin e he; rw [eq]; exact hbnd.trans hu)
    projections
  have shell := complete_shell_budget D.normalizedCover root hroot hdeep hn S
  have hcap : eval z (rimAtoms s.price s.rim) ≤
      (s.price:ℝ)*s.faceCount*(1299038106/1000000000)*(comparisonQ:ℝ)^2 := by
    rw [rimAtoms_eval,hrim,List.map_ofFn,List.sum_ofFn,hcount]
    simp only [Function.comp_apply,hsites]
    have hu' := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ ((18-S.size:ℕ):ℝ)*(1299038106/1000000000) by positivity)
    have hm := mul_le_mul_of_nonneg_left (shell.trans hu') (show (0:ℝ) ≤ s.price by exact_mod_cast hp)
    linarith only [hm]
  apply schur_refutes s.terms z hschur (cost := (s.cost:ℝ)) (limit := (energyFloor:ℝ)) ?_
    (original_floor D z s.base.polygon polygon hρ hb) (by exact_mod_cast hcost)
  rw [ShellStress.terms,eval_append]
  unfold ShellStress.cost
  push_cast
  linarith only [base,hcap]

end
end DiskCovering.N24.Lower.B14
