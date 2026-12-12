module

public import DiskCovering.N24.Lower.B15.AnchorObjective
public import DiskCovering.N24.Lower.B14.ShellStress

@[expose] public section

namespace DiskCovering.N24.Lower.B15
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget Energy.Schur.Exact.HermitianSchur
open scoped Classical BigOperators
noncomputable section

structure Cap (k : ℕ) where
  edges : List (Fin k × Fin k)
  faceCount : ℕ
  price : ℚ

def Cap.cost {k : ℕ} (s : Cap k) :=
  s.price*s.faceCount*(1299038106/1000000000)*comparisonQ^2

def Cap.value {k : ℕ} (z : Fin k → Point) (s : Cap k) :=
  (s.edges.map (fun e => cross (z e.1) (z e.2))).sum/2

/-- The oriented edge multiset used by a cap is the boundary of the very same
original face set. Positive and reversed caps use the same filling. -/
def Cap.OnOriginal {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin k → Point) (s : Cap k) : Prop :=
  ∃ fs : Finset D.Face, ∃ flip : Bool,
    s.faceCount = (if flip then 0 else fs.card) ∧
    (s.edges.map (fun e => cross (z e.1) (z e.2))).sum =
      (if flip then -1 else 1) * ∑ e ∈ boundaryEdges fs
        (fun f => directedEdges (positiveTriangle f)), cross (D.center e.1) (D.center e.2)

theorem Cap.original_le {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hu : D.rho ≤ comparisonRadius) (z : Fin k → Point) (s : Cap k)
    (h : s.OnOriginal D z) (hp : 0 ≤ s.price) :
    eval z (DiskCovering.N24.Lower.B14.rimAtoms s.price s.edges) ≤ (s.cost:ℝ) := by
  obtain ⟨fs,flip,hn,he⟩ := h
  let w (e : Fin D.m × Fin D.m) := cross (D.center e.1) (D.center e.2)
  have hfaces := sum_faces_eq_boundary fs (fun f => directedEdges (positiveTriangle f)) w
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [w,cross]; ring)
  have id : (∑ e ∈ boundaryEdges fs (fun f => directedEdges (positiveTriangle f)),w e)/2 =
      ∑ f ∈ fs, area f := by
    rw [←hfaces,Finset.sum_div]
    rfl
  have hr2 : D.rho^2≤(comparisonQ:ℝ)^2 := sq_le_sq'
    (by change D.rho≤(comparisonQ:ℝ) at hu; linarith [D.radius_nonneg]) hu
  have bound : (∑ f ∈ fs, area f) ≤ fs.card*(1299038106/1000000000)*(comparisonQ:ℝ)^2 := by
    have hs := Finset.sum_le_sum (s:=fs) (fun f _ => DiskCovering.N24.Lower.B14.original_face_area_le D.normalizedCover f)
    simp only [Finset.sum_const,nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_right DiskCovering.N24.Lower.B14.coarse_A (sq_nonneg D.rho)
    have hq := mul_le_mul_of_nonneg_left hr2 (by norm_num : (0:ℝ)≤1299038106/1000000000)
    linarith [mul_le_mul_of_nonneg_left (hm.trans hq) (Nat.cast_nonneg fs.card)]
  have hnon : 0 ≤ ∑ f ∈ fs, area f := Finset.sum_nonneg (fun f _ =>
    div_nonneg (directed_area_positive D.normalizedCover f).le (by norm_num))
  rw [DiskCovering.N24.Lower.B14.rimAtoms_eval,he]
  unfold Cap.cost
  cases flip <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] at hn ⊢
  · rw [hn]; push_cast
    change (s.price:ℝ)*((∑ e ∈ _,w e)/2) ≤ _
    rw [id]
    nlinarith only [mul_le_mul_of_nonneg_left bound (show (0:ℝ)≤s.price by exact_mod_cast hp)]
  · rw [hn]; push_cast
    change (s.price:ℝ)*(-(∑ e ∈ _,w e)/2) ≤ _
    rw [neg_div,id]
    nlinarith only [mul_nonneg (show (0:ℝ)≤s.price by exact_mod_cast hp) hnon]

structure SectorStress (k : ℕ) where
  base : Stress k
  caps : List (Cap k)

def SectorStress.atoms {k} (s : SectorStress k) := s.base.terms ++
  s.caps.flatMap (fun c => DiskCovering.N24.Lower.B14.rimAtoms c.price c.edges)
def SectorStress.cost {k} (s : SectorStress k) := s.base.cost comparisonQ + (s.caps.map Cap.cost).sum
def SectorStress.check {k} (s : SectorStress k) : Bool :=
  decide ((∀ g ∈ s.base.rods,0≤totalPrice g.prices) ∧ (∀ x ∈ s.base.inner,0≤x.2) ∧
    (∀ x ∈ s.base.spans,0≤x.price) ∧ (∀ c∈s.caps,0≤c.price) ∧ s.cost<energyFloor) &&
    Energy.Schur.Exact.HermitianSchur.check s.atoms

theorem SectorStress.sound {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hu : D.rho≤comparisonRadius) (hb : D.B=15) (s : SectorStress k) (hc : s.check=true)
    (z : Fin k → Point)
    (pins : ∀ g ∈ s.base.rods, DiskCovering.N24.Lower.B16.PinsOnCover D z g)
    (units : ∀ e∈s.base.units, ∃ i, z e.1=D.boundary.switch i)
    (inner : ∀ e∈s.base.inner, ∃ i, z e.1=D.center i ∧ sqNorm (D.center i)≤D.rho^2)
    (spans : ∀ a∈s.base.spans, (a.lower:ℝ)≤projection z a)
    (poly : DiskCovering.N24.Lower.B16.OriginalPolygon D z s.base.polygon)
    (caps : ∀ c∈s.caps, c.OnOriginal D z) : False := by
  obtain ⟨h,hpos⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hg,hi,hs,hp,hcost⟩ := of_decide_eq_true h
  have hr2 : D.rho^2≤(comparisonQ:ℝ)^2 := sq_le_sq'
    (by change D.rho≤(comparisonQ:ℝ) at hu; linarith [D.radius_nonneg]) hu
  have base := physical_budget s.base (u:=comparisonQ) hg hi hs z
    (fun g h => by obtain ⟨t,ht,he⟩ := DiskCovering.N24.Lower.B16.pins_have_one_radius D z g (pins g h)
                   exact ⟨t,ht.trans hr2,he⟩)
    (fun e h => by obtain ⟨j,hj⟩ := units e h; rw [hj]; exact D.boundary.switch_unit j)
    (fun e h => by obtain ⟨j,hj,hn⟩ := inner e h; rw [hj]; exact hn.trans hr2) spans
  have sumcaps := sum_bound s.caps (fun c => eval z (DiskCovering.N24.Lower.B14.rimAtoms c.price c.edges))
    (fun c => (c.cost:ℝ)) (fun c h => c.original_le D hu z (caps c h) (hp c h))
  apply schur_refutes s.atoms z hpos (cost:=(s.cost:ℝ)) (limit:=(energyFloor:ℝ)) ?_
    (original_floor D z _ poly hu hb) (by exact_mod_cast hcost)
  rw [SectorStress.atoms,eval_append,eval_flat]
  unfold SectorStress.cost
  push_cast
  rw [List.map_map]
  change eval z s.base.terms + (s.caps.map (fun c => eval z (DiskCovering.N24.Lower.B14.rimAtoms c.price c.edges))).sum +
    (s.base.polygon.map (edgeEnergy z)).sum ≤
    (s.base.cost comparisonQ : ℝ) + (s.caps.map (fun c => (c.cost : ℝ))).sum
  linarith only [base, sumcaps]

end
end DiskCovering.N24.Lower.B15
