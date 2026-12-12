module

public import DiskCovering.N24.Lower.B16.CapSupport
public import DiskCovering.N24.Lower.B16.CentralStarBudget
public import DiskCovering.N24.Lower.B13.OriginalTriangle

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CapBudget
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea B13.OriginalTriangle
open scoped Classical BigOperators
noncomputable section

def h : ℝ := 19/50
def J : ℝ := 464144368937/500000000000
def slope : ℝ := 499/100
def baseline : ℝ := 16*(-239/200)+2*Real.pi*slope
def common : ℝ := 7*J-2*Real.pi*h
def allCap : ℝ := 7*A+common
def fourCap : ℝ := 4+3*A+common
def fiveCap : ℝ := 5*(1873268/1000000)-Real.pi+2*A+common

/-- Both shell angles come from the very same SSO triangle as the support owner. -/
theorem rim_face {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D)
    (i : Fin C.rim.size) :
    area (C.rim.outsideFace i)/D.rho^2 +
      h*(corner (C.rim.outsideFace i) (C.rim.vertex i)+
         corner (C.rim.outsideFace i) (C.rim.vertex (finRotate C.rim.size i)))≤Real.pi*h+J := by
  let a:=C.rim.support i
  let b:=C.rim.vertex i
  let c:=C.rim.vertex (finRotate C.rim.size i)
  let f:=C.rim.outsideFace i
  have shell (k : Fin C.rim.size) : C.rim.vertex k∈interiorSites D.center :=
    originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem k)).1
  have ne (k : Fin C.rim.size) : a≠C.rim.vertex k := by
    intro e
    exact (mem_interiorSites.mp (shell k)) (e ▸ C.rim.support_outer i)
  have bc : b≠c := C.rim.consecutive_ne D.normalizedCover i
  have shape : f.val={a,b,c} := by
    rw [show f.val={b,c,a} from C.rim.outside_vertices i]
    ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have ang:=sum_angles D.normalizedCover shape (ne i) (ne _) bc
  have pay:=certificate D.normalizedCover (B13.Degree.positive_radius D) shape (ne i) (ne _) bc
    DiskCovering.N24.Lower.B16.CapSupport.row DiskCovering.N24.Lower.B16.CapSupport.checked
  norm_num [DiskCovering.N24.Lower.B16.CapSupport.row] at pay
  change area f / D.rho^2+h*(corner f b+corner f c)≤Real.pi*h+J
  unfold h J
  linarith only [pay,ang]

theorem rim_face_at_comparison {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D)
    (hu : D.rho≤comparisonRadius) (i : Fin C.rim.size) :
    area (C.rim.outsideFace i)/comparisonRadius^2 +
      h*(corner (C.rim.outsideFace i) (C.rim.vertex i)+
         corner (C.rim.outsideFace i) (C.rim.vertex (finRotate C.rim.size i)))≤Real.pi*h+J := by
  have pos:=B13.Degree.positive_radius D
  have non : 0≤area (C.rim.outsideFace i) :=
    div_nonneg (directed_area_positive D.normalizedCover _).le (by norm_num)
  have harea := div_le_div_of_nonneg_left non (sq_pos_of_pos pos) (pow_le_pow_left₀ pos.le hu 2)
  exact (add_le_add harea le_rfl).trans (rim_face D C i)

theorem rim_sum {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D)
    (hu : D.rho≤comparisonRadius) :
    (∑ i : Fin C.rim.size,(area (C.rim.outsideFace i)/comparisonRadius^2 +
      h*(corner (C.rim.outsideFace i) (C.rim.vertex i)+
         corner (C.rim.outsideFace i) (C.rim.vertex (finRotate C.rim.size i)))))≤7*(Real.pi*h+J) := by
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>rim_face_at_comparison D C hu i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,C.size,nsmul_eq_mul,Nat.cast_ofNat] using s

theorem margins : allCap-baseline<971/1000 ∧ baseline-fourCap>225/1000 ∧
    fiveCap-baseline<701/1000 := by
  dsimp [allCap,fourCap,fiveCap,baseline,common,h,J,slope]
  constructor
  · linarith only [DiskCovering.N24.Lower.B14.coarse_A,Real.pi_gt_d20]
  constructor <;> linarith only [DiskCovering.N24.Lower.B14.coarse_A,Real.pi_gt_d20]

/-- Gain above one ordinary edge charge per crossed boundary gap. -/
def gain (m : ℕ) : ℝ :=
  if m≤1 then 0 else if m=2 then 9/25 else (-21/10)+(m:ℝ)*(239/200)

theorem gain_nonneg (m : ℕ) : 0≤gain m := by
  unfold gain
  split <;> norm_num
  split <;> norm_num
  have hn : 3≤m := by omega
  have h : (3:ℝ)≤m := by exact_mod_cast hn
  linarith

theorem long_gain {m : ℕ} (hm : 3≤m) : 297/200≤gain m := by
  have h : (3:ℝ)≤m := by exact_mod_cast hm
  simp only [gain,ite_eq_right (show ¬m≤1 by omega),ite_eq_right (show m≠2 by omega)]
  linarith only [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (span : ι→ℕ)

def ears := Finset.univ.filter (fun i=>span i=2)
def total : ℝ := ∑ i,gain (span i)

omit [DecidableEq ι] in
theorem ear_gain : ((ears span).card:ℝ)*(9/25)≤total span := by
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (ears span))
    (f:=fun i=>gain (span i)) (fun i _ _=>gain_nonneg _)
  have eq : (∑ i∈ears span,gain (span i))=∑ _i∈ears span,(9/25:ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
    norm_num [gain]
  rw [eq,Finset.sum_const,nsmul_eq_mul] at sub
  exact sub

omit [DecidableEq ι] in
theorem reduce (ledger : baseline+total span≤allCap) :
    (∀ i,span i≤2) ∧ (ears span).card≤2 := by
  obtain ⟨bound,_,_⟩ := margins
  constructor
  · intro i
    by_contra! high
    have a := Finset.single_le_sum (f:=fun j=>gain (span j))
      (fun j _=>gain_nonneg (span j)) (Finset.mem_univ i)
    have b := long_gain (show 3≤span i by omega)
    change _≤total span at a
    linarith only [ledger,bound,a,b]
  · by_contra! many
    have a : (3:ℝ)≤(ears span).card := by exact_mod_cast (show 3≤(ears span).card by omega)
    linarith only [ear_gain span,ledger,bound,a]

omit [DecidableEq ι] in
theorem no_degree_four (ledger : baseline+total span≤fourCap) : False := by
  have z : 0≤total span := Finset.sum_nonneg (fun i _=>gain_nonneg (span i))
  linarith only [ledger,z,margins.2.1]

omit [DecidableEq ι] in
theorem degree_five (ledger : baseline+total span≤fiveCap) : (ears span).card≤1 := by
  by_contra! many
  have a : (2:ℝ)≤(ears span).card := by exact_mod_cast (show 2≤(ears span).card by omega)
  linarith only [ledger,margins.2.2,ear_gain span,a]

end
end DiskCovering.N24.Lower.B16.CapBudget
