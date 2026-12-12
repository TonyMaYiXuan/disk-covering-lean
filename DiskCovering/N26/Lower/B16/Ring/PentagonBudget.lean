module

public import DiskCovering.N26.Lower.Residual.StarSeventeen
public import DiskCovering.Geometry.Basic.PentagonArea

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.PentagonBudget
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (cross length_nonneg sqNorm sqNorm_nonneg vsub)
open Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Residual.Star
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

private def step (d : ℝ) (u v : Point) : ℝ :=
  ((d*u.1-7*v.1-5*v.2)^2+(d*u.2-7*v.2+5*v.1)^2)/d

private theorem step_nonneg {d : ℝ} (hd : 0<d) (u v : Point) : 0≤step d u v :=
  div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hd.le

def signed (p : Fin 5 → Point) := Geometry.Basic.PentagonArea.signedArea (p 0) (p 1) (p 2) (p 3) (p 4)
def edge (p : Fin 5 → Point) (i : Fin 5) := sqDist (p i) (p (finRotate 5 i))

/-- Rational square completion of the five-edge area inequality on arbitrary
plane points, without any convexity assumption. -/
theorem signed_le (p : Fin 5 → Point) : signed p≤(7/20)*∑ i,edge p i := by
  let v := fun i : Fin 5 => vsub (p i) (p 0)
  have balance : 20*((7/20)*∑ i,edge p i-signed p)=
      step 14 (v 1) (v 2)+step (61/7) (v 2) (v 3)+step (336/61) (v 3) (v 4)+
      (95/168)*sqNorm (v 4) := by
    norm_num [signed,edge,step,v,Geometry.Basic.PentagonArea.signedArea,vsub,sqDist,sqNorm,cross,
      Fin.sum_univ_succ,finRotate_apply,Fin.add_def]
    ring
  have tail := mul_nonneg (by norm_num : (0:ℝ)≤95/168) (sqNorm_nonneg (v 4))
  linarith only [balance,step_nonneg (by norm_num : (0:ℝ)<14) (v 1) (v 2),
    step_nonneg (by norm_num : (0:ℝ)<61/7) (v 2) (v 3),
    step_nonneg (by norm_num : (0:ℝ)<336/61) (v 3) (v 4),tail]

theorem unsigned_le (p : Fin 5 → Point) : |signed p|≤(7/20)*∑ i,edge p i := by
  let q := fun i => ((p i).1,-(p i).2)
  have reflect : signed q= -signed p := by dsimp [q,signed,Geometry.Basic.PentagonArea.signedArea,cross]; ring
  have same (i : Fin 5) : edge q i=edge p i := by dsimp [q,edge,sqDist]; ring
  have reverse := signed_le q
  simp_rw [reflect,same] at reverse
  exact abs_le.mpr ⟨by linarith only [reverse],signed_le p⟩

/-- Charge the five different neighbors across the boundary of a physical
five-sided patch. Each neighbor is priced at the chord it shares with the
patch. -/
theorem patch_price {n : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    (hr : r≤workingUpper) (p : Fin 5 → Point) (a : Fin 5 → Fin n)
    (f : ∀i,IncidentFace c (a i))
    (matchEdge : ∀i,edge p i=(oppositeLength (f i))^2) :
    |signed p|/workingUpper^2 + ∑ i, area (f i).val/workingUpper^2 ≤5*(4301/2000)+2 := by
  have U := sq_pos_of_pos workingUpper_pos
  have each (i : Fin 5) : area (f i).val/workingUpper^2+(edge p i)/(4*workingUpper^2)≤4301/2000 := by
    rw [matchEdge]; exact original_face_square_tax h hr (f i)
  have span (i : Fin 5) : edge p i / workingUpper^2≤4 := by
    have ran := (normalized_chord_mem h workingUpper_pos hr (f i)).2
    have dist := (div_le_iff₀ (by positivity : 0<2*workingUpper)).mp ran
    have pos : 0≤oppositeLength (f i) := length_nonneg _
    have sq := mul_self_le_mul_self pos dist
    rw [matchEdge]
    apply (div_le_iff₀ U).mpr
    nlinarith only [sq]
  have fee := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  have lengths := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => span i)
  simp only [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at fee lengths ⊢
  have areaBound := (div_le_div_of_nonneg_right (unsigned_le p) U.le)
  have tax : (∑ i,edge p i)/(4*workingUpper^2)=(1/4)*((∑ i,edge p i)/workingUpper^2) := by ring
  rw [tax] at fee
  rw [mul_div_assoc] at areaBound
  linarith only [areaBound,fee,lengths]

/-- Twelve original faces cover the two neighboring stars and their five
exterior partners. Up to six further original faces are charged at the
equilateral triangle capacity. -/
theorem patch_excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (cap : R≤workingUpper) (hb : D.B=16)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (picked : Finset D.Face) (contained : picked⊆pool A) (size : picked.card=12)
    (p : Fin 5 → Point) (a : Fin 5 → Fin D.m) (f : ∀i,IncidentFace D.center (a i))
    (matchEdge : ∀i,edge p i=(oppositeLength (f i))^2)
    (inside : (∑ F∈picked,area F)/workingUpper^2≤
      |signed p|/workingUpper^2+∑ i,area (f i).val/workingUpper^2) : False := by
  have u := sq_pos_of_pos workingUpper_pos
  have hr := D.rho_lt.le.trans cap
  have paid := inside.trans (patch_price D.normalizedCover hr p a f matchEdge)
  have num := pool_card_le A
  rw [ten] at num
  have left : ((pool A)\picked).card≤6 := by rw [Finset.card_sdiff_of_subset contained,size]; omega
  have hρ : D.rho^2≤workingUpper^2 := by
    simpa only [sq] using mul_self_le_mul_self D.radius_nonneg hr
  have cost (F : D.Face) : area F/workingUpper^2≤Geometry.UnitDiskVoronoi.VoronoiStarArea.A :=
    (div_le_iff₀ u).2 ((DiskCovering.N26.Lower.Minimality.face_le_equilateral D.normalizedCover F).trans
      ((mul_le_mul_of_nonneg_right hρ DiskCovering.N26.Lower.Minimality.area_bounds.1).trans_eq (mul_comm _ _)))
  have rem := Finset.sum_le_sum (s:=(pool A)\picked) (fun F _ => cost F)
  rw [←Finset.sum_div,Finset.sum_const,nsmul_eq_mul] at rem
  have count : ((((pool A)\picked).card:ℕ):ℝ)≤6 := by exact_mod_cast left
  have remain := rem.trans (mul_le_mul_of_nonneg_right count DiskCovering.N26.Lower.Minimality.area_bounds.1)
  have demand := full_pool_lower D cap A (by omega) full
  rw [hb,Nat.cast_ofNat,←Finset.sum_sdiff contained,add_div] at demand
  linarith only [paid,remain,demand,Real.pi_gt_d20,DiskCovering.N26.Lower.Minimality.area_bounds.2]

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.PentagonBudget
