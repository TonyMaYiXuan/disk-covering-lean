module

public import DiskCovering.N30.Lower.Classification.FourStar.Patch

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.FourStar
open Root (upperRadius)
open DiskCovering.Geometry.Rod (orient orient_reverse)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.OwnerAreaBudget
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem quadrilateral (p : Fin 4→Point) (z : Point) :
    2*(∑ i,orient z (p i) (p (i+1)))≤∑ i,sqDist (p i) (p (i+1)) := by
  let a:=p 0; let b:=p 1; let c:=p 2; let d:=p 3
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 2*(orient z a b+(orient z b c+(orient z c d+orient z d a)))≤
    sqDist a b+(sqDist b c+(sqDist c d+sqDist d a))
  dsimp only [orient,cross,vsub,sqDist]
  nlinarith only [sq_nonneg (a.1-c.1-b.2+d.2),sq_nonneg (a.2-c.2+b.1-d.1),
    sq_nonneg (a.1+c.1-b.1-d.1),sq_nonneg (a.2+c.2-b.2-d.2)]

theorem flank_charge (f : D.Face) {a b : Fin D.m} (ab : a≠b) (ha : a∈f.val) (hb : b∈f.val) :
    4*D.rho^2*area f D.rho+sqDist (D.center a) (D.center b)≤(4301/500)*D.rho^2 := by
  obtain ⟨k,hk,ka,kb⟩:=face_exists_third_label f a b
  let s : ℚ:=1916/1000; let u : ℚ:=3343/1000
  have cost {a b : Fin D.m} (x : a∈f.val) (y : b∈f.val) :
      2*orient (D.center a) (D.center b) (D.center k)+sqDist (D.center a) (D.center b)≤4301/500*D.rho^2 := by
    have h:=cap (D.witness f) _ _ _ (s := s) (u := u) (by norm_num [s]) (by norm_num [u])
      (D.witness_rods f x) (D.witness_rods f y) (D.witness_rods f hk)
    norm_num [intercept,coefficient,s,u] at h
    have nonneg : 0≤sqDist (D.center a) (D.center b):=by dsimp [sqDist]; positivity
    linarith only [h,nonneg]
  rw [named_area ha hb hk ab ka.symm kb.symm]
  have hr:=positive_radius D
  rw [show 4*D.rho^2*(|orient (D.center a) (D.center b) (D.center k)|/(2*D.rho^2))=
    2*|orient (D.center a) (D.center b) (D.center k)| by field_simp [hr.ne']; ring]
  rcases le_total 0 (orient (D.center a) (D.center b) (D.center k)) with h|h
  · rw [abs_of_nonneg h]; exact cost ha hb
  · rw [abs_of_nonpos h,←orient_reverse,sqDist_swap]; exact cost hb ha

private theorem outside_budget (hm : D.m=29) (hb : D.B=16 ∨ D.B=17) (hU : D.rho<upperRadius) :
    (∑ f∈outside D,tax D.rho f)<(limit:ℝ) := by
  by_cases single : ∀ i, face D i≠face D (D.boundary.next i)
  · exact residual_tax D hm hb hU (DiskCovering.N30.Lower.Classification.OwnerTriangle.injective_of_next D single)
  push Not at single
  obtain ⟨i,h⟩:=single
  have hsub : outside D⊆Finset.univ.erase (face D i) := by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp hf).2
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩),Finset.mem_univ _⟩
  have H:=(Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun f _ _ => tax_nonneg D.normalizedCover (positive_radius D) f)).trans_lt (DiskCovering.N30.Lower.Classification.OwnerTriangle.repeated_budget D hm hb hU i h)
  exact H.trans_le (by rcases hb with h|h <;> norm_num [h,DiskCovering.N30.Lower.Classification.OwnerTriangle.debit,limit])

theorem patch_tax {z : Fin D.m} (C : Ring D z) (hi : z∉unitBoundaryCells D.center)
    (deg : (neighbors D.center z).card=4) (H : ClosedRim C) :
    8*maximumArea-4301/500≤∑ f∈Finset.univ.image (inner C)∪Finset.univ.image (flank C H),tax D.rho f := by
  let T:=flank C H
  let A:=Finset.univ.image (inner C); let B:=Finset.univ.image T
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro f ha hb'
    obtain ⟨i,_,e⟩:=Finset.mem_image.mp hb'
    rw [←e, show A = DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z from full C hi deg] at ha
    exact flank_out_star C H i ((mem_star _ _).mp ha)
  let edge:=fun i : Fin 4=>sqDist (D.center (C.p i)) (D.center (C.p (i+1)))
  have s (i : Fin 4) : (2*D.rho^2)*area (inner C i) D.rho=orient (D.center z) (D.center (C.p i)) (D.center (C.p (i+1))) := by
    have nd : ∀ i : Fin 4,i≠i+1:=by decide
    rw [named_area (show z∈(inner C i).val by simp [inner]) ((index_mem C i i).mpr (Or.inl rfl))
      ((index_mem C i _).mpr (Or.inr rfl)) (C.neighbor i).1 (C.neighbor _).1 (C.inj.ne (nd i)),abs_of_pos (C.positive i)]
    field_simp [(positive_radius D).ne']
  have quad:=quadrilateral (fun i=>D.center (C.p i)) (D.center z)
  change 2*(∑ i,orient _ _ _)≤∑ i,edge i at quad
  simp_rw [←s] at quad
  rw [←Finset.mul_sum] at quad
  have side (i : Fin 4) : 4*D.rho^2*area (T i) D.rho+edge i≤4301/500*D.rho^2 :=
    flank_charge D (T i) (C.inj.ne ((show ∀ j : Fin 4,j≠j+1 by decide) i)) (flank_spec C H i).2.1 (flank_spec C H i).2.2
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>side i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at all
  have norm : (∑ i,area (inner C i) D.rho)+(∑ i,area (T i) D.rho)≤4301/500 := by
    apply (mul_le_mul_iff_right₀ (show 0<4*D.rho^2 by have := positive_radius D; positivity)).mp
    linarith only [all,quad]
  change _≤∑ f∈A∪B,tax D.rho f
  rw [Finset.sum_union dis,Finset.sum_image (inner_injective C).injOn,Finset.sum_image (flank_injective C H hi deg).injOn]
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [norm]

theorem five_le {z : Fin D.m} (hz : z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center)
    (hm : D.m=29) (hb : D.B=16 ∨ D.B=17) (hU : D.rho<upperRadius) :
    5≤(neighbors D.center z).card := by
  let hi:=mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have min:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points z hi
  by_contra! bad
  have deg : (neighbors D.center z).card=4:=by omega
  obtain ⟨C⟩:=exists_ring D hi deg
  let H:=deep_closed C hz
  let A:=Finset.univ.image (inner C)
  let B:=Finset.univ.image (flank C H)
  have sub : A∪B⊆outside D := by
    apply Finset.union_subset
    · rw [show A = DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z from full C hi deg]
      exact deep_star_outside D hz
    · intro f hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
      exact flank_outside C hz i
  have total:=(Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun f _ _=>tax_nonneg D.normalizedCover (positive_radius D) f)).trans_lt (outside_budget D hm hb hU)
  have cost:=patch_tax D C hi deg H
  change _≤∑ f∈A∪B,tax D.rho f at cost
  norm_num [limit] at total
  linarith only [cost,total,maximum_lower]

/-- Every four-valent interior site of a 29-site, 16-owner diagram must have
an original triangular sector with two real owners on its opposite side. -/
theorem sixteen_sector {z : Fin D.m} (hi : z∉unitBoundaryCells D.center) (deg : (neighbors D.center z).card=4)
    (hm : D.m=29) (hb : D.B=16) (hU : D.rho<upperRadius) :
    ∃ f : D.Face, z∈f.val ∧ ∃ a∈f.val,∃ b∈f.val,a≠b ∧ a∈unitBoundaryCells D.center ∧ b∈unitBoundaryCells D.center := by
  obtain ⟨C⟩:=exists_ring D hi deg
  by_contra no
  have closed : ClosedRim C:=by
    apply closed_of_interior
    intro i
    by_contra! fail
    have ne : i≠i+1:=((show ∀ j : Fin 4,j≠j+1 by decide) i)
    exact no ⟨inner C i,by simp [inner],_,(index_mem C i i).mpr (Or.inl rfl),_,
      (index_mem C i _).mpr (Or.inr rfl),C.inj.ne ne,fail.1,fail.2⟩
  have cost:=patch_tax D C hi deg closed
  have all:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
    (Finset.univ.image (inner C)∪Finset.univ.image (flank C closed))) (fun f _ _ =>
    tax_nonneg D.normalizedCover (positive_radius D) f)
  have h:=(cost.trans all).trans_lt (deficit_budget D hb (by decide) (by decide) hU)
  norm_num [hm,deficitCap,support] at h
  linarith only [h,maximum_lower]

end
end DiskCovering.N30.Lower.Classification.FourStar
