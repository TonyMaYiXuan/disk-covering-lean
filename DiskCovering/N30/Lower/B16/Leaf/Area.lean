module

public import DiskCovering.N30.Lower.B16.Leaf.Frame
public import DiskCovering.N30.Lower.B16.Individual.ReflectedSlack

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Leaf
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.FourStar DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B16.TwoFiveStars DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi Classification.OwnerAreaBudget
open Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem amount_nonnegative (f : D.Face) : 0≤area f D.rho := by
  dsimp [area]
  positivity

theorem amount_max (f : D.Face) : area f D.rho≤12990382/10000000 :=
  (sub_nonneg.mp (tax_nonneg D.normalizedCover (positive_radius D) f)).trans maximum_upper.le

theorem complement {d : ℕ} (A : Fin d↪D.Face) (hb : D.B=16) (hm : D.m≤30) :
    0≤(∑ f : D.Face,area f D.rho)-(∑ i,area (A i) D.rho) ∧
    (∑ f : D.Face,area f D.rho)-(∑ i,area (A i) D.rho)≤(42-(d:ℝ))*(12990382/10000000) := by
  let S:=Finset.univ.image A
  let T:=(Finset.univ : Finset D.Face)\S
  have dcard : S.card=d:=by simp [S,Finset.card_image_of_injective _ A.injective]
  have nt : T.card+d=Fintype.card D.Face:=by
    dsimp only [T]
    rw [←dcard,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
  have split:=Finset.sum_sdiff (f:=fun f : D.Face=>area f D.rho) (Finset.subset_univ S)
  rw [show (∑ f∈S,area f D.rho)=∑ i,area (A i) D.rho from Finset.sum_image A.injective.injOn] at split
  change (∑ f∈T,area f D.rho)+(∑ i,area (A i) D.rho)=_ at split
  rw [←split,add_sub_cancel_right]
  refine ⟨Finset.sum_nonneg (fun f _=>amount_nonnegative D f),?_⟩
  have hc:= (diagram_faces D).2
  have fc : Fintype.card D.Face=D.faces.card:=Fintype.card_coe _
  have count : (T.card:ℝ)+(d:ℝ)≤42:=by exact_mod_cast (show T.card+d≤42 by omega)
  have h:=Finset.sum_le_sum (s:=T) (fun f _=>amount_max D f)
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [count]) (by norm_num))

theorem four_rim {x : Fin D.m} (C : Ring D x) (hi : x∉unitBoundaryCells D.center)
    (degree : (neighbors D.center x).card=4) :
    4*D.rho^2*(∑ f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x,area f D.rho)≤∑ i,sqDist (D.center (C.p i)) (D.center (C.p (i+1))) := by
  rw [←full C hi degree,Finset.sum_image (inner_injective C).injOn]
  have ne : ∀ i : Fin 4,i≠i+1:=by decide
  have s (i : Fin 4) : (2*D.rho^2)*area (Classification.FourStar.inner C i) D.rho=
      orient (D.center x) (D.center (C.p i)) (D.center (C.p (i+1))) := by
    rw [named_area (show x∈(Classification.FourStar.inner C i).val by simp [Classification.FourStar.inner]) ((index_mem C i i).mpr (Or.inl rfl))
      ((index_mem C i _).mpr (Or.inr rfl)) (C.neighbor i).1 (C.neighbor _).1 (C.inj.ne (ne i)),abs_of_pos (C.positive i)]
    field_simp [(positive_radius D).ne']
  have quad:=quadrilateral (fun i=>D.center (C.p i)) (D.center x)
  simp_rw [←s] at quad
  rw [←Finset.mul_sum] at quad
  linarith only [quad]

theorem four_side {x : Fin D.m} (C : Ring D x) (i : Fin 4) :
    sqDist (D.center (C.p i)) (D.center (C.p (i+1)))≤4*D.rho^2:=by
  let f:=Classification.FourStar.inner C i
  have a:=D.witness_rods f ((index_mem C i i).mpr (Or.inl rfl))
  have b:=D.witness_rods f ((index_mem C i _).mpr (Or.inr rfl))
  have len:=edgeLength_le_of_common_disk D.radius_nonneg a b
  change length (vsub _ _)≤2*D.rho at len
  have hh:=pow_le_pow_left₀ (length_nonneg _) len 2
  rw [length_sq] at hh
  change sqDist (D.center (C.p i)) (D.center (C.p (i+1)))≤_ at hh
  linarith only [hh]

theorem four_bound {x : Fin D.m} (hi : x∉unitBoundaryCells D.center) (degree : (neighbors D.center x).card=4) :
    (∑ f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x,area f D.rho)≤4 := by
  obtain ⟨C⟩:=exists_ring D hi degree
  have quad:=four_rim D C hi degree
  have cap:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>four_side D C i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at cap
  apply (mul_le_mul_iff_right₀ (show 0<4*D.rho^2 by have h:=positive_radius D; positivity)).mp
  linarith only [cap,quad]

theorem four_area {p x : Fin D.m} (F : Frame D p x) :
    (∑ f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x,area f D.rho)≤4 :=
  four_bound D (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp F.leaf.leaf_mem) F.degree

def innerFour {p x : Fin D.m} (F : Frame D p x) : Fin 4↪D.Face :=
  ⟨fun i=>F.faces (i.castLE (by decide)),fun _ _ e=>Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) (F.separate e))⟩

theorem leaf_set {p x : Fin D.m} (F : Frame D p x) :
    Finset.univ.image (innerFour D F)=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x := by
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf
    apply (mem_star _ _).mpr
    fin_cases j <;> first
      | exact F.vertices.1.symm ▸ (by simp)
      | exact F.vertices.2.1.symm ▸ (by simp)
      | exact F.vertices.2.2.1.symm ▸ (by simp)
      | exact F.vertices.2.2.2.1.symm ▸ (by simp)
  · rw [star_card D.normalizedCover (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp F.leaf.leaf_mem),F.degree,
      Finset.card_image_of_injective _ (innerFour D F).injective]
    decide

theorem total_cap {p x : Fin D.m} (F : Frame D p x) (hb : D.B=16) (hn : D.m≤30) :
    (∑ f : D.Face,area f D.rho)≤4+38*(12990382/10000000) := by
  have starCap:=four_area D F
  rw [←leaf_set D F,Finset.sum_image (innerFour D F).injective.injOn] at starCap
  have other:=(complement D (innerFour D F) hb hn).2
  norm_num at other ⊢
  linarith only [starCap,other]

theorem loose_reflection (lo : 1/5≤D.rho) (h : D.rho<upperRadius) (i : Fin D.B)
    (f : D.Face) {v : Fin D.m} (a : D.boundary.owner i∈f.val)
    (b : D.boundary.owner (D.boundary.next i)∈f.val) (s : v∈f.val)
    (va : v≠D.boundary.owner i) (vb : v≠D.boundary.owner (D.boundary.next i)) :
    let A:=D.center (D.boundary.owner i)
    let B:=D.center (D.boundary.owner (D.boundary.next i))
    let Q:=D.boundary.switch i
    sqDist (D.center v) (Individual.ReflectedSlack.other A B Q)+5*sqDist Q A≤6*D.rho^2 := by
  dsimp only
  let d:=sqDist (D.center v) (Individual.ReflectedSlack.other
    (D.center (D.boundary.owner i)) (D.center (D.boundary.owner (D.boundary.next i))) (D.boundary.switch i))
  let q:=sqDist (D.boundary.switch i) (D.center (D.boundary.owner i))
  have rr:=D.anchor_rods i
  have qr : q≤D.rho^2:=rr.2
  have ri : 3*D.rho≤1:=by norm_num [upperRadius,upperRadiusQ] at h;linarith
  have cost : D.rho*(d-D.rho^2)≤D.rho^2-q:=
    Individual.ReflectedSlack.physical D (positive_radius D) ri i f a b s va vb
  change d+5*q≤6*D.rho^2
  by_cases neg : d≤D.rho^2
  · linarith only [neg,qr]
  have delta:=mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (le_of_not_ge neg))
  linarith only [delta,cost]

end
end DiskCovering.N30.Lower.B16.Leaf
