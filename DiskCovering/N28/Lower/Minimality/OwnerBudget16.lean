module

public import DiskCovering.N28.Lower.Minimality.FiveStarSettlement

@[expose] public section

/-! The sixteen actual perimeter edges can pay their affine supports from
the equilateral area budget, even if two edges share an original face. -/
namespace DiskCovering.N28.Lower.Minimality.OwnerBudget16
open Root (upperRadius upperRadiusQ)
open Geometry.Circle (sqDist_scale)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N28.Lower.Minimality.FiveStarSettlement (edgeSquare scaled_cross scaled_square)
open scoped BigOperators Classical

noncomputable section

variable {d : Fin 27 → Point}

def base (C : BoundaryCycle d) (i : Fin C.count) : ℝ :=
  cross (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d (C.owner i)))
    (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d (C.owner (C.next i)))) / 2

def loss (f : VoronoiFace d) : ℝ := Geometry.UnitDiskVoronoi.VoronoiStarArea.A - DiskCovering.N28.Lower.Minimality.FiveStarSettlement.faceArea f

def capacity (z : ℝ) : ℝ := 940936/1000000+(13562/100000)*z

private def tax (z : ℝ) : ℝ := Geometry.UnitDiskVoronoi.VoronoiStarArea.A-capacity z

private def edgeTax (C : BoundaryCycle d) (e : Fin 27 × Fin 27) : ℝ :=
  if e∈outerEdges C then tax (edgeSquare d e.1 e.2) else 0

private def faceTax (C : BoundaryCycle d) (f : VoronoiFace d) : ℝ :=
  ∑ e∈directedEdges (positiveTriangle f), edgeTax C e

private def paidLoss (C : BoundaryCycle d) (f : VoronoiFace d) : ℝ := loss f-faceTax C f

theorem face_cap {a b c w : Point}
    (ha : sqDist w a ≤ 1) (hb : sqDist w b ≤ 1) (hc : sqDist w c ≤ 1) :
    DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c ≤ capacity (sqDist a b) := by
  obtain ⟨x,y,hz,h4,hx,hy,area_eq⟩ := DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.one_edge_data ha hb hc
  let z := sqDist a b
  have tx : 2*(149909/100000:ℝ)*x ≤ z+(149909/100000:ℝ)^2 := by
    nlinarith only [hx, sq_nonneg (x-149909/100000)]
  have ty : 2*(124041/62500:ℝ)*y ≤
      (4-2*(224727/100000:ℝ))*z+(224727/100000:ℝ)^2+(124041/62500:ℝ)^2 := by
    nlinarith only [hy, sq_nonneg (y-124041/62500), sq_nonneg (z-224727/100000)]
  rw [area_eq]
  change x/2+y/4 ≤ capacity z
  unfold capacity
  linarith only [hz,h4,tx,ty]

/-- The common witness bounds the opposite side. Together with the Gram
identity this controls the area in terms of the other two squared lengths. -/
theorem two_edge_square_bound {a b c w : Point} (ha : sqDist w a ≤ 1) (hc : sqDist w c ≤ 1)
    (hs : 4 ≤ sqDist a b+sqDist b c) :
    (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c)^2 ≤ (sqDist a b+sqDist b c-2)/2 := by
  let s := sqDist a b + sqDist b c
  let area := DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c
  have hlen : sqDist a c≤4 := by
    obtain ⟨_,_,_,h4,_⟩ := DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.one_edge_data ha hc ha
    exact h4
  have hGram : (2*area)^2 + ((s-sqDist a c)/2)^2 = sqDist a b*sqDist b c := by
    dsimp [area,s,DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea,cross,sqDist]
    ring
  have hDot : ((s-4)/2)^2 ≤ ((s-sqDist a c)/2)^2 := by
    have hlow : 0≤(s-4)/2 := by linarith only [hs]
    exact (sq_le_sq₀ hlow (by linarith only [hlow,hlen])).mpr (by linarith only [hlen])
  change area^2 ≤ (s-2)/2
  dsimp only [s] at hDot hGram ⊢
  nlinarith only [hDot,hGram,sq_nonneg (sqDist a b-sqDist b c)]

private theorem pays_two {a b c w : Point} (ha : sqDist w a ≤ 1) (hb : sqDist w b ≤ 1)
    (hc : sqDist w c ≤ 1) :
    DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c + tax (sqDist a b) + tax (sqDist b c) ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
  let s := sqDist a b + sqDist b c
  let area := DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c
  have amax : Geometry.UnitDiskVoronoi.VoronoiStarArea.A ≤ 129905/100000 := by
    have h : Real.sqrt 3 ≤ 173206/100000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.A
    linarith only [h]
  change area + tax (sqDist a b) + tax (sqDist b c) ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.A
  unfold tax capacity
  by_cases hs : s≤5
  · linarith only [amax,hs,DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.two_edge_area a b c]
  by_cases hhigh : 53/10≤s
  · have h := Classification.FaceBudget.triangle_bound (r:=1)
      (by simpa using ha) (by simpa using hb) (by simpa using hc)
    unfold area DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea Geometry.UnitDiskVoronoi.VoronoiStarArea.A at *
    norm_num at h
    linarith only [amax,hhigh,h]
  have harea : area^2 ≤ (s-2)/2 := two_edge_square_bound (b:=b) ha hc (by linarith only [hs])
  have hline : 2*(13/10:ℝ)*area ≤ (s-2)/2+(13/10:ℝ)^2 := by
    nlinarith only [harea,sq_nonneg (area-13/10)]
  linarith only [hline,amax,hhigh]

private theorem pays_faces {a b c w : Point} (ha : sqDist w a ≤ 1) (hb : sqDist w b ≤ 1)
    (hc : sqDist w c ≤ 1) (X Y Z : Prop) [Decidable X] [Decidable Y] [Decidable Z]
    (hnot : ¬ (X ∧ Y ∧ Z)) :
    DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c + (if X then tax (sqDist a b) else 0) +
      (if Y then tax (sqDist b c) else 0) + (if Z then tax (sqDist c a) else 0) ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
  have ab := pays_two ha hb hc
  have bc := pays_two hb hc ha
  have ca := pays_two hc ha hb
  have oneA := face_cap ha hb hc
  have oneB := face_cap hb hc ha
  have oneC := face_cap hc ha hb
  rw [←DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.area_cycle a b c] at bc oneB
  rw [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.area_cycle c a b] at ca oneC
  have h := Classification.FaceBudget.triangle_bound (r:=1)
    (by simpa using ha) (by simpa using hb) (by simpa using hc)
  have hA : DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
    unfold DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea Geometry.UnitDiskVoronoi.VoronoiStarArea.A
    norm_num at h
    linarith only [h]
  by_cases hx : X <;> by_cases hy : Y <;> by_cases hz : Z <;>
    simp_all only [ite_eq_left,ite_false,true_and,and_true,not_true_eq_false,tax] <;> linarith

theorem not_three {C : BoundaryCycle d} (h16 : C.count=16) (a b c : Fin 27) :
    ¬ ((a,b)∈outerEdges C ∧ (b,c)∈outerEdges C ∧ (c,a)∈outerEdges C) := by
  rintro ⟨hab,hbc,hca⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hab
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hbc
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hca
  have h₁ : C.next i=j := C.owner_injective ((congrArg Prod.snd hi).trans (congrArg Prod.fst hj).symm)
  have h₂ : C.next j=k := C.owner_injective ((congrArg Prod.snd hj).trans (congrArg Prod.fst hk).symm)
  have h₃ : C.next k=i := C.owner_injective ((congrArg Prod.snd hk).trans (congrArg Prod.fst hi).symm)
  have eq : C.next (C.next (C.next i))=i := by rw [h₁,h₂,h₃]
  have nval (a : Fin C.count) : (C.next a).val=(a.val+1)%C.count := rfl
  have e : (i.val+3)%C.count=i.val := by
    simpa only [nval,Nat.mod_add_mod,Nat.add_assoc,show 1+1+1=3 by decide] using congrArg Fin.val eq
  have hi : i.val<16 := by simpa only [h16] using i.isLt
  have e' : (i.val+3)%16=i.val := by simpa only [h16] using e
  omega

private theorem paidLoss_nonneg (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (h16 : C.count=16) (f : VoronoiFace d) : 0 ≤ paidLoss C f := by
  let t := positiveTriangle f
  let p := fun i => DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d i)
  have ht := positiveTriangle_valid hn f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hr : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have rod (i : Fin 27) (hi : i∈t.vertices) :
      sqDist (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius f.witness) (p i) ≤ 1 := by
    have hf := cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear i
      (by rw [←positiveTriangle_vertices f]; exact hi))
    calc
      _ = upperRadius⁻¹^2*sqDist f.witness (d i) := sqDist_scale _ _ _
      _ ≤ upperRadius⁻¹^2*upperRadius^2 := mul_le_mul_of_nonneg_left hf (sq_nonneg _)
      _ = 1 := by field_simp [hr.ne']
  have hpay := pays_faces (rod t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (rod t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (rod t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    _ _ _ (not_three h16 t.a t.b t.c)
  have area_eq : DiskCovering.N28.Lower.Minimality.FiveStarSettlement.faceArea f = DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea (p t.a) (p t.b) (p t.c) := by
    unfold DiskCovering.N28.Lower.Minimality.FiveStarSettlement.faceArea Geometry.UnitDiskVoronoi.VoronoiStarArea.area DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea
    change ((∑ e∈directedEdges t,cross (d e.1) (d e.2))/2)/upperRadius^2 = _
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton,p,scaled_cross]
    ring
  unfold paidLoss loss
  rw [area_eq]
  change 0 ≤ _ - (∑ e∈directedEdges t,edgeTax C e)
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton]
  simp only [p,scaled_square] at hpay
  unfold edgeTax
  linarith only [hpay]

/-- Sum charges on any subset of actual perimeter edges, each appearing
with its given orientation in precisely one original face. -/
theorem sum_outer_charge (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (hr : upperRadius<1/2) (selected : Finset (Fin 27 × Fin 27))
    (hsub : selected⊆outerEdges C) (charge : Fin 27 × Fin 27 → ℝ) :
    (∑ f : VoronoiFace d, ∑ e∈directedEdges (positiveTriangle f),
      if e∈selected then charge e else 0) = ∑ e∈selected, charge e := by
  let E (f : VoronoiFace d) := directedEdges (positiveTriangle f)
  let q (e : Fin 27 × Fin 27) := if e∈selected then charge e else 0
  let cost (e : Fin 27 × Fin 27) := q e-q e.swap
  have reverse_zero {e : Fin 27 × Fin 27} (he : e∈allEdges Finset.univ E) :
      q e.swap=0 := by
    apply ite_eq_right
    intro ho
    have hm := hsub ho
    rw [←full_boundary_eq_outer C hn hr] at hm
    exact (Finset.mem_filter.mp hm).2 (by simpa using he)
  have h := sum_faces_eq_boundary (Finset.univ : Finset (VoronoiFace d)) E cost
    (fun f _ g _ e hf hg => directed_edge_unique hn f g e hf hg)
    (fun e _ => by simp only [cost,Prod.swap_swap]; ring)
  have hleft (f : VoronoiFace d) : (∑ e∈E f,cost e) = ∑ e∈E f,q e := by
    refine Finset.sum_congr rfl fun e he => ?_
    dsimp only [cost]
    rw [reverse_zero (Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,he⟩),sub_zero]
  have hright {e : Fin 27 × Fin 27} (he : e∈outerEdges C) : cost e = q e := by
    have ha : e∈allEdges Finset.univ E := by
      rw [←full_boundary_eq_outer C hn hr] at he
      exact (Finset.mem_filter.mp he).1
    dsimp only [cost]
    rw [reverse_zero ha,sub_zero]
  simp_rw [hleft] at h
  change _ = ∑ e∈boundaryEdges Finset.univ (fun f : VoronoiFace d => directedEdges (positiveTriangle f)), cost e at h
  rw [full_boundary_eq_outer C hn hr] at h
  change (∑ f : VoronoiFace d, ∑ e∈E f,q e) = _
  rw [h]
  calc
    _ = ∑ e∈outerEdges C,q e := Finset.sum_congr rfl fun _ he => hright he
    _ = ∑ e∈selected,q e := (Finset.sum_subset hsub (fun e _ he => ite_eq_right he)).symm
    _ = _ := Finset.sum_congr rfl fun _ he => ite_eq_left he

private theorem sum_faceTax (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (hr : upperRadius<1/2) :
    (∑ f : VoronoiFace d, faceTax C f) =
      ∑ i, tax (edgeSquare d (C.owner i) (C.owner (C.next i))) := by
  have eq := sum_outer_charge C hn hr (outerEdges C) (fun _ h => h)
    (fun e => tax (edgeSquare d e.1 e.2))
  change (∑ f : VoronoiFace d,faceTax C f) = _ at eq
  rw [eq,outerEdges,Finset.sum_image]
  intro i _ j _ hij
  exact C.owner_injective (congrArg Prod.fst hij)

private theorem budget (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (h16 : C.count=16)
    (price : ∀ i, (961601/100000:ℝ)*DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta C i ≤
      1257/1000+base C i-(13562/100000)*edgeSquare d (C.owner i) (C.owner (C.next i))) :
    (∑ f : VoronoiFace d, paidLoss C f) < (73/100 : ℝ) := by
  have hr : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hw : ∑ i, Classification.OwnerJensen.edgeTurn C i = 1 :=
    Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn hr
  have hturn : ∑ i, DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta C i = 2*Real.pi := by
    simp only [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta,←Finset.mul_sum,hw,mul_one]
  have harea : ∑ i,base C i = ∑ f : VoronoiFace d, DiskCovering.N28.Lower.Minimality.FiveStarSettlement.faceArea f := by
    simp only [base,scaled_cross,DiskCovering.N28.Lower.Minimality.FiveStarSettlement.faceArea,Geometry.UnitDiskVoronoi.VoronoiStarArea.area,←Finset.sum_div]
    rw [Classification.FaceBudget.owner_eq_faces C hn hr]
    ring
  have hcount : Fintype.card (VoronoiFace d) = 36 := by
    have hh := face_count C hn hr
    rw [Fintype.card_coe]
    omega
  have sums := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => price i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hturn,harea,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,h16,nsmul_eq_mul,Nat.cast_ofNat] at sums
  simp only [paidLoss,loss,Finset.sum_sub_distrib,Finset.sum_const,hcount,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_ofNat,sum_faceTax C hn hr,tax,capacity,Finset.sum_add_distrib,
    Fintype.card_fin,h16,←Finset.mul_sum]
  have hs : Real.sqrt 3≤173206/100000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.A
  linarith only [sums,hs,Real.pi_gt_d6]

/-- Any set of genuine original faces without a perimeter edge retains
its full deficit, with total strictly below 0.730. -/
theorem loss_of_unpaid_of_support (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (h16 : C.count=16) (faces : Finset (VoronoiFace d))
    (free : ∀ f∈faces, Disjoint (directedEdges (positiveTriangle f)) (outerEdges C))
    (price : ∀ i, (961601/100000:ℝ)*DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta C i ≤
      1257/1000+base C i-(13562/100000)*edgeSquare d (C.owner i) (C.owner (C.next i))) :
    (∑ f∈faces, loss f) < (73/100 : ℝ) := by
  have zero (f : VoronoiFace d) (hf : f∈faces) : faceTax C f=0 :=
    Finset.sum_eq_zero (fun e he => ite_eq_right fun h => (Finset.disjoint_left.mp (free f hf) he h))
  have same : (∑ f∈faces, loss f) = ∑ f∈faces, paidLoss C f := by
    refine Finset.sum_congr rfl fun f hf => ?_
    simp only [paidLoss,zero f hf,sub_zero]
  rw [same]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun f _ _ => paidLoss_nonneg C hn h16 f)).trans_lt (budget C hn h16 price)

/-- The full original star of a deep site lies off the owner perimeter
and cannot have eight faces. -/
theorem degree_le_seven_of_support (C : BoundaryCycle d)
    (hn : NormalizedCover d upperRadius) (h16 : C.count=16)
    {z : Fin 27} (hz : z∉unitBoundaryCells d)
    (deep : ∀ i, ¬ VoronoiAdjacent d z (C.owner i))
    (price : ∀ i, (961601/100000:ℝ)*DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.delta C i ≤
      1257/1000+base C i-(13562/100000)*edgeSquare d (C.owner i) (C.owner (C.next i))) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card ≤ 7 := by
  by_contra! h
  have hu : 0 < upperRadius^2 := sq_pos_of_pos (by norm_num [upperRadius,upperRadiusQ])
  have hstar : (7354/10000 : ℝ) ≤ ∑ f : IncidentFace d z, loss f.val := by
    have hb := Geometry.UnitDiskVoronoi.VoronoiStarArea.eight_le_loss hn hz (show 8 ≤ _ by omega)
    have hh := (le_div_iff₀ hu).mpr hb
    have scale : (∑ f : IncidentFace d z, (Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)) /
        upperRadius^2 = ∑ f : IncidentFace d z, loss f.val := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      unfold loss DiskCovering.N28.Lower.Minimality.FiveStarSettlement.faceArea
      rw [sub_div, mul_div_cancel_right₀ _ hu.ne']
    rwa [scale] at hh
  let star := Finset.univ.filter fun f : VoronoiFace d => z∈f.val
  have free (f : VoronoiFace d) (hf : f∈star) :
      Disjoint (directedEdges (positiveTriangle f)) (outerEdges C) := by
    refine Finset.disjoint_left.mpr fun e he ho => ?_
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨_,_,ha,_,_,_⟩ := directed_edge_owners hn f he
    exact deep i ⟨fun eq => hz (eq ▸ C.owner_boundary i),f.witness,
      f.witness_mem hn.no_three_collinear z (Finset.mem_filter.mp hf).2,
      f.witness_mem hn.no_three_collinear _ ha⟩
  have hs : (∑ f∈star, loss f) = ∑ f : IncidentFace d z, loss f.val := by
    symm
    simpa only [Finset.subtype_univ,star] using
      (Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ : Finset (VoronoiFace d)))
        (p:=fun f => z∈f.val) loss)
  have hsmall := loss_of_unpaid_of_support C hn h16 star free price
  linarith only [hstar, hs, hsmall]


end
end DiskCovering.N28.Lower.Minimality.OwnerBudget16
