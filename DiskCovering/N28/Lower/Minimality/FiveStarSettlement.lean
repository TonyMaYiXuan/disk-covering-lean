module

public import DiskCovering.N28.Lower.Minimality.FiveStarPatch
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxBudget

@[expose] public section

/-! Area settlement on one actual 37-face diagram. All scalar prices act
on the same original edges that locate the paid faces. -/
namespace DiskCovering.N28.Lower.Minimality.FiveStarSettlement
open Root (upperRadius upperRadiusQ)
open Geometry.Circle (sqDist_scale)
open Geometry.Basic (cross vsmul)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N28.Lower.Minimality.FiveStarPatch
open scoped BigOperators Classical

noncomputable section

variable {d : Fin 27 → Point} {r : ℝ} {z : Fin 27}
variable {h : NormalizedCover d upperRadius} {hz : z ∉ unitBoundaryCells d}
variable {C : BoundaryCycle d}

def faceArea (f : VoronoiFace d) : ℝ := area f / upperRadius^2
def edgeSquare (d : Fin 27 → Point) (i j : Fin 27) : ℝ := sqDist (d i) (d j) / upperRadius^2

def rate : ℝ := 10633/50000
def outerRate : ℝ := 663/12500
def rebate : ℝ := 7609/50000
def intercept : ℝ := 201441/100000
def starBase : ℝ := 5 * (1 - rate / (3441/10000)) * (1245/1000)

theorem scaled_cross (a b : Point) :
    cross (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius a) (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius b) =
      cross a b / upperRadius^2 := by
  have hu : upperRadius ≠ 0 := by norm_num [upperRadius,upperRadiusQ]
  dsimp [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled,vsmul,cross]
  field_simp [hu]

theorem scaled_square (i j : Fin 27) :
    sqDist (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d i)) (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d j)) =
      edgeSquare d i j := by
  rw [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled,DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled,sqDist_scale]
  rw [edgeSquare, inv_pow, ← div_eq_inv_mul]

/-- A positively oriented side fixes the actual triangle's third label
and the cyclic evaluation of its scaled signed area. -/
theorem face_from_side (h : NormalizedCover d upperRadius) (f : VoronoiFace d) {i j : Fin 27}
    (he : (i,j)∈directedEdges (positiveTriangle f)) :
    ∃ k, i∈f.val ∧ j∈f.val ∧ k∈f.val ∧
      DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d i))
        (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d j)) (DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.scaled upperRadius (d k)) = faceArea f := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have h₁ : (t.a,t.b) ≠ (t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have h₂ : (t.a,t.b) ≠ (t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have h₃ : (t.b,t.c) ≠ (t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have area_t : faceArea f = (cross (d t.a) (d t.b)+cross (d t.b) (d t.c)+cross (d t.c) (d t.a)) /
      (2*upperRadius^2) := by
    unfold faceArea area
    change ((∑ e∈directedEdges t,cross (d e.1) (d e.2))/2)/upperRadius^2 = _
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      h₁,h₂,h₃,or_self,not_false_eq_true,Finset.sum_singleton]
    ring
  have va : t.a∈f.val := by rw [←positiveTriangle_vertices f]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have vb : t.b∈f.val := by rw [←positiveTriangle_vertices f]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have vc : t.c∈f.val := by rw [←positiveTriangle_vertices f]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  change (i,j)∈directedEdges t at he
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨t.c,va,vb,vc,by rw [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea,scaled_cross,scaled_cross,scaled_cross,area_t]; ring⟩
  · exact ⟨t.a,vb,vc,va,by rw [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea,scaled_cross,scaled_cross,scaled_cross,area_t]; ring⟩
  · exact ⟨t.b,vc,va,vb,by rw [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea,scaled_cross,scaled_cross,scaled_cross,area_t]; ring⟩

private theorem faceArea_le (hn : NormalizedCover d upperRadius) (f : VoronoiFace d) :
    faceArea f ≤ A := by
  have hu : 0 < upperRadius^2 := sq_pos_of_pos (by norm_num [upperRadius,upperRadiusQ])
  have hf := Classification.FaceBudget.face_bound hn f
  apply (div_le_iff₀ hu).mpr
  dsimp [area,A]
  linarith only [hf]

private theorem star_bound (S : Star h hz) (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    (∑ f : IncidentFace d z, faceArea f.val) ≤
      starBase + rate * ∑ i, edgeSquare d (S.vertex i) (S.vertex (i+1)) := by
  obtain ⟨_,ha,hb⟩ := DiskCovering.N28.Lower.Minimality.FiveStarGeometry.bounds h hz hd S.link S.face S.cycle
  have hu : 0 < upperRadius^2 := sq_pos_of_pos (by norm_num [upperRadius,upperRadiusQ])
  simp only [faceArea,edgeSquare,←Finset.sum_div]
  simp only [finRotate_apply,FiveStarPatch.Star.vertex] at hb ⊢
  apply (div_le_iff₀ hu).mpr
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hu.ne']
  norm_num [starBase, rate]
  linarith only [ha,hb]

/-- Pay the star, all the original faces across its non-perimeter link
sides and any disjoint selection of outer faces. -/
theorem budget (S : Star h hz) (hs : NormalizedCover d r) (hp : PrivateWitnesses d r)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) (h15 : C.count=15)
    (hr : upperRadius<1/2)
    (outer : Fin C.count ↪ VoronoiFace d) (T : Finset (Fin C.count))
    (free : ∀ a∈T, z ∉ (outer a).val ∧ ∀ j, outer a ≠ S.back C hr j)
    (backPay : ∀ j : S.Unmarked C,
      faceArea (S.back C hr j) + rate * edgeSquare d (S.vertex j.val) (S.vertex (j.val+1)) ≤ intercept)
    (outerPay : ∀ a∈T,
      faceArea (outer a) + rebate - outerRate * edgeSquare d (C.owner a) (C.owner (C.next a)) ≤ A) :
    (∑ f : VoronoiFace d, faceArea f) -
        rate * (∑ i ∈ S.marked C, edgeSquare d (S.vertex i) (S.vertex (i+1))) +
        ∑ a ∈ T, (rebate - outerRate * edgeSquare d (C.owner a) (C.owner (C.next a))) ≤
      (27 + ((S.marked C).card : ℝ)) * A + starBase +
        (5 - ((S.marked C).card : ℝ)) * intercept := by
  let I := Finset.univ.filter fun f : VoronoiFace d => z∈f.val
  let back : S.Unmarked C ↪ VoronoiFace d := ⟨S.back C hr,S.back_injective hs hp C hr⟩
  let J := Finset.univ.map back
  let K := T.map outer
  have dis₁ : Disjoint I J := by
    refine Finset.disjoint_left.mpr fun f hi hj => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    exact S.back_not_incident C hr j (Finset.mem_filter.mp hi).2
  have dis₂ : Disjoint (I∪J) K := by
    refine Finset.disjoint_left.mpr fun f hij hk => ?_
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hk
    rcases Finset.mem_union.mp hij with hi | hj
    · exact (free a ha).1 (Finset.mem_filter.mp hi).2
    · obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hj
      exact (free a ha).2 j eq.symm
  have ci : I.card=5 := by
    have hh := (incident_card_eq_neighbor_card h hz).trans hd
    change Fintype.card {f : VoronoiFace d // z∈f.val}=5 at hh
    simpa only [I,Fintype.card_subtype] using hh
  have cb : Fintype.card (S.Unmarked C) = 5-(S.marked C).card := by
    simp [FiveStarPatch.Star.Unmarked]
  have cj : J.card=5-(S.marked C).card := by simpa [J] using cb
  have ck : K.card=T.card := Finset.card_map _
  have allF := Geometry.Radial.BoundaryFaceOrientation.face_count C h hr
  have cf : Fintype.card (VoronoiFace d)=37 := by rw [Fintype.card_coe]; omega
  have cm : (S.marked C).card≤5 := by simpa using Finset.card_le_univ (S.marked C)
  have ct := Finset.card_le_univ ((I∪J)∪K)
  rw [Finset.card_union_of_disjoint dis₂,Finset.card_union_of_disjoint dis₁, ci,cj,ck,cf] at ct
  let rem := ((I∪J)∪K)ᶜ
  have cre : rem.card + T.card + 10 = 37 + (S.marked C).card := by
    change (((I∪J)∪K)ᶜ).card + _ + _ = _
    rw [Finset.card_compl,Finset.card_union_of_disjoint dis₂,Finset.card_union_of_disjoint dis₁,
      ci,cj,ck,cf]
    omega
  have sumI : (∑ f∈I,faceArea f) = ∑ f : IncidentFace d z,faceArea f.val := by
    symm
    simpa only [Finset.subtype_univ,I] using
      (Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ : Finset (VoronoiFace d)))
        (p:=fun f => z∈f.val) faceArea)
  have sumJ : (∑ f∈J,faceArea f) = ∑ j : S.Unmarked C,faceArea (S.back C hr j) := Finset.sum_map _ _ _
  have sumK : (∑ f∈K,faceArea f) = ∑ a∈T, faceArea (outer a) := Finset.sum_map _ _ _
  have sumRest : (∑ f∈rem,faceArea f) ≤ (rem.card:ℝ)*A := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=rem) (fun f _ => faceArea_le h f)
  have total := Finset.sum_add_sum_compl ((I∪J)∪K) faceArea
  rw [Finset.sum_union dis₂,Finset.sum_union dis₁,sumI,sumJ,sumK] at total
  change _ + (∑ f∈rem,faceArea f) = _ at total
  let E (i : Fin 5) := edgeSquare d (S.vertex i) (S.vertex (i+1))
  have split : (∑ i∈S.marked C,E i) + (∑ j : S.Unmarked C,E j.val) = ∑ i,E i := by
    change (∑ i∈S.marked C,E i) + (∑ j∈((S.marked C)ᶜ).attach,E j.val) = ∑ i,E i
    rw [Finset.sum_attach]
    exact Finset.sum_add_sum_compl _ _
  have bp := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => backPay j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bp
  change (∑ j : S.Unmarked C,faceArea (S.back C hr j)) +
    rate * (∑ j : S.Unmarked C,E j.val) ≤ _ at bp
  have cb' : ((Fintype.card (S.Unmarked C)):ℝ) = 5 - ((S.marked C).card:ℝ) := by
    rw [cb,Nat.cast_sub cm]; norm_num
  rw [cb'] at bp
  have op := Finset.sum_le_sum (s:=T) (fun a ha => outerPay a ha)
  have op' : (∑ a∈T,faceArea (outer a)) +
      ∑ a∈T,(rebate - outerRate * edgeSquare d (C.owner a) (C.owner (C.next a))) ≤ (T.card:ℝ)*A := by
    simpa only [add_sub_assoc,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] using op
  have cost := star_bound S hd
  change _ ≤ starBase + rate*(∑ i,E i) at cost
  rw [←split] at cost
  have cre' : (rem.card:ℝ) + T.card + 10 = 37 + (S.marked C).card := by exact_mod_cast cre
  have hA := congrArg (fun t : ℝ => t*A) cre'
  change (∑ f : VoronoiFace d, faceArea f) - rate*(∑ i∈S.marked C,E i) + _ ≤ _
  linarith only [bp,op',total,cost,sumRest,hA]

end
end DiskCovering.N28.Lower.Minimality.FiveStarSettlement
