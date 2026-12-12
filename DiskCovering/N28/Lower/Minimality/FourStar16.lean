module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport

@[expose] public section

/-! Four original faces cannot afford their complete link, even if their
link includes original perimeter edges. -/
namespace DiskCovering.N28.Lower.Minimality.FourStar16
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.Circle (sqDist_scale)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
open scoped BigOperators Classical

noncomputable section

private theorem quad_bound (a b c e : Point) :
    2*(cross a b+cross b c+cross c e+cross e a) ≤
      sqDist a b+sqDist b c+sqDist c e+sqDist e a := by
  unfold sqDist cross
  nlinarith only [sq_nonneg (a.1-c.1-(b.2-e.2)),
    sq_nonneg (a.2-c.2+(b.1-e.1)), sq_nonneg (a.1+c.1-b.1-e.1),
    sq_nonneg (a.2+c.2-b.2-e.2)]

private theorem paid_edge_le {n : ℕ} {d : Fin n → Point} {r : ℝ} (C : BoundaryCycle d)
    (a b : Fin n) (hz : sqDist (scaled r (d a)) (scaled r (d b))≤4) :
    paidEdge C r (a,b) ≤ cross (scaled r (d a)) (scaled r (d b))/2+
      1-sqDist (scaled r (d a)) (scaled r (d b))/4 := by
  let z := sqDist (scaled r (d a)) (scaled r (d b))
  have hA : Real.sqrt 3<2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ht : tax z ≤ 1-z/4 := by
    unfold tax
    apply max_le
    · linarith only [hz]
    · dsimp [intercept,A]
      linarith only [hz,hA]
  have hf : boundaryTax C r (a,b)≤tax z := by
    unfold boundaryTax
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hb : 0≤boundaryTax C r (b,a) := by
    unfold boundaryTax
    split
    · exact le_max_left _ _
    · exact le_rfl
  unfold paidEdge
  change cross (scaled r (d a)) (scaled r (d b))/2+boundaryTax C r (a,b)-
    boundaryTax C r (b,a) ≤ _
  linarith only [ht,hf,hb]

private theorem star_paid {n : ℕ} {d : Fin n → Point} {r : ℝ} (C : BoundaryCycle d)
    (hn : NormalizedCover d r) (hr : 0<r) {z : Fin n} (hz : z∉unitBoundaryCells d)
    (h4 : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4) :
    (∑ f : IncidentFace d z, paidFace C r f.val) ≤ 4 := by
  obtain ⟨v,F,cycle⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle hn hz h4
  let R := finRotate 4
  let u (i : Fin 4) := (v i).val
  let p (i : Fin 4) := scaled r (d (u i))
  let w (a b : Fin n) := paidEdge C r (a,b)
  have short (i : Fin 4) : sqDist (p i) (p (R i))≤4 := by
    have h := (Geometry.UnitDiskVoronoi.VoronoiFullStar.link_area_of_cycle hn hz v F cycle).1 i
    calc
      _ = r⁻¹^2*sqDist (d (u i)) (d (u (R i))) := sqDist_scale _ _ _
      _ ≤ r⁻¹^2*(4*r^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = 4 := by field_simp [hr.ne']
  have local_sum (i : Fin 4) : paidFace C r (F i).val =
      w z (u i)+w (u i) (u (R i))+w (u (R i)) z := by
    have ne₁ : (z,u i) ≠ (u i,u (R i)) := fun h => (v i).property.1 (congrArg Prod.fst h)
    have ne₂ : (z,u i) ≠ (u (R i),z) := fun h => (v (R i)).property.1 (congrArg Prod.fst h)
    have ne₃ : (u i,u (R i)) ≠ (u (R i),z) := fun h => (v (R i)).property.1 (congrArg Prod.snd h).symm
    have side : directedEdges (positiveTriangle (F i).val) = {(z,u i),(u i,u (R i)),(u (R i),z)} := by
      rw [(cycle i).2,Geometry.UnitDiskVoronoi.VoronoiFullStar.step_edges hn hz,(cycle i).1]
    unfold paidFace
    rw [side]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,ne₁,ne₂,ne₃,
      or_self,not_false_eq_true,Finset.sum_singleton]
    change w z (u i)+(w (u i) (u (R i))+w (u (R i)) z)=_
    ring
  have reverse (a b : Fin n) : w a b+w b a=0 := by
    dsimp [w,paidEdge,Prod.swap,cross]
    ring
  have spokes : (∑ i : Fin 4, w (u (R i)) z) = -(∑ i : Fin 4, w z (u i)) := by
    rw [Equiv.sum_comp R (fun i => w (u i) z),←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linarith only [reverse (u i) z]
  have main : (∑ f : IncidentFace d z, paidFace C r f.val) = ∑ i : Fin 4,w (u i) (u (R i)) := by
    rw [←F.sum_comp (fun f : IncidentFace d z => paidFace C r f.val)]
    simp only [local_sum,Finset.sum_add_distrib,spokes]
    ring
  rw [main]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => paid_edge_le C (u i) (u (R i)) (short i))
  change (∑ i : Fin 4,w (u i) (u (R i))) ≤ ∑ i : Fin 4,
    (cross (p i) (p (R i))/2+1-sqDist (p i) (p (R i))/4) at H
  have R0 : R 0=1 := rfl
  have R1 : R 1=2 := rfl
  have R2 : R 2=3 := rfl
  have R3 : R 3=0 := rfl
  simp only [Fin.sum_univ_four,R0,R1,R2,R3] at H ⊢
  linarith only [H,quad_bound (p 0) (p 1) (p 2) (p 3)]

/-- Every actual interior site of a 27-site, sixteen-owner cover has
complete degree at least five. No chord condition is required. -/
theorem five_le {d : Fin 27 → Point} {r : ℝ} (C : BoundaryCycle d)
    (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d r) (hp : PrivateWitnesses d r)
    (h16 : C.count=16) {z : Fin 27} (hz : z∉unitBoundaryCells d) :
    5≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card := by
  by_contra! small
  have four := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four hs hp z hz
  have eq : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 := by omega
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hstar := star_paid C hn hu hz eq
  have stars : Fintype.card (IncidentFace d z)=4 := (incident_card_eq_neighbor_card hn hz).trans eq
  have rest : Fintype.card {f : VoronoiFace d // z ∉ f.val}=32 := by
    have hc := Geometry.Radial.BoundaryFaceOrientation.face_count C hn hh
    have hparts := Fintype.card_subtype_compl (p := fun f : VoronoiFace d => z∈f.val)
    change Fintype.card {f : VoronoiFace d // z ∉ f.val} = _ at hparts
    rw [Fintype.card_coe,stars] at hparts
    omega
  have hrest : (∑ f : {f : VoronoiFace d // z ∉ f.val}, paidFace C upperRadius f.val) ≤ 32*A := by
    simpa only [Finset.sum_const,Finset.card_univ,rest,nsmul_eq_mul,Nat.cast_ofNat] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun f : {f : VoronoiFace d // z ∉ f.val} =>
        fun _ => paidFace_le C hn hu hh (Or.inl h16) f.val))
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun f : VoronoiFace d => z∈f.val) (paidFace C upperRadius)
  rw [sum_paid C hn hh] at hsplit
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => edge_support C hn i)
  have hw : ∑ i, Classification.OwnerJensen.edgeTurn C i = 1 :=
    Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn hh
  have turns : ∑ i, delta C i=2*Real.pi := by simp only [delta,←Finset.mul_sum,hw,mul_one]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,turns,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,h16,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have hA : Real.sqrt 3≤173206/100000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold A at hrest
  linarith only [hstar,hrest,hsplit,hsum,hA,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.Minimality.FourStar16
