module

public import DiskCovering.N24.Lower.B14.M23Ear
public import DiskCovering.N24.Lower.B14.M23Face
public import DiskCovering.N24.Lower.B13.OriginalTriangle

@[expose] public section

namespace DiskCovering.N24.Lower.B14.M23Ledger
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B13.OriginalTriangle
open Minimality.B13OwnerArea
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

abbrev U := comparisonRadius

def outer (i : Fin D.B) : VoronoiFace D.center :=
  Classical.choose (outer_edge_face D.boundary D.normalizedCover D.rho_half i)

theorem data (i : Fin D.B) :
    ∃ j∈(outer D i).val,D.boundary.owner i∈(outer D i).val ∧
      D.boundary.owner (D.boundary.next i)∈(outer D i).val ∧
      D.boundary.owner i≠D.boundary.owner (D.boundary.next i) ∧
      D.boundary.owner (D.boundary.next i)≠j ∧ D.boundary.owner i≠j ∧
      0<orient (p D i) (p D (D.boundary.next i)) (D.center j) :=
  directed_edge_owners D.normalizedCover _ (Classical.choose_spec
    (outer_edge_face D.boundary D.normalizedCover D.rho_half i))

def third (i : Fin D.B) : Fin D.m := Classical.choose (data D i)
theorem third_mem (i : Fin D.B) : third D i∈(outer D i).val := (Classical.choose_spec (data D i)).1

theorem ends (i : Fin D.B) : D.boundary.owner i∈(outer D i).val ∧
      D.boundary.owner (D.boundary.next i)∈(outer D i).val :=
  ⟨(Classical.choose_spec (data D i)).2.1,(Classical.choose_spec (data D i)).2.2.1⟩

theorem distinct (i : Fin D.B) :
    D.boundary.owner i≠D.boundary.owner (D.boundary.next i) ∧
    D.boundary.owner (D.boundary.next i)≠third D i ∧ D.boundary.owner i≠third D i :=
  ⟨(Classical.choose_spec (data D i)).2.2.2.1,(Classical.choose_spec (data D i)).2.2.2.2.1,
    (Classical.choose_spec (data D i)).2.2.2.2.2.1⟩

def edge (i : Fin D.B) := cross (p D i) (p D (D.boundary.next i))/2 * DiskCovering.N24.Lower.B14.M23Edge.scale^2
def realArea (f : VoronoiFace D.center) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f*DiskCovering.N24.Lower.B14.M23Edge.scale^2
def innerAngle (f : VoronoiFace D.center) := ∑ j∈interiorSites D.center,corner f j
def pointCost (f : VoronoiFace D.center) := realArea D f+(3/5)*innerAngle D f

private theorem full_area : (∑ f : VoronoiFace D.center,realArea D f)=∑ i : Fin D.B,edge D i := by
  simp only [realArea,edge,←Finset.sum_mul,area_identity D]

theorem shape {f : VoronoiFace D.center} {a b c : Fin D.m}
    (a0 : a∈f.val) (b0 : b∈f.val) (c0 : c∈f.val) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    f.val={a,b,c} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset a0 (Finset.insert_subset b0
    (Finset.singleton_subset_iff.mpr c0)))
  rw [f.card]; simp [ab,ac,bc]

theorem local_angle {f : VoronoiFace D.center} {a b c : Fin D.m}
    (hf : f.val={a,b,c}) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    innerAngle D f =
      (if a∈interiorSites D.center then corner f a else 0) +
      ((if b∈interiorSites D.center then corner f b else 0) +
       (if c∈interiorSites D.center then corner f c else 0)) := by
  let cost (i : Fin D.m) := if i∈interiorSites D.center then corner f i else 0
  have sum₁ : (∑ i : Fin D.m,cost i)=innerAngle D f := by
    simp [cost,innerAngle]
  have sum₂ : (∑ i∈f.val,cost i)=∑ i,cost i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [cost,corner,hi]
  rw [←sum₁,←sum₂,hf]
  have hbc : b ∉ ({c} : Finset (Fin D.m)) := by simpa using bc
  have ha : a ∉ ({b, c} : Finset (Fin D.m)) := by simp [ab, ac]
  rw [Finset.sum_insert ha, Finset.sum_insert hbc, Finset.sum_singleton]

theorem outer_corners (i : Fin D.B) : innerAngle D (outer D i)≤corner (outer D i) (third D i) := by
  obtain ⟨ab,bc,ac⟩ := distinct D i
  have shape' := shape D (ends D i).1 (ends D i).2 (third_mem D i) ab ac bc
  rw [local_angle D shape' ab ac bc]
  have out (j : Fin D.B) : D.boundary.owner j∉interiorSites D.center :=
    fun hj => mem_interiorSites.mp hj (D.boundary.owner_boundary j)
  simp only [ite_eq_right (out _),zero_add]
  split <;> first | rfl | exact (corner_mem _ _).1

theorem gross (hρ : D.rho≤comparisonRadius) (f : VoronoiFace D.center) :
    realArea D f≤1299039/1000000 := by
  have hp : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have hs := (sq_le_sq₀ D.radius_nonneg hp.le).mpr hρ
  have hf := (DiskCovering.N24.Lower.B14.original_face_area_le D.normalizedCover f).trans
    (mul_le_mul_of_nonneg_left hs (show 0≤DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A by dsimp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A]; positivity))
  have h := mul_le_mul_of_nonneg_right hf (sq_nonneg DiskCovering.N24.Lower.B14.M23Edge.scale)
  have norm : comparisonRadius^2*DiskCovering.N24.Lower.B14.M23Edge.scale^2=1 := by
    dsimp [DiskCovering.N24.Lower.B14.M23Edge.scale]; field_simp [hp.ne']
  rw [mul_assoc,norm,mul_one] at h
  exact h.trans (DiskCovering.N24.Lower.B14.coarse_A.trans (by norm_num))

theorem regular (hρ : D.rho≤comparisonRadius) (f : VoronoiFace D.center) :
    pointCost D f≤3*Real.pi/5+1299039/1000000 := by
  let a:=f.labels 0
  let b:=f.labels 1
  let c:=f.labels 2
  have ab : a≠b := f.labels.injective.ne (by decide)
  have ac : a≠c := f.labels.injective.ne (by decide)
  have bc : b≠c := f.labels.injective.ne (by decide)
  have F := shape D (f.labels_mem 0) (f.labels_mem 1) (f.labels_mem 2) ab ac bc
  have total := sum_angles D.normalizedCover F ab ac bc
  have H (i : Fin D.m) : (if i∈interiorSites D.center then corner f i else 0)≤corner f i := by
    split <;> first | exact le_rfl | exact (corner_mem _ _).1
  have ang : innerAngle D f≤Real.pi := by
    rw [local_angle D F ab ac bc]; linarith only [H a,H b,H c,total]
  dsimp only [pointCost]
  linarith only [gross D hρ f,ang]

private theorem total_cost (hb : D.B=14) (hm : D.m=23) :
    (∑ f : VoronoiFace D.center,pointCost D f)=(∑ i : Fin D.B,edge D i)+(3/5)*(9*(2*Real.pi)) := by
  have sites := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at sites
  have nine : (interiorSites D.center).card=9 := by omega
  have mass : (∑ f : VoronoiFace D.center,innerAngle D f)=9*(2*Real.pi) := by
    unfold innerAngle
    rw [Finset.sum_comm]
    calc
      _ = ∑ _i∈interiorSites D.center,2*Real.pi :=
        Finset.sum_congr rfl (fun i h => sum_star D.normalizedCover (mem_interiorSites.mp h))
      _ = _ := by simp [nine,nsmul_eq_mul]
  simp only [pointCost,Finset.sum_add_distrib,←Finset.mul_sum,mass,full_area D]

variable {Q : Finset (Fin D.m)} (S : Data D.center Q)

theorem rim_corners (hQI : Q⊆interiorSites D.center) (i : Fin S.size) :
    innerAngle D (S.outsideFace i)=Real.pi-corner (S.outsideFace i) (S.support i) := by
  let t:=finRotate S.size i
  have ha := hQI (Finset.mem_inter.mp (S.vertex_mem i)).1
  have hb := hQI (Finset.mem_inter.mp (S.vertex_mem t)).1
  have hc : S.support i∉interiorSites D.center := fun hs => mem_interiorSites.mp hs (S.support_outer i)
  have ab := S.consecutive_ne D.normalizedCover i
  have ac : S.vertex i≠S.support i := fun e => hc (e ▸ ha)
  have bc : S.vertex t≠S.support i := fun e => hc (e ▸ hb)
  have H := sum_angles D.normalizedCover (S.outside_vertices i) ab ac bc
  rw [local_angle D (S.outside_vertices i) ab ac bc]
  change S.vertex (finRotate S.size i) ∈ interiorSites D.center at hb
  simp only [ite_eq_left ha,ite_eq_left hb,ite_eq_right hc,add_zero]
  linarith only [H]

theorem one_outer (hQI : Q⊆interiorSites D.center) (i : Fin S.size)
    {v : Fin D.m} (hv : v∈(S.outsideFace i).val) (ho : v∈unitBoundaryCells D.center) : v=S.support i := by
  rw [S.outside_vertices] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|e
  · exact False.elim (mem_interiorSites.mp (hQI (Finset.mem_inter.mp (S.vertex_mem _)).1) ho)
  · exact False.elim (mem_interiorSites.mp (hQI (Finset.mem_inter.mp (S.vertex_mem _)).1) ho)
  · exact e

theorem rim_inj (hQI : Q⊆interiorSites D.center) :
    Function.Injective S.outsideFace := by
  have at_rim {i k : Fin S.size} (hv : S.vertex i∈(S.outsideFace k).val) : i=k ∨ i=finRotate S.size k := by
    rw [S.outside_vertices] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with a|b|e
    · exact Or.inl (S.vertex.injective a)
    · exact Or.inr (S.vertex.injective b)
    · exact False.elim (mem_interiorSites.mp (hQI (Finset.mem_inter.mp (S.vertex_mem i)).1)
        (e.symm ▸ S.support_outer k))
  intro i k he
  have h₁ : S.vertex i∈(S.outsideFace k).val := by rw [←he,S.outside_vertices]; simp
  have h₂ : S.vertex (finRotate S.size i)∈(S.outsideFace k).val := by rw [←he,S.outside_vertices]; simp
  rcases at_rim h₁ with done|a
  · exact done
  rcases at_rim h₂ with b|b
  · have A := congrArg Fin.val a
    have B := congrArg Fin.val b
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at A B
    have mod : (k.val+2)%S.size=k.val := by
      rw [show k.val+2=k.val+1+1 by omega,←Nat.mod_add_mod,←A,B]
    have ksmall := k.isLt
    have enough := S.size_ge_three
    by_cases sm : k.val+2<S.size
    · rw [Nat.mod_eq_of_lt sm] at mod; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at mod; omega
  · exact (finRotate S.size).injective b

theorem disjoint_images (hQI : Q⊆interiorSites D.center) :
    Disjoint (Finset.univ.image (outer D)) (Finset.univ.image S.outsideFace) := by
  apply Finset.disjoint_left.mpr
  intro f hout hin
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hout
  obtain ⟨k,_,e⟩ := Finset.mem_image.mp hin
  obtain ⟨a,b⟩ := ends D i
  rw [←e] at a b
  exact (distinct D i).1 ((one_outer D S hQI k a (D.boundary.owner_boundary i)).trans
    (one_outer D S hQI k b (D.boundary.owner_boundary _)).symm)

private theorem face_count (hb : D.B=14) (hm : D.m=23) : Fintype.card (VoronoiFace D.center)=30 := by
  have h := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at h
  rw [Fintype.card_coe]; omega

theorem no_ear (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=23)
    (hQI : Q⊆interiorSites D.center) (hk : S.size=8) (houter : Function.Injective (outer D))
    (direct : ∀ i, (376687/50000)*gap D i-2482/1000 ≤ edge D i-pointCost D (outer D i))
    (inner : ∀ k, pointCost D (S.outsideFace k) ≤ 3*Real.pi/5+738/1000) : False := by
  let E := Finset.univ.image (outer D)
  let I := Finset.univ.image S.outsideFace
  let J := Finset.univ \ (E∪I)
  have hdis : Disjoint E I := disjoint_images D S hQI
  have ej : Disjoint (E∪I) J := Finset.disjoint_left.mpr
    (fun _ hmem hj => (Finset.mem_sdiff.mp hj).2 hmem)
  have all : (E∪I)∪J=Finset.univ := by
    ext f
    simp only [J,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]
    tauto
  have ecard : E.card=14 := by simp [E,Finset.card_image_of_injective _ houter,hb]
  have icard : I.card=8 := by simp [I,Finset.card_image_of_injective _ (rim_inj D S hQI),hk]
  have jcard : J.card=8 := by
    have H := congrArg Finset.card all
    rw [Finset.card_union_of_disjoint ej,Finset.card_union_of_disjoint hdis,ecard,icard,
      Finset.card_univ,face_count D hb hm] at H
    omega
  have split :
      (∑ f∈E, pointCost D f)+(∑ f∈I,pointCost D f)+(∑ f∈J,pointCost D f)=
      (∑ f : VoronoiFace D.center,pointCost D f) := by
    rw [←Finset.sum_union hdis,←Finset.sum_union ej,all]
  have ae := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => direct i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,gap_sum D,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,hb,nsmul_eq_mul,Nat.cast_ofNat] at ae
  have ecost : (∑ f∈E,pointCost D f)=∑ i : Fin D.B,pointCost D (outer D i) := by
    dsimp only [E]
    rw [Finset.sum_image houter.injOn]
  have ival (f) (hf : f∈I) : pointCost D f≤3*Real.pi/5+738/1000 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf; exact inner i
  have ai := Finset.sum_le_sum (s:=I) ival
  have aj := Finset.sum_le_sum (s:=J) (fun f _ => regular D (D.rho_lt.le.trans hR) f)
  rw [Finset.sum_const,icard,nsmul_eq_mul] at ai
  rw [Finset.sum_const,jcard,nsmul_eq_mul] at aj
  rw [total_cost D hb hm,ecost] at split
  norm_num at ai aj
  linarith only [split,ae,ai,aj,Real.pi_gt_d20,Real.pi_lt_d20]

theorem ear (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=23)
    (houter : ¬Function.Injective (outer D))
    (short : ∀ i,(167/25)*gap D i-480/1000 ≤ edge D i)
    (long : ∀ i,(366/25)*gap D i-3885/1000 ≤ edge D i) : False := by
  classical
  obtain ⟨i,k,he,hik⟩ : ∃ i k, outer D i=outer D k ∧ i≠k := by
    by_contra! h; exact houter (fun i k e => h i k e)
  obtain ⟨t,ha,hb',hc⟩ := DiskCovering.N24.Lower.B14.M23Ear.collision D (ends D) hik he
  have cap := DiskCovering.N24.Lower.B14.M23Ear.two_step D hR t (outer D t) ha hb' hc
  let s : Finset (Fin D.B) := {t,D.boundary.next t}
  let rest := Finset.univ\s
  have dif := (D.boundary.next_ne_self (by omega : 2≤D.B) t).symm
  have sc : s.card=2 := by simp [s,dif]
  have rc : rest.card=12 := by
    simp [rest,Finset.card_sdiff_of_subset (Finset.subset_univ _),sc,hb]
  have sca : (∑ i∈s,gap D i)≤211/1000*Real.pi := by simpa [s,dif] using cap
  have split (F : Fin D.B→ℝ) : (∑ i∈s,F i)+(∑ i∈rest,F i)=∑ i,F i := by
    simp [rest]
  have ssum := Finset.sum_le_sum (s:=s) (fun i _ =>short i)
  have rsum := Finset.sum_le_sum (s:=rest) (fun i _ =>long i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,sc,rc,nsmul_eq_mul,Nat.cast_ofNat] at ssum rsum
  have G := split (gap D)
  have E := split (edge D)
  rw [gap_sum D] at G
  rw [←full_area D] at E
  have gross_all := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => gross D (D.rho_lt.le.trans hR) f)
  simp only [Finset.sum_const,Finset.card_univ,face_count D hb hm,nsmul_eq_mul,Nat.cast_ofNat] at gross_all
  linarith only [ssum,rsum,sca,G,E,gross_all,Real.pi_gt_d20,Real.pi_lt_d20]

end
end DiskCovering.N24.Lower.B14.M23Ledger
