module

public import DiskCovering.N28.Lower.Minimality.ThreeFanActual
public import DiskCovering.N28.Lower.Minimality.FiveStarPatch

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FiveStar.Shallow16
open Root (upperRadius upperRadiusQ)
open Geometry.Circle (sqDist_scale)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation DiskCovering.N28.Lower.Minimality.TwoSideCapacity DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.Minimality.ThreeFan (Perimeter)
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {i : Fin 27} {C : BoundaryCycle d}

structure Star (d : Fin 27 → Point) (i : Fin 27) where
  normalized : NormalizedCover d upperRadius
  inside : i ∉ unitBoundaryCells d
  degree : (neighbors d i).card=5
  actual : DiskCovering.N28.Lower.Minimality.FiveStarPatch.Star normalized inside

theorem exists_star_of_count (hn : NormalizedCover d upperRadius) (hi : i∉unitBoundaryCells d)
    (h5 : (neighbors d i).card=5) : Nonempty (Star d i) := by
  obtain ⟨S⟩ := DiskCovering.N28.Lower.Minimality.FiveStarPatch.exists_star (h:=hn) (hz:=hi) h5
  exact ⟨⟨hn,hi,h5,S⟩⟩

namespace Star
variable (S : Star d i)

def vertex : Fin 5 ↪ Fin 27 := ⟨S.actual.vertex,S.actual.vertex_injective⟩
def face : Fin 5 ↪ VoronoiFace d := S.actual.face.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
abbrev side := S.actual.side
abbrev marked (C : BoundaryCycle d) := S.actual.marked C
def starFaces := Finset.univ.map S.face
abbrev unmarked (C : BoundaryCycle d) := (S.marked C)ᶜ

theorem corner (j : Fin 5) : Corner (S.face j) i (S.vertex j) (S.vertex (j+1)) :=
  ⟨(S.actual.link j).property.1,(S.actual.link (j+1)).property.1,
    S.vertex.injective.ne (by fin_cases j <;> decide),S.actual.face_vertices j,S.actual.face_edges j⟩

theorem starFaces_eq (_hn : NormalizedCover d upperRadius) (_hi : i∉unitBoundaryCells d)
    (_h5 : (neighbors d i).card=5) :
    S.starFaces=Finset.univ.filter (fun f : VoronoiFace d => i∈f.val) := by
  ext f
  simp only [starFaces,Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨j,rfl⟩
    exact (S.actual.face j).property
  · intro hf
    obtain ⟨j,hj⟩ := S.actual.face.surjective ⟨f,hf⟩
    exact ⟨j,congrArg Subtype.val hj⟩

theorem half : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]

abbrev back (C : BoundaryCycle d) (_hn : NormalizedCover d upperRadius) := S.actual.back C half

theorem back_edge (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius) (j : ↥(S.unmarked C)) :
    (S.side j.val).swap∈sides (S.back C hn j) := S.actual.back_edge C half j

theorem back_not_star (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius) (j : ↥(S.unmarked C)) :
    S.back C hn j ∉ S.starFaces := by
  rw [S.starFaces_eq hn S.inside S.degree]
  exact fun h => S.actual.back_not_incident C half j (Finset.mem_filter.mp h).2

theorem back_injective (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (_hi : i∉unitBoundaryCells d)
    (_h5 : (neighbors d i).card=5) : Function.Injective (S.back C hn) :=
  S.actual.back_injective hs hp C half

def z (j : Fin 5) := sqDist (point (d (S.vertex j))) (point (d (S.vertex (j+1))))
def mass := (∑ j,area2 (S.face j))/2
def squares := ∑ j,sqDist (d (S.vertex j)) (d (S.vertex (j+1)))

theorem bounds (_hn : NormalizedCover d upperRadius) :
    S.mass≤5*(1245/1000)*upperRadius^2 ∧ S.mass≤(3441/10000)*S.squares := by
  obtain ⟨_,ha,hs⟩ := DiskCovering.N28.Lower.Minimality.FiveStarGeometry.bounds S.normalized S.inside S.degree
    S.actual.link S.actual.face S.actual.cycle
  have eq : S.mass=∑ f : Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace d i,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val := by
    rw [← S.actual.face.sum_comp (fun f => Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)]
    simp only [mass,Geometry.UnitDiskVoronoi.VoronoiStarArea.area,←Finset.sum_div]; rfl
  rw [eq]
  exact ⟨ha,by simpa only [squares,finRotate_apply,vertex,Function.Embedding.coeFn_mk,
    FiveStarPatch.Star.vertex] using hs⟩

end Star
theorem Star.weighted (S : Star d i) (hn : NormalizedCover d upperRadius) {m : ℝ}
    (hm : 0≤m) (hm' : m≤3441/10000) :
    (∑ j,value (S.face j)) ≤ (1-m/(3441/10000))*5*(1245/1000)+m*∑ j,S.z j := by
  have hu : upperRadius≠0 := by norm_num [upperRadius,upperRadiusQ]
  obtain ⟨hA,hP⟩ := S.bounds hn
  have first := mul_le_mul_of_nonneg_left hA (sq_nonneg upperRadius⁻¹)
  have second := mul_le_mul_of_nonneg_left hP (sq_nonneg upperRadius⁻¹)
  have eq : (∑ j,value (S.face j))=upperRadius⁻¹^2*S.mass := by
    simp only [value,Star.mass,←Finset.sum_div,←Finset.mul_sum]
  have z : (∑ j,S.z j)=upperRadius⁻¹^2*S.squares := by
    simp only [Star.z,Star.squares,point,scaled,sqDist_scale,←Finset.mul_sum]
  have e : upperRadius⁻¹^2*(5*(1245/1000)*upperRadius^2) = 5*(1245/1000:ℝ) := by field_simp [hu]
  rw [e] at first
  rw [eq,z]
  have l := mul_le_mul_of_nonneg_left first (show 0≤1-m/(3441/10000) by linarith only [hm'])
  have u := mul_le_mul_of_nonneg_left second (show 0≤m/(3441/10000) by positivity)
  linarith only [l,u]

abbrev U (S : Star d i) (C : BoundaryCycle d) := ↥(S.unmarked C)
abbrev M (S : Star d i) (C : BoundaryCycle d) := ↥(S.marked C)

def Free {N : Nat} {hB : C.count=N} (S : Star d i) (hn : NormalizedCover d upperRadius) (R : Perimeter C hB) (a : Fin N) :=
  R.face a ∉ S.starFaces ∧ ∀ j, R.face a≠S.back C hn j

theorem general_budget {N F : Nat} {hB : C.count=N} (S : Star d i)
    (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (hi : i∉unitBoundaryCells d) (h5 : (neighbors d i).card=5)
    (count : (voronoiFaces d).card=F) (R : Perimeter C hB) (T : Finset (Fin N))
    (hT : ∀ j∈T, Free S hn R j) (price outerPrice coupon cap base : ℝ)
    (core : (∑ j,value (S.face j)) ≤ base+price*∑ j,S.z j)
    (side : ∀ {f : VoronoiFace d} {a b : Fin 27}, (a,b)∈sides f →
      value f+price*sqDist (point (d a)) (point (d b))≤cap ∧
      value f+coupon-outerPrice*sqDist (point (d a)) (point (d b))≤A) :
    (∑ a,ownerCost C a) + (T.card:ℝ)*coupon - outerPrice*(∑ j∈T,ownerZ C (finCongr hB.symm j)) -
      price*(∑ j∈S.marked C,S.z j) ≤
      ((F:ℝ)-10+((S.marked C).card:ℝ))*A+base+(5-((S.marked C).card:ℝ))*cap := by
  let attach : Fin 5 ⊕ (U S C ⊕ ↥T) → VoronoiFace d :=
    Sum.elim S.face (Sum.elim (S.back C hn) (fun a => R.face a.val))
  have backInj := S.back_injective C hn hs hp hi h5
  have star_mem (j : Fin 5) : S.face j∈S.starFaces := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have ea : Function.Injective attach := by
    rintro (j|(j|j)) (k|(k|k)) he <;> dsimp only [attach,Sum.elim_inl,Sum.elim_inr] at he
    · exact congrArg Sum.inl (S.face.injective he)
    · exact ((S.back_not_star C hn k) (he ▸ star_mem j)).elim
    · exact ((hT k.val k.property).1 (he ▸ star_mem j)).elim
    · exact ((S.back_not_star C hn j) (he.symm ▸ star_mem k)).elim
    · exact congrArg (fun t : U S C => Sum.inr (Sum.inl t)) (backInj he)
    · exact ((hT k.val k.property).2 j he.symm).elim
    · exact ((hT j.val j.property).1 (he.symm ▸ star_mem k)).elim
    · exact ((hT j.val j.property).2 k he).elim
    · exact congrArg (fun t : ↥T => Sum.inr (Sum.inr t)) (Subtype.ext (R.face.injective he))
  have extB (j : U S C) : value (S.back C hn j)+price*S.z j.val≤cap := by
    have hb := (side (S.back_edge C hn j)).1
    change value (S.back C hn j)+price*sqDist (point (d (S.vertex (j.val+1)))) (point (d (S.vertex j.val)))≤cap at hb
    rwa [sqDist_swap] at hb
  have outB (j : ↥T) : value (R.face j.val)+coupon-outerPrice*ownerZ C (finCongr hB.symm j.val)≤A :=
    (side (R.edge j.val)).2
  have H := excess hn (⟨attach,ea⟩ : _ ↪ VoronoiFace d)
  simp only [Fintype.sum_sum_type,attach,Sum.elim_inl,Sum.elim_inr,Function.Embedding.coeFn_mk,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Fintype.card_sum,
    Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,count,nsmul_eq_mul] at H
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => extB j)
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => outB j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hu ht
  have zU : (∑ j : U S C,S.z j.val)=∑ j∈S.unmarked C,S.z j := Finset.sum_attach _ _
  have zT : (∑ j : ↥T,ownerZ C (finCongr hB.symm j.val))=∑ j∈T,ownerZ C (finCongr hB.symm j) :=
    Finset.sum_attach T (fun j => ownerZ C (finCongr hB.symm j))
  rw [zU] at hu
  rw [zT] at ht
  have cz : (∑ j∈S.unmarked C,S.z j)+(∑ j∈S.marked C,S.z j)=∑ j,S.z j :=
    Finset.sum_compl_add_sum _ _
  have cc := Finset.card_compl_add_card (S.marked C)
  have cU : ((S.unmarked C).card:ℝ)+((S.marked C).card:ℝ)=5 := by exact_mod_cast cc
  rw [total C hn]
  linarith only [H,ht,hu,core,congrArg (fun t : ℝ => price*t) cz,
    congrArg (fun t : ℝ => A*t) cU,congrArg (fun t : ℝ => cap*t) cU]

theorem marked_owner {N : Nat} {hB : C.count=N} (S : Star d i) (j : M S C) :
    ∃ a : Fin N, (C.owner (finCongr hB.symm a),C.owner (C.next (finCongr hB.symm a)))=S.side j.val := by
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp j.property).2
  exact ⟨(finCongr hB.symm).symm a,by simpa using ha⟩

end
end DiskCovering.N28.Lower.Minimality.FiveStar.Shallow16
