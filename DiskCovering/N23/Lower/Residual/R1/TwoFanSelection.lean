module

public import DiskCovering.N23.Lower.Residual.R1.UncappedGeometry
public import DiskCovering.N23.Lower.Classification.ThreeFanFootprint
public import DiskCovering.N23.Lower.Classification.SharedShadowResource

@[expose] public section

/-! Two disjoint actual three-step fans select four of the eight
original root-star charges. This producer is shared by the six- and
seven-root branches; it assumes no numerical resource or new geometry. -/
namespace DiskCovering.N23.Lower.Residual.R1.TwoFanSelection
open Root (gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

abbrev StarCharge := Charge D D.chosenOriginStar
abbrev shell := single_deep_shell_neighbors D D.chosenOriginStar P.deep

def owner (c : StarCharge (D:=D)) : Fin D.B := chargeOwner D D.chosenOriginStar (shell P) c
def edge (c : StarCharge (D:=D)) : Fin D.centralBoundary.size := chargeEdge D D.chosenOriginStar (shell P) c

theorem all_owners : Finset.univ.image (owner P) = D.fullSupportOwners := by
  have hfull : Fintype.card (StarCharge (D:=D)) = D.centralBoundary.size :=
    P.full_charge.trans P.rim.symm
  have hb := Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.chargeEdge_bijective D D.chosenOriginStar (shell P) hfull
  ext o
  constructor
  · intro ho
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨edge P c,Finset.mem_univ _,hc⟩
  · intro ho
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ho
    obtain ⟨c,hc⟩ := hb.2 i
    refine Finset.mem_image.mpr ⟨c,Finset.mem_univ _,?_⟩
    change D.supportOwner (chargeEdge D D.chosenOriginStar (shell P) c)=o
    rw [hc]
    exact hi

def group (i : Fin D.centralBoundary.size) : Finset (StarCharge (D:=D)) :=
  shadowCapCharges D D.chosenOriginStar (shell P) (D.fanOwners P.outside i)

theorem mem_group (i : Fin D.centralBoundary.size) (c : StarCharge (D:=D)) :
    c ∈ group P i ↔ owner P c ∈ D.fanOwners P.outside i := by
  simp only [group,shadowCapCharges,Finset.mem_filter,Finset.mem_univ,true_and,owner]

theorem group_card (hpos : ∀ k,0 < D.fanLength k) (i : Fin D.centralBoundary.size) :
    (group P i).card = 2 := by
  have h := shadow_cap_card D D.chosenOriginStar (shell P)
    (D.support_injective_of_positive_fans P.outside P.caps hpos) (D.fanOwners P.outside i)
  change (group P i).card = (Finset.univ.image (owner P)∩D.fanOwners P.outside i).card at h
  rw [all_owners P,D.positive_fan_support_card P.outside P.caps hpos i] at h
  exact h

theorem group_edge (hpos : ∀ k,0 < D.fanLength k)
    (i : Fin D.centralBoundary.size) (c : StarCharge (D:=D)) (hc : c ∈ group P i) :
    edge P c=previous D.centralBoundary i ∨ edge P c=i := by
  have howner : owner P c ∈ D.fullSupportOwners∩D.fanOwners P.outside i :=
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨edge P c,Finset.mem_univ _,rfl⟩,
      (mem_group P i c).mp hc⟩
  rw [D.positive_fan_support_intersection P.outside P.caps hpos i] at howner
  have hinj := D.support_injective_of_positive_fans P.outside P.caps hpos
  rcases Finset.mem_insert.mp howner with h | h
  · exact Or.inl (hinj h)
  · exact Or.inr (hinj (Finset.mem_singleton.mp h))

theorem groups_disjoint (hpos : ∀ k,0 < D.fanLength k)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    Disjoint (group P i) (group P j) := by
  have hd := D.b14_positive_three_fans_disjoint P.boundary P.outside P.caps hpos i j hne hi hj
  apply Finset.disjoint_left.mpr
  intro c hci hcj
  exact Finset.disjoint_left.mp hd ((mem_group P i c).mp hci) ((mem_group P j c).mp hcj)

def inside (i j : Fin D.centralBoundary.size) : Finset (StarCharge (D:=D)) := group P i∪group P j
def outside (i j : Fin D.centralBoundary.size) : Finset (StarCharge (D:=D)) := Finset.univ\inside P i j

theorem inside_card (hpos : ∀ k,0 < D.fanLength k)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) : (inside P i j).card=4 := by
  rw [inside,Finset.card_union_of_disjoint (groups_disjoint P hpos i j hne hi hj),
    group_card P hpos i,group_card P hpos j]

theorem outside_card (hpos : ∀ k,0 < D.fanLength k)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) : (outside P i j).card=4 := by
  rw [outside,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    P.full_charge,inside_card P hpos i j hne hi hj]

theorem outside_cluster_disjoint (i j : Fin D.centralBoundary.size) :
    Disjoint ((outside P i j).image (owner P)) (D.threeFanPairOwners P.outside i j) := by
  apply Finset.disjoint_left.mpr
  intro o ho hk
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ho
  have hn := (Finset.mem_sdiff.mp hc).2
  apply hn
  rcases Finset.mem_union.mp hk with h | h
  · exact Finset.mem_union.mpr (Or.inl ((mem_group P i c).mpr h))
  · exact Finset.mem_union.mpr (Or.inr ((mem_group P j c).mpr h))

theorem all_arc_resource (hpos : ∀ k,0 < D.fanLength k) :
    1-6*(gapCap : ℝ) ≤ ∑ c : StarCharge (D:=D),(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner P c) := by
  have h := shadow_subset_arc_resource D D.chosenOriginStar (shell P)
    (D.support_injective_of_positive_fans P.outside P.caps hpos) Finset.univ ∅ (by simp)
  rw [Finset.card_univ,P.full_charge] at h
  simp only [P.boundary] at h
  norm_num only [Finset.card_empty,Finset.sum_empty,Nat.cast_ofNat,sub_zero,add_zero] at h
  exact h

theorem fan_arc_resource (hpos : ∀ k,0 < D.fanLength k)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    1-2*(gapCap : ℝ) ≤ DiskCovering.N23.Lower.Geometry.FanFootprint.turn (D.fanRadialAngle i)+
      DiskCovering.N23.Lower.Geometry.FanFootprint.turn (D.fanRadialAngle j)+
        ∑ c ∈ outside P i j,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner P c) := by
  have h := shadow_subset_arc_resource D D.chosenOriginStar (shell P)
    (D.support_injective_of_positive_fans P.outside P.caps hpos)
    (outside P i j) (D.threeFanPairOwners P.outside i j) (outside_cluster_disjoint P i j)
  rw [outside_card P hpos i j hne hi hj,
    D.threeFanPairOwners_card P.boundary P.outside P.caps hpos i j hne hi hj,
    D.threeFanPairOwners_arc P.boundary P.outside P.caps hpos i j hne hi hj] at h
  simp only [P.boundary] at h
  norm_num only [Nat.cast_ofNat] at h
  have h₀ := D.three_fan_arc_le_footprint P.boundary P.outside P.caps i hi
  have h₁ := D.three_fan_arc_le_footprint P.boundary P.outside P.caps j hj
  simp only [owner] at ⊢
  linarith only [h,h₀,h₁]

def selectedSite (i j : Fin D.centralBoundary.size) (c : StarCharge (D:=D)) :
    Fin D.centralBoundary.size := if c ∈ group P i then i else j

theorem selectedSite_group (i j : Fin D.centralBoundary.size)
    (c : StarCharge (D:=D)) (hc : c ∈ inside P i j) : c ∈ group P (selectedSite P i j c) := by
  dsimp only [selectedSite]
  split_ifs with h
  · exact h
  · exact (Finset.mem_union.mp hc).resolve_left h

theorem selected_sum (hpos : ∀ k,0 < D.fanLength k)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3)
    (f : Fin D.centralBoundary.size → ℝ) :
    (∑ c ∈ inside P i j,f (selectedSite P i j c))=2*f i+2*f j := by
  rw [inside,Finset.sum_union (groups_disjoint P hpos i j hne hi hj)]
  have h₀ : (∑ c ∈ group P i,f (selectedSite P i j c))=(group P i).card*f i := by
    calc
      _ = ∑ _c ∈ group P i,f i := Finset.sum_congr rfl (fun c hc => by simp only [selectedSite,ite_eq_left hc])
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have h₁ : (∑ c ∈ group P j,f (selectedSite P i j c))=(group P j).card*f j := by
    calc
      _ = ∑ _c ∈ group P j,f j := by
        apply Finset.sum_congr rfl
        intro c hc
        have hn : c ∉ group P i := fun h =>
          Finset.disjoint_left.mp (groups_disjoint P hpos i j hne hi hj) h hc
        simp only [selectedSite,ite_eq_right hn]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [h₀,h₁,group_card P hpos i,group_card P hpos j]
  norm_num only [Nat.cast_ofNat]

end
end DiskCovering.N23.Lower.Residual.R1.TwoFanSelection
