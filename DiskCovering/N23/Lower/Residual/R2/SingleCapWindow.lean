module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapCharges
public import DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel
public import DiskCovering.N23.Lower.Classification.B15TwoUnitCapSeparation

@[expose] public section

/-! Original owner windows for a four-step fan or two adjacent
three-step fans. The seven named supports are the same seven charges;
the cap tip is retained in the original three-owner cap. -/
namespace DiskCovering.N23.Lower.Residual.R2
open Root (U gapCap)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

structure SingleCapWindow {D : StrictVoronoiCover} {P : D.B15Ear}
    (F : SingleCapFrame P) (adjacent : Bool) where
  rev : Bool
  focus_length : F.fan (focus rev)=if adjacent then 3 else 4
  other_length : adjacent=true → F.fan (other rev)=3
  deriving DecidableEq

namespace SingleCapWindow
variable {D : StrictVoronoiCover} {P : D.B15Ear} {F : SingleCapFrame P}
  {adjacent : Bool} (W : SingleCapWindow F adjacent)

def index (i : Fin 7) : Fin 7 := role adjacent W.rev i
def owner (i : Fin 7) : Fin D.B := F.ownerAt (W.index i)
def arc (i : Fin 7) : ℝ := F.arcAt (W.index i)
def cluster : Finset (Fin D.B) :=
  if adjacent then D.adjacentFanOwners F.outside (F.rimIndex (start W.rev))
  else D.fanOwners F.outside (F.rimIndex (focus W.rev))
def mass : ℝ := ∑ o∈W.cluster,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o
def outsideOwners : Finset (Fin D.B) := (outside adjacent).image W.owner
def outsideMass : ℝ := ∑ i∈outside adjacent,W.arc i

theorem index_bijective : Function.Bijective W.index := role_bijective _ _
theorem owner_injective : Function.Injective W.owner :=
  F.ownerAt_injective.comp W.index_bijective.1
theorem arc_physical (i : Fin 7) : W.arc i∈physicalDomain U := F.arcAt_physical _
theorem arc_nonneg (i : Fin 7) : 0≤W.arc i := (W.arc_physical i).1

theorem endpoint_owner_pair : ({W.owner 0,W.owner 1} : Finset (Fin D.B))={P.index 0,P.index 2} := by
  have h:=congrArg (Finset.image F.ownerAt) (role_endpoints adjacent W.rev)
  simpa only [Finset.image_insert,Finset.image_singleton,F.ownerAt_six,F.ownerAt_zero,
    owner,index] using h

theorem owner_mem_cap (i : Fin 7) : W.owner i∈P.capOwners ↔ i∈endpoints := by
  rw [owner,F.ownerAt_mem_cap]
  have h : ∀ a r : Bool,∀ j : Fin 7,
      (role a r j=6 ∨ role a r j=0) ↔ j∈DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel.endpoints := by decide +kernel
  exact h adjacent W.rev i

theorem arc_of_outside (i : Fin 7) (hi : i∉endpoints) : W.arc i=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (W.owner i) := by
  unfold arc
  apply F.arcAt_of_outside
  intro h
  exact hi ((W.owner_mem_cap i).mp ((F.ownerAt_mem_cap _).mpr h))

theorem arc_of_endpoint (i : Fin 7) (hi : i∈endpoints) :
    W.arc i=D.ownerFootprint (W.owner i) := by
  unfold arc
  exact F.arcAt_of_cap _ ((F.ownerAt_mem_cap _).mp ((W.owner_mem_cap i).mpr hi))

theorem owner_mem_fan (i j : Fin 7) :
    W.owner i∈D.fanOwners F.outside (F.rimIndex j) ↔
      j=W.index i ∨ j=finRotate 7 (W.index i) := by
  constructor
  · intro h
    rcases D.positive_support_mem_fan_indices F.outside
      (D.b15_fanPosition_injective P.boundary F.outside)
      (fun k=>D.b15_all_fans_positive P.boundary k)
      (F.rimIndex (W.index i)) (F.rimIndex j) h with h | h
    · exact Or.inl (F.rimEquiv.injective h)
    · exact Or.inr (F.rimEquiv.injective (h.trans (F.rimIndex_next _)))
  · rintro (rfl | rfl)
    · exact D.support_mem_left_fan F.outside _
    · rw [←F.rimIndex_next]
      exact D.support_mem_right_fan F.outside (F.rimIndex (W.index i))

theorem cluster_eq : W.cluster=D.fanOwners F.outside (F.rimIndex (focus W.rev))∪
    (if adjacent then D.fanOwners F.outside (F.rimIndex (other W.rev)) else ∅) := by
  cases adjacent
  · simp only [cluster,Bool.false_eq_true,ite_false,Finset.union_empty]
  · cases hr : W.rev
    · simp only [cluster,ite_true,hr,start,focus,other,Bool.false_eq_true,ite_false,
        adjacentFanOwners,F.rimIndex_next]
      rfl
    · simp only [cluster,ite_true,hr,start,focus,other,adjacentFanOwners,F.rimIndex_next]
      exact Finset.union_comm _ _

theorem owner_mem_cluster (i : Fin 7) : W.owner i∈W.cluster ↔ i∈windowSupports adjacent := by
  rw [W.cluster_eq,Finset.mem_union,W.owner_mem_fan]
  have hother : W.owner i∈(if adjacent then
      D.fanOwners F.outside (F.rimIndex (other W.rev)) else ∅) ↔
      adjacent=true ∧ (other W.rev=W.index i ∨ other W.rev=finRotate 7 (W.index i)) := by
    cases adjacent
    · simp only [Bool.false_eq_true,ite_false,Finset.notMem_empty,false_and]
    · simp only [ite_true,true_and,W.owner_mem_fan]
  rw [hother]
  exact role_supports adjacent W.rev i

theorem cluster_card : W.cluster.card=if adjacent then 7 else 5 := by
  cases adjacent
  · have hl:=W.focus_length
    simp only [Bool.false_eq_true,ite_false] at hl
    simp only [cluster,Bool.false_eq_true,ite_false,D.fanOwners_card]
    change F.fan (focus W.rev)+1=5
    omega
  · have hl:=W.focus_length
    have hr:=W.other_length rfl
    simp only [ite_true] at hl
    simp only [cluster,ite_true,D.adjacentFanOwners_card,F.rimIndex_next]
    cases hrev : W.rev
    · change F.fan 1+F.fan 2+1=7
      have hf : F.fan 1=3 := by simpa only [hrev,focus,Bool.false_eq_true,ite_false] using hl
      have ho : F.fan 2=3 := by simpa only [hrev,other,Bool.false_eq_true,ite_false] using hr
      omega
    · change F.fan 5+F.fan 6+1=7
      have hf : F.fan 6=3 := by simpa only [hrev,focus,ite_true] using hl
      have ho : F.fan 5=3 := by simpa only [hrev,other,ite_true] using hr
      omega

theorem tip_not_cluster : P.index 1∉W.cluster := by
  have ht (i : Fin D.centralBoundary.size) : P.index 1∉D.fanOwners F.outside i := by
    have h:=D.short_ear_tip_not_in_fan F.outside i F.cap_start
    have he : Classification.B15ShortEars.advance (P.index 0) 1=P.index 1 := by
      exact (P.index_next 0).symm
    change Classification.B15ShortEars.advance (P.index 0) 1 ∉ D.fanOwners F.outside i at h
    rwa [he] at h
  rw [W.cluster_eq]
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact ht _ h
  · cases adjacent
    · simp only [Bool.false_eq_true,ite_false,Finset.notMem_empty] at h
    · exact ht _ h

theorem cluster_inter_cap : W.cluster∩P.capOwners={W.owner 1} := by
  ext o
  constructor
  · intro ho
    have hcap : o=P.index 0 ∨ o=P.index 1 ∨ o=P.index 2 := by
      simpa only [Classification.StrictVoronoiCover.B15Ear.capOwners,Finset.mem_insert,Finset.mem_singleton] using (Finset.mem_inter.mp ho).2
    have hend : o∈({W.owner 0,W.owner 1} : Finset (Fin D.B)) := by
      rw [W.endpoint_owner_pair]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases hcap with h | h | h
      · exact Or.inl h
      · exact (W.tip_not_cluster (h ▸ (Finset.mem_inter.mp ho).1)).elim
      · exact Or.inr h
    rcases Finset.mem_insert.mp hend with h | h
    · have hs:=(W.owner_mem_cluster 0).mp (h ▸ (Finset.mem_inter.mp ho).1)
      cases adjacent <;> norm_num [windowSupports,lastRole] at hs
    · exact h
  · intro ho
    have he:=Finset.mem_singleton.mp ho
    subst o
    refine Finset.mem_inter.mpr ⟨(W.owner_mem_cluster 1).mpr ?_,(W.owner_mem_cap 1).mpr ?_⟩
    · cases adjacent <;> decide +kernel
    · decide +kernel

theorem outsideOwners_card : W.outsideOwners.card=if adjacent then 3 else 4 := by
  rw [outsideOwners,Finset.card_image_of_injective _ W.owner_injective,outside_card]

theorem outsideOwners_disjoint_cluster : Disjoint W.outsideOwners W.cluster := by
  apply Finset.disjoint_left.mpr
  intro o ho hk
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ho
  exact Finset.disjoint_left.mp (outside_disjoint_supports adjacent) hi ((W.owner_mem_cluster i).mp hk)

theorem outsideOwners_disjoint_cap : Disjoint W.outsideOwners P.capOwners := by
  apply Finset.disjoint_left.mpr
  intro o ho hk
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ho
  exact Finset.disjoint_left.mp (outside_disjoint_endpoints adjacent) hi ((W.owner_mem_cap i).mp hk)

theorem outsideOwners_mass : (∑ o∈W.outsideOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=W.outsideMass := by
  rw [outsideOwners,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i hi
    exact (W.arc_of_outside i (fun h=>Finset.disjoint_left.mp
      (outside_disjoint_endpoints adjacent) hi h)).symm
  · exact fun _ _ _ _ h=>W.owner_injective h

theorem cap_mass : (∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤
    DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (W.arc 0)+DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (W.arc 1) := by
  have h:=D.b15_owner_block_endpoint_allowance P.boundary (P.index 0) 3 (Or.inl rfl)
    (D.short_ear_base_adjacent P.boundary F.cap_start)
  norm_num only [show 3-1=(2 : ℕ) by decide] at h
  rw [Classification.B15Caps.short_window_eq,←P.capOwners_window] at h
  have hnext : Classification.B15ShortEars.advance (P.index 0) 2=P.index 2 := by
    have h₁:=P.index_next 0
    have h₂:=P.index_next 1
    change P.index 1=finRotate D.B (P.index 0) at h₁
    change P.index 2=finRotate D.B (P.index 1) at h₂
    rw [h₂,h₁]
    rfl
  have hc : (∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤
      DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (D.ownerFootprint (P.index 0))+
      DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (D.ownerFootprint (P.index 2)) := by
    simpa only [DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap_eq,ownerEndpointAllowance,
      ownerFootprint,DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance,hnext] using h
  have hne : W.owner 0≠W.owner 1 := W.owner_injective.ne (by decide)
  have hsum:=congrArg (fun T : Finset (Fin D.B)=>
    ∑ o∈T,DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (D.ownerFootprint o)) W.endpoint_owner_pair
  rw [Finset.sum_pair hne,Finset.sum_pair (P.index_injective.ne (by decide))] at hsum
  rw [W.arc_of_endpoint 0 (by decide),W.arc_of_endpoint 1 (by decide)]
  linarith only [hc,hsum]

theorem subset_resource (_W : SingleCapWindow F adjacent) (K : Finset (Fin D.B)) :
    1≤(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+(15-(K.card : ℝ))*(gapCap : ℝ) := by
  have h:=(Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) K (fun o _=>(D.arc_lt_gapCap o).le)
  change 1-((D.B : ℝ)-(K.card : ℝ))*(gapCap : ℝ)≤∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o at h
  simp only [P.boundary, Nat.cast_ofNat] at h
  linarith only [h]

theorem second_resource :
    1≤DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (W.arc 0)+
      DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (W.arc 1)+
      W.arc 2+W.arc 3+W.arc 4+W.arc 5+W.arc 6+7*gapCap := by
  let I : Finset (Fin 7):={2,3,4,5,6}
  have hI : I.card=5 := by decide +kernel
  have hIout : ∀ i∈I,i∉endpoints := by decide +kernel
  have hdis : Disjoint P.capOwners (I.image W.owner) := by
    apply Finset.disjoint_left.mpr
    intro o ho hk
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
    exact hIout i hi ((W.owner_mem_cap i).mp ho)
  have hcap : P.capOwners.card=3 := by
    rw [P.capOwners_indices]
    exact D.outerIndices_card P.cap P.cap_outer
  have h:=W.subset_resource (P.capOwners∪I.image W.owner)
  rw [Finset.sum_union hdis,Finset.card_union_of_disjoint hdis,
    hcap,Finset.card_image_of_injective _ W.owner_injective,hI] at h
  have hs : (∑ o∈I.image W.owner,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=W.arc 2+W.arc 3+W.arc 4+W.arc 5+W.arc 6 := by
    rw [Finset.sum_image]
    · have he : (∑ i∈I,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (W.owner i))=∑ i∈I,W.arc i :=
        Finset.sum_congr rfl (fun i hi=>(W.arc_of_outside i (hIout i hi)).symm)
      rw [he]
      norm_num [I,Finset.sum_insert,Finset.sum_singleton]
      ring
    · exact fun _ _ _ _ he=>W.owner_injective he
  rw [hs] at h
  norm_num only [Nat.cast_add,Nat.cast_ofNat] at h
  linarith only [h,W.cap_mass]

theorem root_cases : ∃ e : Fin 4,F.rootMask=rootMask W.rev e := by
  obtain ⟨e,he⟩:=F.central_cases
  obtain ⟨f,hf⟩:=root_relabel W.rev e
  exact ⟨f,he.trans hf⟩

theorem isPort_role {e : Fin 4} (he : F.rootMask=rootMask W.rev e) (i : Fin 7) :
    F.IsPort (W.index i) ↔ i∈ports adjacent e := by
  rw [F.isPort_iff,he]
  exact port_roles adjacent W.rev e i

def value (i : Fin 7) : ℝ := F.valueAt (W.index i)
def phase (i : Fin 7) : ℝ := F.phaseAt (W.index i)

theorem value_demand : 1≤∑ i,W.value i := by
  have he:=Equiv.sum_comp (Equiv.ofBijective W.index W.index_bijective) F.valueAt
  exact he.symm ▸ F.value_demand

theorem phase_budget : (∑ i,W.phase i)≤2 := by
  have he:=Equiv.sum_comp (Equiv.ofBijective W.index W.index_bijective) F.phaseAt
  exact he.symm ▸ F.phase_budget

theorem net_demand {η : ℝ} (hη : 0≤η) (capacity : Fin 7→ℝ)
    (hb : ∀ i,W.value i-η*W.phase i≤capacity i) :
    1≤(∑ i : Fin 7,capacity i)+2*η := by
  have hs:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 7)))=>hb i)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hs
  have hp:=mul_le_mul_of_nonneg_left W.phase_budget hη
  linarith only [W.value_demand,hs,hp]

theorem basic_demand {e : Fin 4} (he : F.rootMask=rootMask W.rev e)
    {η : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (hprice : η≤Real.pi*(8/125)/2) :
    1≤(∑ i : Fin 7,if i∈ports adjacent e then
      DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (W.arc i)-η/4+5*η^2/(192*(8/125 : ℝ))
      else pricedEnvelope .E U η (W.arc i))+2*η := by
  apply W.net_demand hη.1
  intro i
  by_cases hi : i∈ports adjacent e
  · rw [ite_eq_left hi]
    exact F.port_net hprice _ ((W.isPort_role he i).mpr hi)
  · rw [ite_eq_right hi]
    exact F.normal_net hη _ (fun hp=>hi ((W.isPort_role he i).mp hp))

theorem first_resource :
    1≤W.arc 0+W.mass+W.outsideMass+(if adjacent then (4 : ℝ) else 5)*gapCap := by
  have hnot : W.owner 0∉W.cluster∪W.outsideOwners := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have hi:=(W.owner_mem_cluster 0).mp h
      cases adjacent <;> norm_num [windowSupports,lastRole] at hi
    · obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
      have he':=W.owner_injective he
      subst i
      cases adjacent <;> norm_num [outside,lastRole] at hi
  have h:=W.subset_resource (insert (W.owner 0) (W.cluster∪W.outsideOwners))
  rw [Finset.sum_insert hnot,Finset.sum_union W.outsideOwners_disjoint_cluster.symm,
    Finset.card_insert_of_notMem hnot,
    Finset.card_union_of_disjoint W.outsideOwners_disjoint_cluster.symm,
    W.cluster_card,W.outsideOwners_card,W.outsideOwners_mass] at h
  have ha:=F.arc_le_arcAt (W.index 0)
  change (Energy.Analytic.RadialStrictVoronoiCover.arc D) (W.owner 0)≤W.arc 0 at ha
  cases adjacent <;> norm_num only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] at h ⊢ <;> dsimp only [mass] at * <;> linarith only [h,ha]

theorem third_resource :
    1≤DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (W.arc 0)+
      DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (W.arc 1)+W.mass+W.outsideMass+
        (if adjacent then (3 : ℝ) else 4)*gapCap := by
  have hdis : Disjoint (W.cluster∪P.capOwners) W.outsideOwners :=
    Finset.disjoint_union_left.mpr
      ⟨W.outsideOwners_disjoint_cluster.symm,W.outsideOwners_disjoint_cap.symm⟩
  have hcard : (W.cluster∪P.capOwners).card=(if adjacent then 9 else 7) := by
    have h:=Finset.card_union_add_card_inter W.cluster P.capOwners
    rw [W.cluster_inter_cap,Finset.card_singleton,W.cluster_card] at h
    have hc : P.capOwners.card=3 := by rw [P.capOwners_indices];exact D.outerIndices_card P.cap P.cap_outer
    rw [hc] at h
    cases adjacent <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> omega
  have h:=W.subset_resource ((W.cluster∪P.capOwners)∪W.outsideOwners)
  rw [Finset.sum_union hdis,Finset.card_union_of_disjoint hdis,hcard,
    W.outsideOwners_card,W.outsideOwners_mass] at h
  have hs:=Finset.sum_union_inter (s₁:=W.cluster) (s₂:=P.capOwners) (f:=fun o => (Energy.Analytic.RadialStrictVoronoiCover.arc D) o)
  have hn : 0≤∑ o∈W.cluster∩P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o :=
    Finset.sum_nonneg (fun o _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le)
  have hc:=W.cap_mass
  cases adjacent <;> norm_num only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,
    Nat.cast_ofNat] at h ⊢ <;> dsimp only [mass] at * <;> linarith only [h,hs,hn,hc]

end SingleCapWindow
end
end DiskCovering.N23.Lower.Residual.R2
