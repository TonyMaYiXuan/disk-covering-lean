module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapOriginalFan
public import DiskCovering.N23.Lower.Residual.R2.SingleCapWindowAngles
public import DiskCovering.N23.Lower.Geometry.SingleCapInternalDeficit

@[expose] public section

/-! The two strictly internal owners of the actual three-step fan
are distinct from all seven rim supports and from the cap. Their exact
original deficit is retained in the global resource. The same original
OOI face supplies the witness used by the tall-tip lens comparison. -/
namespace DiskCovering.N23.Lower.Residual.R2
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

namespace SingleCapFrame
variable {D : StrictVoronoiCover} {P : D.B15Ear} (F : SingleCapFrame P)

theorem internal_not_support (i : Fin 7) (k : Fin (D.fanLength (F.rimIndex i)+1))
    (hk0 : 0<k.val) (hkl : k.val<D.fanLength (F.rimIndex i)) (e : Fin 7) :
    D.fanOwner F.outside (F.rimIndex i) k≠F.ownerAt e := by
  intro he
  have hm : F.ownerAt e∈D.fanOwners F.outside (F.rimIndex i) :=
    Finset.mem_image.mpr ⟨k,Finset.mem_univ _,he⟩
  rcases (F.ownerAt_mem_fan e i).mp hm with hi | hi
  · have hs : D.fanOwner F.outside (F.rimIndex i) (Fin.last (D.fanLength (F.rimIndex i)))=F.ownerAt e := by
      rw [D.fanOwner_last,hi]
      rfl
    have h:=congrArg Fin.val (D.fanOwner_injective F.outside (F.rimIndex i) (he.trans hs.symm))
    simp only [Fin.val_last] at h
    omega
  · have hs : D.fanOwner F.outside (F.rimIndex i) 0=F.ownerAt e := by
      rw [D.fanOwner_first,hi,←F.rimIndex_next,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]
      rfl
    have h:=congrArg Fin.val (D.fanOwner_injective F.outside (F.rimIndex i) (he.trans hs.symm))
    simp only [Fin.val_zero] at h
    omega

end SingleCapFrame

namespace SingleCapWindow
variable {D : StrictVoronoiCover} {P : D.B15Ear} {F : SingleCapFrame P}
  (W : SingleCapWindow F true)

def internalStart : ℕ := if W.rev then 4 else 1
def internalIndex (j : Fin 2) : Fin 7 :=
  ⟨W.internalStart+j.val,by
    cases hr : W.rev <;>
      simp only [internalStart,hr,Bool.false_eq_true,ite_false,ite_true] <;> omega⟩
def internalOwner (j : Fin 2) : Fin D.B := W.originalOwner (W.internalIndex j)
def internalArc (j : Fin 2) : ℝ := (Energy.Analytic.RadialStrictVoronoiCover.arc D) (W.internalOwner j)
def deficit : ℝ := 2*(gapCap : ℝ)-W.internalArc 0-W.internalArc 1
def internalOwners : Finset (Fin D.B) := {W.internalOwner 0,W.internalOwner 1}
def internalFace : D.Face := D.fanFace (F.rimIndex (focus W.rev))
  ⟨1,by have h:=W.focus_length;change D.fanLength (F.rimIndex (focus W.rev))=3 at h;omega⟩

theorem internal_owner_as_fan (j : Fin 2) : W.internalOwner j=
    D.fanOwner F.outside (F.rimIndex (focus W.rev))
      ⟨j.val+1,by have h:=W.focus_length;change D.fanLength (F.rimIndex (focus W.rev))=3 at h;have hj:=j.isLt;omega⟩ := by
  cases W with
  | mk rev hfocus hother =>
    cases rev
    · let V : SingleCapWindow F true := ⟨false,hfocus,hother⟩
      fin_cases j
      · exact V.originalOwner_left (1 : Fin 4)
      · exact V.originalOwner_left (2 : Fin 4)
    · let V : SingleCapWindow F true := ⟨true,hfocus,hother⟩
      fin_cases j
      · exact V.originalOwner_right (1 : Fin 4)
      · exact V.originalOwner_right (2 : Fin 4)

theorem internalOwner_ne (j k : Fin 2) (hjk : j≠k) : W.internalOwner j≠W.internalOwner k := by
  intro he
  have h:=congrArg Fin.val (W.originalOwner_injective he)
  change W.internalStart+j.val=W.internalStart+k.val at h
  exact hjk (Fin.ext (by omega))

theorem internal_not_support (j : Fin 2) (i : Fin 7) : W.internalOwner j≠F.ownerAt i := by
  rw [W.internal_owner_as_fan]
  apply F.internal_not_support
  · change 0<j.val+1
    omega
  · change j.val+1<D.fanLength (F.rimIndex (focus W.rev))
    have h:=W.focus_length
    change D.fanLength (F.rimIndex (focus W.rev))=3 at h
    have hj:=j.isLt
    omega

theorem internal_not_cap (j : Fin 2) : W.internalOwner j∉P.capOwners := by
  intro ho
  change W.internalOwner j∈({P.index 0,P.index 1,P.index 2} : Finset (Fin D.B)) at ho
  simp only [Finset.mem_insert,Finset.mem_singleton] at ho
  rcases ho with h | h | h
  · exact W.internal_not_support j 6 (h.trans F.ownerAt_six.symm)
  · apply F.cap_tip_not_fan (focus W.rev)
    rw [←h,W.internal_owner_as_fan]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  · exact W.internal_not_support j 0 (h.trans F.ownerAt_zero.symm)

theorem internalOwners_card : W.internalOwners.card=2 :=
  Finset.card_pair (W.internalOwner_ne 0 1 (by decide))

theorem internal_arc_span :
    W.internalArc 0+W.internalArc 1=
      W.originalTurn (W.internalStart+2)-W.originalTurn W.internalStart := by
  have h₀:=W.original_gap W.internalStart
  have h₁:=W.original_gap (W.internalStart+1)
  change W.originalTurn (W.internalStart+1)-W.originalTurn W.internalStart=W.internalArc 0 at h₀
  change W.originalTurn (W.internalStart+1+1)-W.originalTurn (W.internalStart+1)=W.internalArc 1 at h₁
  rw [show W.internalStart+1+1=W.internalStart+2 by omega] at h₁
  linarith only [h₀,h₁]

theorem deficit_nonneg : 0≤W.deficit := by
  have h₀ : W.internalArc 0≤gapCap := (D.arc_lt_gapCap (W.internalOwner 0)).le
  have h₁ : W.internalArc 1≤gapCap := (D.arc_lt_gapCap (W.internalOwner 1)).le
  exact sub_nonneg.mpr (by change W.internalArc 1≤2*(gapCap : ℝ)-W.internalArc 0;linarith only [h₀,h₁])

theorem internalFace_vertices : W.internalFace.val=
    {D.centralBoundary.vertex (F.rimIndex (focus W.rev)),
      D.boundary.owner (W.internalOwner 0),D.boundary.owner (W.internalOwner 1)} := by
  rw [internalFace,D.fanFace_vertices F.outside,W.internal_owner_as_fan,W.internal_owner_as_fan]
  rfl

theorem internal_deficit_height (hΔ : W.deficit≤(3/1250 : ℝ)) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U≤length (D.center (D.centralBoundary.vertex (F.rimIndex (focus W.rev)))) := by
  let A:=D.ownerArcPoint (D.center (D.boundary.owner (W.internalOwner 0)))
  let B:=D.ownerArcPoint (D.center (D.boundary.owner (W.internalOwner 1)))
  let V:=D.ownerArcPoint (D.witness W.internalFace)
  let S:=D.ownerArcPoint (D.center (D.centralBoundary.vertex (F.rimIndex (focus W.rev))))
  have hspan : W.originalTurn (W.internalStart+2)-W.originalTurn W.internalStart∈
      Set.Icc (2*(gapCap : ℝ)-3/1250) (2*(gapCap : ℝ)) := by
    rw [←W.internal_arc_span]
    have h₀ : W.internalArc 0≤gapCap := (D.arc_lt_gapCap (W.internalOwner 0)).le
    have h₁ : W.internalArc 1≤gapCap := (D.arc_lt_gapCap (W.internalOwner 1)).le
    change 2*(gapCap : ℝ)-W.internalArc 0-W.internalArc 1≤3/1250 at hΔ
    constructor <;> linarith only [hΔ,h₀,h₁]
  have hL : sqDist (boundaryPoint (W.originalTurn W.internalStart)) A≤U^2 := by
    simpa only [internalOwner,internalIndex,Fin.val_zero,Nat.add_zero,A] using W.original_left_rod (W.internalIndex 0)
  have hMA : sqDist (boundaryPoint (W.originalTurn (W.internalStart+1))) A≤U^2 := by
    simpa only [internalOwner,internalIndex,Fin.val_zero,Nat.add_zero,A] using W.original_right_rod (W.internalIndex 0)
  have hMB : sqDist (boundaryPoint (W.originalTurn (W.internalStart+1))) B≤U^2 := by
    exact W.original_left_rod (W.internalIndex 1)
  have hR : sqDist (boundaryPoint (W.originalTurn (W.internalStart+2))) B≤U^2 := by
    have h:=W.original_right_rod (W.internalIndex 1)
    change sqDist (boundaryPoint (W.originalTurn (W.internalStart+1+1))) B≤U^2 at h
    simpa only [Nat.add_assoc] using h
  have hrod (v : Fin D.m) (hv : v∈W.internalFace.val) :
      sqDist V (D.ownerArcPoint (D.center v))≤U^2 := by
    dsimp only [V]
    rw [show sqDist (D.ownerArcPoint _) (D.ownerArcPoint _)=sqDist _ _ from
      DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _]
    exact D.witness_rod_upper _ hv
  have h:=DiskCovering.N23.Lower.Geometry.SingleCapInternalDeficit.tall (A:=A) (B:=B) (W:=V) (S:=S) hspan hL hMA hMB hR
    (hrod _ (by rw [W.internalFace_vertices];simp))
    (hrod _ (by rw [W.internalFace_vertices];simp))
    (hrod _ (by rw [W.internalFace_vertices];simp))
  have he : length S=length (D.center (D.centralBoundary.vertex (F.rimIndex (focus W.rev)))) :=
    arc_point_length _
  rw [he] at h
  exact h.le

theorem second_resource_deficit :
    1≤DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (W.arc 0)+
      DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap (W.arc 1)+
      W.arc 2+W.arc 3+W.arc 4+W.arc 5+W.arc 6+7*gapCap-W.deficit := by
  let I : Finset (Fin 7):={2,3,4,5,6}
  let K:=P.capOwners∪I.image W.owner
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
  have hK : K.card=8 := by
    dsimp only [K]
    rw [Finset.card_union_of_disjoint hdis,hcap,
      Finset.card_image_of_injective _ W.owner_injective,hI]
  have hJdis : Disjoint K W.internalOwners := by
    apply Finset.disjoint_left.mpr
    intro o ho hj
    have hi : o=W.internalOwner 0 ∨ o=W.internalOwner 1 := by
      simpa only [internalOwners,Finset.mem_insert,Finset.mem_singleton] using hj
    rcases hi with rfl | rfl
    all_goals
      rcases Finset.mem_union.mp ho with h | h
      · exact W.internal_not_cap _ h
      · obtain ⟨i,_,he⟩:=Finset.mem_image.mp h
        exact W.internal_not_support _ (W.index i) he.symm
  have h:=W.subset_resource (K∪W.internalOwners)
  rw [Finset.sum_union hJdis,Finset.card_union_of_disjoint hJdis,hK,W.internalOwners_card] at h
  have hs : (∑ o∈I.image W.owner,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=W.arc 2+W.arc 3+W.arc 4+W.arc 5+W.arc 6 := by
    rw [Finset.sum_image]
    · have he : (∑ i∈I,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (W.owner i))=∑ i∈I,W.arc i :=
        Finset.sum_congr rfl (fun i hi=>(W.arc_of_outside i (hIout i hi)).symm)
      rw [he]
      norm_num [I,Finset.sum_insert,Finset.sum_singleton]
      ring
    · exact fun _ _ _ _ he=>W.owner_injective he
  dsimp only [K] at h
  rw [Finset.sum_union hdis,hs,internalOwners,
    Finset.sum_pair (W.internalOwner_ne 0 1 (by decide))] at h
  norm_num only [Nat.cast_add,Nat.cast_ofNat] at h
  dsimp only [deficit,internalArc]
  linarith only [h,W.cap_mass]

end SingleCapWindow
end
end DiskCovering.N23.Lower.Residual.R2
