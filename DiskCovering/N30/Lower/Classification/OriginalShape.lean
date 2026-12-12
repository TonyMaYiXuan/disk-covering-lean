module

public import DiskCovering.N30.Lower.Classification.SixteenShellFloor
public import DiskCovering.N30.Lower.Classification.B17Profile.Angles
public import DiskCovering.N30.Lower.Classification.ShortCapsDegree

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OriginalShape
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

/-- Exact labels of a root block and its exterior components, read on the original triangulation. -/
structure Shape (P : Data M.diagram.center (originalBlock M.root)) : Prop where
  lower : 9≤P.size
  small_owners : M.diagram.B≤16 → 10≤P.size
  deep_pos : 0<(deepSites M.diagram.center).card
  partition : P.size+(deepSites M.diagram.center).card=(originalBlock M.root).card
  total : M.diagram.B+P.size+(deepSites M.diagram.center).card+(DiskCovering.N30.Lower.Classification.ShortCaps.annex M).card=M.diagram.m
  faces : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card+P.size+2=2*(originalBlock M.root).card
  edges : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center (originalBlock M.root)).card+P.size+3=3*(originalBlock M.root).card
  turn : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1

theorem exists_shape (hm : M.diagram.m≤30) (bl : 15≤M.diagram.B) (bu : M.diagram.B≤18) :
    ∃ P,Shape M P := by
  let D:=M.diagram
  have hDm : D.m≤30 := hm
  have hDbl : 15≤D.B := bl
  have hDbu : D.B≤18 := bu
  have big:=twelve_le_original_block M hm bl (by omega)
  have thin : D.m<D.B+(originalBlock M.root).card+4 := by omega
  have allDeep:=deep_in_block D M.root thin
  let P:=of_normalizedCover D.normalizedCover M.root M.deep allDeep (by omega)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have hw:=signed_carrier_winding D M.root hU allDeep P
  have hc:=original_counts D M.root M.deep allDeep (by omega) P
  have hd:=DiskCovering.N30.Lower.Classification.TwoFanAttachments.internal_deep_count D M.root allDeep P
  let C:=cutData M.root M.at_origin (deep_bypass D.normalizedCover)
  have : NeZero D.m:=⟨D.positive.ne'⟩
  have h8 : 8≤P.size := by rw [P.size_eq_shell_card]; exact DiskCovering.N30.Lower.Classification.ShellSamples.eight_le C D.covering hU
  have n8 : P.size≠8 := fun e => DiskCovering.N30.Lower.Classification.EightRim.impossible D hU (by omega) P e hw
  have hpos:=Finset.card_pos.mpr (show ∃ z,z∈deepSites D.center from
    ⟨M.root.val,Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩⟩)
  have ha : (interiorSites D.center \ originalBlock M.root).card + (originalBlock M.root).card =
      (interiorSites D.center).card := Finset.card_sdiff_add_card_eq_card (originalBlock_subset M.root)
  have ht:=owner_partition D
  refine ⟨P,⟨by omega,?_,hpos,hd,?_,hc.1,hc.2,hw⟩⟩
  · intro hb
    have n9 : P.size≠9 := fun e => DiskCovering.N30.Lower.Classification.SixteenShellFloor.nine_impossible P e hU hb hw
    omega
  · change D.B+P.size+(deepSites D.center).card+(interiorSites D.center \ originalBlock M.root).card=D.m
    omega

theorem sixteen_29 (hm : M.diagram.m=29) (hb : M.diagram.B=16) :
    ∃ P, Shape M P ∧ originalBlock M.root=interiorSites M.diagram.center ∧
      ((P.size=10 ∧ (deepSites M.diagram.center).card=3) ∨
       (P.size=11 ∧ (deepSites M.diagram.center).card=2)) := by
  obtain ⟨P,S⟩:=exists_shape M (by omega) (by omega) (by omega)
  have he:=DiskCovering.N30.Lower.Classification.ShortCaps.sixteen_twenty_nine_no_annex M hb (by omega)
  change originalBlock M.root=interiorSites M.diagram.center at he
  have ht:=owner_partition M.diagram
  rw [←he] at ht
  have h1 : (deepSites M.diagram.center).card≠1 := by
    intro hh
    obtain ⟨z,hz⟩:=Finset.card_eq_one.mp hh
    exact TwoFanAttached.Closed.singleton M hm (Or.inl hb) he hz
  refine ⟨P,S,he,?_⟩
  have low:=S.small_owners hb.le
  have size:=S.partition
  have pos:=S.deep_pos
  omega

theorem eighteen_30 (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    ∃ P, Shape M P ∧ originalBlock M.root=interiorSites M.diagram.center ∧
      ((P.size=9 ∧ (deepSites M.diagram.center).card=3) ∨
       (P.size=10 ∧ (deepSites M.diagram.center).card=2) ∨
       (P.size=11 ∧ (deepSites M.diagram.center).card=1)) := by
  obtain ⟨P,S⟩:=exists_shape M (by omega) (by omega) (by omega)
  have big:=twelve_le_original_block M (by omega) (by omega) (by omega)
  have ht:=owner_partition M.diagram
  have sub:=originalBlock_subset M.root
  have he:=Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨P,S,he,?_⟩
  rw [←he] at ht
  have low:=S.lower
  have size:=S.partition
  have pos:=S.deep_pos
  omega

end
end DiskCovering.N30.Lower.Classification.OriginalShape
