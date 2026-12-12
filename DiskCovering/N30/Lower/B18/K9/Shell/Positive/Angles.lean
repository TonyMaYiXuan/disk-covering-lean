module

public import DiskCovering.N30.Lower.B18.K9.Shell.Positive.Faces
public import DiskCovering.N30.Lower.B18.Fans.Three.Raised

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveAngles
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open Classification.EighteenFan.OuterPairs B16.StarFaceGeometry B15.PositiveCells.ShellFan Ears.NinePath.Ring
open Equal.B18Actual.NineEqualChart Equal.B18Actual.NineEqualOriginal Zero.B18Actual.NineDual Dual.B18Actual.NineDual DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual Fans.Four.B18Actual.FourFanWalk DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (T : Marking M P hk 3 3) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram
def receiver (i : Fin 9) :=totalAngle M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val))

theorem shell_angle (s : Fin P.size) :
    totalAngle M P whole s (width M P whole s) = ∑j,angleAt (P.vertex s) (atom M P whole s j):=by
  unfold totalAngle
  rw [←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _=>dite_eq_left j.isLt)

theorem outer_all (v : Fin 12) :
    (∑ k : Port M P whole,angleAt (siteAt T v) (atom M P whole k.1 k.2))=
      if h:v.val<9 then receiver T whole ⟨v.val,h⟩ else 0:=by
  rw [Fintype.sum_sigma]
  have owner (i : Fin M.diagram.B) : siteAt T v≠O D i:=fun eq=>
    (mem_interiorSites.mp (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_interior T v)) (eq.symm ▸ M.diagram.boundary.owner_boundary i)
  have off (s : Fin P.size) (diff : siteAt T v≠P.vertex s) (j : Fin (width M P whole s)) :
      angleAt (siteAt T v) (atom M P whole s j)=0:=by
    have absent : siteAt T v∉(atom M P whole s j).val:=by rw [(atom_incidence M P whole s j).1];simp [diff,owner]
    simp [angleAt,absent]
  by_cases h:v.val<9
  · let i : Fin 9:=⟨v.val,h⟩
    let s:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
    have same : siteAt T v=P.vertex s:=by
      simp only [siteAt,dite_eq_left h,Classification.TwoFanTours.vertex,s,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell,i]
      congr 2
      exact (Fin.cast_val_eq_self ⟨v.val, h⟩).symm
    rw [dite_eq_left h,Finset.sum_eq_single s]
    · rw [same];exact (shell_angle (M:=M) (P:=P) whole s).symm
    · intro z _ diff
      exact Finset.sum_eq_zero (fun j _=>off z (fun eq=>diff (P.vertex.injective (eq.symm.trans same))) j)
    · simp
  · rw [dite_eq_right h]
    let d : Fin 3:=⟨v.val-9,by omega⟩
    have deep : siteAt T v=T.site d:=dite_eq_right h
    exact Finset.sum_eq_zero (fun s _=>Finset.sum_eq_zero (fun j _=>off s (fun eq=>
      (Finset.mem_sdiff.mp (T.site_deep d)).2 ((deep.symm.trans eq).symm ▸ (Finset.mem_inter.mp (P.vertex_mem s)).2)) j))

theorem inner_angle (hm : M.diagram.m=30) (hb : M.diagram.B=18) (v : Fin 12) :
    (∑r : Fin 22,angleAt (siteAt T v) (actual T whole r))=
      2*Real.pi-(if h:v.val<9 then receiver T whole ⟨v.val,h⟩ else 0):=by
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have all:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.complete_angle T whole hm hb (by decide) few v
  have ear0 (k : ↥(Planar.B18Actual.RunGeometry.marked M P whole)) :
      angleAt (siteAt T v) (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inr (.inr k))))=0:=by
    let f:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inr (.inr k)))
    have rank:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank_eq T whole (by decide) few (.inr (.inr (.inr k)))
    change (f.val∩interiorSites M.diagram.center).card=0 at rank
    have absent : siteAt T v∉f.val:=fun mem=>by
      have x:=Finset.mem_inter.mpr ⟨mem,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_interior T v⟩
      rw [Finset.card_eq_zero.mp rank] at x;exact Finset.notMem_empty _ x
    change angleAt (siteAt T v) f=_;simp [angleAt,absent]
  simp only [Fintype.sum_sum_type,ear0,Finset.sum_const_zero,add_zero] at all
  rw [←outer_all T whole v,Fin.sum_univ_add (a:=13) (b:=9)]
  simp only [actual,Fin.addCases_left,Fin.addCases_right,outside]
  change (∑ x, angleAt (siteAt T v) (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl x))) +
      ((∑ x, angleAt (siteAt T v) (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inl x)))) +
        ∑ k : Port M P whole, angleAt (siteAt T v) (atom M P whole k.1 k.2)) = 2 * Real.pi at all
  linarith only [all]

theorem total_angles : (∑i,receiver T whole i) = ∑f∈layer D (Q D) 1,sector D (Q D) f:=by
  let E : Fin 9≃Fin P.size:=(Equiv.addLeft (T.base.cast hk)).trans (finCongr hk.symm)
  have hsh (i : Fin 9) : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = E i := by simp [E, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell, Classification.TwoFanTours.index]
  simp_rw [receiver, hsh]
  rw [E.sum_comp (fun s => totalAngle M P whole s (width M P whole s))]
  simp_rw [shell_angle (M:=M) (P:=P) whole]
  have hsig : (∑ x, ∑ j : Fin (width M P whole x), angleAt (P.vertex x) (atom M P whole x j)) =
      ∑ k : Port M P whole, angleAt (P.vertex k.1) (atom M P whole k.1 k.2) :=
    (Fintype.sum_sigma (fun k : Port M P whole => angleAt (P.vertex k.1) (atom M P whole k.1 k.2))).symm
  rw [hsig]
  let g:=fun f : ↥(layer D (Q D) 1)=>sector D (Q D) f.val
  have each (k : Port M P whole) : angleAt (P.vertex k.1) (atom M P whole k.1 k.2)=g (entries M P whole k):=by
    let f:=atom M P whole k.1 k.2
    have inc:=atom_incidence M P whole k.1 k.2
    have sf : P.vertex k.1∈f.val:=by rw [show f.val=_ from inc.1];simp
    have inner : P.vertex k.1∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem k.1)).1
    have inter : f.val∩Q D={P.vertex k.1}:=by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨sf,inner⟩))
      rw [show (f.val∩Q D).card=1 from (Finset.mem_filter.mp inc.2.1).2,Finset.card_singleton]
    change angleAt (P.vertex k.1) f=sector D (Q D) f
    rw [sector_on,inter,Finset.sum_singleton]
  simp_rw [each]
  exact ((entries M P whole).sum_comp g).trans
    (Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (fun f=>sector D (Q D) f)).symm

end
end DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveAngles
