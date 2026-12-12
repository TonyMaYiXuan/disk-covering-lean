module

public import DiskCovering.N29.Lower.B16.K10.DiskRootFront
public import DiskCovering.N29.Lower.B16.K10.DiskPhysical
meta import DiskCovering.N29.Lower.B16.K10.DiskPacked
import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group00
import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group01
import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group02
import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group03
import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group04
import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group05
meta import DiskCovering.N29.Lower.B16.K10.DiskPhysical
meta import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group00
meta import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group01
meta import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group02
meta import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group03
meta import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group04
meta import DiskCovering.N29.Lower.B16.K10.DiskChecks.Group05

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
open DiskChecks.Classification.SixteenRingCore.TenDisk (firstChecked001 firstChecked002 firstChecked003 firstChecked004 firstChecked005 firstChecked006 firstChecked007 rootChecked001 rootChecked002 rootChecked003 rootChecked004 rootChecked005 rootChecked006 secondChecked001 secondChecked002 thirdChecked000 thirdChecked001 thirdChecked002 thirdChecked003 thirdChecked004)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped Classical
noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}

theorem whole : search ∅ 14 = true := by
  apply whole_of_rootCases
  intro i
  fin_cases i
  · apply firstRoot_from_front
    · apply firstGrandchild_search
      · apply secondFront_search
        intro third
        fin_cases third
        · exact thirdChecked000
        · exact thirdChecked001
        · exact thirdChecked002
        · exact thirdChecked003
        · exact thirdChecked004
      · intro second
        fin_cases second
        · exact secondChecked001
        · exact secondChecked002
    · intro child
      fin_cases child
      · exact firstChecked001
      · exact firstChecked002
      · exact firstChecked003
      · exact firstChecked004
      · exact firstChecked005
      · exact firstChecked006
      · exact firstChecked007
  · exact rootChecked001
  · exact rootChecked002
  · exact rootChecked003
  · exact rootChecked004
  · exact rootChecked005
  · exact rootChecked006

structure Placement (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10) where
  index : Id
  pose : Pose
  label : Site ↪ Fin n
  shell : ∀ j,label (shellSite j)=v (W.perm ((finCongr size).symm (shellMove pose j)))
  sites : Finset.univ.image label=Q
  faces : (source index).image (fun f=>f.map label)=onBlock D.labels.1 Q
  deep : ∀ j : Site,10≤j.val → label j ∈ B15.Classification.FifteenOuter.deep D Q

theorem classified (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10) (observed:Observed D Q W hk):
    Nonempty (Placement D Q W hk):=by
  obtain ⟨P,L,ten,order,good⟩:=observed
  obtain ⟨i,p,located⟩:=all_original good whole
  let lab:Site↪Fin n:=(embedding p).trans L.core
  refine ⟨⟨i,p,lab,?_,?_,?_,?_⟩⟩
  · intro j
    have same:embedding p (shellSite j)=shellSite (shellMove p j):=by
      change move p (shellSite j)=shellSite (shellMove p j)
      rw [move,dite_eq_left (show (shellSite j).val<10 from j.isLt)]
      exact congrArg (fun i : Fin 10 => shellSite (shellMove p i)) (Fin.ext rfl)
    exact (congrArg L.core same).trans (order _)
  · have span:Finset.univ.image (embedding p)=Finset.univ:=by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ (embedding p).injective]
    change Finset.univ.image (L.core ∘ embedding p)=Q
    rw [←Finset.image_image,span,L.core_set]
  · have actual:=L.real.1
    rw [←located] at actual
    simpa only [positioned,Finset.image_image,Function.comp_def,Finset.map_map,lab] using actual
  · intro j large
    have remains : ∀ q:Pose,∀ j:Site,10≤j.val→10≤(embedding q j).val:=by native_decide
    exact L.rest_at (embedding p j) (by have:=remains p j large;omega)
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
