module

public import DiskCovering.N28.Lower.B18.OneEar.AllFans
public import DiskCovering.N28.Lower.B18.OneEar.EightGrid
public import DiskCovering.N28.Lower.B18.K8.Reduction

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Eight
open Root (upperRadius)
open Geometry.Basic (length)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount B16.OwnerCaps.RadialChain Classification.EarFanLedger
open DiskCovering.N28.Lower.B18.FourFan (rotate)
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

private theorem support_inj (h18 : C.count=18) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) : Function.Injective A.supportOwner :=by
  obtain ⟨_,none⟩:=K8.EightShell.support_rows _ (Classification.SupportPrice.survivors A (by decide) (by omega) hu hn) h18 h8
  change Classification.SupportPrice.multiple A = 0 at none
  intro i j same
  let a:=A.supportOwner i
  have low : (A.fiber a).card≤1 :=by
    by_contra! big
    have h : a∈Finset.univ.filter (fun k=>2≤A.multiplicity k):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩
    have small:=Finset.card_pos.mpr ⟨_,h⟩
    change Classification.SupportPrice.multiple A>0 at small
    omega
  exact Finset.card_le_one_iff.mp low (by simp [Classification.ActualCentral.Frame.fiber,a]) (by simp [Classification.ActualCentral.Frame.fiber,a,same])

def supportSite (h18 : C.count=18) (i : Fin A.rim.size) :=DiskCovering.N28.Lower.B18.OneEar.Subfan.coord T h18 (A.supportOwner i)

theorem retained_supports (h18 : C.count=18) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) :
    Function.Injective (supportSite T h18) ∧ ∀ i,supportSite T h18 i≠1 :=by
  have inject:=support_inj (A:=A) h18 h8 hu hn
  refine ⟨(rotate h18 T.start).symm.injective.comp inject,?_⟩
  intro i
  have pos : 0<A.advance i:=by
    by_contra! zero
    have eq:Fin.last (A.advance i)=(0:Fin (A.advance i+1)):=Fin.ext (by simpa using zero)
    have supp:=A.ownerAt_last Q i
    rw [eq,A.ownerAt_first Q i] at supp
    have bad:=inject supp
    have last:=Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous A.rim i
    rw [bad] at last
    exact A.rim.consecutive_ne A.diagram.normalized i (congrArg A.rim.vertex last.symm)
  let t : Fin (A.advance i):=⟨A.advance i-1,by omega⟩
  have endEq : t.succ=Fin.last (A.advance i):=Fin.ext (by change A.advance i-1+1=A.advance i; omega)
  have tip:=(DiskCovering.N28.Lower.B18.OneEar.Subfan.retained T h18 hn ⟨i,t⟩).2
  change DiskCovering.N28.Lower.B18.OneEar.Subfan.coord T h18 (A.ownerAt Q i t.succ)≠1 at tip
  rwa [endEq,A.ownerAt_last Q] at tip

def kept : Finset (Fin 18):=Finset.univ.erase 1

theorem credits (h18 : C.count=18) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (v : Fin 18→K8.EightShell.Price.Cell) :
    (∑ j∈kept,(credit (v j):ℝ))+8*(mu:ℝ)≤∑ i,(K8.EightShell.Price.H (v (supportSite T h18 i)):ℝ) :=by
  let f:=supportSite T h18
  let a:=Finset.univ.image f
  obtain ⟨inj,off⟩:=retained_supports T h18 h8 hu hn
  have sub:a⊆kept:=by
    rintro j hj
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨off i,Finset.mem_univ _⟩
  have loss:(∑ j∈kept \ a,(credit (v j):ℝ))≤0:=
    Finset.sum_nonpos (fun j _=>by exact_mod_cast (min_le_left 0 (K8.EightShell.Price.H (v j)-mu)))
  have total:=Finset.sum_sdiff (f:=fun j=>(credit (v j):ℝ)) sub
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
    (show (credit (v (f i)):ℝ)≤(K8.EightShell.Price.H (v (f i)):ℝ)-(mu:ℝ) by
      exact_mod_cast (min_le_right 0 (K8.EightShell.Price.H (v (f i))-mu))))
  rw [show (∑ j∈a,(credit (v j):ℝ))=∑ i,(credit (v (f i)):ℝ) by
    unfold a; rw [Finset.sum_image (fun _ _ _ _ e=>inj e)]] at total
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,h8,nsmul_eq_mul,Nat.cast_ofNat] at paid
  dsimp only [f] at paid total
  linarith only [paid,total,loss]

theorem shell_paid (h18 : C.count=18) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (v : Fin 18→K8.EightShell.Price.Cell)
    (low : ∀ j,(K8.EightShell.Price.r (v j):ℝ)*upperRadius≤length (d (DiskCovering.N28.Lower.B18.OneEar.Budget.site T h18 j))) :
    2*(∑ j∈kept,(credit (v j):ℝ))+16*(mu:ℝ)+(45/4)*(2*Real.pi)≤(25/2)*Minimality.OwnerEdgeTax.A :=by
  have allH:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => K8.EightShell.Price.actual_tax A h8 hu hn i (v (supportSite T h18 i))
    (by simpa only [DiskCovering.N28.Lower.B18.OneEar.Budget.site,supportSite,DiskCovering.N28.Lower.B18.OneEar.Subfan.coord,Equiv.apply_symm_apply] using low (supportSite T h18 i)))
  have sumθ : (∑ i,DiskCovering.N28.Lower.B18.EightShell.angle A i)=2*Real.pi :=by
    have hw:=A.shell_turn_one hu
    change (∑ i,DiskCovering.N28.Lower.B18.EightShell.angle A i/(2*Real.pi))=1 at hw
    rw [←Finset.sum_div] at hw
    simpa only [one_mul] using (div_eq_iff (ne_of_gt (by positivity : 0<2*Real.pi))).mp hw
  have realH : (∑ i,(K8.EightShell.Price.H (v (supportSite T h18 i)):ℝ))≤
      (5/8)*(B16.LowDegree.DeepPayment.outerArea A/upperRadius^2-9*(2*Real.pi)):=by
    simp only [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,sumθ] at allH
    simpa only [B16.LowDegree.DeepPayment.outerArea,DiskCovering.N28.Lower.B18.EightShell.shellPoint,div_div] using allH
  have deep:A.root.val∈deepSites d:=Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  have pos:=DiskCovering.N28.Lower.B18.PortArea.lower_area
  have cap:=K8.EightShell.Price.normalized_inner A h18 h8 hu A.root.val deep 0
    (by simpa only [zero_mul] using (show 0≤B16.LowDegree.DeepPayment.deficit d σ A.root.val from Finset.sum_nonneg (fun f _ => by
      have H:=Classification.FaceBudget.face_bound A.diagram.normalized f.val
      dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area]
      linarith only [H])))
    (by
      norm_num [DiskCovering.N28.Lower.B18.PortArea.lowerA] at pos
      change 129903810567 / 100000000000 ≤ Minimality.OwnerEdgeTax.A at pos
      linarith only [pos])
  linarith only [cap,realH,credits T h18 h8 hu hn v]
end
end DiskCovering.N28.Lower.B18.OneEar.Eight
