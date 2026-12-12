module

public import DiskCovering.N28.Lower.B17.OneEar.Octagon.Grid
public import DiskCovering.N28.Lower.B17.OneEar.Positions
public import DiskCovering.N28.Lower.B17.K8.SupportInjection
public import DiskCovering.N28.Lower.B17.K8.JointLedger

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Octagon
open Root (upperRadius)
open Geometry.Basic (length)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.B17.FanSpan (rotate)
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open B16.LowDegree.DeepPayment (patch patch_sum outerArea)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)
def supportSite (h17 : C.count=17) (i : Fin A.rim.size) :=DiskCovering.N28.Lower.B17.OneEar.Positions.coord T h17 (A.supportOwner i)

theorem retained_supports (h17 : C.count=17) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) :
    Function.Injective (supportSite T h17) ∧ ∀ i,supportSite T h17 i≠1 :=by
  have inject:=K8.EightSaturation.injective A h17 h8 hu hn
  refine ⟨(rotate h17 T.start).symm.injective.comp inject,?_⟩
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
  have tip:=(DiskCovering.N28.Lower.B17.OneEar.Positions.retained T h17 hn ⟨i,t⟩).2
  change DiskCovering.N28.Lower.B17.OneEar.Positions.coord T h17 (A.ownerAt Q i t.succ)≠1 at tip
  rwa [endEq,A.ownerAt_last Q] at tip

def kept : Finset (Fin 17):=Finset.univ.erase 1

theorem credits (h17 : C.count=17) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (v : Fin 17→B18.K8.EightShell.Price.Cell) :
    (∑ j∈kept,(credit (v j):ℝ))+8*(mu:ℝ)≤∑ i,(K8.EightJoint.H (v (supportSite T h17 i)):ℝ) :=by
  let f:=supportSite T h17
  let a:=Finset.univ.image f
  obtain ⟨inj,off⟩:=retained_supports T h17 h8 hu hn
  have sub:a⊆kept:=by
    rintro j hj
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨off i,Finset.mem_univ _⟩
  have loss:(∑ j∈kept \ a,(credit (v j):ℝ))≤0:=
    Finset.sum_nonpos (fun j _=>by exact_mod_cast (min_le_left 0 (K8.EightJoint.H (v j)-mu)))
  have total:=Finset.sum_sdiff (f:=fun j=>(credit (v j):ℝ)) sub
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
    (show (credit (v (f i)):ℝ)≤(K8.EightJoint.H (v (f i)):ℝ)-(mu:ℝ) by
      exact_mod_cast (min_le_right 0 (K8.EightJoint.H (v (f i))-mu))))
  rw [show (∑ j∈a,(credit (v j):ℝ))=∑ i,(credit (v (f i)):ℝ) by
    unfold a; rw [Finset.sum_image (fun _ _ _ _ e=>inj e)]] at total
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,h8,nsmul_eq_mul,Nat.cast_ofNat] at paid
  dsimp only [f] at paid total
  linarith only [paid,total,loss]

theorem shell_paid (h17 : C.count=17) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (v : Fin 17→B18.K8.EightShell.Price.Cell)
    (low : ∀ j,(B18.K8.EightShell.Price.r (v j):ℝ)*upperRadius≤length (d (DiskCovering.N28.Lower.B17.OneEar.site T h17 j))) :
    2*(∑ j∈kept,(credit (v j):ℝ))+16*(mu:ℝ)+(231/10)*(2*Real.pi)≤(66/5)*Minimality.OwnerEdgeTax.A :=by
  have allH:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => K8.EightJoint.actual_tax A h8 hu hn i (v (supportSite T h17 i))
    (by simpa only [DiskCovering.N28.Lower.B17.OneEar.site,supportSite,DiskCovering.N28.Lower.B17.OneEar.Positions.coord,Equiv.apply_symm_apply] using low (supportSite T h17 i)))
  have sumθ : (∑ i,B18.EightShell.angle A i)=2*Real.pi :=by
    have hw:=A.shell_turn_one hu
    change (∑ i,B18.EightShell.angle A i/(2*Real.pi))=1 at hw
    rw [←Finset.sum_div] at hw
    simpa only [one_mul] using (div_eq_iff (ne_of_gt (by positivity : 0<2*Real.pi))).mp hw
  have realH : (∑ i,(K8.EightJoint.H (v (supportSite T h17 i)):ℝ))≤
      (11/20)*(B16.LowDegree.DeepPayment.outerArea A/upperRadius^2-21*(2*Real.pi)):=by
    simp only [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,sumθ] at allH
    simpa only [B16.LowDegree.DeepPayment.outerArea,B18.EightShell.shellPoint,div_div] using allH
  have patchCap:=Finset.sum_le_sum (s:=patch A) (fun f _=>face_max hn f)
  have shoelace : (∑ f∈patch A,value f)=outerArea A/upperRadius^2:=by
    change (∑ f∈patch A,upperRadius⁻¹^2*Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)=_
    rw [←Finset.mul_sum,patch_sum,div_eq_mul_inv,inv_pow,mul_comm]
  simp only [shoelace,Finset.sum_const,(K8.EightDeficit.sizes A h17 h8 Q).2,nsmul_eq_mul,Nat.cast_ofNat] at patchCap
  linarith only [patchCap,realH,credits T h17 h8 hu hn v]
end
end DiskCovering.N28.Lower.B17.OneEar.Octagon
