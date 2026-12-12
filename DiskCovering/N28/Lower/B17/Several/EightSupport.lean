module

public import DiskCovering.N28.Lower.B17.Several.Residual
public import DiskCovering.N28.Lower.B17.OneEar.Octagon.Support

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Eight
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Minimality.TwoSideCapacity Minimality.FiveStar
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)

open B16.LowDegree.DeepPayment (patch patch_sum outerArea)
open OneEar.Octagon (credit mu)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

theorem only_face (h17 : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)
    {j : I} (hm:j∈marks h17 a) (f : VoronoiFace d) (hit:site h17 a (j+1)∈f.val) : f=(pick h17 a hm).val :=by
  let b:=rotate h17 a (j+1)
  let P:=Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outer C hn (by norm_num [upperRadius,upperRadiusQ]) b
  let x:=site h17 a j
  let y:=site h17 a (j+1)
  let z:=site h17 a (j+2)
  let v:=pick h17 a hm
  have last:Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev C b=rotate h17 a j:=(Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.eq_prev_of_next C (rotate_next h17 a j)).symm
  have start : C.next b=rotate h17 a (j+2):=by dsimp [b];rw [rotate_next,show j+1+1=j+2 by rw [add_assoc]; rfl]
  have m:=P.length_ge_two
  let lo:Fin P.length:=⟨0,by omega⟩
  let hi:Fin P.length:=⟨P.length-1,by omega⟩
  have first : P.vertex lo=z:=P.first_eq.trans (congrArg C.owner start)
  have end' : P.vertex hi=x:=P.last_eq.trans (congrArg C.owner last)
  have graph : v.val.val={x,y,z}:=(corner h17 a hm).vertices
  obtain ⟨i,atEar⟩:=P.face_complete v.val trivial (by rw [graph];simp [y,site,b])
  let u:Fin P.length:=⟨i.val,by have:=i.isLt;omega⟩
  let t:Fin P.length:=⟨i.val+1,by have:=i.isLt;omega⟩
  have actual : v.val.val={y,P.vertex u,P.vertex t}:=by rw [←atEar];exact P.face_vertices i
  have outer (p:Fin P.length) (hp : P.vertex p∈v.val.val):p=lo ∨ p=hi:=by
    have h : P.vertex p=x ∨ P.vertex p=y ∨ P.vertex p=z:=by simpa [graph] using hp
    rcases h with h|h|h
    · exact Or.inr (P.vertex.injective (h.trans end'.symm))
    · exact False.elim (P.vertex_ne p h)
    · exact Or.inl (P.vertex.injective (h.trans first.symm))
  have uEnds:=outer u (by rw [actual];simp)
  have tEnds:=outer t (by rw [actual];simp)
  have sz : P.length=2:=by
    rcases uEnds with h|h <;> rcases tEnds with g|g <;>
      have hu:=congrArg Fin.val h <;> have ht:=congrArg Fin.val g <;>
      dsimp [u,t,lo,hi] at hu ht <;> omega
  obtain ⟨k,eq⟩:=P.face_complete f trivial hit
  have unique:k=i:=Fin.ext (by have:=k.isLt;have:=i.isLt;omega)
  exact eq.symm.trans (by rw [unique];exact atEar)

def id (h17 : C.count=17) (a : Fin C.count) (i : Fin A.rim.size):=(rotate h17 a).symm (A.supportOwner i)
theorem retained_supports (h17 : C.count=17) (a : Fin C.count) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) :
    Function.Injective (id (A:=A) h17 a) ∧ ∀ i,id (A:=A) h17 a i∉tips (marks h17 a) :=by
  refine ⟨(rotate h17 a).symm.injective.comp (K8.EightSaturation.injective A h17 h8 hu hn),?_⟩
  intro i member
  obtain ⟨j,marked,eq⟩:=Finset.mem_image.mp member
  have eq' : site h17 a (j+1)=A.rim.support i:=by
    rw [site,eq,id,Equiv.apply_symm_apply]
    exact A.supportOwner_eq _
  have same:=only_face h17 a hn marked (A.rim.outsideFace i) (by rw [eq',A.rim.outside_vertices];simp)
  have non : A.rim.vertex i∉unitBoundaryCells d:=mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  exact non ((pick h17 a marked).property (by rw [←same,A.rim.outside_vertices];simp))

def kept (h17 : C.count=17) (a : Fin C.count):=(tips (marks h17 a))ᶜ
theorem credits (h17 : C.count=17) (a : Fin C.count) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (v : I→B18.K8.EightShell.Price.Cell) :
    (∑j∈kept h17 a,(credit (v j):ℝ))+8*(mu:ℝ)≤∑ i,(K8.EightJoint.H (v (id (A:=A) h17 a i)):ℝ) :=by
  let f:=id (A:=A) h17 a
  let X:=Finset.univ.image f
  obtain ⟨inj,off⟩:=retained_supports h17 a h8 hu hn
  have sub:X⊆kept h17 a:=by rintro j hj;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj;exact Finset.mem_compl.mpr (off i)
  have loss:(∑j∈kept h17 a \ X,(credit (v j):ℝ))≤0:=
    Finset.sum_nonpos (fun j _=>by exact_mod_cast (min_le_left 0 (K8.EightJoint.H (v j)-mu)))
  have total:=Finset.sum_sdiff (f:=fun j=>(credit (v j):ℝ)) sub
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
    (show (credit (v (f i)):ℝ)≤(K8.EightJoint.H (v (f i)):ℝ)-(mu:ℝ) by exact_mod_cast (min_le_right 0 (K8.EightJoint.H (v (f i))-mu))))
  rw [show (∑j∈X,(credit (v j):ℝ))=∑i,(credit (v (f i)):ℝ) by unfold X;rw [Finset.sum_image (fun _ _ _ _ e=>inj e)]] at total
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,h8,nsmul_eq_mul,Nat.cast_ofNat] at paid
  dsimp only [f] at paid total
  linarith only [paid,total,loss]

theorem shell_paid (h17 : C.count=17) (a : Fin C.count) (Q : originalBlock A.root=interiorSites d) (h8 : A.rim.size=8) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (v : Fin 17→B18.K8.EightShell.Price.Cell)
    (low : ∀ j,(B18.K8.EightShell.Price.r (v j):ℝ)*upperRadius≤length (d (site h17 a j))) :
    2*(∑ j∈kept h17 a,(credit (v j):ℝ))+16*(mu:ℝ)+(231/10)*(2*Real.pi)≤(66/5)*Minimality.OwnerEdgeTax.A :=by
  have allH:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => K8.EightJoint.actual_tax A h8 hu hn i (v (id (A:=A) h17 a i))
    (by simpa only [site,id,Equiv.apply_symm_apply] using low (id (A:=A) h17 a i)))
  have sumθ : (∑ i,B18.EightShell.angle A i)=2*Real.pi :=by
    have hw:=A.shell_turn_one hu
    change (∑ i,B18.EightShell.angle A i/(2*Real.pi))=1 at hw
    rw [←Finset.sum_div] at hw
    simpa only [one_mul] using (div_eq_iff (ne_of_gt (by positivity : 0<2*Real.pi))).mp hw
  have realH : (∑ i,(K8.EightJoint.H (v (id (A:=A) h17 a i)):ℝ))≤
      (11/20)*(B16.LowDegree.DeepPayment.outerArea A/upperRadius^2-21*(2*Real.pi)):=by
    simp only [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,sumθ] at allH
    simpa only [B16.LowDegree.DeepPayment.outerArea,B18.EightShell.shellPoint,div_div] using allH
  have patchCap:=Finset.sum_le_sum (s:=patch A) (fun f _=>face_max hn f)
  have shoelace : (∑ f∈patch A,value f)=outerArea A/upperRadius^2:=by
    change (∑ f∈patch A,upperRadius⁻¹^2*Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)=_
    rw [←Finset.mul_sum,patch_sum,div_eq_mul_inv,inv_pow,mul_comm]
  simp only [shoelace,Finset.sum_const,(K8.EightDeficit.sizes A h17 h8 Q).2,nsmul_eq_mul,Nat.cast_ofNat] at patchCap
  linarith only [patchCap,realH,credits h17 a h8 hu hn v]
end
end DiskCovering.N28.Lower.B17.Several.Eight
