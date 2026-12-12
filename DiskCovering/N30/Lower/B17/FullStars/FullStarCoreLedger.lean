module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarLookup

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarTriangle DiskCovering.N30.Lower.B17.FullStars.FullStarModel DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical

def lift (i:Fin 13):Site:=Fin.castAdd 11 i
private theorem labels : (∀i:Fin 13,innerIndex (Unmarked.ZeroTaxOriginal.decode i)=lift i) ∧
    (∀i:Site,∀j:Fin 13,deepOrShell i=some j↔i=lift j) ∧ Function.Injective lift:=by decide +kernel

def atInner (f:Fin 13→ℝ) (i:Site):ℝ:=((deepOrShell i).map f).getD 0

/-- Sum over the same thirteen inner names even when two boundary supports coincide. -/
theorem sum_named (t:Tile) (f:Fin 13→ℝ) (g:Site→ℝ):
    ∑i∈t,atInner f i*g i=∑j:Fin 13,if lift j∈t then f j*g (lift j) else 0:=by
  have expand (i:Site) : atInner f i*g i=∑j:Fin 13,if i=lift j then f j*g i else 0:=by
    cases e:deepOrShell i with
    | none=>
      have off (j:Fin 13):i≠lift j:=fun hit=>by have same:=(labels.2.1 i j).mpr hit;simp [e] at same
      simp only [atInner,e,Option.map_none,Option.getD_none,zero_mul,off,ite_false,Finset.sum_const_zero]
    | some j=>
      have eq: i=lift j:=(labels.2.1 i j).mp e
      have same (k:Fin 13):i=lift k↔j=k:=eq ▸ labels.2.2.eq_iff
      simp [atInner,e,same]
  simp_rw [expand]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _=>by simp)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
local notation "D" => M.diagram
local notation "v" => coord M P hk two p
local notation "face" => original M P hk two p

theorem name (i:Fin 13):v (lift i)=Whole.Eleven.ElevenCatalog.name M P hk two p (Unmarked.ZeroTaxOriginal.decode i):=by
  rw [←labels.1,inner_coord]

theorem occurs (T:Chart M P hk two p) (t:Tile) (member:t∈tiles p.model) (i:Fin 13):
    v (lift i)∈(face t).val↔lift i∈t:=by
  rw [T.face t member,Finset.mem_image]
  refine ⟨fun ⟨j,h,e⟩=>?_,fun h=>⟨_,h,rfl⟩⟩
  have uniq:=DeepGeometry.Flux.DeepFlux.inner_fiber M P hk two p (Unmarked.ZeroTaxOriginal.decode i) j
  rw [labels.1] at uniq
  exact uniq.mp e ▸ h

theorem turn (T:Chart M P hk two p) (t:Tile) (ht:t∈tiles p.model) (flux:ℝ):
    DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.turn M flux (face t)= -flux*ownerAt M P hk two p t:=by
  have rank {n:ℕ} (h:(face t)∈layer D (Q D) n) : ((face t).val∩Q D).card=n:=(Finset.mem_filter.mp h).2
  rcases Finset.mem_union.mp ht with hi|ho
  · have three:(face t)∈layer D (Q D) 3:=T.central ▸ Finset.mem_image_of_mem _ hi
    have n1:(face t)∉layer D (Q D) 1:=fun h=>by have:=rank h;have:=rank three;omega
    have n2:(face t)∉layer D (Q D) 2:=fun h=>by have:=rank h;have:=rank three;omega
    simp [DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.turn,n1,n2,core_no_owner M P hk two p hi]
  · have two':(face t)∈layer D (Q D) 2:=T.collar ▸ Finset.mem_image_of_mem _ ho
    have n1:(face t)∉layer D (Q D) 1:=fun h=>by have:=rank h;have:=rank two';omega
    rw [DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.turn,ite_eq_right n1,ite_eq_left two',owner_angles M P hk two p T ht];ring

def bill (r:Rate) (w:Code) (f:M.diagram.Face):ℝ:=
  let k:=key p.model w
  DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.faceCost M (fun j=>v (lift j)) (fun j=>Fee r (k j)/100000)
    (fun j=>U r (k j)/100000) (fun j=>B r (k j)/100000) (r.flux/100000) f

def base (r:Rate) (w:Code) (t:Tile):ℝ:=
  (weight r p.model w t/100000:ℝ)*areaAt M P hk two p t+
  ∑i∈t,((angle r p.model w i/100000:ℝ)*theta M P hk two p t i+
      (side r p.model w i/100000:ℝ)*square M P hk two p i t)

/-- For the 24 retained central and collar faces the owner term belongs to precisely the SSO
corner. The other three coefficients come from the same physical inner sites. -/
theorem base_bill (T:Chart M P hk two p) (r:Rate) (w:Code) (t:Tile) (ht:t∈tiles p.model):
    base M P hk two p r w t=bill M P hk two p r w (face t):=by
  let k:=key p.model w
  let a (i:Fin 13):ℝ:=(Fee r (k i))/100000
  let u (i:Fin 13):ℝ:=(U r (k i):ℝ)/100000
  let b (i:Fin 13):ℝ:=(B r (k i):ℝ)/100000
  let A:=areaAt M P hk two p t;let th:=theta M P hk two p t;let sq:=fun i=>square M P hk two p i t
  let l₀:ℝ:=r.flux/100000
  have eqs (i:Site):
      (angle r p.model w i/100000:ℝ)=atInner a i-(if tip i then l₀ else 0) ∧
      (polygon r p.model w i/100000:ℝ)=atInner u i ∧ (side r p.model w i/100000:ℝ)=atInner b i:=by
    by_cases h:i.val<13
    · simp [angle,polygon,side,atVertex,deepOrShell,atInner,tip,h,Nat.not_le.mpr h,a,u,b,k,l₀]
    · simp [angle,polygon,side,atVertex,deepOrShell,atInner,tip,h,Nat.le_of_not_lt h,a,u,b,k,l₀,neg_div]
  have L (i:Fin 13):
      DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line D (v (lift i)) (a i) (u i) (b i) (face t)=
      (if lift i∈t then a i*th (lift i) else 0)+(if lift i∈t then b i*sq (lift i) else 0)-
      (if lift i∈t then u i*A else 0):=by
    by_cases h:lift i∈t
    · have hit:=(occurs M P hk two p T t ht i).mpr h
      simp only [DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line,ite_eq_left hit,ite_eq_left h,th,theta,sq,square,DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.side,
        dite_eq_left hit,A,areaAt]
    · have off:=mt (occurs M P hk two p T t ht i).mp h
      simp [DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line,h,off]
  have E (i:Site):(angle r p.model w i/100000:ℝ)*th i=atInner a i*th i-l₀*(if tip i then th i else 0):=by
    rw [(eqs i).1]
    cases tip i
    · simp
    · simp; ring
  have W:(weight r p.model w t/100000:ℝ)*A=A-∑i∈t,atInner u i*A:=by
    simp only [weight,Int.cast_sub,Int.cast_ofNat,Int.cast_sum,sub_div,Finset.sum_div,sub_mul,Finset.sum_mul,
      fun i=>(eqs i).2.1];ring
  change (weight r p.model w t/100000:ℝ)*A+(∑i∈t,((angle r p.model w i/100000:ℝ)*th i+
    (side r p.model w i/100000:ℝ)*sq i))=A+DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.turn M l₀ (face t)+∑i,DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line D (v (lift i)) (a i) (u i) (b i) (face t)
  simp_rw [W,E,fun i=>(eqs i).2.2,L]
  rw [turn M P hk two p T t ht]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sum_named,ownerAt]
  ring

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger
