module

public import DiskCovering.N28.Lower.B17.Several.EightGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Eight
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral
open B16.OwnerCaps.Radial (rad)
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open OneEar.Octagon (OctCell V step credit mu)
open DiskCovering.N28.Lower.B17.Several.Double (forward backward)
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open Fin.NatCast
open scoped Classical BigOperators

open B18.K8.EightShell.Price in
private theorem flip (i j : OctCell) : step i j=step j i:=by
  have ea : s i j=s j i:=add_comm _ _
  have eb : dist i j=dist j i:=max_comm _ _
  have ec : g i j=g j i:=by unfold g;rw [ea,eb];ring
  have ed : tag i j = tag j i := by
    apply Fin.ext
    change min 149 ((50 * g i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * g j i + 1/2).floor.toNat - 1)
    rw [ec]
  have eq:edgeAt 24 i j=edgeAt 24 j i:=by unfold edgeAt;rw [ea,eb,ec,ed,mul_comm (r i) (r j)]
  unfold step;rw [eq];ring

private theorem walk (v : I→OctCell) (g : I→ℝ)
    (paid : ∀ i,(step (v i) (v (i+1)):ℝ)≤g i) (k : Nat) (cap : k≤8) (x : I) :
    (OneEar.Octagon.V k (v x):ℝ)≤((forward k x).map g).sum ∧ (OneEar.Octagon.V k (v x):ℝ)≤((backward k x).map g).sum :=by
  induction k generalizing x with
  | zero=>simp [forward,backward,(OneEar.Octagon.bounds _).1]
  | succ k ih=>
    have f:=OneEar.Octagon.trans ⟨k,by omega⟩ (v x) (v (x+1))
    have b:=OneEar.Octagon.trans ⟨k,by omega⟩ (v x) (v (x-1))
    rw [flip (v x) (v (x-1))] at b
    have f' : (OneEar.Octagon.V (k+1) (v x):ℝ)≤(step (v x) (v (x+1)):ℝ)+OneEar.Octagon.V k (v (x+1)):=by exact_mod_cast f
    have b' : (OneEar.Octagon.V (k+1) (v x):ℝ)≤(step (v (x-1)) (v x):ℝ)+OneEar.Octagon.V k (v (x-1)):=by exact_mod_cast b
    have u:=paid x
    have t:=paid (x-1)
    rw [sub_add_cancel] at t
    have u':=(ih (by omega) (x+1)).1
    have t':=(ih (by omega) (x-1)).2
    simp only [forward,backward,List.map_cons,List.sum_cons]
    constructor <;> linarith only [f',b',u,t,u',t']

def chain (x : I):=forward 6 (x+4)++backward 7 x
private def leftEnd (x : I):=[x,x+2]++chain x
private def rightEnd (x : I):=[x+2,x+4]++(chain x).map (·+1)
private theorem endpoints : ∀ x : I,(leftEnd x).Nodup ∧ (rightEnd x).Nodup ∧
    (leftEnd x).toFinset=(tips {x,x+2})ᶜ ∧ (rightEnd x).toFinset=(tips {x,x+2})ᶜ :=by decide +kernel
private theorem weights (x : I) (w : I→ℝ) :
    ((chain x).map (fun i=>w i+w (i+1))).sum+w x+2*w (x+2)+w (x+4)
      =2*∑j∈(tips {x,x+2})ᶜ,w j:=by
  obtain ⟨ln,rn,lc,rc⟩:=endpoints x
  have le:=List.sum_toFinset w ln
  have re:=List.sum_toFinset w rn
  rw [lc] at le
  rw [rc] at re
  simp only [leftEnd,rightEnd,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,add_zero,List.map_map,Function.comp_def] at le re
  rw [List.sum_map_add]
  linarith only [le,re]

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

theorem no_eight (h : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (many : 2≤Fintype.card (OwnerFace d)) : False :=by
  let a : Fin C.count:=⟨0,by omega⟩
  obtain ⟨x,shape,_⟩:=DiskCovering.N28.Lower.B17.Several.Double.any_two h a hn many
  let e:=rotate h a
  let ρ:=fun j=>rad C (e j)
  let b:=fun i=>cost h a hn i-24*angle h a i
  let jump:=fun i=>cutCost h a hn i-24*double h a i
  choose v lo hi foot using fun j:I=>B18.K8.EightShell.Price.cells (C:=C) hn (e j)
  let w (j : I):ℝ:=credit (v j)
  let g:=fun i=>b i+(w i+w (i+1))
  have U:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have radial (i:I) : (B18.K8.EightShell.Price.r (v i):ℝ)≤ρ i ∧ ρ i≤(B18.K8.EightShell.Price.R (v i):ℝ) :=
    ⟨(le_div_iff₀ U).mpr (lo i),(div_le_iff₀ U).mpr (hi i)⟩
  have pos (i:I) : 0≤(B18.K8.EightShell.Price.r (v i):ℝ):=by
    have q:(3:ℝ)<B18.K8.EightShell.Price.r (v i):=by exact_mod_cast (B18.K8.EightShell.Price.radial _).2.2.1
    linarith only [q]
  have paid (i:I) : (step (v i) (v (i+1)):ℝ)≤g i:=by
    have span:=B16.OwnerCaps.Radial.footprint_edge hn (e i)
    rw [rotate_next h a i] at span
    have width:angle h a i≤(B18.K8.EightShell.Price.s (v i) (v (i+1)):ℝ):=by
      change delta C (e i) ≤ _
      unfold B18.K8.EightShell.Price.s
      push_cast
      exact span.trans (add_le_add (foot i) (foot (i+1)))
    have r:=B18.K8.EightShell.Price.regular_at 24 hn (e i) _ (DiskCovering.N28.Lower.B17.FourCut.row_edge hn (e i)) (v i) (v (i+1))
      (radial i) (by rw [rotate_next];exact radial _) width
    simp only [g,b,w,step,cost,angle,Rat.cast_add];dsimp only [e] at r;push_cast at r;linarith only [r]
  have fx: x∈marks h a:=by simp [shape]
  have fy: x+2∈marks h a:=by simp [shape]
  have slide : x+2+2=x+4:=by rw [add_assoc]; rfl
  obtain ⟨l,l0,l1,_,ll,la⟩:=cut_geometry h a hn x fx
  have mass: (B18.K8.EightShell.Price.r (v x):ℝ)*B18.K8.EightShell.Price.r (v (x+2))≤ρ x*ρ (x+2):=
    mul_le_mul (radial x).1 (radial _).1 (pos _) ((pos _).trans (radial _).1)
  have ql:=scalar 1 (v (x+2)) (v x) l l0 l1 (by simpa only [mul_comm (B18.K8.EightShell.Price.r (v (x+2)):ℝ)] using mass)
    (by rw [ll];nlinarith only [sq_nonneg (ρ x-ρ (x+2))])
  change (jumpBnd 1 (group (v (x+2))):ℝ)≤(OneEar.Octagon.V 7 (v x):ℝ)+w x+
    ρ x*ρ (x+2)*Real.sin (double h a x)/2+(_-l.area)-24*double h a x at ql
  obtain ⟨r,r0,r1,_,rr,ra⟩:=cut_geometry h a hn (x+2) fy
  rw [slide] at rr ra
  have qr:=scalar 0 (v (x+2)) (v (x+4)) r r0 r1
    (mul_le_mul (radial _).1 (radial _).1 (pos _) ((pos _).trans (radial _).1))
    (by rw [rr];nlinarith only [sq_nonneg (ρ (x+2)-ρ (x+4))])
  change (jumpBnd 0 (group (v (x+2))):ℝ)≤(OneEar.Octagon.V 6 (v (x+4)):ℝ)+w (x+4)+
    ρ (x+2)*ρ (x+4)*Real.sin (double h a (x+2))/2+(_-r.area)-24*double h a (x+2) at qr
  have bound : (241/5)*(B16.OwnerCaps.Radial.Grid.upperA:ℝ)<(jumpBnd 0 (group (v (x+2))):ℝ)+jumpBnd 1 (group (v (x+2)))+
      2*w (x+2)+16*(mu:ℝ)+(471/10)*(2*(3141592/10^6)):=by
    have converted := (Rat.cast_lt (K := ℝ)).2 (total (v (x+2)))
    push_cast at converted
    norm_num at converted ⊢
    exact converted
  have F:=(walk v g paid 6 (by decide) (x+4)).1
  have B:=(walk v g paid 7 (by decide) x).2
  have add:((chain x).map g).sum=((chain x).map b).sum+((chain x).map (fun i=>w i+w (i+1))).sum:=by
    exact List.sum_map_add
  have all:((chain x).map g).sum=((forward 6 (x+4)).map g).sum+((backward 7 x).map g).sum:=by
    simp [chain]
  have Cw:=weights x w
  have shell:=shell_paid h a Q h8 hu hn v lo
  change 2*(∑j∈kept h a,w j)+16*(mu:ℝ)+(231/10)*(2*Real.pi)≤(66/5)*Minimality.OwnerEdgeTax.A at shell
  unfold kept at shell
  rw [shape] at shell
  have index : DiskCovering.N28.Lower.B17.Several.Double.ordinaryList x 0=chain x:=by
    change forward 6 (DiskCovering.N28.Lower.B17.Several.Double.second x 0+2)++backward 7 x=forward 6 (x+4)++backward 7 x
    simp only [DiskCovering.N28.Lower.B17.Several.Double.second,Fin.val_zero,Nat.cast_zero,add_zero,slide]
  have tf:=DiskCovering.N28.Lower.B17.Several.Double.fees h a hn 24 x 0 (by simpa [DiskCovering.N28.Lower.B17.Several.Double.second] using shape)
  rw [index] at tf
  change (∑i,net h a hn 24 i)=jump x+jump (DiskCovering.N28.Lower.B17.Several.Double.second x 0)+((chain x).map b).sum at tf
  simp only [DiskCovering.N28.Lower.B17.Several.Double.second,Fin.val_zero,Nat.cast_zero,add_zero] at tf
  have budget:=net_sum h a hn 24
  have diff : ∀ i:I,i≠i+2:=by decide +kernel
  have sz:(marks h a).card=2:=by rw [shape,Finset.card_pair (diff x)]
  rw [sz] at budget
  norm_num at budget
  have no:=deficit_nonneg h a hn
  dsimp only [jump,ρ,e] at *
  linarith only [ql,qr,la,ra,B16.OwnerCaps.Radial.A_hi,Real.pi_gt_d6,bound,F,B,add,all,Cw,shell,tf,budget,no]
end
end DiskCovering.N28.Lower.B17.Several.Eight
