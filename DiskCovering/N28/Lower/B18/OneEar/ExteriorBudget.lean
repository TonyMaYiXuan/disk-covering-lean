module

public import DiskCovering.N28.Lower.B18.OneEar.BudgetFaces

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Budget
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length vsmul)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open DiskCovering.N28.Lower.B18.FourFan (rotate rotate_zero rotated_next rad)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open B17.FourCut (row row_edge)
open Geometry.Radial.BoundaryCenterWinding
open Geometry.Wheel.PolarChordDistance (polarPoint)
open Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d}
theorem phase2 (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (a : Fin C.count) :
    let e:=rotate h18 a
    let o:=fun i => d (C.owner (e i))
    let δ:=fun i => delta C (e i)
    ∃ u : ℝ,point (o 0)=polarPoint (rad C (e 0)) u ∧
      point (o 2)=polarPoint (rad C (e 2)) (u+(δ 0+δ 1)) := by
  let e:=rotate h18 a
  let p:=fun i => d (C.owner (e i))
  let δ:=fun i => delta C (e i)
  have hr : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have len (i : Fin 18) : 0<length (p i) := (owner_bounds C hn hr hh _).1
  have valueStep (j : Fin 18) : Geometry.Basic.SignedAngle.value (p j) (p (j+1))=δ j := by
    change Geometry.Basic.SignedAngle.value (d (C.owner (e j))) (d (C.owner (e (j+1)))) = delta C (e j)
    have step : e (j+1) = C.next (e j) := (rotated_next h18 a j).symm
    rw [step]
    dsimp [delta,edgeTurn,Geometry.Basic.SignedAngle.turn]
    field_simp [Real.pi_ne_zero]
  obtain ⟨u,_,hu⟩:=Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (len 0)
  have st (j : Fin 18) {v} (eq : p j=polarPoint (length (p j)) v) :
      p (j+1)=polarPoint (length (p (j+1))) (v+δ j) := by
    simpa only [valueStep] using Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p (j+1)) (len j) eq
  have e2 := st 1 (st 0 hu)
  have scale (i : Fin 18) {t} (eq : p i=polarPoint (length (p i)) t) :
      point (p i)=polarPoint (rad C (e i)) t := by
    change vsmul upperRadius⁻¹ (p i)=_
    conv_lhs => rw [eq]
    unfold rad; dsimp [polarPoint,vsmul,p]; apply Prod.ext <;> ring
  refine ⟨u,scale 0 hu,scale 2 ?_⟩
  simpa only [show (1 : Fin 18) + 1 = 2 by decide, add_assoc] using e2
def left (j : Nat) : Fin 18:=Fin.ofNat 18 (2+j)
def right (j : Nat) : Fin 18:=Fin.ofNat 18 (17-j)
def backwards (j : Nat) : Fin 18:=Fin.ofNat 18 (18-j)
def out (f : Fin 18→ℝ) := (∑ j∈Finset.range 8,f (left j))+(∑ j∈Finset.range 8,f (right j))
theorem partition (f : Fin 18→ℝ) : (∑ i,f i)=f 0+f 1+out f :=by
  simp [out,left,right,Fin.sum_univ_succ,Finset.sum_range_succ,Fin.ofNat]; ring
theorem mappings : ∀ j : Fin 8,left j.val+1=left (j.val+1) ∧ right j.val+1=backwards j.val ∧
    right j.val=backwards (j.val+1) ∧ left j.val≠0 ∧ left j.val≠1 ∧ right j.val≠0 ∧ right j.val≠1 :=by decide +kernel
open K8.EightShell.Price in
private theorem edge_sym (i j : Cell) : edgeAt p i j=edgeAt p j i :=by
  have e : s i j=s j i:=add_comm _ _
  have v : dist i j=dist j i:=max_comm _ _
  have q : g i j=g j i:=by unfold g; rw [e,v]; ring
  have t : tag i j = tag j i := by
    apply Fin.ext
    change min 149 ((50 * g i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * g j i + 1/2).floor.toNat - 1)
    rw [q]
  unfold edgeAt; rw [e,v,q,t,mul_comm (r i) (r j)]

theorem pathPair (V₈ : K8.EightShell.Price.Cell→ℚ) (edge : K8.EightShell.Price.Cell→K8.EightShell.Price.Cell→ℚ)
    (symm : ∀ i j,edge i j=edge j i) (walk : ∀ s : Nat→K8.EightShell.Price.Cell,
      V₈ (s 0)≤∑ j∈Finset.range 8,edge (s j) (s (j+1))) (v : Fin 18→K8.EightShell.Price.Cell) (g : Fin 18→ℝ)
    (regular : ∀ j : Fin 18,j≠0 → j≠1 → (edge (v j) (v (j+1)):ℝ)≤g j) :
    (V₈ (v 0):ℝ)+V₈ (v 2)≤out g :=by
  have l:=walk (fun j=>v (left j))
  have r:=walk (fun j=>v (backwards j))
  have toR (x : Nat→ℚ) (v : ℚ) (h : v≤∑ j∈Finset.range 8,x j) :
      (v:ℝ)≤∑j∈Finset.range 8,(x j:ℝ) :=by exact_mod_cast h
  have a:=toR _ _ l
  have b:=toR _ _ r
  have h₁ : (∑ j∈Finset.range 8,(edge (v (left j)) (v (left (j+1))):ℝ))≤
      ∑ j∈Finset.range 8,g (left j) :=Finset.sum_le_sum (s:=Finset.range 8) (fun j hj=>by
    let f:=mappings ⟨j,Finset.mem_range.mp hj⟩
    simpa only [f.1] using regular _ f.2.2.2.1 f.2.2.2.2.1)
  have h₂ : (∑ j∈Finset.range 8,(edge (v (backwards j)) (v (backwards (j+1))):ℝ))≤
      ∑ j∈Finset.range 8,g (right j) :=Finset.sum_le_sum (s:=Finset.range 8) (fun j hj=>by
    let f:=mappings ⟨j,Finset.mem_range.mp hj⟩
    have step : (edge (v (backwards j)) (v (backwards (j+1))):ℝ)≤g (right j) :=by
      rw [←f.2.1,←f.2.2.1,symm]; exact regular _ f.2.2.2.2.2.1 f.2.2.2.2.2.2
    exact step)
  change (V₈ (v 2):ℝ)≤_ at a
  change (V₈ (v 0):ℝ)≤_ at b
  unfold out; linarith only [a,b,h₁,h₂]

theorem costs (v : Fin 18→K8.EightShell.Price.Cell) (g : Fin 18→ℝ)
    (regular : ∀ j : Fin 18,j≠0 → j≠1 → (K8.EightShell.Price.edgeAt p (v j) (v (j+1)):ℝ)≤g j) :
    (V 8 (v 0):ℝ)+V 8 (v 2)≤out g :=pathPair (V 8) (K8.EightShell.Price.edgeAt p) edge_sym (path (n:=8) le_rfl) v g regular

variable {A : Frame d σ C} {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

include T in
theorem residual (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius)
    {z : Fin 28} (hz : z∈deepSites d) :
    (∑ f : IncidentFace d z,(Minimality.OwnerEdgeTax.A-value f.val))<71/100 :=by
  let e:=rotate h18 T.start
  let R:=fun j=>rad C (e j)
  let δ:=fun j=>delta C (e j)
  let b:=fun j=>ownerCost C (e j)
  let f:=face T h18 hn
  let a:=Minimality.OwnerEdgeTax.A
  let price (j : Fin 18):=b j+a-value (f j)
  have hu : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  choose v lo hi angle using fun j:Fin 18=>K8.EightShell.Price.cells (C:=C) hn (e j)
  have radial (i) : (K8.EightShell.Price.r (v i):ℝ)≤R i ∧ R i≤(K8.EightShell.Price.R (v i):ℝ) :=
    ⟨(le_div_iff₀ hu).mpr (lo i),(div_le_iff₀ hu).mpr (hi i)⟩
  have width (i : Fin 18) : δ i≤(K8.EightShell.Price.s (v i) (v (i+1)):ℝ) :=by
    have base:=B16.OwnerCaps.Radial.footprint_edge hn (e i)
    rw [rotated_next h18 T.start i] at base
    unfold K8.EightShell.Price.s; push_cast; linarith only [base,angle i,angle (i+1)]
  have paid:=costs v (fun i=>price i-(p:ℝ)*δ i) (by
    intro i i0 i1
    have s:=B17.FourCut.row_edge hn (e i)
    have reg:=K8.EightShell.Price.regular_at p hn (e i) _ s (v i) (v (i+1)) (radial i)
      (by rw [rotated_next h18 T.start i]; exact radial (i+1)) (width i)
    simpa [price,b,f,face,i0,i1,a,δ] using reg)
  have total:=excess_with T h18 one hn hz
  have full : (∑ i,price i)+(∑ f : IncidentFace d z,(a-value f.val))≤36*a :=by
    simpa only [price,Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_eq_add_neg,add_assoc,
      b,e,f,a] using total
  have turns : ∑ i,δ i=2*Real.pi :=by
    rw [e.sum_comp (delta C)]
    simp only [delta, ←Finset.mul_sum]
    have winding : (∑ i, edgeTurn C i) = 1 :=
      boundary_centers_turn_one C hn (by norm_num [upperRadius, upperRadiusQ])
    rw [winding, mul_one]
  have cut:=ear_area T h18 hn
  have a0:=start T h18
  have ar : price 0+price 1=2*a+cross (point (d (site T h18 0))) (point (d (site T h18 2)))/2-value (seam T) :=by
    have eo : e 0=T.start:=rotate_zero h18 T.start
    have eo1 : e 1=C.next T.start :=(rotated_next h18 T.start 0).symm.trans (congrArg C.next eo)
    change b 0+a-value E.val+(b 1+a-value (seam T))=_
    dsimp only [b]; rw [eo,eo1]; linarith only [cut]
  let θ:=δ 0+δ 1
  obtain ⟨t,pt0,pt2⟩:=phase2 hn h18 T.start
  obtain ⟨cr,sq⟩:=B16.OwnerCaps.Radial.pair_polar pt0 pt2
  change cross (point (d (site T h18 0))) (point (d (site T h18 2)))=R 0*R 2*Real.sin θ at cr
  change sqDist (point (d (site T h18 0))) (point (d (site T h18 2)))=(R 0-R 2)^2+4*R 0*R 2*(Real.sin (θ/2))^2 at sq
  have θ0 : 0≤θ:=by
    have h (i : Fin 18): 0≤δ i:=mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) (e i)).le
    exact add_nonneg (h 0) (h 1)
  have θ1 : θ≤5/4 :=by
    have b1 (i : Fin 18) : (K8.EightShell.Price.S (v i) : ℝ) < 1 / 4 := by
      have h := (Rat.cast_lt (K := ℝ)).2 (K8.EightShell.Price.radial (v i)).2.2.2.2.2
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    have w0:=width 0; have w1:=width 1
    unfold K8.EightShell.Price.s at w0 w1; push_cast at w0 w1
    dsimp only [θ]; linarith only [w0,w1,b1 0,b1 1,b1 2]
  have sets:=seam_vertices T h18
  obtain ⟨leg,len,area⟩:=B17.FourCut.from_members hn (seam T) (u:=site T h18 0) (v:=site T h18 2)
    (by rw [sets];simp) (by rw [sets];simp) ((ids T h18).ne (by decide))
  have pos (i : Fin 18) : 0≤(K8.EightShell.Price.r (v i):ℝ) :=by
    have hi: (3:ℝ)<(K8.EightShell.Price.r (v i):ℝ) :=by exact_mod_cast (K8.EightShell.Price.radial _).2.2.1
    linarith only [hi]
  have mass:=mul_le_mul (radial 0).1 (radial 2).1 (pos 2) ((pos 0).trans (radial 0).1)
  have hard:=scalar (v 0) (v 2) leg θ0 θ1 mass (by rw [len,sq]; nlinarith only [sq_nonneg (R 0-R 2)])
  rw [area] at hard
  rw [partition,ar,cr] at full
  rw [partition] at turns
  have cash : out (fun i=>price i-(p:ℝ)*δ i)=out price-(p:ℝ)*out δ :=by
    simp only [out,Finset.sum_sub_distrib,←Finset.mul_sum]; ring
  rw [cash] at paid
  change θ+out δ=2*Real.pi at turns
  change 35*a-71/100<_ at hard
  nlinarith only [paid,full,hard,congrArg (fun x:ℝ=>(p:ℝ)*x) turns]

end
end DiskCovering.N28.Lower.B18.OneEar.Budget
