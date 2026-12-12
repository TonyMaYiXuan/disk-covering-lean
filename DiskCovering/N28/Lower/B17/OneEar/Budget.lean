module

public import DiskCovering.N28.Lower.B17.OneEar.Faces

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length vsmul)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open B16.OwnerCaps.Radial (rad)
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B17.FourCut (row row_edge)
open Geometry.Radial.BoundaryCenterWinding
open Geometry.Wheel.PolarChordDistance (polarPoint)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d}
theorem phase2 (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count) :
    let e:=rotate h17 a
    let o:=fun i => d (C.owner (e i))
    let δ:=fun i => delta C (e i)
    ∃ u : ℝ,point (o 0)=polarPoint (rad C (e 0)) u ∧
      point (o 2)=polarPoint (rad C (e 2)) (u+(δ 0+δ 1)) := by
  let e:=rotate h17 a
  let p:=fun i => d (C.owner (e i))
  let δ:=fun i => delta C (e i)
  have hr : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have len (i : Fin 17) : 0<length (p i) := (owner_bounds C hn hr hh _).1
  have valueStep (j : Fin 17) : Geometry.Basic.SignedAngle.value (p j) (p (j+1))=δ j := by
    change Geometry.Basic.SignedAngle.value (d (C.owner (e j))) (d (C.owner (e (j+1)))) = delta C (e j)
    have step : e (j+1) = C.next (e j) := (rotate_next h17 a j).symm
    rw [step]
    dsimp [delta,edgeTurn,Geometry.Basic.SignedAngle.turn]
    field_simp [Real.pi_ne_zero]
  obtain ⟨u,_,hu⟩:=Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (len 0)
  have st (j : Fin 17) {v} (eq : p j=polarPoint (length (p j)) v) :
      p (j+1)=polarPoint (length (p (j+1))) (v+δ j) := by
    simpa only [valueStep] using Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p (j+1)) (len j) eq
  have e2 := st 1 (st 0 hu)
  have scale (i : Fin 17) {t} (eq : p i=polarPoint (length (p i)) t) :
      point (p i)=polarPoint (rad C (e i)) t := by
    change vsmul upperRadius⁻¹ (p i)=_
    conv_lhs => rw [eq]
    unfold rad; dsimp [polarPoint,vsmul,p]; apply Prod.ext <;> ring
  refine ⟨u,scale 0 hu,scale 2 ?_⟩
  simpa only [show (1 : Fin 17) + 1 = 2 by decide, add_assoc] using e2
def forward (j : Nat) : Fin 17:=Fin.ofNat 17 (2+j)
def right (j : Nat) : Fin 17:=Fin.ofNat 17 (16-j)
def backwards (j : Nat) : Fin 17:=Fin.ofNat 17 (17-j)
def out (f : Fin 17→ℝ) := (∑ j∈Finset.range 8,f (forward j))+(∑ j∈Finset.range 7,f (right j))
theorem partition (f : Fin 17→ℝ) : (∑ i,f i)=f 0+f 1+out f :=by
  simp [out,forward,right,Fin.sum_univ_succ,Finset.sum_range_succ,Fin.ofNat]; ring
theorem mappings : ∀ j : Fin 8,forward j.val+1=forward (j.val+1) ∧ right j.val+1=backwards j.val ∧
    right j.val=backwards (j.val+1) ∧ forward j.val≠0 ∧ forward j.val≠1 ∧ right j.val≠0 ∧ right j.val≠1 :=by decide +kernel
theorem walk_pair {α : Type} (e : α→α→ℚ) (v7 v8 : α→ℚ)
    (sym : ∀ i j,e i j=e j i)
    (w7 : ∀ s : Nat→α,v7 (s 0)≤∑j∈Finset.range 7,e (s j) (s (j+1)))
    (w8 : ∀ s : Nat→α,v8 (s 0)≤∑j∈Finset.range 8,e (s j) (s (j+1))) (v : Fin 17→α) (g : Fin 17→ℝ)
    (reg : ∀ j : Fin 17,j≠0 → j≠1 → (e (v j) (v (j+1)):ℝ)≤g j) :
    (v7 (v 0):ℝ)+v8 (v 2)≤out g :=by
  have pa:=w8 (fun j=>v (forward j))
  have pb:=w7 (fun j=>v (backwards j))
  have cast (k : Nat) (f : Nat→ℚ) (a : ℚ) (h : a≤∑ j∈Finset.range k,f j) :
      (a:ℝ)≤∑j∈Finset.range k,(f j:ℝ):=by exact_mod_cast h
  have a:=cast 8 _ _ pa
  have b:=cast 7 _ _ pb
  have h₁ : (∑ j∈Finset.range 8,(e (v (forward j)) (v (forward (j+1))):ℝ))≤
      ∑ j∈Finset.range 8,g (forward j):=Finset.sum_le_sum (fun j hj=>by
    have w:=mappings ⟨j,Finset.mem_range.mp hj⟩
    simpa only [w.1] using reg _ w.2.2.2.1 w.2.2.2.2.1)
  have h₂ : (∑ j∈Finset.range 7,(e (v (backwards j)) (v (backwards (j+1))):ℝ))≤
      ∑ j∈Finset.range 7,g (right j):=Finset.sum_le_sum (fun j hj=>by
    have h7:=Finset.mem_range.mp hj
    have w:=mappings ⟨j,by omega⟩
    rw [←w.2.1,←w.2.2.1,sym]; exact reg _ w.2.2.2.2.2.1 w.2.2.2.2.2.2)
  change (v8 (v 2):ℝ)≤_ at a
  change (v7 (v 0):ℝ)≤_ at b
  unfold out; linarith only [a,b,h₁,h₂]

theorem costs (v : Fin 17→Cell) (g : Fin 17→ℝ)
    (reg : ∀ j : Fin 17,j≠0 → j≠1 → (edge (v j) (v (j+1)):ℝ)≤g j) :
    (V 7 (v 0):ℝ)+V 8 (v 2)≤out g :=
  walk_pair edge (V 7) (V 8) symmetric (path (by decide)) (path (by decide)) v g reg

variable {A : Frame d σ C} {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

theorem residual (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius)
    : (∑ f∈unpaid T h17 hn,(Minimality.OwnerEdgeTax.A-value f))<36/25 :=by
  let e:=rotate h17 T.start
  let rho:=fun j=>rad C (e j)
  let δ:=fun j=>delta C (e j)
  let b:=fun j=>ownerCost C (e j)
  let f:=face T h17 hn
  let a:=Minimality.OwnerEdgeTax.A
  let price (j : Fin 17):=b j+a-value (f j)
  have hu : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  choose v lo hi angle using fun j:Fin 17=>cells (C:=C) hn (e j)
  have radial (i : Fin 17) : (r (v i):ℝ)≤rho i ∧ rho i≤(R (v i):ℝ):=⟨lo i,hi i⟩
  have w (i : Fin 17) : δ i≤(width (v i) (v (i+1)):ℝ) :=by
    have base:=B16.OwnerCaps.Radial.footprint_edge hn (e i)
    rw [rotate_next h17 T.start i] at base
    unfold width; push_cast; linarith only [base,angle i,angle (i+1)]
  have paid:=costs v (fun i=>price i-(p:ℝ)*δ i) (by
    intro i i0 i1
    have reg:=regular hn (e i) _ (DiskCovering.N28.Lower.B17.FourCut.row_edge hn (e i)) (v i) (v (i+1))
      (radial i) (by rw [rotate_next h17 T.start i]; exact radial (i+1)) (w i)
    simpa [price,b,f,face,i0,i1,a,δ] using reg)
  have total:=ledger T h17 one hn
  have full : (∑ i,price i)+(∑ f∈unpaid T h17 hn,(a-value f))=37*a :=by
    simpa only [price,Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_eq_add_neg,add_assoc,b,e,f,a] using total
  have turns : ∑ i,δ i=2*Real.pi :=by
    rw [e.sum_comp (delta C)]
    simp only [delta, ←Finset.mul_sum]
    have winding : (∑ i, edgeTurn C i) = 1 :=
      boundary_centers_turn_one C hn (by norm_num [upperRadius, upperRadiusQ])
    rw [winding, mul_one]
  have cut:=ear_area T h17 hn
  have a0:=start T h17
  have ar : price 0+price 1=2*a+cross (point (d (site T h17 0))) (point (d (site T h17 2)))/2-value (seam T) :=by
    have eo : e 0=T.start:=rotate_zero h17 T.start
    have eo1 : e 1=C.next T.start :=(rotate_next h17 T.start 0).symm.trans (congrArg C.next eo)
    change b 0+a-value E.val+(b 1+a-value (seam T))=_
    dsimp only [b]; rw [eo,eo1]; linarith only [cut]
  let θ:=δ 0+δ 1
  obtain ⟨t,pt0,pt2⟩:=phase2 hn h17 T.start
  obtain ⟨cr,sq⟩:=B16.OwnerCaps.Radial.pair_polar pt0 pt2
  change cross (point (d (site T h17 0))) (point (d (site T h17 2)))=rho 0*rho 2*Real.sin θ at cr
  change sqDist (point (d (site T h17 0))) (point (d (site T h17 2)))=(rho 0-rho 2)^2+4*rho 0*rho 2*(Real.sin (θ/2))^2 at sq
  have θ0 : 0≤θ:=by
    have h (i : Fin 17): 0≤δ i:=mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) (e i)).le
    exact add_nonneg (h 0) (h 1)
  have lim (i : Fin 17) : (S (v i):ℝ)≤228/1000:=by
    obtain ⟨_,_,_,_,q,_⟩:=valid_radius (v i)
    have bound := (Rat.cast_le (K := ℝ)).2 q
    push_cast at bound
    exact bound
  have xc : θ≤(S (v 0):ℝ)+S (v 2)+456/1000:=by
    have w0:=w 0; have w1:=w 1
    unfold width at w0 w1; push_cast at w0 w1
    change δ 0≤(S (v 0):ℝ)+S (v 1) at w0
    change δ 1≤(S (v 1):ℝ)+S (v 2) at w1
    dsimp only [θ]; linarith only [w0,w1,lim 1]
  have θ1 : θ≤5/4 :=by linarith only [xc,lim 0,lim 2]
  have sets:=seam_vertices T h17
  obtain ⟨leg,len,area⟩:=DiskCovering.N28.Lower.B17.FourCut.from_members hn (seam T) (u:=site T h17 0) (v:=site T h17 2)
    (by rw [sets];simp) (by rw [sets];simp) ((ids T h17).ne (by decide))
  have hard := scalar (v 0) (v 2) leg (radial 0) (radial 2) θ0 θ1 xc (by rw [len, sq]; ring)
  rw [area] at hard
  rw [partition,ar,cr] at full
  rw [partition] at turns
  have cash : out (fun i=>price i-(p:ℝ)*δ i)=out price-(p:ℝ)*out δ :=by
    simp only [out,Finset.sum_sub_distrib,←Finset.mul_sum]; ring
  rw [cash] at paid
  change θ+out δ=2*Real.pi at turns
  change 36*a-36/25<_ at hard
  nlinarith only [paid,full,hard,congrArg (fun x:ℝ=>(p:ℝ)*x) turns]

end
end DiskCovering.N28.Lower.B17.OneEar
