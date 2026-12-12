module

public import DiskCovering.N28.Lower.B18.FourFanGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B18.FourFan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length vsmul)
open DiskCovering.N28.Lower.B18.FourFan.Grid Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.Wheel.PolarChordDistance
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ}

def forward (j : Nat) : Fin 18 := Fin.ofNat 18 (4+j)
def back (j : Nat) : Fin 18 := Fin.ofNat 18 (17-j)
def backVertex (j : Nat) : Fin 18 := Fin.ofNat 18 (18-j)
def out (f : Fin 18 → ℝ) := (∑ j∈Finset.range 7,f (forward j))+(∑ j∈Finset.range 7,f (back j))
def head4 (f : Fin 18 → ℝ) := f 0+f 1+f 2+f 3

theorem split18 (f : Fin 18 → ℝ) : (∑ i,f i)=head4 f+out f := by
  simp [head4,out,forward,back,Fin.sum_univ_succ,Finset.sum_range_succ,Fin.ofNat]; ring

private theorem at_step : ∀ j : Fin 7, forward j.val+1=forward (j.val+1) ∧
    back j.val+1=backVertex j.val ∧ back j.val=backVertex (j.val+1) := by decide +kernel

private theorem symmetric (i j : Cell) : bound i j=bound j i := by
  have dz : diff i j=diff j i := max_comm _ _
  have hi : chordMax i j=chordMax j i := by unfold chordMax; rw [dz]; ring
  have hk : index i j=index j i := by apply Fin.ext; simp only [index,hi]
  unfold bound
  rw [dz,hk,hi,add_comm (ang i) (ang j),mul_comm (r i) (r j)]

theorem path_pair_regular (v : Fin 18 → Cell) (g : Fin 18 → ℝ)
    (h : ∀ j : Fin 18,4≤j.val → (bound (v j) (v (j+1)):ℝ)≤g j) :
    (V 7 (v 0):ℝ)+(V 7 (v 4):ℝ)≤out g := by
  have q:=path (fun j => v (forward j)) (fun j => g (forward j)) (by
    intro j hj; simpa only [(at_step ⟨j,hj⟩).1] using h (forward j) ((by decide : ∀ k : Fin 7,4≤(forward k.val).val) ⟨j,hj⟩))
  have s:=path (fun j => v (backVertex j)) (fun j => g (back j)) (by
    intro j hj; rw [←(at_step ⟨j,hj⟩).2.1,←(at_step ⟨j,hj⟩).2.2,symmetric]; exact h _ ((by decide : ∀ k : Fin 7,4≤(back k.val).val) ⟨j,hj⟩))
  change (V 7 (v 4):ℝ)≤_ at q
  change (V 7 (v 0):ℝ)≤_ at s
  unfold out; linarith only [q,s]

theorem phase4 (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (a : Fin C.count) :
    let e:=rotate h18 a
    let o:=fun i => d (C.owner (e i))
    let δ:=fun i => delta C (e i)
    ∃ u : ℝ,point (o 0)=polarPoint (rad C (e 0)) u ∧
      point (o 4)=polarPoint (rad C (e 4)) (u+head4 δ) := by
  let e:=rotate h18 a
  let p:=fun i => d (C.owner (e i))
  let δ:=fun i => delta C (e i)
  have hr : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have len (i : Fin 18) : 0<length (p i) := (owner_bounds C hn hr hh _).1
  have valueStep (j : Fin 18) : Geometry.Basic.SignedAngle.value (p j) (p (j+1))=δ j := by
    unfold p δ
    rw [←rotated_next]
    change Geometry.Basic.SignedAngle.value (p j) (d (C.owner (C.next (e j)))) = _
    dsimp [δ,delta,edgeTurn,Geometry.Basic.SignedAngle.turn]
    field_simp [Real.pi_ne_zero]
    rfl
  obtain ⟨u,_,hu⟩:=Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (len 0)
  have st (j : Fin 18) {v} (eq : p j=polarPoint (length (p j)) v) :
      p (j+1)=polarPoint (length (p (j+1))) (v+δ j) := by
    simpa only [valueStep] using Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p (j+1)) (len j) eq
  have e4 := st 3 (st 2 (st 1 (st 0 hu)))
  have scale (i : Fin 18) {t} (eq : p i=polarPoint (length (p i)) t) :
      point (p i)=polarPoint (rad C (e i)) t := by
    change vsmul upperRadius⁻¹ (p i)=_
    conv_lhs => rw [eq]
    unfold rad; dsimp [polarPoint,vsmul,p]; apply Prod.ext <;> ring
  refine ⟨u,scale 0 hu,scale 4 ?_⟩
  have last : (3 : Fin 18)+1 = 4 := by decide +kernel
  rw [last] at e4
  change p 4 = polarPoint (length (p 4)) (u + head4 δ)
  simpa only [head4,add_assoc] using e4

/-- Only the fourteen complementary rows must border their ordinary owner
edge. The four head rows are charged together by their genuine signed area. -/
theorem impossible (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (a : Fin C.count)
    (y : Fin 28) (cost : Fin 18→ℝ)
    (ordinary : ∀ j : Fin 18,4≤j.val → let i:=rotate h18 a j
      ∃ f : VoronoiFace d,(C.owner i,C.owner (C.next i))∈sides f ∧ cost j=ownerCost C i+A-value f)
    (area : (∑ i,cost i)≤36*A)
    (capcut : let p:=fun j=>point (d (C.owner (rotate h18 a j)))
      head4 cost=4*A+cross (p 0) (p 4)/2-faceArea (p 0) (p 4) (point (d y)))
    (near0 : sqDist (point (d (C.owner (rotate h18 a 0)))) (point (d y))≤4)
    (near4 : sqDist (point (d (C.owner (rotate h18 a 4)))) (point (d y))≤4) : False :=by
  let e:=rotate h18 a
  let δ := fun i => delta C (e i)
  let p := fun i => point (d (C.owner (e i)))
  let s:=point (d y)
  let r (i : Fin 18):=rad C (e i)
  choose v left right ang using fun i : Fin 18 => cell_for C hn (e i)
  have step (i : Fin 18) : C.next (e i)=e (i+1) := rotated_next h18 a i
  have hdir (i : Fin 18) (outside : 4 ≤ i.val) : (Grid.bound (v i) (v (i+1)):ℝ)≤cost i-(P:ℝ)*δ i := by
    obtain ⟨F,edge,how⟩:=ordinary i outside
    rw [how]
    apply cost_of_edge hn (e i) _ edge _ _ ⟨left i,right i⟩
    · rw [step]; exact ⟨left _,right _⟩
    · have h:=footprint_edge hn (e i)
      rw [step] at h
      exact h.trans (add_le_add (ang i) (ang (i+1)))
  have paid:=path_pair_regular v (fun j => cost j-(P:ℝ)*δ j) hdir
  have outside : out (fun j => cost j-(P:ℝ)*δ j)=out cost-(P:ℝ)*out δ := by
    simp [out,Finset.sum_sub_distrib,←Finset.mul_sum]; ring
  rw [outside] at paid
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have turns : (∑ i,δ i)=2*Real.pi := by
    rw [show (∑ i,δ i)=(∑ i,delta C i) from e.sum_comp _]
    simp only [delta,edgeTurn,←Finset.mul_sum,boundary_centers_turn_one C hn hh,mul_one]
  rw [split18] at turns
  change head4 cost=4*A+cross (p 0) (p 4)/2-faceArea (p 0) (p 4) s at capcut
  rw [split18,capcut] at area
  obtain ⟨len,sag⟩:=lens near0 near4
  obtain ⟨u,start,finish⟩:=phase4 hn h18 a
  obtain ⟨cr,dist⟩:=pair_polar start finish
  have pos (j : Fin 18) : 0≤δ j := mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn hh _).le
  have small (j : Fin 18) : δ j≤1/2 := by
    have g:=footprint_edge hn (e j); rw [step] at g
    have ai:(Grid.ang (v j):ℝ)<1/4 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).2 (radii_ok (v j)).2.2.2.2
    have aj:(Grid.ang (v (j+1)):ℝ)<1/4 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).2 (radii_ok (v (j+1))).2.2.2.2
    linarith only [g,ang j,ang (j+1),ai,aj]
  have d0 : 0≤head4 δ := by unfold head4; linarith only [pos 0,pos 1,pos 2,pos 3]
  have d1 : head4 δ≤5/4 := by
    by_contra! big
    have h:=Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum start finish (eta:=head4 δ) (congrArg Real.cos (by ring)) (r:=2)
      (by norm_num) (H:=343/100) (by norm_num) (by linarith only [posrad hn (e 0),posrad hn (e 4)]) (angleMin:=5/4)
      (by norm_num) (by linarith [Real.pi_gt_three]) ⟨big.le,by unfold head4; linarith only [small 0,small 1,small 2,small 3,Real.pi_gt_three]⟩
      (by have sn:=Real.sin_ge_sub_cube (show (0:ℝ)≤5/8 by norm_num); norm_num at sn ⊢; linarith only [sn])
    exact (not_lt_of_ge len) (by linarith only [h])
  have ms : (Grid.r (v 0):ℝ)*(Grid.r (v 4):ℝ)≤r 0*r 4 :=
    mul_le_mul (left 0) (left 4) (by exact_mod_cast (radii_ok (v 4)).1.le)
      ((by norm_num : (0:ℝ)≤343/100).trans (posrad hn (e 0)))
  have ch : 4*(r 0*r 4)*(Real.sin (head4 δ/2))^2≤sqDist (p 0) (p 4) := by
    change sqDist (p 0) (p 4)=(r 0-r 4)^2+_ at dist
    linarith only [dist,sq_nonneg (r 0-r 4)]
  change sqDist (p 0) (p 4)≤16 at len
  change 16*faceArea (p 0) (p 4) s^2≤sqDist (p 0) (p 4)*(16-sqDist (p 0) (p 4)) at sag
  have bad:=cut (v 0) (v 4) d0 d1 ms ch len sag
  change cross (p 0) (p 4)=r 0*r 4*Real.sin (head4 δ) at cr
  rw [cr] at area
  nlinarith only [paid,area,bad,congrArg (fun v : ℝ => (P:ℝ)*v) turns]

end
end DiskCovering.N28.Lower.B18.FourFan
