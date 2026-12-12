module

public import DiskCovering.N28.Lower.B16.OwnerCaps.Grid

@[expose] public section

namespace DiskCovering.N28.Lower.B16.OwnerCaps
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.B16.OwnerCaps.Radial Radial.Grid DiskCovering.N28.Lower.Classification.OwnerJensen Minimality.FiveStar Minimality.TwoSideCapacity
open Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B16.OwnerCaps.RadialChain LowDegree.FourStep Geometry.Radial.BoundaryCenterWinding
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

def fee (a : Fin C.count) (n : Nat) := ∑j∈Finset.range n,ownerCost C (visit a j)
def edge (a : Fin C.count) (n : Nat) := cross (point (d (C.owner a))) (point (d (C.owner (visit a n))))/2

theorem visits (a : Fin C.count) (i j : Nat) : visit (visit a i) j=visit a (i+j) := by
  simp only [visit,Nat.add_comm i j,Function.iterate_add_apply]
theorem splits (a : Fin C.count) (i j : Nat) :
    fee a (i+j)=fee a i+fee (visit a i) j ∧ turn a (i+j)=turn a i+turn (visit a i) j:=by
  simp only [fee,turn,Finset.sum_range_add,visits,and_self]
theorem back (h16 : C.count=16) (a : Fin C.count) : visit a 16=a := by
  rw [show (16:Nat)=15+1 by decide,visit_succ,show visit a 15=rotate h16 a 15 from visit_eq h16 a 15,
    rotated_next,show (15:Fin 16)+1=0 by decide,rotate_zero]

theorem total_fee (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (a : Fin C.count) :
    fee a 16=∑f:VoronoiFace d,value f:=by
  rw [fee,←Fin.sum_univ_eq_sum_range]
  simp_rw [visit_eq h16 a]
  exact ((rotate h16 a).sum_comp (ownerCost C)).trans (Minimality.TwoSideCapacity.total C hn)

def radiusCell (hn : NormalizedCover d upperRadius) (a : Fin C.count) := (cell_for C hn a).choose

theorem segment (hn : NormalizedCover d upperRadius) (a : Fin C.count) (n : Nat) (m : Fin 4) (le : n≤steps m) :
    (lb m n:ℝ) ≤ (base m (radiusCell hn a):ℝ)+fee a n-(slope m:ℝ)*turn a n+
      (base m (radiusCell hn (visit a n)):ℝ) := by
  let cells:=fun j=>radiusCell hn (visit a j)
  let cost:=fun j=>ownerCost C (visit a j)-(slope m:ℝ)*delta C (visit a j)
  have step (j : Nat) : (energy (cells j) (cells (j+1)) (ang (cells j)+ang (cells (j+1))) (slope m):ℝ)≤cost j := by
    let i:=visit a j
    have l:=(cell_for C hn i).choose_spec
    have r:=(cell_for C hn (C.next i)).choose_spec
    obtain ⟨u,p,q⟩:=polar_edge hn i
    have val:=congrArg (·/2) (pair_polar p q).1
    change ownerCost C i=rad C i*rad C (C.next i)*Real.sin (delta C i)/2 at val
    have h:=gap hn i
    have g:=footprint_edge hn i
    change _≤ownerCost C i-(slope m:ℝ)*delta C i
    rw [val]
    apply term _ _ l.1 (by simpa [cells,radiusCell,i,visit_succ,rad] using r.1) h.1
    · push_cast
      simpa [cells,radiusCell,i,visit_succ] using g.trans (add_le_add l.2.2 r.2.2)
    · unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at h; linarith only [h.2,Real.pi_pos,Real.pi_lt_d2,Real.pi_gt_three]
  have h:=path m n le cells cost (fun j _=>step j)
  simpa only [cost,fee,turn,Finset.sum_sub_distrib,←Finset.mul_sum,cells,visit,Function.iterate_zero_apply,add_sub_assoc] using h

theorem chord_estimates (hn : NormalizedCover d upperRadius) (a : Fin C.count) {n : Nat} (short : n≤6)
    (ch : sqDist (point (d (C.owner a))) (point (d (C.owner (visit a n))))≤4) :
    let i:=radiusCell hn a
    let j:=radiusCell hn (visit a n)
    (base 0 i:ℝ)+base 1 i+((base 0 j:ℝ)+base 1 j)≤ -13*turn a n ∧
    (base 2 i:ℝ)+base 2 j≤edge a n-19*turn a n := by
  let i:=radiusCell hn a;let j:=radiusCell hn (visit a n)
  let θ:=turn a n
  have θ₀ : 0≤θ:=Finset.sum_nonneg fun b _=>(gap hn _).1
  have θ₁ : θ≤Real.pi:=by
    have bound : θ≤n*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap:=(Finset.sum_le_sum (fun b _=>(gap hn (visit a b)).2)).trans_eq (by simp)
    have u : (n:ℝ)≤6:=by exact_mod_cast short
    have h : DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap≤1/2:=by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap;linarith only [Real.pi_lt_d2]
    linarith only [bound,mul_le_mul_of_nonneg_left h (show 0≤(n:ℝ) by positivity),u,Real.pi_gt_three]
  obtain ⟨u,at'⟩:=phase hn a
  have p:=at' 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at p
  have q:=at' n
  have hdist:=Geometry.Wheel.PolarChordDistance.sqDist_polar_halfangle p q (eta:=θ) (congrArg Real.cos (by dsimp [θ];ring))
  have geom : (rad C a+rad C (visit a n))*Real.sin (θ/2)≤2:=by
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [hdist,ch,mul_nonneg (sq_nonneg (rad C a-rad C (visit a n))) (sq_nonneg (Real.cos (θ/2)))]
  have l:=(cell_for C hn a).choose_spec.1;have r:=(cell_for C hn (visit a n)).choose_spec.1
  have ang : θ≤(maxTurn i j:ℝ):=angle l r θ₀ θ₁ geom
  have pay:=term (i:=i) (j:=j) 19 (maxTurn i j) l r θ₀ ang θ₁
  have t:=tips i j
  have aa : (base 0 i:ℝ)+base 1 i+((base 0 j:ℝ)+base 1 j)≤ -13*(maxTurn i j:ℝ):=by exact_mod_cast t.1
  have bb : (base 2 i:ℝ)+base 2 j≤(energy i j (maxTurn i j) 19:ℝ):=by exact_mod_cast t.2
  have cr:=congrArg (·/2) (pair_polar p q).1
  change edge a n=rad C a*rad C (visit a n)*Real.sin θ/2 at cr
  constructor
  · linarith only [aa,ang]
  · rw [cr]
    exact bb.trans (by norm_num only [Rat.cast_ofNat] at pay; exact pay)

theorem face_count16 (hn : NormalizedCover d upperRadius) (sixteen : C.count=16) :
    Fintype.card (VoronoiFace d)=38 := by
  rw [Fintype.card_coe]
  have h:=Geometry.Radial.BoundaryFaceOrientation.face_count C hn (show upperRadius<1/2 by norm_num [upperRadius,upperRadiusQ]);omega

/-- A chord across three actual boundary turns is impossible already on the
original uncut owner polygon. The endpoint prices appear on both its true paths. -/
theorem three (hn : NormalizedCover d upperRadius) (sixteen : C.count=16) (a : Fin C.count)
    (ch : sqDist (point (d (C.owner a))) (point (d (C.owner (visit a 3))))≤4) : False := by
  let b:=visit a 3
  have close : visit b 13=a:=(visits a 3 13).trans (back sixteen a)
  have head:=segment hn a 3 1 (by decide)
  have rest:=segment hn b 13 0 (by decide)
  have cut:=(chord_estimates hn a (by decide : 3≤6) ch).1
  change _≤(base 1 (radiusCell hn a):ℝ)+fee a 3-7*turn a 3+(base 1 (radiusCell hn b):ℝ) at head
  change _≤(base 0 (radiusCell hn b):ℝ)+fee b 13-20*turn b 13+(base 0 (radiusCell hn (visit b 13)):ℝ) at rest
  rw [close] at rest
  have full:=splits a 3 13
  have turn0:=turn_all16 hn sixteen a
  have cap : fee a 16≤38*Minimality.OwnerEdgeTax.A:=by
    rw [total_fee hn sixteen a]
    refine (Finset.sum_le_sum (fun f _=>face_max hn f)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, face_count16 hn sixteen, nsmul_eq_mul]
    norm_num
  have test : 38*(upperA:ℝ)<(lb 0 13:ℝ)+lb 1 3+40*(3141592/10^6):= by
    have h := (Rat.cast_lt (K := ℝ)).2 final_three
    push_cast at h
    exact h
  have pi : (3141592/10^6:ℝ)≤Real.pi:=by linarith only [Real.pi_gt_d6]
  dsimp only [b] at *
  linarith only [head,rest,cut,full.1,full.2,turn0,cap,test,pi,Radial.A_hi]

/-- Two disjoint two-step cuts on one original circle can meet at either
endpoint. Each original corner appears with its signed closing chord. -/
theorem two_price (hn : NormalizedCover d upperRadius) (sixteen : C.count=16) (a : Fin C.count)
    (j : Nat) (limit : j≤12)
    (ch : sqDist (point (d (C.owner a))) (point (d (C.owner (visit a 2))))≤4)
    (ch' : sqDist (point (d (C.owner (visit a (2+j))))) (point (d (C.owner (visit (visit a (2+j)) 2))))≤4) :
    let b:=visit a 2
    let c:=visit a (2+j)
    let e:=visit c 2
    36*Minimality.OwnerEdgeTax.A<edge a 2+fee b j+edge c 2+fee e (12-j) := by
  let b:=visit a 2;let c:=visit a (2+j);let e:=visit c 2
  have bc:visit b j=c:=visits a 2 j
  have back':visit e (12-j)=a:=by
    rw [show e=visit a (2+j+2) from visits a (2+j) 2,visits,show 2+j+2+(12-j)=16 by omega,back sixteen]
  have p:=(chord_estimates hn a (by decide : 2≤6) ch).2
  have q:=(chord_estimates hn c (by decide : 2≤6) ch').2
  have s:=segment hn b j 2 (by change j≤12;omega)
  have t:=segment hn e (12-j) 2 (by change 12-j≤12;omega)
  change _≤(base 2 (radiusCell hn b):ℝ)+fee b j-19*turn b j+(base 2 (radiusCell hn (visit b j)):ℝ) at s
  change _≤(base 2 (radiusCell hn e):ℝ)+fee e (12-j)-19*turn e (12-j)+(base 2 (radiusCell hn (visit e (12-j))):ℝ) at t
  rw [bc] at s;rw [back'] at t
  have b1:=splits a 2 j
  have b2:=splits a (2+j) 2
  have b3:=splits a (2+j+2) (12-j)
  have vv:visit a (2+j+2)=e:=(visits a (2+j) 2).symm
  rw [vv,show 2+j+2+(12-j)=16 by omega] at b3
  have bound:=final_two (⟨j,by omega⟩:Fin 13)
  have bt:36*(upperA:ℝ)<(lb 2 j:ℝ)+lb 2 (12-j)+38*(3141592/10^6):= by
    have h := (Rat.cast_lt (K := ℝ)).2 bound
    push_cast at h
    exact h
  have pi : (3141592/10^6:ℝ)≤Real.pi:=by linarith only [Real.pi_gt_d6]
  have sum:=turn_all16 hn sixteen a
  change 36*Minimality.OwnerEdgeTax.A<edge a 2+fee b j+edge c 2+fee e (12-j)
  linarith only [p,q,s,t,b1.2,b2.2,b3.2,bt,pi,sum,Radial.A_hi]

end
end DiskCovering.N28.Lower.B16.OwnerCaps
