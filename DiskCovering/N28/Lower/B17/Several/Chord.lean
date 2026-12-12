module

public import DiskCovering.N28.Lower.B17.Several.Filling
public import DiskCovering.N28.Lower.B17.Several.ChordGrid
public import DiskCovering.N28.Lower.Minimality.CapEuler

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B17.FanSpan
open Geometry.Radial.BoundaryCenterWinding Classification.OwnerJensen
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

theorem return_to_start (h17 : C.count=17) (a : Fin C.count) : visit a 17=a :=by
  have e:=DiskCovering.N28.Lower.B17.FanSpan.visit_rotate h17 a (16:Fin 17)
  change visit a 16 = _ at e
  rw [visit_succ a 16, e, DiskCovering.N28.Lower.B17.FanSpan.rotate_next]
  exact DiskCovering.N28.Lower.B17.OneEar.rotate_zero h17 a

theorem to_endpoint (h17 : C.count=17) (a b : Fin C.count) :
    ∃ n<17,visit a n=b :=by
  let j:=(DiskCovering.N28.Lower.B17.FanSpan.rotate h17 a).symm b
  exact ⟨j.val,j.isLt,(DiskCovering.N28.Lower.B17.FanSpan.visit_rotate h17 a j).trans (Equiv.apply_symm_apply _ _)⟩

/-- Choose the smaller angular arc in the actual increasing owner cycle.
The complementary footprint estimate bounds its number of edges. -/
theorem choose (hn : NormalizedCover d upperRadius) (h17 : C.count=17) {a b : Fin C.count}
    (adj : VoronoiAdjacent d (C.owner a) (C.owner b)) :
    (∃ n,0<n ∧ n≤4 ∧ visit a n=b ∧ turn a n≤3/5) ∨
    (∃ n,0<n ∧ n≤4 ∧ visit b n=a ∧ turn b n≤3/5) :=by
  obtain ⟨n,len,at'⟩:=to_endpoint h17 a b
  have pos : 0<n:=by
    by_contra! none
    have eq:n=0:=by omega
    subst n
    exact adj.1 (congrArg C.owner at')
  let k:=17-n
  have sum:n+k=17:=by dsimp [k]; omega
  have back:visit b k=a :=by
    rw [←at']; unfold visit
    rw [←Function.iterate_add_apply,Nat.add_comm k n,sum]
    exact return_to_start h17 a
  have full:=turn_all hn h17 a
  rw [←sum,DiskCovering.N28.Lower.B17.RadialArc.split_turn,at'] at full
  have bound (x : Fin C.count) (m : Nat) : turn x m≤m*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap :=
    (Finset.sum_le_sum (s:=Finset.range m) (fun j _=>(gap hn (visit x j)).2)).trans_eq (by simp)
  have few {j : Nat} (cost : 2*Real.pi-3/5≤j*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap) : 13≤j :=by
    by_contra! low
    have z:(j:ℝ)≤12:=by exact_mod_cast (show j≤12 by omega)
    have p:0≤DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap:=by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap; positivity
    have c:=mul_le_mul_of_nonneg_right z p
    unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at cost c
    linarith only [c,cost,Real.pi_gt_three]
  by_cases small:turn a n≤Real.pi
  · have x:=DiskCovering.N28.Lower.B17.RadialArc.short_turn hn small (at'.symm ▸ adj)
    have k13:=few (j:=k) (by linarith only [full,x,bound b k])
    exact Or.inl ⟨n,pos,by omega,at',x⟩
  · have x:=DiskCovering.N28.Lower.B17.RadialArc.short_turn hn (show turn b k≤Real.pi by linarith only [full,le_of_not_ge small]) (back.symm ▸ adj.symm)
    have n13:=few (j:=n) (by linarith only [full,x,bound a n])
    exact Or.inr ⟨k,by omega,by omega,back,x⟩

open B16.OwnerCaps (radiusCell fee edge visits energy maxTurn)
open B16.OwnerCaps.Radial (cell_for polar_edge pair_polar footprint_edge A_hi rad)
open B16.OwnerCaps.Radial.Grid (Cell r ang upperA)
open DiskCovering.N28.Lower.B17.RadialArc (outlay bill split_bill)
open Classification.OwnerEarPairs (Near Consecutive consecutive)
open Classification.ActualCentral (OwnerFace)

theorem price_path (hn : NormalizedCover d upperRadius) (b : Fin C.count) (n : Nat) (sz : n≤14) :
    (V n (radiusCell hn b):ℝ)≤fee b n-12*turn b n+(V 0 (radiusCell hn (visit b n)):ℝ) :=by
  let s j:=radiusCell hn (visit b j)
  have cash:=chain sz s
  have h (j : Nat) :
      (energy (s j) (s (j+1)) (ang (s j)+ang (s (j+1))) 12:ℝ)≤
        ownerCost C (visit b j)-12*delta C (visit b j) :=by
    let i:=visit b j
    have l:=(cell_for C hn i).choose_spec
    have k:=(cell_for C hn (C.next i)).choose_spec
    obtain ⟨u,p,q⟩:=polar_edge hn i
    have value:=congrArg (·/2) (pair_polar p q).1
    change ownerCost C i=rad C i*rad C (C.next i)*Real.sin (delta C i)/2 at value
    change _≤ownerCost C i-12*delta C i
    rw [value]
    have g:=gap hn i
    have next : visit b (j+1) = C.next i := visit_succ b j
    have k' : (r (s (j+1)) : ℝ) ≤ rad C (C.next i) := by
      change (r (radiusCell hn (visit b (j+1))) : ℝ) ≤ _
      rw [next]
      exact k.1
    apply B16.OwnerCaps.term _ _ l.1 k' g.1
    · push_cast;simpa [s,radiusCell,i,visit_succ] using (footprint_edge hn i).trans (add_le_add l.2.2 k.2.2)
    · unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at g;linarith only [g.2,Real.pi_gt_three,Real.pi_lt_d2]
  have z:=Finset.sum_le_sum (s:=Finset.range n) (fun j _=>h j)
  have cash': (V n (s 0):ℝ)≤(∑ j∈Finset.range n,(energy (s j) (s (j+1)) (ang (s j)+ang (s (j+1))) 12:ℝ))+
      (V 0 (s n):ℝ):=by exact_mod_cast cash
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at z
  exact cash'.trans (add_le_add z le_rfl)

theorem price_chord (hn : NormalizedCover d upperRadius) (a : Fin C.count) {n : Nat}
    (small : turn a n≤3/5) (ch : sqDist (point (d (C.owner a))) (point (d (C.owner (visit a n))))≤4) :
    (V 0 (radiusCell hn a):ℝ)+V 0 (radiusCell hn (visit a n))≤edge a n-12*turn a n :=by
  let i:=radiusCell hn a;let j:=radiusCell hn (visit a n)
  let θ:=turn a n
  have θ₀ : 0≤θ:=Finset.sum_nonneg fun v _=>(gap hn _).1
  have θ₁ : θ≤Real.pi:=by change θ≤3/5 at small;linarith only [small,Real.pi_gt_three]
  obtain ⟨u,at'⟩:=phase hn a
  have p:=at' 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at p
  have q:=at' n
  have hdist:=Geometry.Wheel.PolarChordDistance.sqDist_polar_halfangle p q (eta:=θ) (congrArg Real.cos (by dsimp [θ];ring))
  have geom : (rad C a+rad C (visit a n))*Real.sin (θ/2)≤2:=by
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [hdist,ch,mul_nonneg (sq_nonneg (rad C a-rad C (visit a n))) (sq_nonneg (Real.cos (θ/2)))]
  have l:=(cell_for C hn a).choose_spec.1
  have k:=(cell_for C hn (visit a n)).choose_spec.1
  have bound : θ≤(maxTurn i j:ℝ):=B16.OwnerCaps.angle l k θ₀ θ₁ geom
  have term:=B16.OwnerCaps.term 12 (maxTurn i j) l k θ₀ bound θ₁
  have v:=congrArg (·/2) (pair_polar p q).1
  change edge a n=rad C a*rad C (visit a n)*Real.sin θ/2 at v
  rw [v]
  change (energy i j (maxTurn i j) 12 : ℝ) ≤
    rad C a * rad C (visit a n) * Real.sin θ / 2 - 12 * θ at term
  exact (by exact_mod_cast end_cash i j : (V 0 i:ℝ)+V 0 j≤(energy i j (maxTurn i j) 12:ℝ)).trans term

theorem bill_all (hn : NormalizedCover d upperRadius) (h : C.count=17) (a : Fin C.count) :
    outlay a 17=∑ f : VoronoiFace d,paidFace C upperRadius f:=by
  rw [sum_paid C hn (by norm_num [upperRadius,upperRadiusQ]),outlay,←Fin.sum_univ_eq_sum_range]
  simp only [bill,visit_succ,visit_rotate h a]
  exact (rotate h a).sum_comp
    (fun k => edgePrice upperRadius (d (C.owner k)) (d (C.owner (C.next k))))

theorem retained (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count) (m : Size)
    (adj : VoronoiAdjacent d (C.owner a) (C.owner (visit a (width m)))) (small : turn a (width m)≤3/5) : False :=by
  let w:=width m
  let b:=visit a w
  let n:=14-m.val
  have sum : w+n=17:=by dsimp [n,w,width]; have:=m.isLt;omega
  have back:visit b n=a:=by change visit (visit a w) n=a; rw [visits,sum,return_to_start h17 a]
  obtain ⟨F,_,num,init⟩:=fill h17 hn a m adj
  have face37 : Fintype.card (VoronoiFace d)=37:=by
    rw [Fintype.card_coe]
    have z:=Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ]);omega
  have size : Fᶜ.card≤35-m.val:=by rw [Finset.card_compl,face37];dsimp [w,width] at *;omega
  have rest:=Finset.sum_le_sum (s:=Fᶜ) (fun f _=>paidFace_le_of_count C hn
    (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ]) (Or.inr (Or.inl h17)) f)
  simp only [Finset.sum_const,nsmul_eq_mul] at rest
  have pay:=mul_le_mul_of_nonneg_right (show (Fᶜ.card:ℝ)≤((35-m.val:Nat):ℝ) by exact_mod_cast size)
    (show 0≤Minimality.OwnerEdgeTax.A by unfold Minimality.OwnerEdgeTax.A;positivity)
  have cap:=mul_le_mul_of_nonneg_left A_hi (show 0≤((35-m.val:Nat):ℝ) by positivity)
  have ledger:=Finset.sum_add_sum_compl F (paidFace C upperRadius)
  rw [←bill_all hn h17 a,receipt h17 hn a m F init] at ledger
  change outlay a w-edge a w+_=outlay a 17 at ledger
  have edges:=split_bill a w n
  have tot:=DiskCovering.N28.Lower.B17.RadialArc.split_turn a w n
  rw [sum] at edges tot
  rw [DiskCovering.N28.Lower.B17.FanSpan.turn_all hn h17 a] at tot
  have pure : fee b n≤outlay b n:=by
    apply Finset.sum_le_sum
    intro j _
    change ownerCost C (visit b j)≤bill b j
    simp only [bill,visit_succ,edgePrice,ownerCost]
    exact le_add_of_nonneg_right (le_max_left _ _)
  have paths:=price_path hn b n (by dsimp only [n];omega)
  rw [back] at paths
  have cut:=price_chord hn a small (Minimality.ThreeChain.scaled_adjacent hn adj)
  have amount' := (Rat.cast_lt (K := ℝ)).2 (amount m (radiusCell hn b))
  push_cast at amount'
  change ((35-m.val : Nat) : ℝ)*(upperA : ℝ) <
    (V 0 (radiusCell hn b) : ℝ) + V n (radiusCell hn b) + 24*(3141592/10^6) at amount' 
  change _=turn a w+turn b n at tot
  change outlay a 17=outlay a w+outlay b n at edges
  change (V 0 (radiusCell hn a):ℝ)+V 0 (radiusCell hn b)≤edge a w-12*turn a w at cut
  linarith only [rest,pay,cap,ledger,edges,tot,pure,paths,cut,amount',Real.pi_gt_d6]

theorem near (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (f : VoronoiFace d)
    (a b : Fin C.count) (ne : a≠b) (left : C.owner a∈f.val) (right : C.owner b∈f.val) : Near C a b :=by
  have adj : VoronoiAdjacent d (C.owner a) (C.owner b):=
    ⟨C.owner_injective.ne ne,f.witness,f.witness_mem hn.no_three_collinear _ left,f.witness_mem hn.no_three_collinear _ right⟩
  have few {x y : Fin C.count} (h : VoronoiAdjacent d (C.owner x) (C.owner y))
      (v : ∃ n,0<n ∧ n≤4 ∧ visit x n=y ∧ turn x n≤3/5) : y=C.next x ∨ y=C.next (C.next x) :=by
    obtain ⟨n,pos,le,hit,small⟩:=v
    by_cases wide : 3≤n
    · let m:Size:=⟨n-3,by omega⟩
      have eq : width m=n:=by dsimp [width,m];omega
      exact (retained hn h17 x m (by rwa [eq,hit]) (by rwa [eq])).elim
    interval_cases n <;> first | omega | exact Or.inl hit.symm | exact Or.inr hit.symm
  rcases choose hn h17 adj with xy|yx
  · exact (few adj xy).elim Or.inl (fun h=>Or.inr (Or.inr (Or.inl h)))
  · exact (few adj.symm yx).elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inr (Or.inr (Or.inr h)))

theorem ears (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (f : OwnerFace d) :
    ∃ a,Consecutive C f a :=
  consecutive hn (by norm_num [upperRadius,upperRadiusQ]) (Or.inr (Or.inl h17)) f (near hn h17 f.val)
end
end DiskCovering.N28.Lower.B17.Several
