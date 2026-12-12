module

public import DiskCovering.N28.Lower.B18.OwnerCaps.Filling
public import DiskCovering.N28.Lower.Classification.OwnerEarPairs

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OwnerCaps
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open B16.OwnerCaps.RadialChain Classification.EarFanLedger Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerEarPairs
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

def outlay (a : Fin C.count) (n : Nat):=∑ i∈Finset.range n,bill a i

theorem split_bill (a : Fin C.count) (m n : Nat) :
    outlay a (m+n)=outlay a m+outlay (visit a m) n :=by
  have add (i j : Nat) : visit (visit a i) j=visit a (i+j) :=by
    simp only [visit,Nat.add_comm i j,Function.iterate_add_apply]
  simp only [outlay,bill,Finset.sum_range_add,add,Nat.add_assoc]

theorem bill_all (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (a : Fin C.count) :
    outlay a 18=∑ f : VoronoiFace d,paidFace C upperRadius f:=by
  rw [sum_paid C hn (by norm_num [upperRadius,upperRadiusQ]),outlay,←Fin.sum_univ_eq_sum_range]
  simp only [bill,visit_succ,OneEar.Subfan.visit_eq h18 a]
  exact (DiskCovering.N28.Lower.B18.FourFan.rotate h18 a).sum_comp (fun i=>edgePrice upperRadius (d (C.owner i)) (d (C.owner (C.next i))))

theorem lower (hn : NormalizedCover d upperRadius) (a : Fin C.count) (n : Nat) :
    (389/50:ℝ)*turn a n-(n:ℝ)/5≤outlay a n :=by
  have h:=Finset.sum_le_sum (s:=Finset.range n) (fun i _=>edge_support C hn (visit a i))
  simpa only [turn,outlay,bill,visit_succ,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,div_eq_mul_inv,one_mul] using h

/-- The complementary faces pay every retained original edge, with the
shared closing chord counted in its original orientation. -/
theorem too_many (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (a : Fin C.count) (m : Size)
    (adj : VoronoiAdjacent d (C.owner a) (C.owner (visit a (width m)))) (small : turn a (width m)≤3/5) : False :=by
  let w:=width m
  let n:=18-w
  let b:=visit a w
  have sum : w+n=18:=by dsimp [n,w,width];have:=m.isLt;omega
  obtain ⟨F,_,num,init⟩:=fill h18 hn a m adj
  have face36 : Fintype.card (VoronoiFace d)=36:=by
    rw [Fintype.card_coe]
    have h:=Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ]);omega
  have size : Fᶜ.card≤37-w:=by rw [Finset.card_compl,face36];dsimp [w,width] at *;omega
  have rest:=Finset.sum_le_sum (s:=Fᶜ) (fun f _=>paidFace_le_of_count C hn
    (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ]) (Or.inr (Or.inr h18)) f)
  simp only [Finset.sum_const,nsmul_eq_mul] at rest
  have pay:=mul_le_mul_of_nonneg_right (show (Fᶜ.card:ℝ)≤((37-w:Nat):ℝ) by exact_mod_cast size)
    (show 0≤Minimality.OwnerEdgeTax.A by unfold Minimality.OwnerEdgeTax.A;positivity)
  have capped:=mul_le_mul_of_nonneg_left B16.OwnerCaps.Radial.A_hi (show 0≤((37-w:Nat):ℝ) by positivity)
  have ledger:=Finset.sum_add_sum_compl F (paidFace C upperRadius)
  rw [←bill_all hn h18 a,receipt h18 hn a m F init] at ledger
  change outlay a w-cross (node a 0) (node a w)/2+_=outlay a 18 at ledger
  have edges:=split_bill a w n
  have turns:=split_turn a w n
  rw [sum] at edges turns
  rw [all_turn hn h18 a] at turns
  have c:=cut_price hn a w small
  have ordinary:=lower hn b n
  change outlay a 18=outlay a w+outlay b n at edges
  change 2*Real.pi=turn a w+turn b n at turns
  have h : 2*Real.pi*(389/50)-(n:ℝ)/5-7/5≤((37-w:Nat):ℝ)*(B16.OwnerCaps.Radial.Grid.upperA:ℝ):=by
    linarith only [ledger,edges,turns,rest,pay,capped,c,ordinary]
  fin_cases m <;> norm_num [n,w,width,B16.OwnerCaps.Radial.Grid.upperA] at h <;> linarith only [h,Real.pi_gt_d6]

theorem near (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (f : VoronoiFace d)
    (a b : Fin C.count) (ne : a≠b) (left : C.owner a∈f.val) (right : C.owner b∈f.val) : Near C a b :=by
  have adj : VoronoiAdjacent d (C.owner a) (C.owner b):=
    ⟨C.owner_injective.ne ne,f.witness,f.witness_mem hn.no_three_collinear _ left,f.witness_mem hn.no_three_collinear _ right⟩
  have few {x y : Fin C.count} (h : VoronoiAdjacent d (C.owner x) (C.owner y))
      (v : ∃ n,0<n ∧ n≤5 ∧ visit x n=y ∧ turn x n≤3/5) : y=C.next x ∨ y=C.next (C.next x) :=by
    obtain ⟨n,pos,le,hit,small⟩:=v
    by_cases wide : 3≤n
    · let m:Size:=⟨n-3,by omega⟩
      have eq : width m=n:=by dsimp [width,m];omega
      exact (too_many hn h18 x m (by rwa [eq,hit]) (by rwa [eq])).elim
    interval_cases n <;> first | omega | exact Or.inl hit.symm | exact Or.inr hit.symm
  rcases choose hn h18 adj with xy|yx
  · exact (few adj xy).elim Or.inl (fun h=>Or.inr (Or.inr (Or.inl h)))
  · exact (few adj.symm yx).elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inr (Or.inr (Or.inr h)))

theorem ears (hn : NormalizedCover d upperRadius) (h18 : C.count=18) (f : OwnerFace d) :
    ∃ a,Consecutive C f a :=
  consecutive hn (by norm_num [upperRadius,upperRadiusQ]) (Or.inr (Or.inr h18)) f (near hn h18 f.val)
end
end DiskCovering.N28.Lower.B18.OwnerCaps
