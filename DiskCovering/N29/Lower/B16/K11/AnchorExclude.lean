module

public import DiskCovering.N29.Lower.B16.K11.AnchorRows

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}
theorem excludes_of_nonnegative {i : Id} (live : (anchored i).isSome=true) (Z : Placed W (g i) b a)
    (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (paid : 0 ≤ value Z.z (form i)) : False:=by
  let w:=g i;let m:=matrixAt w
  have retainedHere:=directory_ok.2.1 i (Or.inr live)
  have radius:=radial Z hr cap (tiled i retainedHere)
  have row (t : Ticket) : (coin i t:ℝ)*value Z.z (term w m (item t))≤(coin i t:ℝ)*(cost w m (item t):ℝ):=by
    obtain ⟨leq,eq⟩:=paid_row live Z hr cap radius areas fees (item t) (addresses t).1
    cases h:equality (item t) with
    | true=>rw [eq h]
    | false=>
      have ht: t.val<200:=(addresses t).2.mp h
      let j:Fin 200:=⟨t.val,ht⟩
      have non:Int.ofNat 0≤coin i t:=of_decide_eq_true (List.all_eq_true.mp (signs i live) j (List.mem_finRange _))
      exact mul_le_mul_of_nonneg_left leq (by exact_mod_cast non)
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>row t)
  have top : (∑ t : Ticket,(coin i t:ℝ)*(cost w m (item t):ℝ))=(bill i:ℝ):=by
    simp only [bill,coin,w,m,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
  rw [top] at total
  have positive := paid
  change 0≤value Z.z (weight (-(unitPrice:ℚ)) chargeTerm++all fun t : Ticket=>weight (coin i t) (term w m (item t))) at positive
  simp only [value_append,value_weight,value_all,charge_val,Rat.cast_neg,Rat.cast_intCast] at positive
  have cashQ : bill i<(unitPrice:ℚ)*chargedFloor:=of_decide_eq_true (cash_paid i live)
  have cashR : (bill i:ℝ)<(unitPrice:ℝ)*(chargedFloor:ℝ):=by exact_mod_cast cashQ
  have cost:=mul_le_mul_of_nonneg_left (charged Z.order) (show (0:ℝ)≤unitPrice by norm_num [unitPrice])
  linarith only [cost,positive,cashR,total]

theorem excludes {i : Id} (live : (anchored i).isSome=true) (Z : Placed W (g i) b a)
    (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (paid : checked i=true) : False :=
  excludes_of_nonnegative live Z fees areas hr cap (nonnegative (L := form i) paid Z.z)

theorem excludes_first (Z : Placed W (g firstId) b a) (fees : Charges (g firstId) Z.z r)
    (areas : AreaWallet (g firstId) Z.z r) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) : False :=
  excludes_of_nonnegative first_schur.2.1 Z fees areas hr cap (first_production_nonnegative Z.z)
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
