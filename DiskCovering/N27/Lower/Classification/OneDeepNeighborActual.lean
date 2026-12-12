module

public import DiskCovering.N27.Lower.Classification.OneDeepNeighborPrices
public import DiskCovering.N27.Lower.Classification.Bundle04
public import DiskCovering.N27.Lower.Classification.Bundle07

@[expose] public section

/-! The true deep neighbors alone pay the harmonic star circle.  Every
other shell disk keeps its original endpoint, radial-circle and owner
responsibility, and receives the checked lower no-star price.  The final
three degree conclusions are conditional only on the actual support
assignment being injective, exactly as in the original mathematical
statement. -/
namespace DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting
open DiskCovering.N27.Root (upperRadius_pos)
open DiskCovering.N27.Lower.Classification.SupportAccounting
open scoped BigOperators

theorem paid_bound_varying {k b : ℕ} (owner : Fin k → Fin b)
    (next : Equiv.Perm (Fin k)) (eta common outer : Fin b → ℝ)
    (endpoint vertex price : Fin k → ℝ) (mass extra cO : ℝ) (hk : 0<k)
    (hbudget : Real.pi*mass≤direction owner eta common endpoint+
      (∑ o : Fin b,outer o)+(∑ i : Fin k,vertex i)+extra)
    (hpoint : ∀ i,contribution owner next eta common outer endpoint vertex i<
      (price i+price (next i))/2)
    (houter : ∀ o∉used owner,outer o≤cO) :
    Real.pi*mass<(∑ i : Fin k,price i)+((b : ℝ)-(used owner).card)*cO+extra := by
  have hs : (∑ i : Fin k,contribution owner next eta common outer endpoint vertex i)<
      ∑ i : Fin k,(price i+price (next i))/2 := by
    apply Finset.sum_lt_sum
    · exact fun i hi => (hpoint i).le
    · exact ⟨⟨0,hk⟩,Finset.mem_univ _,hpoint _⟩
  rw [contribution_sum,vertex_half_sum] at hs
  have hout : (∑ o∈Finset.univ\used owner,outer o)≤
      ((Finset.univ\used owner).card : ℝ)*cO := by
    calc
      _ ≤ ∑ _o∈Finset.univ\used owner,cO := Finset.sum_le_sum
        (fun o ho => houter o (Finset.mem_sdiff.mp ho).2)
      _ = _ := by simp
  have hsplit : (∑ o : Fin b,outer o)=
      (∑ o∈used owner,outer o)+∑ o∈Finset.univ\used owner,outer o := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    ring
  have hcard : ((Finset.univ\used owner).card : ℝ)+(used owner).card=b := by
    exact_mod_cast (show (Finset.univ\used owner).card+(used owner).card=b by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner)))
  have hcard' : ((Finset.univ\used owner).card : ℝ)=(b : ℝ)-(used owner).card := by linarith
  rw [hcard'] at hout
  rw [hsplit] at hbudget
  linarith only [hbudget,hs,hout]

end DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)
open DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.N27.Lower.Classification.OneDeepNeighborPrices
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Exact.Interval
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

def neighborVertex (r : Row) (j : Fin C.siteCount) : ℝ :=
  radialValue r.radial (length (C.scaledSite j))+
    if j∈C.deepNeighbors then (r.star : ℝ)*C.starMass r.linear r.quadratic j else 0

def neighborLimitAt (i : Fin 2) (j : Fin C.siteCount) : ℝ :=
  if j∈C.deepNeighbors then (neighborLimit i : ℝ) else (nonneighborLimit i : ℝ)

theorem neighbor_band (hdeep : C.blockDeep.card=1) :
    0≤length C.scaledDeep ∧ length C.scaledDeep≤(DiskCovering.N27.Lower.Classification.OneDeepPriceData.eccentricity : ℝ) := by
  exact ⟨length_nonneg _,by rw [eccentricity_cast]; exact C.scaledDeep_eccentricity hdeep⟩

theorem neighbor_endpoint_price (hdeep : C.blockDeep.card=1) (row : Fin 2)
    (i : Fin C.boundaryCycleOfBlock.length) (j : Fin C.siteCount)
    (hj : j∈C.interfaceShell)
    (hrod : sqDist (C.cycleSupportWitness i) (C.centers j)≤C.coveringRadius^2) :
    endpoint (C.priceOwnerRadius (C.cycleSupportOwner i)) (length (C.scaledSite j))+
      C.neighborVertex (original row) j+C.priceOwner (original row) (C.cycleSupportOwner i)<
        C.neighborLimitAt row j := by
  have ho := C.priceOwnerRadius_mem (C.cycleSupportOwner i)
  have ht : (DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.shellLower : ℝ)≤length (C.scaledSite j) := by
    rw [shellLower_cast]
    exact C.scaledShell_lower hj
  have hs := C.scaledShell_deep_distance_pos hdeep hj
  have htriangle := C.price_star_triangle j
  have hrods := C.price_two_rods i j hrod
  by_cases hn : j∈C.deepNeighbors
  · have hp := original_joint row ho ht (C.neighbor_band hdeep) hs htriangle hrods
    rw [original_value] at hp
    simpa only [neighborVertex,neighborLimitAt,ite_eq_left hn,priceOwner,starMass,
      priceStarDistance,length_sq,add_assoc] using hp
  · have hp := no_star_joint row ho ht (C.neighbor_band hdeep) hs htriangle hrods
    simpa only [neighborVertex,neighborLimitAt,ite_eq_right hn,add_zero,priceOwner] using hp

theorem neighbor_star_sum (hdeep : C.blockDeep.card=1) (f : Fin C.siteCount → ℝ) :
    (∑ i : Fin C.boundaryCycleOfBlock.length,
      if C.boundaryCycleOfBlock.vertex i∈C.deepNeighbors then f (C.boundaryCycleOfBlock.vertex i) else 0)=
      ∑ j∈C.deepNeighbors,f j := by
  rw [C.cycle_shell_sum (fun j => if j ∈ C.deepNeighbors then f j else 0), ← Finset.sum_filter]
  have he : C.interfaceShell.filter (fun j => j∈C.deepNeighbors)=C.deepNeighbors := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hj => ⟨C.oneDeep_neighbor_mem_shell hdeep hj,hj⟩⟩
  rw [he]

theorem neighbor_total_budget (hdeep : C.blockDeep.card=1) (row : Fin 2) :
    Real.pi*((original row).totalMass : ℝ)≤
      DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.direction C.cycleSupportOwner (fun _ => 0)
        C.physicalSupportCharge C.endpointHalfCharge+
      (∑ o : Fin C.owners.card,C.priceOwner (original row) o)+
      (∑ i : Fin C.boundaryCycleOfBlock.length,
        C.neighborVertex (original row) (C.boundaryCycleOfBlock.vertex i))+
      C.priceAuxiliary (original row) := by
  let r := original row
  have hr := original_analytic row
  obtain ⟨hlow,horder,hhigh,hq,hdensity,hp,hs⟩ := r.analytic_sound hr
  have hpR : (0 : ℝ)≤r.outer := by exact_mod_cast hp
  have hsR : (0 : ℝ)≤r.star := by exact_mod_cast hs
  have hdir := C.mixed_endpoint_budget (fun _ => 0) (by intro o ho; norm_num)
  have hout := mul_le_mul_of_nonneg_left C.outer_beta_budget hpR
  have hradial := C.oneDeep_radial_budget_auxiliary hdeep r hr
  have hstarBase : Real.pi≤∑ j∈C.deepNeighbors,C.starMass r.linear r.quadratic j := by
    apply C.oneDeep_neighborMass_budget hdeep r.linear r.quadratic r.high
    · exact_mod_cast hq
    · exact_mod_cast hlow.trans horder
    · rw [← length_sq C.scaledDeep]
      have hb := C.neighbor_band hdeep
      have hh : length C.scaledDeep≤(r.high : ℝ) := by
        change length C.scaledDeep ≤ (((original row).high : ℚ) : ℝ)
        rw [(original_band row).2]
        exact hb.2
      nlinarith [length_nonneg C.scaledDeep]
    · exact (r.analytic_density hr).le
  have hstar := mul_le_mul_of_nonneg_left hstarBase hsR
  have hownerEq : (∑ o : Fin C.owners.card,C.priceOwner r o)=
      (r.outer : ℝ)*(∑ o : Fin C.owners.card,
        beta DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius (C.priceOwnerRadius o))+
      ∑ o : Fin C.owners.card,radialValue r.radial (C.priceOwnerRadius o) := by
    simp only [priceOwner,ownerValue,outerRadius_cast,Finset.sum_add_distrib,Finset.mul_sum]
  have hvertexEq : (∑ i : Fin C.boundaryCycleOfBlock.length,
      C.neighborVertex r (C.boundaryCycleOfBlock.vertex i))=
      (∑ i : Fin C.boundaryCycleOfBlock.length,radialValue r.radial (C.priceShellRadius i))+
        (r.star : ℝ)*∑ j∈C.deepNeighbors,C.starMass r.linear r.quadratic j := by
    simp only [neighborVertex,Finset.sum_add_distrib,priceShellRadius]
    rw [C.neighbor_star_sum hdeep (fun j => (r.star : ℝ) * C.starMass r.linear r.quadratic j),
      Finset.mul_sum]
  change Real.pi*(r.totalMass : ℝ)≤_
  rw [hownerEq,hvertexEq]
  have hmass : (r.totalMass : ℝ)=1+(r.outer : ℝ)+r.star+r.radialMass := by
    simp only [OneDeepPriceData.Row.totalMass,Rat.cast_add,Rat.cast_one]
  rw [hmass]
  change Real.pi≤DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.direction C.cycleSupportOwner (fun _ => 0)
    C.physicalSupportCharge C.endpointHalfCharge at hdir
  change (r.outer : ℝ)*Real.pi≤(r.outer : ℝ)*
    ∑ o : Fin C.owners.card,beta DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius (C.priceOwnerRadius o) at hout
  nlinarith only [hdir,hout,hradial,hstar]

theorem distinct_support_multiplicity
    (hinj : Function.Injective C.cycleSupportOwner) (i : Fin C.boundaryCycleOfBlock.length) :
    DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner (C.cycleSupportOwner i)=1 := by
  have he : Finset.univ.filter (fun j => C.cycleSupportOwner j=C.cycleSupportOwner i)={i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hinj.eq_iff,Finset.mem_singleton]
  simp only [DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity,he,Finset.card_singleton]

theorem neighbor_edge_price (hdeep : C.blockDeep.card=1)
    (hinj : Function.Injective C.cycleSupportOwner) (row : Fin 2)
    (i : Fin C.boundaryCycleOfBlock.length) :
    DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution C.cycleSupportOwner
      (finRotate C.boundaryCycleOfBlock.length) (fun _ => 0)
      C.physicalSupportCharge (C.priceOwner (original row)) C.endpointHalfCharge
      (fun j => C.neighborVertex (original row) (C.boundaryCycleOfBlock.vertex j)) i<
      (C.neighborLimitAt row (C.boundaryCycleOfBlock.vertex i)+
        C.neighborLimitAt row (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))/2 := by
  have hshell := C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)
  have h0 := C.neighbor_endpoint_price hdeep row i _ hshell.1 (C.cycleSupport_three_rods i).1
  have h1 := C.neighbor_endpoint_price hdeep row i _ hshell.2 (C.cycleSupport_three_rods i).2.1
  rw [C.price_endpoint_identity] at h0 h1
  simp only [DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.contribution,zero_mul,sub_zero,one_mul,zero_add,
    C.distinct_support_multiplicity hinj,Nat.cast_one,div_one,endpointHalfCharge]
  linarith

theorem neighbor_limit_sum (hdeep : C.blockDeep.card=1) (row : Fin 2) :
    (∑ i : Fin C.boundaryCycleOfBlock.length,C.neighborLimitAt row (C.boundaryCycleOfBlock.vertex i))=
      (C.deepNeighbors.card : ℝ)*neighborLimit row+
        ((C.interfaceShell.card : ℝ)-C.deepNeighbors.card)*nonneighborLimit row := by
  have hlocal (j : Fin C.siteCount) : C.neighborLimitAt row j=
      (nonneighborLimit row : ℝ)+
        if j∈C.deepNeighbors then (neighborLimit row : ℝ)-nonneighborLimit row else 0 := by
    unfold neighborLimitAt
    split_ifs <;> ring
  simp_rw [hlocal]
  rw [Finset.sum_add_distrib, C.neighbor_star_sum hdeep
    (fun _ => (neighborLimit row : ℝ) - nonneighborLimit row)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← C.interfaceShell_card_eq_cycle_length]
  ring

theorem neighbor_auxiliary_price (row : Fin 2) :
    C.priceAuxiliary (original row)≤(C.outsideBlock.card : ℝ)*auxiliaryLimit row := by
  calc
    _ ≤ ∑ _j∈C.outsideBlock,(auxiliaryLimit row : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply DiskCovering.N27.Lower.Classification.OneDeepNeighborPrices.auxiliary_price
      rw [scaledSite,length_scaled]
      exact div_pos (C.auxiliary_length_pos hj) DiskCovering.N27.Root.upperRadius_pos
    _ = _ := by simp

/-- The full actual scalar budget, valid for any shell and owner counts
with injective physical support and the same single deep site. -/
theorem neighbor_paid_bound (hdeep : C.blockDeep.card=1)
    (hinj : Function.Injective C.cycleSupportOwner) (row : Fin 2) :
    Real.pi*((original row).totalMass : ℝ)<
      (total row C.owners.card C.interfaceShell.card C.deepNeighbors.card C.outsideBlock.card : ℝ) := by
  have hk : 0<C.boundaryCycleOfBlock.length := C.boundaryCycleOfBlock.length_pos
  have hpaid := DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.paid_bound_varying C.cycleSupportOwner
    (finRotate C.boundaryCycleOfBlock.length) (fun _ => 0) C.physicalSupportCharge
    (C.priceOwner (original row)) C.endpointHalfCharge
    (fun j => C.neighborVertex (original row) (C.boundaryCycleOfBlock.vertex j))
    (fun j => C.neighborLimitAt row (C.boundaryCycleOfBlock.vertex j))
    ((original row).totalMass : ℝ) (C.priceAuxiliary (original row)) (original row).outerLimit hk
    (C.neighbor_total_budget hdeep row) (C.neighbor_edge_price hdeep hinj row)
    (fun o ho => (DiskCovering.N27.Lower.Classification.OneDeepNeighborPrices.outer_price row (C.priceOwnerRadius_mem o)).le)
  have hused : (used C.cycleSupportOwner).card=C.interfaceShell.card := by
    rw [used,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
    exact C.interfaceShell_card_eq_cycle_length.symm
  rw [C.neighbor_limit_sum hdeep row,hused] at hpaid
  have haux := C.neighbor_auxiliary_price row
  unfold total
  push_cast
  linarith

theorem sixteen_nine_neighbor_degree_eight (hB : C.owners.card=16)
    (hk : C.interfaceShell.card=9) (hdeep : C.blockDeep.card=1)
    (haux : C.outsideBlock.card=0) (hinj : Function.Injective C.cycleSupportOwner) :
    8≤C.deepNeighbors.card := by
  by_contra hbad
  have hd : C.deepNeighbors.card≤7 := by omega
  have hc := (of_decide_eq_true budget_check).1 ⟨C.deepNeighbors.card,by omega⟩ hd
  have hpaid := C.neighbor_paid_bound hdeep hinj 0
  rw [hB,hk,haux] at hpaid
  have hm := (original 0).analytic_totalMass_pos (original_analytic 0)
  have hupper : (total 0 16 9 C.deepNeighbors.card 0 : ℝ)<
      Real.pi*((original 0).totalMass : ℝ) :=
    (by exact_mod_cast hc : (total 0 16 9 C.deepNeighbors.card 0 : ℝ)<
      (piLower : ℝ)*(original 0).totalMass).trans (mul_lt_mul_of_pos_right piLower_lt hm)
  exact lt_asymm hpaid hupper

theorem sixteen_nine_neighbor_degree_seven (hB : C.owners.card=16)
    (hk : C.interfaceShell.card=9) (hdeep : C.blockDeep.card=1)
    (haux : C.outsideBlock.card≤1) (hinj : Function.Injective C.cycleSupportOwner) :
    7≤C.deepNeighbors.card := by
  by_contra hbad
  have hd : C.deepNeighbors.card≤6 := by omega
  have hc := (of_decide_eq_true budget_check).2.1 ⟨C.deepNeighbors.card,by omega⟩ hd
  have hpaid := C.neighbor_paid_bound hdeep hinj 0
  rw [hB,hk] at hpaid
  have hauxR : (C.outsideBlock.card : ℝ)≤1 := by exact_mod_cast haux
  have hmono : (total 0 16 9 C.deepNeighbors.card C.outsideBlock.card : ℝ)≤
      total 0 16 9 C.deepNeighbors.card 1 := by
    have h := mul_le_mul_of_nonneg_right hauxR (nonnegative 0).2
    unfold total
    push_cast
    linarith
  have hm := (original 0).analytic_totalMass_pos (original_analytic 0)
  have hupper : (total 0 16 9 C.deepNeighbors.card 1 : ℝ)<
      Real.pi*((original 0).totalMass : ℝ) :=
    (by exact_mod_cast hc : (total 0 16 9 C.deepNeighbors.card 1 : ℝ)<
      (piLower : ℝ)*(original 0).totalMass).trans (mul_lt_mul_of_pos_right piLower_lt hm)
  exact lt_asymm (hpaid.trans_le hmono) hupper

theorem fifteen_ten_neighbor_degree_nine (hB : C.owners.card=15)
    (hk : C.interfaceShell.card=10) (hdeep : C.blockDeep.card=1)
    (haux : C.outsideBlock.card≤1) (hinj : Function.Injective C.cycleSupportOwner) :
    9≤C.deepNeighbors.card := by
  by_contra hbad
  have hd : C.deepNeighbors.card≤8 := by omega
  have hc := (of_decide_eq_true budget_check).2.2 ⟨C.deepNeighbors.card,by omega⟩ hd
  have hpaid := C.neighbor_paid_bound hdeep hinj 1
  rw [hB,hk] at hpaid
  have hauxR : (C.outsideBlock.card : ℝ)≤1 := by exact_mod_cast haux
  have hmono : (total 1 15 10 C.deepNeighbors.card C.outsideBlock.card : ℝ)≤
      total 1 15 10 C.deepNeighbors.card 1 := by
    have h := mul_le_mul_of_nonneg_right hauxR (nonnegative 1).2
    unfold total
    push_cast
    linarith
  have hm := (original 1).analytic_totalMass_pos (original_analytic 1)
  have hupper : (total 1 15 10 C.deepNeighbors.card 1 : ℝ)<
      Real.pi*((original 1).totalMass : ℝ) :=
    (by exact_mod_cast hc : (total 1 15 10 C.deepNeighbors.card 1 : ℝ)<
      (piLower : ℝ)*(original 1).totalMass).trans (mul_lt_mul_of_pos_right piLower_lt hm)
  exact lt_asymm (hpaid.trans_le hmono) hupper




end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
