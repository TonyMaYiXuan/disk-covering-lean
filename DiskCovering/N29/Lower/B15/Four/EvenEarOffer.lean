module

public import Mathlib.Data.Nat.Notation
public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N29.Lower.B15.Four.Add300Exit
meta import DiskCovering.N29.Lower.B15.Four.Add300Exit

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.EvenEar
def fees : Vector ℕ 106:=#v[3768473,6231527,6280788,31637569,30591133,26798030,642611,342611,342611,6231527,4532020,6280788,342611,642611,342611,342611,342611,642611,31403941,30591133,26798030,642611,342611,342611,30591133,14162562,18842365,342611,342611,342611,342611,342611,642611,14162562,20960591,12142857,342611,342611,342611,20960591,13029557,12142857,342611,642611,342611,342611,342611,642611,13029557,20960591,12142857,342611,342611,342611,20960591,14162562,12142857,342611,642611,342611,342611,342611,642611,14162562,30591133,18842365,342611,342611,342611,342611,342611,342611,342611,642611,342611,17586207,13596059,10197044,642611,642611,10197044,13596059,17586207,18842365,642611,642611,15492611,26169155,26059113,16183435,642611,642611,15882563,26059113,26059113,15320502,642611,642611,15623481,26059113,26999797,15492611,642611,642611,18842365,78177340]
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.EvenEar

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.EvenEar
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement centers inside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (gAt table)
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.Energy DiskCovering.Energy.Graph
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain (low scale)
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.Net (mask mode ordered_phases whole_circle)
open scoped BigOperators Classical
abbrev Bond:=Fin 106
def edge (e : Bond):K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.Node×K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.Node:=if h : e.val<105 then K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.edge (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.table (gAt 59)) ⟨e.val,h⟩
  else (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.site (inside 0),K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.site (inside 2))
def capCoin (e : Bond):ℤ:=((4*fees.get e*scale):ℕ)
def money (e : Bond):ℤ:=if e.val<105 then capCoin e else ((fees.get e*scale):ℕ)
def input:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.graph edge money)
def result:=(DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=65) K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.pivots input).getD #[]
def limit:ℚ:=(∑ e : Bond,(capCoin e:ℚ))*Root.cap^2
def cert : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 65 where
  boundary:=15
  pivots:=K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.pivots
  input:=input
  output:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.graph K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.boundary (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.keep result))
def checked:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 50 cert && decide (
  (∀ j,K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.row ((K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.table (gAt 59)).get j)∈centers (gAt 59)) ∧
  (∀ p,0≤K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.keep result p) ∧ ∀ u v : O,limit+1≤∑ p : K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.Pair,
      2*(K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.keep result p:ℚ)*low (mode p) (mask p u) (mask p v))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem first : checked=true:=by native_decide

theorem spent {r : ℝ} (U : Placement (gAt 59) r) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (short : sqDist (U.center (inside 0)) (U.center (inside 2))≤(2*r)^2) : False:=by
  obtain ⟨schur,test⟩:=Bool.and_eq_true_iff.mp first
  obtain ⟨rows,positive,coeff⟩:=of_decide_eq_true test
  obtain ⟨z,qa,sites,rods⟩:=K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.physical U _ rows
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at schur
  have cut:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound cert schur z z (fun _ _=>rfl)
  have net : weightedEnergy K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.boundary (fun p=>(K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.keep result p:ℝ)) z≤weightedEnergy edge (fun e=>(money e:ℝ)) z:=by
    simpa only [cert,input,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.graph_cast,networkEnergy_edgeNetwork] using cut
  have localCost (e : Bond) : (money e:ℝ)*sqDist (z (edge e).1) (z (edge e).2)≤(capCoin e:ℝ)*r^2:=by
    by_cases leg : e.val<105
    · simp only [money,ite_eq_left leg,edge,dite_eq_left leg]
      exact mul_le_mul_of_nonneg_left (rods ⟨e.val,leg⟩) (by unfold capCoin;positivity)
    · have h:=mul_le_mul_of_nonneg_left short (by positivity : 0≤((fees.get e*scale:ℕ):ℝ))
      simp only [money,ite_eq_right leg,edge,dite_eq_right leg,sites,capCoin,Int.cast_natCast]
      push_cast at h ⊢
      convert h using 1; ring
  have pay : weightedEnergy edge (fun e=>(money e:ℝ)) z≤(limit:ℝ):=by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    exact (localCost e).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr cap 2) (by unfold capCoin;positivity))
  have upper:=net.trans pay
  change (∑ p : K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.Pair,(K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.keep result p:ℝ)*sqDist (z (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor p.1)) (z (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor p.2)))≤_ at upper
  simp only [qa] at upper
  obtain ⟨phase,p⟩:=ordered_phases U.order
  have lower:=whole_circle _ limit positive (fun p hp=>by simp [K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.keep,hp]) coeff U.order.degree_one
    (fun i=>⟨U.order.nonnegative i,U.order.capped i⟩) U.anchor p
  exact lower.not_ge upper

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.EvenEar
