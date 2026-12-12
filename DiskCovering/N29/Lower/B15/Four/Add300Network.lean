module

public import DiskCovering.N29.Lower.B15.Four.Data
public import DiskCovering.N29.Lower.B15.Four.ShortcutExit
meta import DiskCovering.N29.Lower.B15.Four.ShortcutExit

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Add300
def cells : Vector Triple 41:=#v[(0,1,10),(0,1,15),(0,9,10),(0,9,14),(0,14,15),(1,2,10),(1,2,17),(1,15,16),(1,16,17),(2,3,11),(2,3,18),(2,10,11),(2,17,18),(3,4,11),(3,4,20),(3,18,19),(3,19,20),(4,5,11),(4,5,21),(4,20,21),(5,6,12),(5,6,23),(5,11,12),(5,21,22),(5,22,23),(6,7,12),(6,7,24),(6,23,24),(7,8,12),(7,8,26),(7,24,25),(7,25,26),(8,9,13),(8,9,27),(8,12,13),(8,26,27),(9,10,13),(9,14,28),(9,27,28),(10,11,12),(10,12,13)]
def fees : Vector ℕ 153:=#v[2291105,3616352,3099730,2841420,5424528,4649596,3099730,7749326,7232704,3358041,7232704,6716083,2100180,2482031,3099730,3874663,4907907,5166217,6716083,6716083,8265948,4391285,4391285,2291105,3436658,2482031,4391285,6716083,4391285,6300539,6199461,7232704,9299191,9040881,8524259,9040881,7232704,5424528,5424528,3818509,2672956,3818509,4391285,3099730,4391285,4200359,4773136,2482031,4009434,2482031,5523750,2863881,5536837,5727763,3358041,6491465,6682390,2672956,2482031,2482031,5424528,2353178,4649596,8782570,3358041,8265948,12657233,8018868,9040881,7446092,7446092,4391285,9557502,3054807,9815813,2841420,3874663,3099730,3099730,5166217,4391285,2100180,2291105,2291105,3616352,5941150,6974394,5620391,4132974,6716083,3874663,5424528,2291105,3627583,2482031,4582210,2672956,3245732,3054807,5536837,8209793,8973495,4200359,5166217,1718329,4200359,3874663,3627583,5918688,6457772,2100180,7232704,8007637,2863881,6682390,6682390,3874663,3616352,4200359,3616352,3627583,3358041,2863881,18600291,16273585,13432165,6974394,6974394,15625095,16610512,16992363,14319407,7749326,7491015,12664267,19373315,18137916,12982929,9557502,10074124,12792004,19505092,15498652,12915544,6716083,6716083,16015274,16228661,19092543,14391403,9299191,9299191,12601078]
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Add300

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Add300
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (gAt)
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.Energy DiskCovering.Energy.Graph
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain (low scale)
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.Net (mask mode ordered_phases whole_circle)
open scoped Classical BigOperators
def edge := DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.edgeOf cells.get
def money (e : Edge) : ℤ:=((fees.get e*scale):ℕ)
def input:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.graph edge money)
def terminal:=(DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=85) DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.pivots input).getD #[]
def limit:ℚ:=(∑ e : Edge,(money e:ℚ))*Root.cap^2
def cert : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 85 where
  boundary:=15
  pivots:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.pivots
  input:=input
  output:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.graph boundary (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep terminal))
def checked := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 70 cert && decide (
    (∀ p,0≤DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep terminal p) ∧ ∀ u v : O,limit+1≤∑ p : BoundaryPair,
      2*(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep terminal p:ℚ)*low (mode p) (mask p u) (mask p v))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem first : checked=true:=by native_decide

theorem atlas : ∀ i : H,(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.central (cells.get i) ∨ DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.outer (cells.get i)) ∧
    (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.central (cells.get i) → (verts (cells.get i)).image (fun j=>DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.back 0 (coreAt j))
        ∈Index.Supplement.cells 300):=by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
theorem exclude {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ))
    (src : ∀ j,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.central (cells.get j) → (verts (cells.get j)).image (fun i=>C.label (coreAt i))∈onBlock D.labels.1 Q) : False:=by
  obtain ⟨b,scalars⟩:=Bool.and_eq_true_iff.mp first
  obtain ⟨positive,pos⟩:=of_decide_eq_true scalars
  obtain ⟨z,qa,_,rods⟩:=physical_cloud C cells.get (fun j=>cell_input C M _ (src j) (atlas j).1)
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at b
  have cut:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound cert b z z (fun _ _=>rfl)
  have priced : weightedEnergy boundary (fun p=>(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep terminal p:ℝ)) z≤weightedEnergy edge (fun e=>(money e:ℝ)) z:=by
    simpa only [cert,input,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.graph_cast,networkEnergy_edgeNetwork] using cut
  have rods' : weightedEnergy edge (fun e=>(money e:ℝ)) z≤(limit:ℝ):=by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e _=>mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ M.covering.1 cap 2))
      (by unfold money;positivity)
  have high:=priced.trans rods'
  change (∑ p : BoundaryPair,(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep terminal p:ℝ)*sqDist (z (anchorId p.1)) (z (anchorId p.2)))≤_ at high
  simp only [qa] at high
  obtain ⟨b,phase⟩:=ordered_phases U.order
  have lower:=whole_circle (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep terminal) limit positive (fun p hp=>by simp [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep,hp]) pos
    U.order.degree_one (fun i=>⟨U.order.nonnegative i,U.order.capped i⟩) U.anchor phase
  exact lower.not_ge high

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Add300
