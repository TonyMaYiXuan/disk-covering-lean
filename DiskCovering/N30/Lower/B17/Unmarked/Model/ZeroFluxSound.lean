module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFluxMarket

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFlux
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DeepGeometry.Flux.DeepFlux B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.NinePath.Ring.Ledgers
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (C : Data M.diagram.center (originalBlock M.root))
variable (hk : C.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)
local notation "D" => M.diagram

theorem finite_turn (ss : List StarTerm) :
    (lowTurn ss:ℝ)≤((ss.map DeepGeometry.Flux.DeepFlux.StarTerm.angle).sum:ℝ)*(2*Real.pi):=by
  let k:=(ss.map DeepGeometry.Flux.DeepFlux.StarTerm.angle).sum
  by_cases sign:0≤k
  · have n:(0:ℝ)≤k:=by exact_mod_cast sign
    have pi:=mul_le_mul_of_nonneg_right Real.pi_gt_d6.le n
    simp only [lowTurn,show (ss.map DeepGeometry.Flux.DeepFlux.StarTerm.angle).sum=k from rfl,sign,ite_true,
      Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_ofScientific]
    linarith only [pi]
  · have n:(k:ℝ)≤0:=by exact_mod_cast le_of_not_ge sign
    have pi:=mul_le_mul_of_nonpos_right Real.pi_lt_d6.le n
    simp only [lowTurn,show (ss.map DeepGeometry.Flux.DeepFlux.StarTerm.angle).sum=k from rfl,sign,ite_false,
      Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_ofScientific]
    linarith only [pi]

theorem impossible (T : Chart M C hk two p) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q D) (ear : Bool) (flag : ears D=if ear then 1 else 0)
    (ss : List StarTerm) (physical : ∀s∈ss,closedStar M C hk two p s.vertex)
    (bank : Array B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) (rows : ∀f : FacePayment,f.ref<bank.size → B18.K9.Shell.Ears.NinePath.Ring.Faces.check (atPrice bank f)=true)
    (es : List FacePayment) (accepted : accepts bank ss p.model ear es=true) : False:=by
  obtain ⟨budget,rest⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨degrees,hloc⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨each,transfer⟩:=Bool.and_eq_true_iff.mp hloc
  obtain ⟨nodup,same,gap⟩:=of_decide_eq_true budget
  let R:=starring ss
  let value:=localValue M C hk two p R
  let length:=lengths M C hk two p
  have per (f : FacePayment) (hf:f∈es) :
      value f.tile+foldSum f.terms (cost length)≤((ceiling R f.tile*(atPrice bank f).fare:ℤ):ℝ)/1000000:=by
    have inTable:=List.all_eq_true.mp each _ hf
    obtain ⟨ref,ok⟩:=Bool.and_eq_true_iff.mp inTable
    have ht:f.tile∈tiles p.model:=same ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩)
    exact charge_face M C hk two p T R f _ (rows f (of_decide_eq_true ref)) ht ok
  have upper:=bounded_sum es _ _ per
  rw [add_sum,mapped_sum es DeepGeometry.Flux.DeepFlux.FacePayment.tile ⟨nodup,same⟩ value,←flat_sum es DeepGeometry.Flux.DeepFlux.FacePayment.terms length,
    balance_sound _ length transfer,add_zero,fare_sum] at upper
  have degreesAndStars (s : StarTerm) (h:s∈ss) := And.intro (physical s h)
    (of_decide_eq_true (List.all_eq_true.mp degrees _ h))
  have lower:=stars_income M C hk two p T ss degreesAndStars ear hm hb whole flag
  change (∑t∈tiles p.model,localValue M C hk two p (starring ss) t)≤(fullFare bank (starring ss) es:ℝ)/1000000 at upper
  have paid : (fullFare bank (starring ss) es:ℝ)/1000000<100000*(floor ear:ℝ)+(lowTurn ss:ℝ):=by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr gap
    push_cast at h
    exact h
  linarith only [lower,upper,paid,finite_turn ss]

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFlux
