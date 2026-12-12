module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.All.Ear10AllBank
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.All.Ear11AllBank
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.All.Ear10AllBank
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.All.Ear11AllBank

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart Rings.RingMesh Unmarked.ZeroTaxPhysical
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile B16.TwoFiveStars

def geometry {k : Nat} [NeZero k] (r : Price):=decide
  (genuine (k:=k) r ∧ DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch.labeled r k)
def plain {k : Nat} [NeZero k] (r : Price):=decide (r.tip=0 ∧ r.baseTax=0 ∧ r.collarTax=0) && geometry (k:=k) r

def fits {k : Nat} [NeZero k] (w : Code k) (r : Price):=
  decide (w.ear=r.word.ear ∧ ∀j : Fin k,w.step j=r.word.step j)

def accepts {k : Nat} [NeZero k] (cs : List Price) (w : Code k):=cs.any (fits w)

set_option maxRecDepth 30000 in
theorem ten_words : Certificates.Ten.All.Ear10AllBank.bank.val.length=32 ∧ Certificates.Ten.All.Ear10AllBank.bank.val.all (plain (k:=10))=true:=by native_decide
set_option maxRecDepth 30000 in
theorem eleven_words : Certificates.Eleven.All.Ear11AllBank.bank.val.length=325 ∧ Certificates.Eleven.All.Ear11AllBank.bank.val.all (plain (k:=11))=true:=by native_decide

theorem same {k : Nat} [NeZero k] {w : Code k} {r : Price} (on : fits w r=true) : w=r.word:=by
  obtain ⟨ear,step⟩:=of_decide_eq_true on
  have equal (v : Code k) (h:w.ear=v.ear) (s:∀j,w.step j=v.step j) : w=v:=by
    cases w;cases v
    exact congrArg₂ Rings.RingMesh.Code.mk (funext s) h
  exact equal _ ear step

noncomputable section
open scoped BigOperators
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm whole in
theorem forbidden (sz : k=10 ∨ k=11) (S : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (cs : {xs : List Price // xs.all (check k)=true}) (free : cs.val.all (plain (k:=k))=true)
    (p : Motion k) (w : Code k) (net : Mesh M P hk hb p w) : accepts cs.val w=false:=by
  cases paid:accepts cs.val w with
  | false=>rfl
  | true=>
    obtain ⟨r,mem,matchWord⟩:=List.any_eq_true.mp paid
    have orig:=List.all_eq_true.mp cs.property r mem
    obtain ⟨zero,faces⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp free r mem)
    obtain ⟨tip,b,h⟩:=of_decide_eq_true zero
    obtain ⟨inside,ties⟩:=of_decide_eq_true faces
    have fund (fs : Finset M.diagram.Face) : 0≤∑f∈fs,tax M.diagram.rho f:=Finset.sum_nonneg fun f _=>
      tax_nonneg M.diagram.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f
    have chart:Mesh M P hk hb p r.word:=same matchWord ▸ net
    have noTip:trueTip M P hk hb p r:=by simp [trueTip,MarkedEarRows.Price.tipFaces,tip]
    exact (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit.excluded M P hk hb p r chart inside noTip sz hm whole S one low ties orig
      (by simpa [b] using fund (paidBase M)) (by simpa [h] using fund (paidCollar M P))).elim

include hm whole in
theorem original (S : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5) (sz : k=10 ∨ k=11) :
    ∃p : Motion k,∃w : Code k,w.ear=some (0,0) ∧ Synchronized M P hk p whole w ∧ Mesh M P hk hb p w ∧
      (if k=10 then accepts Certificates.Ten.All.Ear10AllBank.bank.val w else accepts Certificates.Eleven.All.Ear11AllBank.bank.val w)=false:=by
  obtain ⟨p,w,tag,sync,net,_⟩:=Ears.EarOrigin.physical M P hk hm hb whole one
  refine ⟨p,w,tag,sync,net,?_⟩
  rcases sz with rfl|rfl
  · simpa only [ite_true] using forbidden M P hk hm hb whole (Or.inl rfl) S one low
      Certificates.Ten.All.Ear10AllBank.bank ten_words.2 p w net
  · simpa only [show ¬(11:Nat)=10 by decide,ite_false] using forbidden M P hk hm hb whole (Or.inr rfl) S one low
      Certificates.Eleven.All.Ear11AllBank.bank eleven_words.2 p w net

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords
