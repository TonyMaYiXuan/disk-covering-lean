module

public import DiskCovering.N29.Lower.B15.Four.PortRim
public import DiskCovering.N29.Lower.B15.K10.ExtendedPortData
public import DiskCovering.N29.Lower.B15.AngularFourExit
meta import DiskCovering.N29.Lower.B15.K10.ExtendedPortData
meta import DiskCovering.N29.Lower.B15.AngularFourExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Extended
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten (CoreSite boundary graph shellId)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port (PortIndex Rod co den shellSite shellTerms witnessId)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id)
open Geometry.Basic (length)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient dist_orient)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev Disk := Fin 51
def field (i : Disk) (j : ℕ) := (data.getD (194*i.val+j) 0).toNat
def address (i : Disk) : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.Id := (field i 0 : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.Id)
def face (i : Disk) (j : Fin 16) := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.triple (address i) j
def flipped (i : Disk) (h : Fin 16) := (field i 1).testBit h.val
def faceAt (i : Disk) (h : Fin 16) : Finset CoreSite :=
  let f := face i h
  {f.1,f.2.1,f.2.2}
def labelAt (i : Disk) (e : Rod) : CoreSite :=
  let f := face i ⟨e.val/3,by omega⟩
  if e.val%3=0 then f.1 else if e.val%3=1 then f.2.1 else f.2.2
def rows (i : Disk) : List (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Triangle 14) := List.ofFn fun h : Fin 16 =>
  let f := face i h
  if flipped i h then (f.1,f.2.2,f.2.1) else f
def rodCost (i : Disk) (k : PortIndex) (e : Rod) := field i (2+48*k.val+e.val)
def mass (i : Disk) (k : PortIndex) := ∑ e, rodCost i k e
def bonds (i : Disk) (k : PortIndex) : Terms 30 := all fun e : Rod =>
  weight (rodCost i k e) (atom (.sq (co (labelAt i e)) (witnessId ⟨e.val/3,by omega⟩)))
def form (i : Disk) (k : PortIndex) : Terms 30 :=
  weight (den.get k) (bonds i k) ++ weight (-(mass i k:ℚ)) (shellTerms k) ++ atom (.scalar (shellSite 0) (shellSite 0))
def valid (i : Disk) : Bool :=
  decide ((rows i).length=16 ∧
    (∀ t∈rows i,∃ j,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.nodes t=faceAt i j) ∧
    DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.cancel ((rows i).flatMap DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary ++ DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.rim shellId true) []=[] ∧
    (∀ (h : Fin 16) (x : CoreSite), x∈faceAt i h → ∃ e : Rod, labelAt i e=x ∧ e.val/3=h.val) ∧
    ∀ k : PortIndex, 0 < mass i k ∧ DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.check (form i k)=true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem all_disks : ∀ i : Disk,valid i=true := by native_decide

theorem labelled (i : Disk) : Finset.univ.image (faceAt i)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph (address i) :=
  (of_decide_eq_true (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.correct_all (address i))).1

end
end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Extended
