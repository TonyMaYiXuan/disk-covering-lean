module

public import DiskCovering.N29.Lower.B15.K11.DispatchLight
public import DiskCovering.N29.Lower.B15.Four.Chains

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
open scoped BigOperators
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes rim cancel integral edgeValue triangle_bill cancel_sum boundary_value polygon)
def toCore (b : Bool) (s : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) (x : Fin 14) : Fin 14 :=
  if h:x.val<11 then DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (spin b s ⟨x.val,h⟩) else x
def toRing (b : Bool) (s : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) (x : Fin 14) : Fin 14 :=
  if h:x.val<11 then let j : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S := ⟨x.val,h⟩;DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (if b then s-j else j-s) else x
def act (f : Fin 14→Fin 14) (t : Tri) : Tri := (f t.1,f t.2.1,f t.2.2)
def cycle (t : Tri) : Tri := if t.1≤t.2.1 ∧ t.1≤t.2.2 then t else
  if t.2.1≤t.2.2 then (t.2.1,t.2.2,t.1) else (t.2.2,t.1,t.2.1)
def rawTriangle (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (j : Fin 15) : Tri := unpack (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.token i j)
def surface (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (b : Bool) (s : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) := List.ofFn (fun j : Fin 15=>
  let t:=act (toRing b s) (rawTriangle i j)
  let minus:=(orientation.getD i.val 0).toNat.testBit j.val
  cycle (if b != minus then (t.1,t.2.2,t.2.1) else t))
def coreOK (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) := decide (∀ b s,let fs:=surface i b s
  fs.length=15 ∧ fs.Nodup ∧ (∀ t∈fs,(nodes t).image (toCore b s)∈DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.source i) ∧
    cancel (fs.flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary++rim DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite true) []=[])
def bare (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) := ∀ t∈DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.source i,∃ a∈t,11≤a.val
instance (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) : Decidable (bare i) := by unfold bare;infer_instance
def ear (j : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) : Tri := (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite j,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (j+1),DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (j+2))
def dead (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (fs : List Tri) := ∃ j : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt i (j+1)=0 ∧ cycle (ear j)∈fs
instance (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (fs : List Tri) : Decidable (dead i fs) := by unfold dead;infer_instance
def rename (v : Fin 3) (x : Fin 14) : Fin 14 := if x.val<11 then x else ⟨11+v.val,by omega⟩
def selected (n : Responses.Wallet.Index) (v : Fin 3) := (named n).map (fun t=>cycle (act (rename v) t))
def rest (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) := fs.filter (fun t=>!(selected n v).contains t)
def traced (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) :=
  (rest fs n v).length+(named n).length=15 ∧
    cancel (((rest fs n v++selected n v).flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary)++rim DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite true) []=[]
instance (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) : Decidable (traced fs n v) := by unfold traced;infer_instance
def fits (id : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) : Prop :=
  word n=id ∧ kind n<6 ∧ (kind n=5 → bare i) ∧ (selected n v).Nodup ∧ (∀ t∈selected n v,t∈fs) ∧ traced fs n v
attribute [local irreducible] kind selected word in
instance (id : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (fs : List Tri) (n : Responses.Wallet.Index) (v : Fin 3) :
    Decidable (fits id i fs n v) := by
  unfold fits
  let _ : Decidable (kind n = 5 → bare i) := inferInstance
  let _ : Decidable (∀ t ∈ selected n v, t ∈ fs) := List.decidableBAll _ _
  infer_instance

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
