module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxAccount
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxRows
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Charges

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.Geometry.Basic (length)
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog B18.K9.Shell.Ears.NinePath.Ring
open B18.K9.Shell.Ears.NinePath.Ring.Ledgers (Term balanced)
open scoped BigOperators

structure FacePayment where
  x : Site
  y : Site
  z : Site
  a : ℤ
  b : ℤ
  c : ℤ
  ref : ℕ
  deriving DecidableEq

structure Payment where
  model : Fin 1038
  flags : ℕ
  kx : K11.Star.ElevenLow.Key
  ky : K11.Star.ElevenLow.Key
  ax : ℤ
  ay : ℤ
  px : ℤ
  py : ℤ
  entries : List FacePayment
  deriving DecidableEq

def FacePayment.tile (f : FacePayment) : Tile:={f.x,f.y,f.z}
def FacePayment.terms (f : FacePayment) : List Term :=
  [⟨pair f.y.val f.z.val,f.a⟩,⟨pair f.x.val f.z.val,f.b⟩,⟨pair f.x.val f.y.val,f.c⟩]

def permit (P : Payment) (e : Bool) := if e then P.flags/2=1 else P.flags%2=1
instance (P : Payment) (e : Bool) : Decidable (permit P e):=by unfold permit;split <;> infer_instance

def corner (P : Payment) (i : Site) : ℤ :=
  if i=deepIndex 0 then P.ax else if i=deepIndex 1 then P.ay else if tip i then -54000 else 0

def rebound (P : Payment) (i : Site) : ℚ :=
  if i=deepIndex 0 then (P.px:ℚ)*(K11.Star.ElevenLow.coefficient P.kx:ℚ)/100000 else
  if i=deepIndex 1 then (P.py:ℚ)*(K11.Star.ElevenLow.coefficient P.ky:ℚ)/100000 else 0

def areaWeight (P : Payment) (t : Tile) : ℤ :=
  100000-(if deepIndex 0∈t then P.px else 0)-(if deepIndex 1∈t then P.py else 0)
def major (P : Payment) (f : FacePayment) := max 1 (areaWeight P f.tile)

def priceTable : Array B18.K9.Shell.Ears.NinePath.Ring.Faces.Row := Prices.bank.val.toArray
def quote (f : FacePayment) : B18.K9.Shell.Ears.NinePath.Ring.Faces.Row := priceTable.getD f.ref ⟨0,0,0,0,0,0,0,0⟩
theorem quote_checked (f : FacePayment) (inTable : f.ref<priceTable.size) : B18.K9.Shell.Ears.NinePath.Ring.Faces.check (quote f)=true:=by
  have mem : quote f∈Prices.bank.val:=by
    have valid : f.ref<Prices.bank.val.length:=by simpa only [priceTable,List.size_toArray] using inTable
    simp only [quote,priceTable,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_eq_getElem valid,Option.getD_some]
    exact List.getElem_mem _
  exact List.all_eq_true.mp Prices.bank.property _ mem

def admitted (P : Payment) (f : FacePayment) : Bool :=
  let r:=quote f;let h:ℚ:=major P f
  let side (i : Site) (s w k : ℤ) :=
    (corner P i:ℚ)≤h*(w:ℚ)/10000 ∧ (s:ℚ)+rebound P i≤h*(k:ℚ)/40000
  decide (f.ref<priceTable.size ∧ f.x≠f.y ∧ f.x≠f.z ∧ f.y≠f.z ∧
    side f.x f.a r.wx r.kx ∧ side f.y f.b r.wy r.ky ∧ side f.z f.c r.wz r.kz)

def totalFare (P : Payment) := (P.entries.map fun f=>major P f*(quote f).fare).sum
def turnFloor (P : Payment) : ℚ :=
  let a:=P.ax+P.ay
  2*(a:ℚ)*(if 0≤a then 3.141592 else 3.141593)

def paid (P : Payment) (e : Bool) := (totalFare P:ℚ)/1000000<100000*floor e+turnFloor P
instance (P : Payment) (e : Bool) : Decidable (paid P e):=by unfold paid;infer_instance

def check (P : Payment) : Bool :=
  let ts:=P.entries.map FacePayment.tile
  decide (0≤P.px ∧ 0≤P.py ∧ ts.Nodup ∧ ts.toFinset=tiles P.model ∧
    (incident P.model 0).card=K11.Star.ElevenLow.degree P.kx ∧ (incident P.model 1).card=K11.Star.ElevenLow.degree P.ky ∧
    (permit P false → paid P false) ∧ (permit P true → paid P true)) &&
  (P.entries.all (admitted P) && balanced (P.entries.flatMap FacePayment.terms))

attribute [irreducible] priceTable
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
