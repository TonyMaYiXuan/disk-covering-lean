module

public import DiskCovering.N29.Lower.B17.K10.Zero.BoxExit
public import DiskCovering.N29.Lower.B17.VariableLedger
public import DiskCovering.N29.Lower.B16.RoleBudget
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.Zero.BoxExit
meta import DiskCovering.N29.Lower.B17.VariableLedger
meta import DiskCovering.N29.Lower.B16.RoleBudget
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
structure Ticket where
  wordKey : Nat
  seqKey : Nat
  backwards : Bool
  start : Nat
  paths : Nat
  deriving Inhabited,DecidableEq

def evidence (bank : Array (List (Nat×Nat))) (pool : Array Nat) (s : Central.Classification.SeventeenCentral.SourceRods.Word) (t : Ticket) :=
  let seq:=bank.getD t.seqKey []
  B17Unit22.ChordWalk.cycleCheck pool (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges s) (if t.backwards then seq.reverse else seq) t.start t.paths

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s}
theorem impossible (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (bank : Array (List (Nat×Nat))) (pool : Array Nat) (t : Ticket) : evidence bank pool s t=false := by
  cases h : evidence bank pool s t with
  | false=>rfl
  | true=>
    apply False.elim
    exact B17Unit22.ChordWalk.cycle_excludes P.winds hr cap (fun z yes=>P.bounds z (by simpa [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges] using yes)) h

def wordAt (shape : Fin 471) (code : Nat) : Central.Classification.SeventeenCentral.SourceRods.Word:=⟨shape,false,0,(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code).toArray⟩
def package (bank : Array (List (Nat×Nat))) (pool : Array Nat) (shape : Fin 471) (xs : List Ticket) :=
  xs.all (fun t=>evidence bank pool (wordAt shape t.wordKey) t)

variable {m : Nat} {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
theorem transport {F : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn F) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (bank : Array (List (Nat×Nat))) (pool : Array Nat) (shape : Fin 471) (xs : List Ticket)
    (tested : package bank pool shape xs=true) (key : C.key=shape) (t : Ticket) (member : t∈xs) :
    cuts C.cumulative C.pose≠DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits t.wordKey := by
  intro word
  have same : sheet C=wordAt shape t.wordKey:=by simp [sheet,wordAt,key,word]
  have paid:=List.all_eq_true.mp tested t member
  rw [←same,impossible P hr cap bank pool t] at paid
  contradiction

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase
def cycles : Array (List (Nat×Nat)):=#[[(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(8,8)],[(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(3,4),(7,8)],[(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(3,4),(1,2),(7,8)],[(1,2),(1,2),(1,2),(1,2),(1,2),(3,4),(1,2),(1,2),(7,8)],[(1,2),(1,2),(1,2),(1,2),(1,2),(4,6),(8,8)],[(1,2),(1,2),(1,2),(1,2),(1,2),(5,6),(7,8)],[(1,2),(1,2),(1,2),(1,2),(3,4),(1,2),(1,2),(1,2),(7,8)],[(1,2),(1,2),(1,2),(1,2),(4,6),(1,2),(8,8)],[(1,2),(1,2),(1,2),(1,2),(4,6),(4,6),(5,6)],[(1,2),(1,2),(1,2),(1,2),(4,6),(5,6),(4,6)],[(1,2),(1,2),(1,2),(1,2),(5,8),(8,8)],[(1,2),(1,2),(1,2),(1,2),(6,8),(7,8)],[(1,2),(1,2),(1,2),(3,4),(4,6),(7,8)],[(1,2),(1,2),(1,2),(3,4),(7,8),(4,6)],[(1,2),(1,2),(1,2),(4,6),(1,2),(1,2),(8,8)],[(1,2),(1,2),(1,2),(4,6),(1,2),(4,6),(5,6)],[(1,2),(1,2),(1,2),(4,6),(1,2),(5,6),(4,6)],[(1,2),(1,2),(1,2),(4,6),(1,2),(7,8),(1,2),(5,8),(8,8),(5,8)],[(1,2),(1,2),(1,2),(4,6),(3,4),(7,8)],[(1,2),(1,2),(1,2),(4,6),(4,6),(1,2),(5,6)],[(1,2),(1,2),(1,2),(4,6),(7,8),(1,2),(1,2),(5,8),(7,8),(6,8)],[(1,2),(1,2),(1,2),(5,8),(1,2),(8,8)],[(1,2),(1,2),(1,2),(6,8),(1,2),(7,8)],[(1,2),(1,2),(1,2),(6,8),(8,8)],[(1,2),(1,2),(1,2),(7,8),(7,8)],[(1,2),(1,2),(2,4),(6,8),(7,8)],[(1,2),(1,2),(2,4),(7,8),(6,8)],[(1,2),(1,2),(3,4),(4,6),(1,2),(7,8)],[(1,2),(1,2),(3,4),(4,6),(4,6),(4,6)],[(1,2),(1,2),(3,4),(5,8),(7,8)],[(1,2),(1,2),(3,4),(6,8),(6,8)],[(1,2),(1,2),(3,4),(7,8),(1,2),(4,6)],[(1,2),(1,2),(3,4),(7,8),(5,8)],[(1,2),(1,2),(4,6),(1,2),(1,2),(4,6),(1,2),(7,8),(1,2),(1,2),(4,6),(1,2),(7,8)],[(1,2),(1,2),(4,6),(1,2),(1,2),(4,6),(5,6)],[(1,2),(1,2),(4,6),(1,2),(1,2),(6,8),(6,8),(1,2),(1,2),(4,6),(8,8)],[(1,2),(1,2),(4,6),(1,2),(1,2),(6,8),(6,8),(6,8),(1,2),(7,8)],[(1,2),(1,2),(4,6),(1,2),(1,2),(7,8),(1,2),(4,6),(1,2),(1,2),(4,6),(1,2),(7,8)],[(1,2),(1,2),(4,6),(1,2),(3,4),(7,8)],[(1,2),(1,2),(4,6),(1,2),(4,6),(1,2),(5,6)],[(1,2),(1,2),(4,6),(1,2),(5,6),(1,2),(4,6)],[(1,2),(1,2),(4,6),(1,2),(5,8),(1,2),(7,8),(1,2),(1,2),(4,6),(8,8)],[(1,2),(1,2),(4,6),(1,2),(5,8),(1,2),(7,8),(1,2),(1,2),(5,6),(7,8)],[(1,2),(1,2),(4,6),(1,2),(7,8),(1,2),(1,2),(5,8),(6,8),(7,8)],[(1,2),(1,2),(4,6),(1,2),(7,8),(1,2),(1,2),(6,8),(5,8),(7,8)],[(1,2),(1,2),(4,6),(1,2),(7,8),(6,8),(1,2),(1,2),(6,8),(6,8)],[(1,2),(1,2),(4,6),(1,2),(8,8),(1,2),(4,6),(1,2),(1,2),(5,8),(7,8)],[(1,2),(1,2),(4,6),(3,4),(1,2),(7,8)],[(1,2),(1,2),(4,6),(3,4),(4,6),(4,6)],[(1,2),(1,2),(4,6),(4,6),(1,2),(1,2),(5,6)],[(1,2),(1,2),(4,6),(4,6),(7,8)],[(1,2),(1,2),(4,6),(5,6),(1,2),(1,2),(7,8),(1,2),(5,8),(1,2),(7,8)],[(1,2),(1,2),(4,6),(5,6),(6,8)],[(1,2),(1,2),(4,6),(5,8),(1,2),(1,2),(7,8),(6,8),(1,2),(7,8)],[(1,2),(1,2),(4,6),(6,8),(5,6)],[(1,2),(1,2),(4,6),(7,8),(4,6)],[(1,2),(1,2),(4,6),(8,8),(6,8),(1,2),(5,8),(1,2),(7,8)],[(1,2),(1,2),(5,6),(1,2),(1,2),(6,8),(1,2),(4,6),(3,4),(4,6),(1,2),(6,8)],[(1,2),(1,2),(5,6),(4,6),(6,8)],[(1,2),(1,2),(5,8),(1,2),(1,2),(8,8)],[(1,2),(1,2),(5,8),(1,2),(4,6),(1,2),(7,8),(1,2),(5,8),(8,8)],[(1,2),(1,2),(5,8),(1,2),(4,6),(1,2),(7,8),(1,2),(6,8),(7,8)],[(1,2),(1,2),(5,8),(3,4),(7,8)],[(1,2),(1,2),(5,8),(6,8),(7,8),(1,2),(6,8),(7,8)],[(1,2),(1,2),(5,8),(7,8),(1,2),(1,2),(6,8),(4,6),(1,2),(7,8)],[(1,2),(1,2),(6,8),(1,2),(1,2),(7,8)],[(1,2),(1,2),(6,8),(1,2),(4,6),(7,8),(1,2),(1,2),(6,8),(6,8)],[(1,2),(1,2),(6,8),(1,2),(8,8)],[(1,2),(1,2),(6,8),(2,4),(7,8)],[(1,2),(1,2),(6,8),(3,4),(6,8)],[(1,2),(1,2),(6,8),(6,8),(6,8),(1,2),(6,8),(7,8)],[(1,2),(1,2),(6,8),(6,8),(6,8),(1,2),(7,8),(6,8)],[(1,2),(1,2),(7,8),(1,2),(7,8)],[(1,2),(1,2),(7,8),(8,8)],[(1,2),(2,4),(6,8),(1,2),(7,8)],[(1,2),(2,4),(7,8),(1,2),(6,8)],[(1,2),(2,4),(7,8),(7,8)],[(1,2),(3,4),(4,6),(1,2),(4,6),(4,6)],[(1,2),(3,4),(4,6),(4,6),(1,2),(4,6)],[(1,2),(3,4),(5,8),(1,2),(7,8)],[(1,2),(3,4),(6,8),(1,2),(6,8)],[(1,2),(3,4),(6,8),(7,8)],[(1,2),(3,4),(7,8),(1,2),(5,8)],[(1,2),(3,4),(7,8),(6,8)],[(1,2),(4,6),(1,2),(4,6),(3,4),(4,6)],[(1,2),(4,6),(1,2),(4,6),(7,8)],[(1,2),(4,6),(1,2),(5,6),(6,8)],[(1,2),(4,6),(1,2),(6,8),(1,2),(6,8),(8,8),(1,2),(6,8)],[(1,2),(4,6),(1,2),(6,8),(1,2),(7,8),(7,8),(1,2),(6,8)],[(1,2),(4,6),(4,6),(1,2),(7,8)],[(1,2),(4,6),(4,6),(4,6),(4,6)],[(1,2),(4,6),(4,6),(8,8)],[(1,2),(4,6),(5,6),(1,2),(6,8)],[(1,2),(4,6),(5,6),(7,8)],[(1,2),(4,6),(5,8),(7,8)],[(1,2),(4,6),(6,8),(6,8)],[(1,2),(4,6),(7,8),(5,6)],[(1,2),(4,6),(7,8),(5,8)],[(1,2),(4,6),(8,8),(4,6)],[(1,2),(5,6),(4,6),(7,8)],[(1,2),(5,6),(5,8),(6,8)],[(1,2),(5,6),(6,8),(5,8)],[(1,2),(5,8),(4,6),(7,8)],[(1,2),(5,8),(5,6),(6,8)],[(1,2),(5,8),(7,8),(6,8),(1,2),(7,8),(1,2),(6,8)],[(1,2),(5,8),(7,8),(6,8),(1,2),(7,8),(7,8)],[(1,2),(6,8),(3,4),(7,8)],[(1,2),(6,8),(4,6),(6,8)],[(1,2),(7,8),(1,2),(8,8)],[(1,2),(7,8),(2,4),(7,8)],[(2,4),(4,6),(4,6),(7,8)],[(3,4),(4,6),(4,6),(6,8)],[(3,4),(4,6),(6,8),(4,6)],[(3,4),(7,8),(7,8)],[(4,6),(4,6),(4,6),(5,6)],[(4,6),(5,8),(8,8)],[(4,6),(6,8),(7,8)],[(5,6),(5,8),(7,8)],[(5,6),(6,8),(6,8)]]
def pathPool : Array Nat:=#[9233145684376259849,9378391170952892043,9451016112990768908,9741515983667841168,9741515983667562640,9741515949039388816,10104640795336068102,9378391170952908556,10395140632748117514,9668891007001528464,9668891041629980816,10322515656079969673,9668891041629702288,10322515690710240649,10177265772004215943,10177265737373944967,9959390876630043396,10249890714042092808]
def tickets : List Ticket:=[⟨290034832,11,true,16,4295360522⟩,⟨289973456,0,false,7,65539⟩,⟨289744080,0,false,7,65539⟩,⟨289973400,0,false,7,65539⟩,⟨289744024,0,false,7,65539⟩,⟨307037265,22,true,16,4295884812⟩,⟨275326033,22,false,6,4295753739⟩,⟨273491025,22,false,6,4295753739⟩,⟨273229393,0,false,7,65540⟩,⟨308814481,22,false,6,4295753741⟩,⟨306979473,22,true,16,4295884812⟩,⟨275325585,22,false,6,4295753739⟩,⟨273490577,22,false,6,4295753739⟩,⟨440730769,0,false,7,65540⟩,⟨319333521,0,false,7,65540⟩,⟨275293329,0,false,7,65540⟩,⟨407184529,0,false,7,65540⟩,⟨275063953,0,false,7,65540⟩,⟨289514641,0,false,7,65540⟩,⟨272999569,0,false,7,65540⟩,⟨304624785,0,false,7,65540⟩,⟨289485969,0,false,7,65540⟩,⟨273225361,0,false,7,65540⟩,⟨304621201,0,false,7,65540⟩,⟨306255001,0,false,7,65540⟩,⟨289481881,0,false,7,65540⟩,⟨272966809,0,false,7,65540⟩,⟨440967810,0,false,2,65537⟩,⟨440738434,0,false,2,65537⟩,⟨304947842,11,false,2,4295426054⟩,⟨172795010,65,false,6,4295753745⟩,⟨170730626,22,true,16,4295950348⟩,⟨172304002,0,false,7,65540⟩,⟨170468994,0,false,7,65540⟩,⟨172561602,0,false,7,65540⟩,⟨172303554,0,false,7,65540⟩,⟨170468546,0,false,7,65540⟩,⟨321462410,0,false,2,65537⟩,⟨306524298,65,false,2,4295426064⟩,⟨308814474,22,false,6,4295753741⟩,⟨306979466,22,true,16,4295884812⟩,⟨40444554,22,false,6,4295753739⟩,⟨323032202,0,false,2,65537⟩,⟨308352138,0,false,7,65540⟩,⟨55121034,0,false,7,65540⟩,⟨40440970,0,false,7,65540⟩,⟨407184522,0,false,7,65540⟩,⟨54862986,0,false,7,65540⟩,⟨53027978,0,false,7,65540⟩,⟨168633482,0,false,7,65540⟩,⟨36512906,0,false,7,65540⟩,⟨289514634,0,false,7,65540⟩,⟨168404106,0,false,7,65540⟩,⟨38319242,0,false,7,65540⟩,⟨289485962,0,false,7,65540⟩,⟨306513546,0,false,7,65540⟩,⟨302556362,0,false,7,65540⟩,⟨168371402,0,false,7,65540⟩,⟨36250826,0,false,7,65540⟩,⟨308614162,22,false,6,4295753741⟩,⟨292099090,65,false,6,4295753745⟩,⟨308610130,0,false,7,65540⟩,⟨424215634,0,false,7,65540⟩,⟨172819538,0,false,7,65540⟩,⟨306545746,0,false,7,65540⟩,⟨304710738,0,false,7,65540⟩,⟨172590162,0,false,7,65540⟩,⟨323032146,0,false,2,65537⟩,⟨308352082,0,false,7,65540⟩,⟨436773970,0,false,2,65537⟩,⟨319333458,0,false,2,65537⟩,⟨168633426,0,false,7,65540⟩,⟨168404050,0,false,7,65540⟩,⟨304624722,0,false,7,65540⟩,⟨306513490,0,false,7,65540⟩,⟨272967250,0,false,7,65540⟩,⟨321429650,0,false,2,65537⟩,⟨189309074,11,false,6,4295557128⟩,⟨321397394,0,false,2,65537⟩,⟨304882322,0,false,7,65540⟩,⟨290202258,0,false,7,65540⟩,⟨436773522,0,false,2,65537⟩,⟨319333010,0,false,2,65537⟩,⟨407184018,0,false,7,65540⟩,⟨289514130,0,false,7,65540⟩,⟨304624274,0,false,7,65540⟩,⟨36254354,0,false,7,65540⟩,⟨423953554,0,false,7,65540⟩,⟨423695506,0,false,7,65540⟩,⟨291574930,0,false,7,65540⟩,⟨174134418,0,false,7,65540⟩,⟨407180434,0,false,7,65540⟩,⟨168629394,0,false,7,65540⟩,⟨289510546,0,false,7,65540⟩,⟨185115794,0,false,7,65540⟩,⟨168600722,0,false,7,65540⟩,⟨170407058,0,false,7,65540⟩,⟨168342674,0,false,7,65540⟩,⟨36222098,0,false,7,65540⟩,⟨289736338,0,false,0,65536⟩,⟨172295826,0,false,0,65536⟩,⟨289478290,0,false,0,65536⟩,⟨272963218,0,false,0,65536⟩,⟨170403474,0,false,0,65536⟩,⟨304652498,0,false,7,65541⟩,⟨289972434,0,false,7,65541⟩,⟨304620242,0,false,7,65541⟩,⟨302555858,0,false,7,65541⟩,⟨168370898,0,false,7,65541⟩,⟨289735890,0,false,0,65536⟩,⟨172295378,0,false,0,65536⟩,⟨306517018,0,false,7,65540⟩,⟨304682010,0,false,7,65540⟩,⟨172561434,0,false,7,65540⟩,⟨306512986,0,false,7,65540⟩,⟨306254938,0,false,7,65540⟩,⟨289481818,0,false,7,65540⟩,⟨304652442,0,false,7,65541⟩,⟨289972378,0,false,7,65541⟩,⟨36246682,0,false,0,65536⟩,⟨36218010,0,false,0,65536⟩,⟨306750083,0,false,3,65538⟩,⟨306520707,0,false,3,65538⟩,⟨306749579,0,false,3,65538⟩,⟨306717323,0,false,3,65538⟩,⟨304620683,0,false,3,65538⟩,⟨36250763,0,false,7,65540⟩,⟨306517011,0,false,3,65538⟩,⟨304682003,0,false,3,65538⟩,⟨36250707,0,false,7,65540⟩,⟨172499603,0,false,7,65541⟩,⟨272966291,0,false,7,65541⟩,⟨272962707,0,false,0,65536⟩,⟨36246675,0,false,0,65536⟩,⟨170402963,0,false,0,65536⟩,⟨168338579,0,false,0,65536⟩,⟨36218003,0,false,0,65536⟩]
def paidCount : Nat:=137
def historicalCount : Nat:=119
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section

def paid := (tickets.map Ticket.wordKey).toFinset
def short := (exterior 0).filter (fun code=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.gate DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape 0 (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code))
def firstBox := (exterior 0).filter (fun c=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.contains DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.reference.box (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits c))
def remaining := exterior 0\(paid∪firstBox)
theorem receipts : package cycles pathPool DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape tickets=true ∧ cycles.size=119 ∧
    paid.card=paidCount ∧ tickets.length=paidCount ∧ paid⊆exterior 0 ∧ short⊆paid ∧ short.card=historicalCount ∧
    historicalCount<paidCount ∧ (paid∩firstBox).card=3 ∧ remaining.card=39 := by native_decide
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}
theorem out (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) (key : C.key=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape) (code : Nat) (member : code∈paid) :
    cuts C.cumulative C.pose≠DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code := by
  obtain ⟨t,inSet,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp member)
  exact transport P hr cap cycles pathPool DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape tickets receipts.1 key t inSet

structure Filtered (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Original D Q hb cover where
  cyclesOut : (origins D hb).card=0 →
    let C:=toOriginal.toEightFiltered.toObserved.toPricedWindows.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    C.key=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape →
      (∀ code∈Phase.paid,cuts C.cumulative C.pose≠DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code) ∧ Phase.paid.card=paidCount ∧ short⊆Phase.paid ∧ short.card=historicalCount ∧ historicalCount<paidCount ∧ remaining.card=39 ∧
      (∀ code∈exterior 0,cuts C.cumulative C.pose=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code → code∈remaining)
theorem original_cycles (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Original D Q hb cover)) :
    Nonempty (Filtered D Q hb cover) := by
  obtain ⟨P⟩ := stock
  refine ⟨⟨P, ?_⟩⟩
  intro none
  dsimp only
  intro key
  obtain ⟨H,faces,edges,A,ids,⟨Z⟩,allBoxes,refBox,_⟩:=P.certificates none
  refine ⟨out Z L.covering.1 cap key,receipts.2.2.1,receipts.2.2.2.2.2.1,receipts.2.2.2.2.2.2.1,receipts.2.2.2.2.2.2.2.1,receipts.2.2.2.2.2.2.2.2.2,?_⟩
  intro code member eq
  refine Finset.mem_sdiff.mpr ⟨member,?_⟩;intro hit
  rcases Finset.mem_union.mp hit with known|box
  · exact out Z L.covering.1 cap key code known eq
  · have valid:=(refBox key).1
    rw [eq] at valid
    have accepted : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.contains DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.reference.box (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code)=true:= (Finset.mem_filter.mp box).2
    rw [accepted] at valid
    cases valid
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length_vsub_swap)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.VariableRadius
open scoped Classical
noncomputable section
def subset (s : Central.Classification.SeventeenCentral.SourceRods.Word) (f : Family) := f.legs.all (fun z=>decide (z∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges s ∨ (z.2,z.1)∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges s))
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s}
theorem free (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (cap : r≤(Root.cap:ℝ)) (f : Family) (given : subset s f=true) :
    Nonempty (B17Unit22.VariableRadius.Original f.legs) := by
  obtain ⟨u,hu⟩:=B17Unit22.ChordWalk.lift_of_gaps P.winds
  refine ⟨⟨P.points,u,hu,?_⟩⟩;intro e mem
  rcases of_decide_eq_true (List.all_eq_true.mp given e mem) with straight|back
  · exact (P.bounds e (by simpa [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges] using straight)).trans (by simpa only [Root.cap,upperBound] using cap)
  · rw [length_vsub_swap];exact (P.bounds (e.2,e.1) (by simpa [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges] using back)).trans (by simpa only [Root.cap,upperBound] using cap)
theorem contradiction (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (cap : r≤(Root.cap:ℝ)) (bank : List B17Unit22.VariableRadius.Ledger.Tariff) (ok : bank.all B17Unit22.VariableRadius.Ledger.good=true)
    (f : Family) (given : subset s f=true) (cy : B17Unit22.VariableRadius.Ledger.cycle bank f=true) : False :=by
  obtain ⟨phys⟩:=free P cap f given
  exact B17Unit22.VariableRadius.impossible phys f.cycle (B17Unit22.VariableRadius.Ledger.cycle_sound ok cy)
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial
open B17Unit22.VariableRadius
def rates : List B17Unit22.VariableRadius.Ledger.Tariff:=[⟨0,1,1,(35576/1000000)⟩,⟨0,2,2,(73103/1000000)⟩,⟨0,2,4,(172059/1000000)⟩,⟨0,2,6,(317640/1000000)⟩,⟨0,3,3,(115785/1000000)⟩,⟨0,4,4,(173494/1000000)⟩,⟨1,0,1,(35576/1000000)⟩,⟨1,0,3,(115633/1000000)⟩,⟨1,0,7,(336130/1000000)⟩,⟨1,4,3,(163037/1000000)⟩,⟨2,0,4,(172059/1000000)⟩,⟨2,1,3,(158006/1000000)⟩,⟨2,3,1,(65184/1000000)⟩,⟨2,3,3,(258596/1000000)⟩,⟨3,0,5,(277742/1000000)⟩,⟨3,2,1,(65184/1000000)⟩,⟨3,2,3,(258596/1000000)⟩,⟨3,4,1,(115083/1000000)⟩,⟨4,2,2,(146637/1000000)⟩,⟨4,3,1,(115083/1000000)⟩]
def pins : Array Station:=#[⟨6,23,0,[],(0/1000000)⟩,⟨24,24,1,[7,24],(35576/1000000)⟩,⟨8,25,0,[],(0/1000000)⟩,⟨69,28,2,[11,28,69],(73103/1000000)⟩,⟨41,28,3,[11,28,57,41],(115785/1000000)⟩,⟨70,30,2,[13,30,70],(73103/1000000)⟩,⟨34,17,3,[0,17,46,34],(115785/1000000)⟩,⟨5,22,0,[],(0/1000000)⟩,⟨23,23,1,[6,23],(35576/1000000)⟩,⟨7,24,0,[],(0/1000000)⟩,⟨69,27,2,[10,27,69],(73103/1000000)⟩,⟨41,27,3,[10,27,56,41],(115785/1000000)⟩,⟨70,29,2,[12,29,70],(73103/1000000)⟩,⟨34,17,3,[0,17,63,34],(115785/1000000)⟩,⟨68,25,2,[8,25,68],(73103/1000000)⟩,⟨40,25,3,[8,25,54,40],(115785/1000000)⟩,⟨39,26,3,[9,26,55,39],(115785/1000000)⟩,⟨68,28,2,[11,28,68],(73103/1000000)⟩,⟨40,28,3,[11,28,57,40],(115785/1000000)⟩,⟨69,30,2,[13,30,69],(73103/1000000)⟩,⟨41,30,3,[13,30,59,41],(115785/1000000)⟩,⟨70,32,2,[15,32,70],(73103/1000000)⟩,⟨17,17,1,[0,17],(35576/1000000)⟩,⟨74,17,4,[0,17,46,34,74],(173494/1000000)⟩,⟨66,23,2,[6,23,66],(73103/1000000)⟩,⟨38,23,3,[6,23,52,38],(115785/1000000)⟩,⟨67,26,2,[9,26,67],(73103/1000000)⟩,⟨67,25,2,[8,25,67],(73103/1000000)⟩,⟨11,28,0,[],(0/1000000)⟩,⟨29,29,1,[12,29],(35576/1000000)⟩,⟨12,29,0,[],(0/1000000)⟩,⟨30,30,1,[13,30],(35576/1000000)⟩,⟨16,33,0,[],(0/1000000)⟩,⟨39,25,3,[8,25,54,39],(115785/1000000)⟩,⟨68,27,2,[10,27,68],(73103/1000000)⟩,⟨76,17,4,[0,17,46,34,76],(173494/1000000)⟩,⟨66,22,2,[5,22,66],(73103/1000000)⟩,⟨38,22,3,[5,22,51,38],(115785/1000000)⟩,⟨74,17,4,[0,17,63,34,74],(173494/1000000)⟩,⟨67,24,2,[7,24,67],(73103/1000000)⟩,⟨10,27,0,[],(0/1000000)⟩,⟨68,26,2,[9,26,68],(73103/1000000)⟩,⟨40,26,3,[9,26,55,40],(115785/1000000)⟩,⟨9,26,0,[],(0/1000000)⟩,⟨39,24,3,[7,24,53,39],(115785/1000000)⟩,⟨76,17,4,[0,17,62,43,76],(173494/1000000)⟩]
def step (a b : Nat) (p : List Nat) (t : ℚ) (carry : ℤ) (c : ℚ) : Edge:=⟨pins[a]!,pins[b]!,p,t,carry,c⟩
def families : Array Family:=#[⟨306750993,[(0,17),(6,23),(6,24),(7,24),(7,25),(8,25),(8,26),(11,28),(13,30),(17,46),(23,51),(26,55),(28,57),(28,69),(30,70),(34,46),(34,74),(34,76),(37,51),(37,74),(40,55),(40,69),(41,57),(41,69),(41,70),(42,70),(42,76)],[step 0 1 [6,24] (35576/1000000) (0) (35576/1000000),step 1 2 [24,7,25,8] (115633/1000000) (0) (106727/1000000),step 2 3 [8,26,55,40,69] (172059/1000000) (0) (172059/1000000),step 3 4 [69,41] (65184/1000000) (0) (65184/1000000),step 4 5 [41,70] (65184/1000000) (0) (65184/1000000),step 5 6 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 6 0 [34,74,37,51,23,6] (277742/1000000) (0) (277742/1000000)]⟩,⟨323527760,[(0,17),(5,22),(5,23),(6,23),(6,24),(7,24),(7,25),(10,27),(12,29),(17,63),(22,50),(25,54),(27,56),(27,69),(29,70),(34,63),(34,74),(34,76),(37,50),(37,74),(40,54),(40,69),(41,56),(41,69),(41,70),(42,70),(42,76)],[step 7 8 [5,23] (35576/1000000) (0) (35576/1000000),step 8 9 [23,6,24,7] (115633/1000000) (0) (106727/1000000),step 9 10 [7,25,54,40,69] (172059/1000000) (0) (172059/1000000),step 10 11 [69,41] (65184/1000000) (0) (65184/1000000),step 11 12 [41,70] (65184/1000000) (0) (65184/1000000),step 12 13 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 13 7 [34,74,37,50,22,5] (277742/1000000) (0) (277742/1000000)]⟩,⟨306749642,[(0,17),(6,23),(6,24),(7,24),(7,25),(8,25),(8,26),(11,28),(13,30),(17,46),(23,51),(26,55),(28,57),(28,69),(30,70),(34,46),(34,73),(34,76),(36,51),(36,73),(40,55),(40,69),(41,57),(41,69),(41,70),(42,70),(42,76)],[step 0 1 [6,24] (35576/1000000) (0) (35576/1000000),step 1 2 [24,7,25,8] (115633/1000000) (0) (106727/1000000),step 2 3 [8,26,55,40,69] (172059/1000000) (0) (172059/1000000),step 3 4 [69,41] (65184/1000000) (0) (65184/1000000),step 4 5 [41,70] (65184/1000000) (0) (65184/1000000),step 5 6 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 6 0 [34,73,36,51,23,6] (277742/1000000) (0) (277742/1000000)]⟩,⟨440996881,[(0,17),(5,22),(5,23),(8,25),(10,27),(12,29),(17,46),(22,50),(23,52),(25,54),(25,68),(27,56),(27,69),(29,70),(34,46),(34,74),(34,76),(37,50),(37,74),(39,52),(39,68),(40,54),(40,68),(40,69),(41,56),(41,69),(41,70),(42,70),(42,76)],[step 7 14 [5,23,52,39,68] (172059/1000000) (0) (172059/1000000),step 14 15 [68,40] (65184/1000000) (0) (65184/1000000),step 15 10 [40,69] (65184/1000000) (0) (65184/1000000),step 10 11 [69,41] (65184/1000000) (0) (65184/1000000),step 11 12 [41,70] (65184/1000000) (0) (65184/1000000),step 12 6 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 6 7 [34,74,37,50,22,5] (277742/1000000) (0) (277742/1000000)]⟩,⟨38351498,[(0,17),(6,23),(9,26),(11,28),(13,30),(15,32),(17,46),(17,62),(23,52),(23,66),(26,55),(26,67),(28,57),(28,68),(30,59),(30,69),(32,70),(34,46),(34,74),(37,66),(37,74),(38,52),(38,66),(38,67),(39,55),(39,67),(39,68),(40,57),(40,68),(40,69),(41,59),(41,69),(41,70),(42,62),(42,70)],[step 16 17 [39,68] (65184/1000000) (0) (65184/1000000),step 17 18 [68,40] (65184/1000000) (0) (65184/1000000),step 18 19 [40,69] (65184/1000000) (0) (65184/1000000),step 19 20 [69,41] (65184/1000000) (0) (65184/1000000),step 20 21 [41,70] (65184/1000000) (0) (65184/1000000),step 21 22 [70,42,62,17] (158006/1000000) (-1) (-841994/1000000),step 22 23 [17,46,34,74] (163037/1000000) (0) (163037/1000000),step 23 24 [74,37,66] (146637/1000000) (0) (146637/1000000),step 24 25 [66,38] (65184/1000000) (0) (65184/1000000),step 25 26 [38,67] (65184/1000000) (0) (65184/1000000),step 26 16 [67,39] (65184/1000000) (0) (65184/1000000)]⟩,⟨289776784,[(6,23),(8,25),(11,28),(11,29),(12,29),(12,30),(13,30),(13,31),(14,31),(14,32),(15,32),(15,33),(16,17),(16,33),(17,63),(23,52),(23,66),(25,67),(28,56),(34,63),(34,74),(37,66),(37,74),(38,52),(38,66),(38,67),(39,56),(39,67)],[step 27 28 [67,39,56,28,11] (172059/1000000) (0) (172059/1000000),step 28 29 [11,29] (35576/1000000) (0) (35576/1000000),step 29 30 [29,12] (35576/1000000) (0) (35576/1000000),step 30 31 [12,30] (35576/1000000) (0) (35576/1000000),step 31 32 [30,13,31,14,32,15,33,16] (336130/1000000) (0) (249029/1000000),step 32 24 [16,17,63,34,74,37,66] (317640/1000000) (-1) (-682360/1000000),step 24 25 [66,38] (65184/1000000) (0) (65184/1000000),step 25 27 [38,67] (65184/1000000) (0) (65184/1000000)]⟩,⟨304686609,[(0,17),(6,23),(8,25),(10,27),(12,29),(12,30),(17,46),(23,52),(23,66),(25,54),(25,67),(27,68),(29,57),(30,59),(34,46),(34,74),(34,76),(37,66),(37,74),(38,52),(38,66),(38,67),(39,54),(39,67),(39,68),(40,57),(40,68),(42,59),(42,76)],[step 33 34 [39,68] (65184/1000000) (0) (65184/1000000),step 34 30 [68,40,57,29,12] (172059/1000000) (0) (172059/1000000),step 30 35 [12,30,59,42,76] (173494/1000000) (-1) (-826506/1000000),step 35 6 [76,34] (115083/1000000) (0) (115083/1000000),step 6 24 [34,74,37,66] (258596/1000000) (0) (258596/1000000),step 24 25 [66,38] (65184/1000000) (0) (65184/1000000),step 25 27 [38,67] (65184/1000000) (0) (65184/1000000),step 27 33 [67,39] (65184/1000000) (0) (65184/1000000)]⟩,⟨304690193,[(0,17),(5,22),(8,25),(10,27),(12,29),(12,30),(17,46),(22,51),(22,66),(25,54),(25,67),(27,68),(29,57),(30,59),(34,46),(34,74),(34,76),(37,66),(37,74),(38,51),(38,66),(38,67),(39,54),(39,67),(39,68),(40,57),(40,68),(42,59),(42,76)],[step 33 34 [39,68] (65184/1000000) (0) (65184/1000000),step 34 30 [68,40,57,29,12] (172059/1000000) (0) (172059/1000000),step 30 35 [12,30,59,42,76] (173494/1000000) (-1) (-826506/1000000),step 35 6 [76,34] (115083/1000000) (0) (115083/1000000),step 6 36 [34,74,37,66] (258596/1000000) (0) (258596/1000000),step 36 37 [66,38] (65184/1000000) (0) (65184/1000000),step 37 27 [38,67] (65184/1000000) (0) (65184/1000000),step 27 33 [67,39] (65184/1000000) (0) (65184/1000000)]⟩,⟨306553936,[(0,17),(5,22),(7,24),(10,27),(10,28),(13,30),(17,63),(22,51),(22,66),(24,67),(27,55),(28,57),(30,70),(34,63),(34,74),(34,76),(37,66),(37,74),(38,51),(38,66),(38,67),(39,55),(39,67),(41,57),(41,70),(42,70),(42,76)],[step 38 36 [74,37,66] (146637/1000000) (0) (146637/1000000),step 36 37 [66,38] (65184/1000000) (0) (65184/1000000),step 37 39 [38,67] (65184/1000000) (0) (65184/1000000),step 39 40 [67,39,55,27,10] (172059/1000000) (0) (172059/1000000),step 40 5 [10,28,57,41,70] (172059/1000000) (0) (172059/1000000),step 5 13 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 13 38 [34,74] (115083/1000000) (0) (115083/1000000)]⟩,⟨306753674,[(0,17),(5,22),(8,25),(8,26),(11,28),(13,30),(17,46),(22,66),(25,53),(26,55),(28,57),(28,69),(30,70),(34,46),(34,74),(34,76),(37,66),(37,74),(38,53),(38,66),(40,55),(40,69),(41,57),(41,69),(41,70),(42,70),(42,76)],[step 36 2 [66,38,53,25,8] (172059/1000000) (0) (172059/1000000),step 2 3 [8,26,55,40,69] (172059/1000000) (0) (172059/1000000),step 3 4 [69,41] (65184/1000000) (0) (65184/1000000),step 4 5 [41,70] (65184/1000000) (0) (65184/1000000),step 5 6 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 6 36 [34,74,37,66] (258596/1000000) (0) (258596/1000000)]⟩,⟨306811921,[(0,17),(5,22),(5,23),(9,26),(11,28),(13,30),(17,46),(22,50),(23,52),(26,55),(26,68),(28,57),(28,69),(30,70),(34,46),(34,74),(34,76),(37,50),(37,74),(39,52),(39,68),(40,55),(40,68),(40,69),(41,57),(41,69),(41,70),(42,70),(42,76)],[step 7 41 [5,23,52,39,68] (172059/1000000) (0) (172059/1000000),step 41 42 [68,40] (65184/1000000) (0) (65184/1000000),step 42 3 [40,69] (65184/1000000) (0) (65184/1000000),step 3 4 [69,41] (65184/1000000) (0) (65184/1000000),step 4 5 [41,70] (65184/1000000) (0) (65184/1000000),step 5 6 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 6 7 [34,74,37,50,22,5] (277742/1000000) (0) (277742/1000000)]⟩,⟨306811984,[(0,17),(5,22),(5,23),(9,26),(11,28),(13,30),(17,63),(22,50),(23,52),(26,55),(26,68),(28,57),(28,69),(30,70),(34,63),(34,74),(34,76),(37,50),(37,74),(39,52),(39,68),(40,55),(40,68),(40,69),(41,57),(41,69),(41,70),(42,70),(42,76)],[step 7 41 [5,23,52,39,68] (172059/1000000) (0) (172059/1000000),step 41 42 [68,40] (65184/1000000) (0) (65184/1000000),step 42 3 [40,69] (65184/1000000) (0) (65184/1000000),step 3 4 [69,41] (65184/1000000) (0) (65184/1000000),step 4 5 [41,70] (65184/1000000) (0) (65184/1000000),step 5 13 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 13 7 [34,74,37,50,22,5] (277742/1000000) (0) (277742/1000000)]⟩,⟨307011722,[(0,17),(5,22),(7,25),(11,28),(13,30),(17,46),(22,50),(25,54),(28,57),(28,69),(30,70),(34,46),(34,73),(34,76),(36,50),(36,73),(40,54),(40,69),(41,57),(41,69),(41,70),(42,70),(42,76)],[step 7 0 [] (0/1000000) (0) (71151/1000000),step 0 9 [] (0/1000000) (0) (71151/1000000),step 9 3 [7,25,54,40,69] (172059/1000000) (0) (172059/1000000),step 3 4 [69,41] (65184/1000000) (0) (65184/1000000),step 4 5 [41,70] (65184/1000000) (0) (65184/1000000),step 5 6 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 6 7 [34,73,36,50,22,5] (277742/1000000) (0) (277742/1000000)]⟩,⟨307012226,[(0,17),(5,22),(7,25),(11,28),(13,30),(17,46),(22,50),(25,54),(28,57),(28,69),(30,70),(34,46),(34,74),(34,76),(37,50),(37,74),(40,54),(40,69),(41,57),(41,69),(41,70),(42,70),(42,76)],[step 7 0 [] (0/1000000) (0) (71151/1000000),step 0 9 [] (0/1000000) (0) (71151/1000000),step 9 3 [7,25,54,40,69] (172059/1000000) (0) (172059/1000000),step 3 4 [69,41] (65184/1000000) (0) (65184/1000000),step 4 5 [41,70] (65184/1000000) (0) (65184/1000000),step 5 6 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 6 7 [34,74,37,50,22,5] (277742/1000000) (0) (277742/1000000)]⟩,⟨308618257,[(0,17),(5,22),(5,23),(6,23),(6,24),(7,24),(7,25),(8,25),(8,26),(9,26),(9,27),(13,30),(17,46),(22,50),(27,56),(30,70),(34,46),(34,74),(34,76),(37,50),(37,74),(41,56),(41,70),(42,70),(42,76)],[step 8 43 [23,6,24,7,25,8,26,9] (336130/1000000) (0) (249029/1000000),step 43 5 [9,27,56,41,70] (172059/1000000) (0) (172059/1000000),step 5 6 [70,42,76,34] (258596/1000000) (-1) (-741404/1000000),step 6 7 [34,74,37,50,22,5] (277742/1000000) (0) (277742/1000000),step 7 8 [5,23] (35576/1000000) (0) (35576/1000000)]⟩,⟨438903888,[(0,17),(5,22),(7,24),(9,26),(11,28),(11,29),(17,62),(17,63),(22,51),(22,66),(24,53),(24,67),(26,68),(28,56),(29,58),(34,63),(34,74),(34,76),(37,66),(37,74),(38,51),(38,66),(38,67),(39,53),(39,67),(39,68),(40,56),(40,68),(42,58),(42,76),(43,62),(43,76)],[step 44 41 [39,68] (65184/1000000) (0) (65184/1000000),step 41 28 [68,40,56,28,11] (172059/1000000) (0) (172059/1000000),step 28 45 [11,29,58,42,76] (173494/1000000) (-1) (-826506/1000000),step 45 13 [76,34] (115083/1000000) (0) (115083/1000000),step 13 36 [34,74,37,66] (258596/1000000) (0) (258596/1000000),step 36 37 [66,38] (65184/1000000) (0) (65184/1000000),step 37 39 [38,67] (65184/1000000) (0) (65184/1000000),step 39 44 [67,39] (65184/1000000) (0) (65184/1000000)]⟩]
def routes : List (Nat×Nat):=[(38351498,4),(289776784,5),(304686609,6),(304690193,7),(306553936,8),(306749642,2),(306749649,2),(306750993,0),(306753674,9),(306779161,0),(306779665,0),(306807889,0),(306811921,10),(306811984,11),(307011722,12),(307012226,13),(308618257,14),(323527760,1),(323556432,1),(438903888,15),(440968272,1),(440992849,3),(440996881,3),(440996944,1)]
def remainingKeys : List Nat:=[172568714,172569218,172597386,189341834,189342338,290005656,290006104,290006545,290006608,290009226,290010129,290037898,292103185,292103248,424223824]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.VariableRadius
open scoped Classical
noncomputable section
def flagged := (routes.map Prod.fst).toFinset
def address (s : Nat×Nat) := decide (s.2<families.size) && subset (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.wordAt DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape s.1) families[s.2]!
theorem receipts : rates.all B17Unit22.VariableRadius.Ledger.good=true ∧ families.all (B17Unit22.VariableRadius.Ledger.cycle rates)=true ∧ routes.all address=true ∧
    flagged.card=24 ∧ flagged⊆DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.remaining ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.remaining\flagged=remainingKeys.toFinset ∧
    remainingKeys.toFinset.card=15 := by native_decide
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}
theorem out (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (cap : r≤(Root.cap:ℝ)) (key : C.key=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape) (code : Nat) (member : code∈flagged) :
    cuts C.cumulative C.pose≠DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code := by
  obtain ⟨⟨k,i⟩,atEntry,idx⟩:=List.mem_map.mp (List.mem_toFinset.mp member)
  change k=code at idx;subst k
  have row:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp receipts.2.2.1 _ atEntry)
  have bound : i<families.size:=of_decide_eq_true row.1
  have cycle : B17Unit22.VariableRadius.Ledger.cycle rates (families[i]!)=true:=by
    simpa [bound] using Array.all_eq_true.mp receipts.2.1 i bound
  intro eq
  have same : sheet C=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.wordAt DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape code:=by simp [sheet,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.wordAt,key,eq]
  exact contradiction P cap rates receipts.1 families[i]! (same.symm ▸ row.2) cycle

structure Routed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends toPhaseFiltered : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.Filtered D Q hb cover where
  exactLabels : (origins D hb).card=0 →
    let C:=toPhaseFiltered.toOriginal.toEightFiltered.toObserved.toPricedWindows.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    C.key=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape → ∀ code∈exterior 0,cuts C.cumulative C.pose=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code →
      code∈remainingKeys ∧ remainingKeys.toFinset.card=15
theorem original_radial (D : PhysicalDiagram d mark r) (_L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.Filtered D Q hb cover)) :
    Nonempty (Routed D Q hb cover) := by
  obtain ⟨P⟩ := stock
  refine ⟨⟨P, ?_⟩⟩
  intro none
  dsimp only
  intro key code mem eq
  have previous:=(P.cyclesOut none key).2.2.2.2.2.2 code mem eq
  obtain ⟨H,_,_,A,_,⟨Z⟩,_,_⟩:=P.certificates none
  have rem : code∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.remaining\flagged:=Finset.mem_sdiff.mpr ⟨previous,fun h=>out Z cap key code h eq⟩
  rw [receipts.2.2.2.2.2.1] at rem
  exact ⟨List.mem_toFinset.mp rem,receipts.2.2.2.2.2.2⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Unpaid
def rows : Vector DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Row 7:=#v[⟨⟨#v[0,2,2,4,5,8,9,11,13,15,17],#v[0,2,3,5,5,8,10,12,14,16,17]⟩,[45372,44664,43399,45972,90781,56363,46435,47218,61470,106156,61456,36900,37480,39077,37050,58006,82784,56277,81547,74527,54475,54847,75933,76827,52449,50859,69393,91705,38949,36923,71857,44620,43798,73838,35429,3186,35504,3345,3814,1212,5838,6527,3059,71309,81026,106678,49601,27575,54637,35766,29271,11820,26846,28519,8508,40850,57753,19587,10026,6269,3656,5858,30393,30406,9482,2812,9158,44455,20464,36176,43601,40151,20153,15626,16370,7334,145840,159931,126165,8052,19207,19162,86382,77202,113172,26827,24309,18596,21609,18453,12997,18800,18409,10455,25539,29212,19036,17099,13724,12085,66731,52314,29965,82603,33915,66180,572,5958,6047,27017,23056,28578,673,5972,5928,37668,29465,21611,21707,15941,15564,51750,25385,42444,70367,32067,64204,815,7815,8033,47826,41968,44216,817,8700,8612,51133,49094,38780,799,6590,6134,138175,96968,75955,721,6283,6602,8898,10598,7989],100000,197,[582,435,-2724,10817,-7841,386,7003,902,-4427,-3195,8078,120,8215,-11835,3707,1894,2477],false⟩,⟨⟨#v[0,2,2,4,5,7,8,11,13,15,17],#v[0,2,3,5,5,7,10,12,14,16,17]⟩,[45409,45417,43614,46244,93897,57187,46813,47703,62634,93351,66563,48287,49797,75801,66215,52241,88699,63405,62275,78091,51128,50407,79855,73561,46450,44953,64832,83296,34189,32951,68856,42841,41999,71689,36522,3158,36559,3330,3725,1173,5796,6301,3069,65975,50388,85358,32917,31876,43885,34239,31999,441,36917,37997,13750,44021,60550,21149,10756,6581,3907,6060,29707,29973,10282,2771,9952,39450,19621,30496,44825,40668,23624,18033,19117,7751,148748,150767,112716,6819,13086,13570,62801,76770,97279,62192,58500,30568,29440,26503,14923,16765,16727,9825,32969,39908,28178,17284,12354,14039,66216,51382,30180,87233,35535,69639,563,5933,6024,26969,23134,29422,680,6350,6383,28788,25517,20639,27829,19186,24335,105570,55276,83785,2462,8458,9215,3251,10762,10545,83104,61834,62805,780,7393,7346,54608,50871,40138,773,6155,5745,126787,87429,72588,722,6143,6501,9295,10741,8256],100000,242,[-43,-234,-3781,10725,-3721,1951,-1040,-2855,664,4283,4943,-5140,8769,-11682,4948,1965,2571],false⟩,⟨⟨#v[0,0,2,4,6,7,10,12,14,15,17],#v[0,1,3,5,6,8,10,12,15,15,17]⟩,[1200185,678479,607060,609637,685330,820621,519399,509566,772141,850234,495933,677582,781762,508026,666255,772803,373332,350191,532137,728424,841593,481997,469414,728198,749262,527726,409600,421203,631794,877641,576270,426898,462375,828289,66117,36275,24101,18560,22500,7980,20256,26062,11224,351145,343325,429220,74260,101508,39521,1096165,829226,992560,805433,832251,803195,721636,716002,287534,555888,370839,705191,426857,1468909,1499058,133580,89022,117227,828877,596672,596406,599231,625040,477439,34086,32053,17315,826886,950294,825228,34754,26919,32443,658081,1148745,1000730,48756,43060,37166,127362,115287,56737,39732,42154,30253,86487,87635,59310,43513,38563,26857,1995,16476,17752,114444,123955,137030,1855,22789,22440,682680,560109,501475,1790,17438,17048,878337,689583,549212,440487,341392,357999,2010,19489,18510,757950,668412,389942,104208,65806,86928,46612,42238,46586,79849,72853,75386,56479,53920,45410,361544,239605,362205,2076,19531,19715,96031,113842,84107,26249,28809,30105],1000000,1362,[-98168,100869,36310,59396,-19380,-10495,-3575,3234,83781,-22739,1013,36689,12580,107483,-117671,87581,3374],false⟩,⟨⟨#v[0,0,2,3,6,7,9,11,13,15,17],#v[0,1,3,3,6,8,10,12,14,15,17]⟩,[971170,558713,508171,511463,579277,975805,512263,401152,434949,398294,339611,491717,872582,550471,659862,797992,454653,470338,937645,783899,555129,559038,789582,797807,541149,529610,743117,914093,449515,500152,692255,443533,454093,785683,162869,82121,56796,46283,46751,18784,83164,382979,414872,605126,316265,590802,137215,136252,57037,323553,265929,109167,224641,234736,70015,343270,464733,160181,221784,184182,254374,237467,1222200,1238526,90874,73482,59633,237220,53990,220418,1027127,1300012,753681,183251,189026,91708,744739,1101975,783828,225156,158202,217421,415565,760187,728971,260096,252276,194565,444996,414268,206811,229936,225939,157680,273088,292650,210285,314999,282836,178067,7509,61610,65766,129102,143547,166108,6287,64644,64497,873365,700487,353926,238142,167399,153980,564759,279064,450768,336961,184199,337291,7462,73130,72561,1093271,703532,851320,7725,70551,72977,502902,445244,466016,7971,86651,86041,529665,504050,425452,7797,68494,64907,1104062,887398,574546,119150,134698,106934,78680,86257,90056],1000000,2668,[-60128,109433,-41061,549,33566,21170,-29746,-6024,47480,-70477,75253,-2427,76056,-97197,18419,36794,6968],false⟩,⟨⟨#v[0,0,2,3,5,7,10,11,13,15,17],#v[0,1,3,3,5,8,10,12,14,15,17]⟩,[101891,59493,54292,54624,61462,94132,50097,41017,48024,71010,63158,41035,35001,34953,52481,53900,37720,44669,45340,55605,111931,68856,69942,74680,54954,53938,72122,93240,45750,50376,74915,47588,48415,83600,16588,8338,5782,4630,4595,1847,8221,30990,34342,69325,74886,80922,38983,38173,19561,60568,21895,58596,15962,16978,4537,25611,35416,11793,22485,16940,24809,21094,127327,129084,9159,7390,5929,18980,5256,17265,90926,100995,67075,11052,11723,7598,80623,121163,108419,21947,19465,21147,84746,126131,121732,12729,9585,11740,32238,27059,15847,14947,15587,9826,22387,23896,16890,25485,22542,11306,760,6334,6753,13054,14713,16995,638,6740,6746,76070,63983,34000,19589,14398,14048,22449,16902,14851,54327,26963,45329,731,5682,5714,56636,46760,28059,80211,32309,68010,17247,12803,19225,840,10499,10346,42492,42901,36566,789,7110,6731,117333,91675,62981,10677,12328,10194,7799,8645,9082],100000,220,[-6682,10543,-2320,2949,-3301,-1014,7643,-4661,4860,-533,-6235,5124,8642,-7218,1668,2719,-11],false⟩,⟨⟨#v[0,0,2,3,5,6,9,11,13,15,17],#v[0,1,3,3,5,7,9,11,14,15,17]⟩,[103839,59555,54005,54434,61765,91309,51527,45795,51999,69345,70668,45456,56798,64370,37248,37819,47573,64825,83428,47324,46241,72826,70230,48634,42986,40935,51446,65431,37029,44719,71645,43640,44198,78778,18344,9017,6438,4706,4574,1916,8801,27410,31516,55399,44442,62917,21029,27247,11285,92226,65396,84334,63245,71752,71808,72879,81862,29577,30421,20292,30571,22578,125107,129113,9915,7786,6326,20570,5453,18521,91660,108754,68296,15507,17336,9062,86055,119288,91219,16685,12438,16709,62043,102351,94979,17083,15482,13882,35638,32150,16587,12390,12429,9993,26889,28233,18156,22285,20007,11908,762,6167,6624,13935,15126,17917,643,6833,6865,73096,61598,35233,33771,20824,26917,42005,28566,35650,764,6658,6373,70274,59492,34037,32083,18332,25549,11750,10523,11064,15840,13402,14711,22896,19464,15717,34773,23042,31012,795,6683,6495,89214,63678,55145,9658,10616,9724,9269,9170,9940],100000,218,[-7789,10473,-1447,2474,-2549,619,-1129,6586,-2017,-1514,1791,-22,8617,-9316,3759,2772,581],false⟩,⟨⟨#v[0,0,2,3,5,6,8,10,12,14,17],#v[0,1,3,3,5,7,9,11,13,14,17]⟩,[124268,58126,54231,54443,59103,87187,45390,43268,49453,60561,81156,54665,71315,86714,42156,43620,101024,80931,54135,54278,81098,82531,51332,50053,73865,87706,45294,60783,65718,33907,32338,30647,33450,81352,6730,3486,2264,1316,1262,533,2980,11552,13074,52263,28629,55165,3105,3216,1423,28655,23874,9569,22496,23871,6310,35145,48202,16177,43785,53393,59978,63921,153155,169801,3607,2903,2137,8395,1654,7684,117116,132191,69381,4726,5215,2787,90574,127891,96340,4276,3726,4634,52054,96560,99296,22380,21169,15662,31743,28875,14975,16602,16171,8705,25097,28702,19534,13371,11169,8485,197,1549,1688,5621,6860,8253,167,1967,1978,79479,68889,34353,41585,20751,35634,37196,22856,35845,186,1921,1892,117301,75919,91111,200,1881,1948,44174,41825,42609,217,2539,2511,49041,49048,39020,205,1882,1779,91921,79740,38572,15113,12290,9872,11317,9337,9404,6106,5039,4538],100000,115,[-11639,12537,1335,3983,-133,-266,-238,5668,-7369,9114,765,9118,-8056,-1127,1397,12400,-2678],false⟩]
def uses : List (Nat×Fin 7):=[(172568714,0),(172569218,0),(172597386,1),(189341834,1),(189342338,1),(290005656,2),(290006104,2),(290006545,3),(290006608,3),(290009226,0),(290010129,4),(290037898,1),(292103185,5),(292103248,5),(424223824,6)]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Unpaid

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Unpaid
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
def positive (i : Fin 7) := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.positive (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.form DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape (rows.get i))
def inexpensive (i : Fin 7) :=
  let r:=rows.get i
  decide (r.weights.length=(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rods DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape r.box).length) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.budget (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.form DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape r)
theorem receipt : (∀ i,inexpensive i=true) ∧ (uses.map Prod.fst).toFinset=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial.remainingKeys.toFinset ∧
    uses.all (fun q=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.contains (rows.get q.2).box (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits q.1))=true ∧
    (List.finRange 7).map (fun i=>(uses.filter (fun q=>q.2=i)).length)=[3,4,2,2,1,2,1] := by native_decide
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}
theorem unfinished (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (blank : origins D hb=∅) (L : CappedMinimum 29 m r v)
    (cap : r≤(Root.cap:ℝ)) (root : C.key=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape) (code : Nat) (kept : code∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial.remainingKeys)
    (eq : cuts C.cumulative C.pose=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code) : ∃ i : Fin 7,(code,i)∈uses ∧ positive i=false := by
  have m : code∈(uses.map Prod.fst).toFinset:=receipt.2.1.symm ▸ List.mem_toFinset.mpr kept
  obtain ⟨⟨a,i⟩,found,which⟩:=List.mem_map.mp (List.mem_toFinset.mp m)
  change a=code at which;subst a;refine ⟨i,found,?_⟩
  cases result : positive i with
  | false=>rfl
  | true=>
    have certified : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.valid C.key (rows.get i)=true:=by rw [root];exact Bool.and_eq_true_iff.mpr ⟨receipt.1 i,result⟩
    have inside:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.window_of_hit _ _ (List.all_eq_true.mp receipt.2.2.1 _ found)
    exact False.elim (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.excludes P blank L cap (rows.get i) certified (eq.symm ▸ inside))

structure Localized (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial.Routed D Q hb cover where
  fixed_matrices : (origins D hb).card=0 →
    let C:=toRouted.toCoordinates
    C.key=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rootShape → ∀ code∈exterior 0,cuts C.cumulative C.pose=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.digits code → ∃ i : Fin 7,(code,i)∈uses ∧ positive i=false
theorem original_localized (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial.Routed D Q hb cover)) :
    Nonempty (Localized D Q hb cover) := by
  obtain ⟨P⟩ := stock
  refine ⟨⟨P, ?_⟩⟩
  intro none
  dsimp only
  intro root code member eq
  let C:=P.toCoordinates
  let b:=backwards C.cumulative.flip C.pose
  obtain ⟨H,_,_,A,_,⟨Z⟩,_,_⟩:=P.certificates none
  have L' : CappedMinimum 29 n r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d):=by cases b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  exact unfinished Z (Finset.card_eq_zero.mp none) L' cap root code (P.exactLabels none root code member eq).1 eq
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Unpaid

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles
open DiskCovering.N29.Lower.Classification (Autonomous DiagramLabels Rim positiveOwners profile_budget repeated singles)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Radial.RadialNormalization DiskCovering.N29.Lower.Classification.ShellCone
open scoped Classical BigOperators
noncomputable section
def enough (s j : Nat) : Prop :=
  (1+42/100:ℚ)*(31415/10000)≤s*(3462/10000)+j*(5391/10000)+(42/100)*17*DiskCovering.N29.Lower.Classification.ShellPrice.angleCap
instance (a b : Nat) : Decidable (enough a b) := by unfold enough;infer_instance
def Supply {n k : Nat} (O : Finset (Fin n)) (v : Fin k→Fin n) := enough (singles (B16.Classification.SixteenRoleBudget.multiplicity O v)).card (repeated (B16.Classification.SixteenRoleBudget.multiplicity O v)).card

theorem mother {n : ℕ} {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ) (C : BoundaryCycle e)
    (root : InteriorVertex e) (P : Data e (originalBlock root)) (hd : deepSites e⊆originalBlock root)
    (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ≤1) (size : (unitBoundaryCells e).card=17) : Supply (unitBoundaryCells e) P.support := by
  have bill:=profile_budget h C root hd P small DiskCovering.N29.Lower.Classification.ShellPrice.profile17 (by norm_num) DiskCovering.N29.Lower.Classification.ShellPrice.profile17_check
  have eq : mult P=B16.Classification.SixteenRoleBudget.multiplicity (unitBoundaryCells e) P.support:=by
    funext i;unfold mult B16.Classification.SixteenRoleBudget.multiplicity;congr 1;ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and];exact Subtype.ext_iff
  rw [size,eq] at bill
  let s:=(singles (B16.Classification.SixteenRoleBudget.multiplicity (unitBoundaryCells e) P.support)).card
  let j:=(repeated (B16.Classification.SixteenRoleBudget.multiplicity (unitBoundaryCells e) P.support)).card
  have realBound : (1+42/100:ℝ)*(31415/10000)≤(s:ℝ)*(3462/10000)+(j:ℝ)*(5391/10000)+(42/100)*17*(DiskCovering.N29.Lower.Classification.ShellPrice.angleCap:ℝ):=by
    change _≤(s:ℝ)*_+(j:ℝ)*_+_ at bill
    norm_num at bill ⊢;linarith only [bill,Real.pi_gt_d4]
  change enough s j
  unfold enough
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
    using realBound

theorem original {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {K : DiagramLabels n}
    {Q : Finset (Fin n)} (A : Autonomous d mark r K Q) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=17) (attach : n<(positiveOwners d).card+Q.card+4)
    (size : (shell Q (positiveOwners d) K.1).card=10) :
    ∃ v o : Fin 10→Fin n,NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧ Supply (positiveOwners d) o := by
  have get:=original_cycle_with_geometry A cap attach size (fun _ o=>Supply (positiveOwners d) o)
    (fun _ _ _ _ _=>True) (by intro _ _;simp) (by
      intro ε e C root P ha small faces same hd _
      refine ⟨?_,trivial⟩;rw [←ha.boundary_labels];exact mother ha.normalized C root P hd small (by rwa [ha.boundary_labels]))
  obtain ⟨v,o,_,L,_,_,bill,_⟩:=get
  exact ⟨v,o,L,bill⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim diskEdges ownerShell positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (columns raw)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def triples (v o : Central.Classification.SeventeenCentral.Annular.ShellSlot→Fin n) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Finset (Fin n) :={v i,v (i+1),o i}
theorem original_fiber (v o : Central.Classification.SeventeenCentral.Annular.ShellSlot→Fin n) (inject : Function.Injective v) (non : ∀ i,v i∉positiveOwners d)
    (owner : ∀ i,o i∈positiveOwners d) (actual : ∀ i,triples v o i∈D.labels.1) (num : (row D 1).card=10) (z : ↥(positiveOwners d)) :
    B16.Classification.SixteenRoleBudget.multiplicity (positiveOwners d) o z=((row D 1).filter (fun f=>z.val∈f)).card := by
  let F:=triples v o
  have inter (i) : F i∩positiveOwners d={o i}:=by
    ext x;simp only [F,triples,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|id,yes⟩
      · exact (non _ yes).elim
      · exact (non _ yes).elim
      · exact id
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),owner i⟩
  have outside (i) : (F i).filter (·∉positiveOwners d)=({i,i+1}:Finset Central.Classification.SeventeenCentral.Annular.ShellSlot).image v:=by
    ext x
    simp only [F, triples, Finset.mem_filter, Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, outside⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (outside (owner i)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, non i⟩
      · exact ⟨Or.inr (Or.inl rfl), non (i + 1)⟩
  have distinct : Function.Injective F:=by
    intro i j eq
    have same:=congrArg (fun f : Finset (Fin n)=>f.filter (·∉positiveOwners d)) eq;rw [outside,outside] at same
    exact (by decide : Function.Injective (fun t : Central.Classification.SeventeenCentral.Annular.ShellSlot=>({t,t+1}:Finset Central.Classification.SeventeenCentral.Annular.ShellSlot))) (Finset.image_injective inject same)
  have included : Finset.univ.image F⊆row D 1:=by
    intro f h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨actual i,by rw [inter];simp⟩
  have all : Finset.univ.image F=row D 1:=Finset.eq_of_subset_of_card_le included (by rw [num,Finset.card_image_of_injective _ distinct];decide)
  have found (i) : z.val∈F i ↔ o i=z.val:=by
    have equivalence : z.val∈F i ↔ z.val∈F i∩positiveOwners d:=by simp [z.property]
    rw [equivalence,inter,Finset.mem_singleton,eq_comm]
  have eq : (Finset.univ.filter (fun i=>o i=z.val)).image F=(row D 1).filter (fun f=>z.val∈f):=by
    ext f;rw [←all];simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,yes,rfl⟩;exact ⟨⟨i,rfl⟩,(found i).mpr yes⟩
    · rintro ⟨⟨i,rfl⟩,yes⟩;exact ⟨i,(found i).mp yes,rfl⟩
  rw [←eq,Finset.card_image_of_injective _ distinct];rfl

def seamOwner (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) :=
  indexAt C p (Central.Classification.SeventeenCentral.Annular.o (cut C.cumulative p (i.val+1):Slot))
def endAt (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Slot:=cut C.cumulative p (i.val+1)
def count (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i : Slot) := (Finset.univ.filter (fun j=>endAt C p j=i)).card
theorem supply (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    Supply (positiveOwners d) (seamOwner C p) := by
  let O:=positiveOwners d
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have number:=(columns C.toTour.toChart full A hn short).2
  have size : (shell Q O D.labels.1).card=10 := by
    change (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)).card = 10
    rw [←C.patch.vertex_set,Finset.card_image_of_injective _ C.patch.vertices.injective,Finset.card_univ,Fintype.card_fin,C.size]
  have attach : n<O.card+Q.card+4:=by
    have total:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
    rw [←full,Finset.card_univ,Fintype.card_fin] at total;omega
  obtain ⟨v,o,labels,price⟩:=original A cap hb attach size
  have notShell (i) : v i∉O:=by
    have inc:=Finset.mem_image_of_mem v (Finset.mem_univ i)
    rw [labels.2.1] at inc;exact (Finset.mem_sdiff.mp (full ▸ (Finset.mem_filter.mp inc).1)).2
  have raw (i) : triples v o i∈D.labels.1:=by
    have step : ∀ i : Central.Classification.SeventeenCentral.Annular.ShellSlot,finRotate 10 i=i+1:=by decide
    simpa only [triples,step] using labels.2.2.2 i
  let x:=fun t=>indexAt C p (Central.Classification.SeventeenCentral.Annular.sh t)
  have xinj : Function.Injective x:= (indexAt C p).injective.comp (by decide : Function.Injective Central.Classification.SeventeenCentral.Annular.sh)
  have notx (i) : x i∉O:=by
    rw [show x i=_ from shell_at_pose C p i]
    let k := finCongr C.size.symm (Central.Classification.SeventeenCentral.Annular.cell C.cumulative (sector C.cumulative p i))
    have inc : C.patch.vertices k ∈ Finset.univ.image C.patch.vertices :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [C.patch.vertex_set] at inc
    have inQ : C.patch.vertices k ∈ Q := (Finset.mem_filter.mp inc).1
    have shellMem := Eq.mp (congrArg (fun S : Finset (Fin n) => C.patch.vertices k ∈ S) full) inQ
    exact (Finset.mem_sdiff.mp shellMem).2
  have inO (i) : seamOwner C p i∈O:=by
    rw [seamOwner,owner_at_pose]
    let j := place C.cumulative p (cut C.cumulative p (i.val + 1) : Slot)
    have mem : ownerAt D hb j ∈ Finset.univ.image (ownerAt D hb) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [(rim17 D hb).2.1] at mem
    exact mem
  have paid (i) : triples x (seamOwner C p) i∈D.labels.1:=by
    simpa only [triples,x,seamOwner,owner_at_pose] using seam_at_pose C p i
  have eq : B16.Classification.SixteenRoleBudget.multiplicity O (seamOwner C p)=B16.Classification.SixteenRoleBudget.multiplicity O o:=by
    funext z;rw [original_fiber x (seamOwner C p) xinj notx inO paid number z,
      original_fiber v o labels.1 notShell labels.2.2.1 raw number z]
  change enough _ _ at price ⊢
  rw [eq];exact price
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners repeated singles)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem original_counts (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    enough (singles (count C p)).card (repeated (count C p)).card :=by
  let O:=positiveOwners d;let m:=B16.Classification.SixteenRoleBudget.multiplicity O (seamOwner C p)
  let v:=fun j=>indexAt C p (Central.Classification.SeventeenCentral.Annular.o j)
  have inj : Function.Injective v:= (indexAt C p).injective.comp (by decide : Function.Injective Central.Classification.SeventeenCentral.Annular.o)
  have yes (i : Slot) : v i∈O:=by
    rw [show v i = _ from owner_at_pose C p i]
    let j := place C.cumulative p i
    have mem : ownerAt D hb j ∈ Finset.univ.image (ownerAt D hb) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [(rim17 D hb).2.1] at mem
    exact mem
  let f : Slot→↥O:=fun j=>⟨v j,yes j⟩
  have finj : Function.Injective f:=fun i j eq=>inj (congrArg Subtype.val eq)
  have all : Finset.univ.image f=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    simp only [Finset.card_image_of_injective _ finj,Finset.card_univ,Fintype.card_fin,Fintype.card_coe]
    exact hb.le)
  let perm : Slot≃↥O:=Equiv.ofBijective f ⟨finj,fun a=>by
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (all.symm ▸ Finset.mem_univ a);exact ⟨j,eq⟩⟩
  have align (i : Slot) : m (perm i)=count C p i:=by
    unfold count;change (Finset.univ.filter (fun t=>v (endAt C p t)=v i)).card=_
    simp only [inj.eq_iff]
  have matchCost (pred : Nat→Prop) [DecidablePred pred] :
      (Finset.univ.filter (fun z : ↥O=>pred (m z))).card=(Finset.univ.filter (fun j : Slot=>pred (count C p j))).card:=by
    simp only [Finset.card_filter]
    rw [←perm.sum_comp (fun z=>if pred (m z) then (1:ℕ) else 0)]
    simp only [align]
  have z:=supply C p M A hn full coarse cap
  change enough (Finset.univ.filter (fun i : ↥O=>m i=1)).card (Finset.univ.filter (fun i : ↥O=>2≤m i)).card at z
  rw [matchCost (·=1),matchCost (2≤·)] at z
  exact z

def histogram (f : Slot→Nat) := ((List.finRange 4).map (fun j=>(Finset.univ.filter (fun k=>f k=j.val+1)).card))
def allowed : List (List Nat):=[[10,0,0,0],[8,1,0,0],[7,0,1,0],[6,2,0,0],[4,3,0,0]]
theorem count_total (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) : (∑ i,count C p i)=10 :=by
  simp only [count,Finset.card_filter];rw [Finset.sum_comm];simp
theorem classes (f : Slot→Nat) (total : (∑ i,f i)=10) (legal : enough (singles f).card (repeated f).card) :
    (∀ i,f i≤3) ∧ histogram f∈allowed :=by
  let S:=(singles f).card;let J:=(repeated f).card;let ext:=fun i=>f i-2
  have one (i) : (if f i=1 then 1 else 0)+2*(if 2≤f i then 1 else 0)+ext i=f i:=by dsimp [ext];split_ifs <;> omega
  have count : S+2*J+∑ i,ext i=10:=by
    rw [←total];simp only [S,J,singles,repeated,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>one i)
  have tight : 0≤S ∧ S≤10 ∧ J≤5:=by omega
  have zeroJ : J = 0 → S = 10 := by
    intro hJ
    have hnone : ∀ i : Slot, ext i = 0 := by
      intro i
      have nm : i ∉ repeated f := by
        have emp := Finset.card_eq_zero.mp hJ
        exact emp ▸ Finset.notMem_empty i
      simp only [repeated, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at nm
      dsimp [ext]; omega
    have hsum : (∑ i, ext i) = 0 := Finset.sum_eq_zero (fun i _ => hnone i)
    omega
  have finite : ∀ (s : Fin 11) (j : Fin 6),s.val+2*j.val≤10 → (j.val=0 → s.val=10) → enough s.val j.val →
      (s.val=10 ∧ j.val=0) ∨ (s.val=8 ∧ j.val=1) ∨ (s.val=7 ∧ j.val=1) ∨ (s.val=6 ∧ j.val=2) ∨ (s.val=4 ∧ j.val=3):=by native_decide
  have small : S + 2 * J ≤ 10 := by omega
  have bounds : (S=10 ∧ J=0) ∨ (S=8 ∧ J=1) ∨ (S=7 ∧ J=1) ∨ (S=6 ∧ J=2) ∨ (S=4 ∧ J=3) :=
    finite ⟨S, by omega⟩ ⟨J, by omega⟩ small zeroJ legal
  have extra : (∑ i,ext i)≤1:=by rcases bounds with b|b|b|b|b <;> omega
  have hi (i) : f i≤3:=by
    have b:=Finset.single_le_sum (f:=ext) (fun j _=>Nat.zero_le (ext j)) (Finset.mem_univ i)
    change f i-2≤_ at b;omega
  let n2:=(Finset.univ.filter (fun i=>f i=2)).card
  let n3:=(Finset.univ.filter (fun i=>f i=3)).card
  have j : J=n2+n3:=by
    simp only [J,n2,n3,repeated,Finset.card_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by have h:=hi i;split_ifs <;> omega)
  have x : (∑ i,ext i)=n3:=by
    simp only [n3,Finset.card_filter];exact Finset.sum_congr rfl (fun i _=>by have h:=hi i;dsimp [ext];split_ifs <;> omega)
  have no : (Finset.univ.filter (fun i=>f i=4)).card=0:=Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    (fun i m=>by have a:=(Finset.mem_filter.mp m).2;have b:=hi i;omega))
  have display : histogram f=[S,n2,n3,0]:=by
    change [S,n2,n3,(Finset.univ.filter (fun i=>f i=4)).card]=_;rw [no]
  refine ⟨hi,?_⟩
  rw [display];simp only [allowed,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,and_true]
  rcases bounds with b|b|b|b|b <;> omega
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles
def sourceProfiles : List (List Nat) := [[10, 0, 0, 0], [8, 1, 0, 0], [7, 0, 1, 0], [6, 2, 0, 0], [4, 3, 0, 0]]
def originalCounts : List Nat := [420, 2293, 464, 2391, 629]
def originalsPayload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨6197, r"3jtF=0^79#fE)k+]]h5+5CPx+8yXoFXC56KU]qFBe=8;;B55K5^NryA^NraXaEvGS[^.z)^KI/of4Kkw01f~I^M%cNZ%6=s2OteV*Zv:;1%3bj000L7CKyM#.N81V5C8#C8~[2PAH)Cv00V)cpbEqQ00aO;04It,um*t8;Z?NC00ICG0h&I.001EwfC4x2cz?%_asUN@Z%6.;KL]D500ct,0VI3K3PJ^s1%Ly9oPQ7izv2J^KyU!CA7TJ(AMgL4qy=kRfL#&x01AS=0I&X#1eg:6KmY)M8UPaPAOHXe0t5lA0FVg-#(@ux060d#08hC9:OcS:-kX7T00lr=07Oy%5C8zO7/QpD01*O*1rRnMJVM.:1=^BTeF6L+2S7A]Q2]k1f205aU~T]sgV+ENH6Q=EPbd@iAOIIIb?;]XT95z%fMj3=0iX_+eiJ^n02:6s5Y0_c7#ac22M7&C2m;_x2@I4bP&YyccmN-+5CCigXv6gz0EL+X4_cDUMZ?Hu]&)vE0x6Hbici]*fCO:;R2u]lN2CA%0Av6I7mPrZQZ*m^pktT;Gy-4H03rb36h4puPz55e0viDU5DtI/0IDG64)lNm2QdngKt(]%1ekyrfB,,RAPaZ+0K9/%-1J+65C9$n1Hb?E]]Q;yYyb@v?&=ORkN@+JumXkq)PejVgPxHB06+zh3BiN@2f#xV0I&#AuupOTSL]Fm003^T7l;QQe!ld8d@w#HJJJ9@qcA~0^Kb22HYo$A00091::viA3jk0+P2:Oo001BWFeg01I1Lb]kq=YVpWy%ifY2Z$74#06KuiR^AQA&e0iYo&z,$pxf@y/w5!ncWAPN8;@.#W709*(E0_voG(gZR=-t&7_0pfuYf[S08eF#7Va0V4XK!!j8fMTFZf(bx80x1KqAOHg38Xyq7KmY)?5)cA5C@o=k!hmpqf&if#fE)w:fWW]8(*SY+3%DYHIuL*W0^23bKmfoIgLs3n0doNGszdld6afq&!wBgB4h#tc1([;.6jlM;w4eYYn1s9oasko+MBfMj016OB27rUS5P$#(JtzTbfB-.t0~E-cE&wcqXb3.6LQ/8=W&m31-Q$4^RD$6Fhynn+et,+q2movVRv(Z60M%e6(f^Rq3YaV_KmmCKni.Flum*r/001?QCLk2j^55,5i2=CYd=w@V+yM#z4FHiyr~-4xYNmP!vIXHAhy92F!b./$WCg$gg3W:d,~n*tiFGItiFgPUK&@ZtA#[HafB--.EE7-HF6=8@0RapEsW5-5sRDSwA$$/KfH)y-eFy*q7vUNOQUW0&Nn[*3AP(:v2SjGdCI^$CxFq__C-*WIv^,2@36Sami4cGQWE@G300ltd5)_PNOb[h^s/x-fg#!Vvg+sy!5?]hEKV$&8H2Z-~00Ed7Tj;Y+7KZ[A(7=VTi-*dT1:&0,4k$nX1#wdd22xUDM[QpODPIP3(qMFAf]Ji+82^vdgun^hT@Z#T(PRJsFb9+Z^Ld[L00sB^KvfS24YL5q0V+Vz4FJ0+89=M0kO&Mjp[ic(fJ7tg0.3^QCJ+J[q/-A]Au~V?a1Q][6t$3kgur~nKrjP9fSCX?2B3Jd:R?DN/r*D#0YZQ*H?Kl5V-Gx;.OtLl0s=s6hXJ55kW:[[6bt_Lr~xua1Vjx~05uXJ3=FUa7=~^#Kps$=0=xw/0uTTQ4KQC:&PV[/,~~p2Kmaxq8~^d90[W[&*bw=V4TNeD1RzoXKm$bBKwiMS^E;qG00H~^Ld[znE,(P7h/5F=W*8PdY(P8@*csr%8^eT5LLI-;A.DW22A_]P6HoyVNB^HJNP*Zw9:fFO4,6NWsDPLN5MvC,V*sGb00U+TBL,Nc05qUXyr[aF!yo]R0xQs/CN^?%=UMVjDG)IUfQ7gi05Jrx022Vx7]wr(RSdw-G8Z6]0g;k56JRO-H6Q=I*Ha9nct8OeDG3/vfec[P0ChkG7J7iT0pkH605bumK-)$Wx*.QLEAapTfoUibfQ)3A0EUy-0mv^52N+KTFhH?p2=tS/Y2pw7AR3^p0BFDz79b7q7#IV=?kBg,YygNP4dRdhLqIe=WQYMk=PHSHuu#c:1,O7P02T(b1yRKypnwrrYCsDB00Alk00^NPkd+^:4Tb?0A?,r0H]yg4g8xVW!T;?vkN@SZfH@a!^40G7n*f8iazF@KAn7?.=ESl4Vgm67gba[y5CRA_KqN5uAK/JcKLi]SWPfyw08_6ffN9H?F)f4=WK1Aq^D1y8$xa7.zzZb[m-+JDkz[V!fM?YwC=p]t52Z2$av[Wv5CC2QC.OW*Y7ve%oP9.RZ+e&vZwLW,Pyhn#*#H9+NB_Pkn1C4#wiNJ*fQmo:0:GH*7l0FlCWqS)CIWx_K%L,l7-u13Kz0oGfDsN2jFu-m90LgvFbX5JON=YC0o8yy0L(cAG%j&S]D1&_ZU@MsSRjC4Z~$6:001OFVgm$70Bn#~3;Kjk1(1L$g8%[h0T2WS+#qNGk$@oG0?&C(En~3&1-md4Z4tvDk%HR82IMzZ2OqHjA@%%]BFXp,fL]o_$pNzfi1gkBKm],b04@z$1PlPk2vmWf8Zn+&IY5I*$N&ZGq(EtMIxN5y&M*!SKmZS,=PH$l^Ne0kKma)J0P/kJR0C9~&X=wpTOI%ZAOJf8$?h.tumhL@g_fjD!;*(eAYcHAFJ43@NB]/,JqQQi/P(5z4T0bPLsFClk]~7n195N=0WlzGzyJBx79v;/EkHz^*ff9uv4i]x,~:Vd4*]TW,GRa^sDN=q06Z8HgUm^C4xs/r1jGQr00bw.4lEDp^IP[BN5ZZD4Mqaf:OcS:8Yl/LWJP/+7/j[IAb]=!@.#q%fY3pA5Cj2h76FhK8Y;NJU.(1F(j:[150NDJ%~+5lItT/nAOH)K7n(Q;Acok0pu~~=bxjmuU4Ybp2mk._VBj2^CV:(F2mvA,g2jvh.H7(7AZP%_45R?R4JB-^1%iOE2gCtS)-KK$LI42(NdSEWfB+7Gt?vu?57L3W#FkYsTmR;yY[[J6Mc9A.$eGlDct8ORGyrkr6T_37=([:TNB_wjhyVtP!2&dWfJ(F(d(Q$0Ls9;%a18(lC.r2em-;a)STCqRH-4cLB9RCHcws0YfB*/9paQ7aK!7m-Fo3^I,~fP+zzYHpOV.DT1PR0f)/@]03FE*2:),!/2CnaaZ~ya.Q~*$+Fo5@+006N7NB];N2m^B~m.omhfCu0kKmd3&X#fU%,@8PHldAE9m]0)lqyP&78VCaqEMW2wPym=Mh7N%R00Y1Y1u)doJ[])p8f4f7PEY@K.$z!?=Bw%PjR,RaPOujUkOJ5Mzywf(Z~bNf007::Z~%%a4*._8NDvSh0Z.w)0iyjOfhrJ:fCV5n05(7t1(J[kGz8w#gQkZtJOC?P3cln34iJEl03ha&ssSWIA%Fl789)^7PymR)Kmc$NfC3zR00V$w5F6i+018jrG?)(L;L,L(FaS^GfC3~u1I7RV1LYJF0b&7#2;3,4r_]%Mz:o%j0wLCu03,l~NT3QpY-X@+$N&~0fC35c0R#W?0:uL^VgLXlFSrE101*H%17E%%)QDCH00#wHNGHGK0bmp^1p,8dM*rV]c:mG:LOL)e1)u,~fYiT8Kn6f@2nMC%3X91QApn3H2hd.1rceJ6hQu&bLJ^Mi0uBtw.N#Pk(%47$0uo326~%th3P?oM5f%ullMLW0bjTsqz%)msNowXK0MJ!~08^L;U8o4yQ%DODhyk!wlSg#zN?F3LfD$Hk2Jpk!0wFF=NQg.8KM)Uq872b)/:*ML06aR&AZP([TLD(35oE,PZPFsNQUGi.Ap%uDvIb#~6LJ6m5CfnOUO3o*5CcF6Aw&(K5C92*1@F-81sYsJA7EB8Js.!OT[UEj!~h4V01*H-1fE8u6aWYW0Ei6%1BDB4*nk6OPM[pYJ_Bl&+.*s+ARmJGF#rPo7/gt-5F3BT01iMP08=TI,.1a@02r"⟩
attribute [irreducible] originalsPayload
def originals : Array Nat := (originalsPayload.decode.getD #[]).map Int.toNat
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles
