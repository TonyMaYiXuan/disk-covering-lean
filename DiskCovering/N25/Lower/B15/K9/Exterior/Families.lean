module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreFaces
public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
open DiskCovering.Geometry.Basic (length)

def Route.fitsCore (r : Route) (faces : Finset (Finset Nat)) : Bool :=
  (List.finRange (entry r.source).stars).all (fun f => fits faces r.choice[f.val]!)

def models : Array (Fin 97 × Core.NineCore.Frame) := #[(56,(0,false)), (56,(0,true)), (56,(1,false)), (56,(1,true)), (56,(2,false)), (56,(2,true)), (56,(3,false)), (56,(3,true)), (56,(4,false)), (56,(4,true)), (56,(5,false)), (56,(5,true)), (56,(6,false)), (56,(6,true)), (56,(7,false)), (56,(7,true)), (56,(8,false)), (56,(8,true)), (62,(0,false)), (62,(0,true)), (62,(1,false)), (62,(1,true)), (62,(2,false)), (62,(2,true)), (62,(3,false)), (62,(3,true)), (62,(4,false)), (62,(4,true)), (62,(5,false)), (62,(5,true)), (62,(6,false)), (62,(6,true)), (62,(7,false)), (62,(7,true)), (62,(8,false)), (62,(8,true)), (67,(0,false)), (67,(0,true)), (67,(1,false)), (67,(1,true)), (67,(2,false)), (67,(2,true)), (67,(3,false)), (67,(3,true)), (67,(4,false)), (67,(4,true)), (67,(5,false)), (67,(5,true)), (67,(6,false)), (67,(6,true)), (67,(7,false)), (67,(7,true)), (67,(8,false)), (67,(8,true)), (77,(0,false)), (77,(0,true)), (77,(1,false)), (77,(1,true)), (77,(2,false)), (77,(2,true)), (77,(3,false)), (77,(3,true)), (77,(4,false)), (77,(4,true)), (77,(5,false)), (77,(5,true)), (77,(6,false)), (77,(6,true)), (77,(7,false)), (77,(7,true)), (77,(8,false)), (77,(8,true)), (88,(0,false)), (88,(0,true)), (88,(1,false)), (88,(1,true)), (88,(2,false)), (88,(2,true)), (88,(3,false)), (88,(3,true)), (88,(4,false)), (89,(0,false)), (89,(0,true)), (89,(1,false)), (89,(1,true)), (89,(2,false)), (89,(3,false)), (89,(4,false)), (89,(5,false)), (89,(6,false)), (90,(0,false)), (90,(0,true)), (90,(1,false)), (90,(1,true)), (90,(2,false)), (90,(2,true)), (90,(3,false)), (90,(3,true)), (90,(4,false)), (90,(4,true)), (90,(5,false)), (90,(5,true)), (90,(6,false)), (90,(6,true)), (90,(7,false)), (90,(7,true)), (90,(8,false)), (90,(8,true)), (91,(0,false)), (91,(1,false)), (91,(2,false)), (91,(3,false)), (91,(4,false)), (91,(5,false)), (91,(6,false)), (91,(7,false)), (91,(8,false)), (92,(0,false)), (92,(0,true)), (92,(1,true)), (93,(0,false)), (93,(0,true)), (93,(1,false)), (93,(1,true)), (93,(2,false)), (93,(2,true)), (93,(3,false)), (93,(3,true)), (93,(4,true)), (94,(0,false)), (94,(0,true)), (94,(1,false)), (94,(1,true)), (94,(2,false)), (94,(2,true)), (94,(3,true)), (94,(4,true)), (94,(5,true)), (95,(0,false)), (95,(0,true)), (95,(1,false)), (95,(1,true)), (95,(2,false)), (95,(3,false)), (95,(4,false)), (95,(5,false)), (95,(6,false))]

def terminalFaces (g : Fin 97 × Core.NineCore.Frame) : Finset (Finset Nat) :=
  let central := Core.NineCore.graph g.1
  (Core.NineCore.cliqueFaces central.1 central.2).image (fun f => f.image (Core.NineCore.Frame.turn g.2))

def familyFaces : Array (Finset (Finset Nat)) := models.map terminalFaces

def model (k : Fin 147) : Finset (Finset Nat) := familyFaces[k.val]!

structure Family where
  route : Route
  targets : List (Fin 147)

def Family.check (f : Family) : Bool :=
  f.route.check && f.targets.all (fun k => f.route.fitsCore (model k))

private def readTarget : Exact.Certificate.CompactStream.Reader (Fin 147) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < 147 then some (⟨v, h⟩, c) else none

private def readFamily : Exact.Certificate.CompactStream.Reader Family := fun c => do
  let (route, c) ← readRoute c
  let (targets, c) ← Exact.Certificate.CompactStream.readList readTarget c
  return (⟨route, targets⟩, c)

@[no_expose] def decodeFamilies (p : Exact.Certificate.CompactStream.Payload) : Option (List Family) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readFamily)

@[no_expose] def checkFamiliesPayload (count : Nat) (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  match decodeFamilies p with
  | some rs => rs.length == count && rs.all Family.check
  | none => false

theorem decodeFamilies_sound (count : Nat) (p : Exact.Certificate.CompactStream.Payload)
    (h : checkFamiliesPayload count p = true) :
    ((decodeFamilies p).getD []).all Family.check = true := by
  unfold checkFamiliesPayload at h
  cases hd : decodeFamilies p with
  | none => simp [hd] at h
  | some rs =>
      simp only [hd, Option.getD_some, Bool.and_eq_true] at h ⊢
      exact h.2

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
