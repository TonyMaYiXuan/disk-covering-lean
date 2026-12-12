module

public import DiskCovering.N29.Lower.B17.Central.AnnularIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Listed PhysicalDiagram Rim ShellPatch StrictArcFamily TurnBox positiveOwners switchPoint)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
def Counted (S : Finset Slot) (F : Frame) (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) : Prop :=
  ∀ i : Slot,∀ x : ShellSlot,
    let size:=(Finset.univ.filter (fun j=>({o i,sh x}:Finset (Fin 29))⊆rows S F k p j)).card
    size=0 ∨ size=2

/-- Every normalized frame below has all of its horizontal and vertical
owner-shell incidences attached to the actual triangles, before choosing
an initial sector or a reflection. -/
structure Chart (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) where
  patch : ShellPatch (positiveOwners d) Q D.labels.1
  labels : Labels D Q patch hb
  size : patch.size=10
  key : Fin 471
  pose : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose
  ears : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb
  frame : Frame
  rods : Physical D labels (faces ears labels size key pose)
  turns : TurnBox 17
  shellAngles : OriginalShellAngles labels
  disk : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk.required labels.faces
  agrees : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.agrees labels key pose
  realized : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.RealizedShape labels cover key pose
  degrees : ∀ x∈Q\shell Q (positiveOwners d) D.labels.1,(neighbors D.labels.1 x).card+(origins D hb).card≤9
  coverFaces : Finset.univ.image (faces ears labels size key pose)=D.labels.1
  distinct : Function.Injective (faces ears labels size key pose)
  rodCount : (Finset.univ.image (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.edge rods.ports)).card=151
  listed : Listed (positiveOwners d) D.labels.2 (rim labels)
  arcs : StrictArcFamily (rim labels) d turns
  anchor : ∀ i,switchPoint turns i=originalAnchor D hb i
  bound : Bound ears patch size frame
  tip : ∀ a∈origins D hb,∀ j,frame.port j≠tip a
  counted : Counted (origins D hb) frame key pose
  row_real : ∀ j,(rows (origins D hb) frame key pose j).map labels.centers=faces ears labels size key pose j
  exact_rods : Finset.univ.image (raw ∘ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.edge rods.ports)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.rods (rows (origins D hb) frame key pose)

abbrev Observed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) := Nonempty (Chart D Q hb cover)

theorem original (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hb : (positiveOwners d).card=17) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (h : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.Observed D Q hb M.covering) : Observed D Q hb M.covering := by
  obtain ⟨P,L,sz,k,p,E,N,t,turn,sys,agree,shape,deg,all,inj,count,list,arcs,anchor,_⟩:=h
  obtain ⟨F,B⟩:=from_original P sz full E
  have eq:=mapped P sz L E F B k p
  have short : K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have excluded:= (enumerate D hb P A short).2
  have port (a) (m : a∈origins D hb) (j : ShellSlot) : F.port j≠tip a:=by
    intro id;exact (excluded a m).2 _ ((B.link j).trans (congrArg (ownerAt D hb) id))
  exact ⟨⟨P,L,sz,k,p,E,F,N,t,turn,sys,agree,shape,deg,all,inj,count,list,arcs,anchor,B,port,
    even P sz L E F B k p full all inj,eq,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.by_sites N _ eq⟩⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
