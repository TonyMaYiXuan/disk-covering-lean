module

public import DiskCovering.N29.Lower.B17.Central.NetworkPort

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Listed PhysicalDiagram Rim ShellPatch StrictArcFamily TurnBox positiveOwners switchPoint)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}

private theorem transfer {b : ℕ} (eq : b=17) (o : Fin b→Fin n) (t : TurnBox b) {B : Finset (Fin n)}
    {E : Finset (Fin n × Fin n)} (list : Listed B E o) (arcs : StrictArcFamily o d t) :
    ∃ u : TurnBox 17, Listed B E (o ∘ finCongr eq.symm) ∧ StrictArcFamily (o ∘ finCongr eq.symm) d u ∧
      ∀ i,switchPoint u i=switchPoint t (finCongr eq.symm i) := by
  subst b;exact ⟨t,by simpa using list,by simpa using arcs,fun _=>rfl⟩

def rim (L : Labels D Q P hb) (i : Fin 17) := L.centers (Fin.castAdd 12 i)

theorem ordered (D : PhysicalDiagram d mark r) {P : ShellPatch (positiveOwners d) Q D.labels.1}
    (L : Labels D Q P hb) :
    ∃ t : TurnBox 17,Listed (positiveOwners d) D.labels.2 (rim L) ∧ StrictArcFamily (rim L) d t ∧
      ∀ i,switchPoint t i=originalAnchor D hb i := by
  have eq : rim L=D.owner ∘ finCongr hb.symm:=funext L.owner_at
  rw [eq];exact transfer hb D.owner D.turns D.listed D.arcs

/-- The common original diagram carries one ordered labelling for the seventeen
anchors, all twenty-nine centers, and the thirty-nine equally distant real
witnesses. Each of the 151 distinct rods is paid at the same radius. -/
def Observed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) : Prop := ∃ (P : ShellPatch (positiveOwners d) Q D.labels.1) (L : Labels D Q P hb)
    (sz : P.size=10) (k : Fin 471) (pose : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (N : Physical D L (faces E L sz k pose)) (t : TurnBox 17),
    OriginalShellAngles L ∧ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk.required L.faces ∧ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.agrees L k pose ∧ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.RealizedShape L cover k pose ∧
    (∀ x∈Q\shell Q (positiveOwners d) D.labels.1,(neighbors D.labels.1 x).card+(origins D hb).card≤9) ∧
    Finset.univ.image (faces E L sz k pose)=D.labels.1 ∧ Function.Injective (faces E L sz k pose) ∧
    (Finset.univ.image (edge N.ports)).card=151 ∧ Listed (positiveOwners d) D.labels.2 (rim L) ∧
    StrictArcFamily (rim L) d t ∧ (∀ i,switchPoint t i=originalAnchor D hb i) ∧
    (∀ w : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.Word,(∀ j,(DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.row w j).map L.centers=faces E L sz k pose j) →
      Finset.univ.image (raw ∘ edge N.ports)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.rods (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.row w)) ∧
    ((∀ j,(DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.row DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.zeroWord j).map L.centers=faces E L sz k pose j) →
      Finset.univ.image (raw ∘ edge N.ports)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.unpack DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.zeroEdges) ∧
    ((∀ j,(DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.row DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.singleWord j).map L.centers=faces E L sz k pose j) →
      Finset.univ.image (raw ∘ edge N.ports)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.unpack DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.singleEdges)

theorem original (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hb : (positiveOwners d).card=17) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (C : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk.Catalogue D Q hb M.covering) : Observed D Q hb M.covering := by
  obtain ⟨P,L,sz,turn,sys,k,pose,real,shape,deg⟩:=C
  obtain ⟨E,eq,inj⟩:=full_faces M A P hb hn sz full coarse cap L k pose real
  have face (i) : faces E L sz k pose i∈D.labels.1:=eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨N⟩:=actual D M L hn _ face
  obtain ⟨t,listed,arcs,anchors⟩:=ordered D L
  exact ⟨P,L,sz,k,pose,E,N,t,turn,sys,real,shape,deg,eq,inj,count N.ports,listed,arcs,anchors,as_source N,original_pair N⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
