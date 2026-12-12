module

public import DiskCovering.N29.Lower.B17.Central.Incidence

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch diskEdges onBlock positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}

def Labels.rim (L : Labels D Q P hb) (i : Fin 17) := L.centers (Fin.castAdd 12 i)
def Labels.slot (L : Labels D Q P hb) (i : Fin P.size) : Fin 12 := ⟨i.val,by have := L.shell_size;omega⟩
def rimSlot (i : Fin 17) := Fin.castAdd 12 i
def middleSlot (i : Fin 12) := Fin.natAdd 17 i

theorem Labels.rimEdges (L : Labels D Q P hb) :
    D.labels.2=Finset.univ.image (fun i : Fin 17=>(L.rim i,L.rim (nextOwner i))) := by
  simpa only [rim,L.owner_at] using (rim17 D hb).2.2

theorem Labels.shellFace (L : Labels D Q P hb) (i : Fin P.size) :
    ∃ o : Fin 17, L.rim o=P.supporter i ∧
      ({middleSlot (L.slot i),middleSlot (L.slot (finRotate P.size i)),rimSlot o}:Finset (Fin 29))∈L.total := by
  have own : P.supporter i∈Finset.univ.image (ownerAt D hb) :=
    Eq.mpr (congrArg (fun S : Finset (Fin n) => P.supporter i∈S) (rim17 D hb).2.1)
      (P.genuine_owner i)
  obtain ⟨j,_,who⟩:=Finset.mem_image.mp own
  refine ⟨j,by simpa only [rim,L.owner_at] using who,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  simpa only [Finset.map_insert,Finset.map_singleton,middleSlot,rimSlot,L.inner_at,slot,L.shell_at,L.owner_at,who] using P.outside i

theorem Labels.rods (L : Labels D Q P hb) (cover : covers n d r) {f : Finset (Fin 29)} (hf : f∈L.total) :
    ∃ p,inUnitDisk p ∧ (∀ i∈f,sqDist (d (L.centers i)) p≤r^2) ∧
      (∀ i∈f,∀ j∈f,sqDist p (d (L.centers i))=sqDist p (d (L.centers j))) := by
  obtain ⟨p,p0,obs⟩:=D.face_rods cover (Finset.mem_filter.mp hf).2
  have each (i) (m : i∈f) := obs _ (Finset.mem_map.mpr ⟨i,m,rfl⟩)
  exact ⟨p,p0,fun i m=>(each i m).1,fun i mi j mj=>le_antisymm ((each i mi).2 _) ((each j mj).2 _)⟩

def RealFrame (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) : Prop :=
  ∃ L : Labels D Q P hb,L.total.image (fun f=>f.map L.centers)=D.labels.1 ∧
    L.faces.image (fun f=>f.map L.core)=onBlock D.labels.1 Q ∧ L.edges.image (fun f=>f.map L.core)=onBlock (diskEdges D.labels.1) Q ∧
    L.faces.card+P.size+2=24 ∧ L.edges.card+P.size+3=36 ∧
    D.labels.2=Finset.univ.image (fun i : Fin 17=>(L.rim i,L.rim (nextOwner i))) ∧
    (∀ i : Fin P.size,∃ o : Fin 17,L.rim o=P.supporter i ∧
      ({middleSlot (L.slot i),middleSlot (L.slot (finRotate P.size i)),rimSlot o}:Finset (Fin 29))∈L.total) ∧
    ∀ f∈L.total,∃ p,inUnitDisk p ∧ (∀ i∈f,sqDist (d (L.centers i)) p≤r^2) ∧
      (∀ i∈f,∀ j∈f,sqDist p (d (L.centers i))=sqDist p (d (L.centers j)))

theorem frame (D : PhysicalDiagram d mark r) (cover : covers n d r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (hn : n=29) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d) :
    RealFrame D Q P hb := by
  obtain ⟨L⟩:=labels D (hb:=hb) P q full
  exact ⟨L,L.full hn,L.real.1,L.real.2,(L.counts q).1,(L.counts q).2,L.rimEdges,L.shellFace,fun _ m=>L.rods cover m⟩
end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
