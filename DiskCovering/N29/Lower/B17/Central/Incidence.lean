module

public import DiskCovering.N29.Lower.B17.Central.Labels
public import DiskCovering.N29.Lower.Classification.LabelIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.LabelIncidence
open scoped Classical
noncomputable section
variable {m n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}

def Labels.faces (L : Labels D Q P hb) := pull L.core D.labels.1
def Labels.edges (L : Labels D Q P hb) := pull L.core (diskEdges D.labels.1)
def Labels.total (L : Labels D Q P hb) := pull L.centers D.labels.1

theorem Labels.real (L : Labels D Q P hb) :
    L.faces.image (fun f=>f.map L.core)=onBlock D.labels.1 Q ∧
    L.edges.image (fun e=>e.map L.core)=onBlock (diskEdges D.labels.1) Q := by
  constructor <;> simpa only [faces,edges,L.core_set] using push L.core _
private theorem mapped_inj (e : Fin m↪Fin n) : Function.Injective (fun z : Finset (Fin m)=>z.map e) := by
  intro a b h
  change a.map e=b.map e at h
  ext i
  have v : e i∈a.map e ↔ e i∈b.map e := by rw [h]
  simpa using v

theorem Labels.counts (L : Labels D Q P hb) (q : Q.card=12) :
    L.faces.card+P.size+2=24 ∧ L.edges.card+P.size+3=36 := by
  obtain ⟨f,e⟩:=L.real
  have a:=congrArg Finset.card f
  have b:=congrArg Finset.card e
  rw [Finset.card_image_of_injective _ (mapped_inj L.core)] at a b
  have ff:=P.face_count;have ee:=P.edge_count;omega

theorem Labels.full (L : Labels D Q P hb) (hn : n=29) :
    L.total.image (fun f=>f.map L.centers)=D.labels.1 := by
  have range : Finset.univ.image L.centers=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ L.centers.injective]
    simp [hn]
  rw [total,push,range]
  ext f;simp [onBlock]

theorem Labels.circle (L : Labels D Q P hb) (cover : covers n d r) {f : Finset (Fin 12)} (hf : f∈L.faces) :
    ∃ p,inUnitDisk p ∧ (∀ i∈f,sqDist (d (L.core i)) p≤r^2) ∧
      (∀ i∈f,∀ j∈f,sqDist p (d (L.core i))=sqDist p (d (L.core j))) := by
  have actual : f.map L.core∈D.labels.1 := (Finset.mem_filter.mp hf).2
  obtain ⟨p,p0,obs⟩:=D.face_rods cover actual
  have arm (i) (m : i∈f) := obs _ (Finset.mem_map.mpr ⟨i,m,rfl⟩)
  exact ⟨p,p0,fun i m=>(arm i m).1,fun i mi j mj=>le_antisymm ((arm i mi).2 _) ((arm j mj).2 _)⟩
end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
