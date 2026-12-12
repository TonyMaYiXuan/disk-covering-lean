module

public import DiskCovering.N29.Lower.B16.K10.PortGates.Part00
public import DiskCovering.N29.Lower.B16.K10.PortGates.Part01
public import DiskCovering.N29.Lower.B16.K10.PortGates.Part02
public import DiskCovering.N29.Lower.B16.K10.PortGates.Part03
public import DiskCovering.N29.Lower.B16.K10.PortWitness

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
open DiskCovering.N29.Lower.B16.K10.PortGates.Classification.SixteenRingCore.TenDisk.Ports
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)

theorem every (s : Shape) (p : Port) : checked s p=true:=by
  fin_cases p
  · exact family0 s
  · exact family1 s
  · exact family2 s
  · exact family3 s

noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
variable {W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {hk:k=10}
def Active (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10):Prop :=
  ∃ L:Placement D Q W hk,¬DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window.forbidden L.index ∧
    (∀ f a,footprint L.index L.pose f a → ∃ j,W.g ((finCongr hk).symm j)≠DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Sparse97.runs.get f a j) ∧
    ((∃ s:Shape,index s=L.index) ∧ Physical W hk ∨ ∀ s:Shape,index s≠L.index)
theorem original (M:CappedMinimum 29 n r d) (inGraph:DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window.Active D Q W hk):Active D Q W hk:=by
  classical
  obtain ⟨L,chords,sd⟩:=inGraph
  refine ⟨L,chords,sd,?_⟩
  by_cases hit:∃ s:Shape,index s=L.index
  · obtain ⟨s,h⟩:=hit
    exact Or.inl ⟨⟨s,h⟩,measured M L s h (every s)⟩
  · exact Or.inr (fun s h=>hit ⟨s,h⟩)
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
