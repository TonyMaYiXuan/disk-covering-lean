module

public import DiskCovering.N29.Lower.B16.DeepFourTax
public import DiskCovering.N29.Lower.B16.RingAdvances

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen.Wide
open scoped Classical BigOperators
noncomputable section
variable {n k:ℕ} [NeZero k] {r:ℝ} {d:Fin n→Point} {mark:Fin n→Rim} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}

/-- The real low star pays into a specified part of the measured triangulation.
If every deep degree is large, the low degree occurs at a measured shell word position. -/
def LowShape (D:PhysicalDiagram d mark r) (Q:Finset (Fin n)) {v o:Fin k→Fin n}
    (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) : Prop :=
  WholeTax D ∧ ( (∃ x∈B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 x).card=4 ∧
        Four.Loss D (onBlock D.labels.1 Q) (133/100) ∧ Four.Loss D (Four.band D Q v o) (179/100) ∧
        Four.Loss D D.labels.1 (179/100)) ∨
    (∃ x∈B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 x).card=5 ∧
        (∀ y∈B15.Classification.FifteenOuter.deep D Q,5≤(neighbors D.labels.1 y).card) ∧
        Four.Loss D (onBlock D.labels.1 Q) (27/100)) ∨
    ((∀ x∈B15.Classification.FifteenOuter.deep D Q,6≤(neighbors D.labels.1 x).card) ∧
        ∃ j:Fin k,2≤centralStar D Q (v (W.perm j))+W.g j ∧ centralStar D Q (v (W.perm j))+W.g j≤3) )

theorem low_shape (P:ShellPatch (positiveOwners d) Q D.labels.1) (hk:P.size=k) (size:P.size=10∨P.size=11∨P.size=12)
    (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q)
    (R:Full D Q v o) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (none:∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (low:LowStar D Q) : LowShape D Q W:=by
  refine ⟨low.2,?_⟩
  by_cases four:∃ z∈B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 z).card=4
  · obtain ⟨z,m,eq⟩:=four;exact Or.inl ⟨z,m,eq,Four.observations P size B M A R m eq⟩
  right
  have five (z) (m:z∈B15.Classification.FifteenOuter.deep D Q):5≤(neighbors D.labels.1 z).card:=by
    have lo:=(B.star z m).1
    have ne:(neighbors D.labels.1 z).card≠4:=fun eq=>four ⟨z,m,eq⟩
    omega
  by_cases existsFive:∃ z∈B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 z).card=5
  · obtain ⟨z,m,eq⟩:=existsFive
    refine Or.inl ⟨z,m,eq,five,?_⟩;intro T pos
    apply DiskCovering.N29.Lower.Classification.SmallStar.contained M T pos z (Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp m).1) eq.le
      _ (Finset.filter_subset _ _)
    intro f mf;obtain ⟨known,hit⟩:=Finset.mem_filter.mp mf
    exact Finset.mem_filter.mpr ⟨known,B.incident_in A m known hit⟩
  have six (z) (m:z∈B15.Classification.FifteenOuter.deep D Q):6≤(neighbors D.labels.1 z).card:=by
    have lo:=five z m;have ne:(neighbors D.labels.1 z).card≠5:=fun eq=>existsFive ⟨z,m,eq⟩;omega
  refine Or.inr ⟨six,?_⟩
  obtain ⟨z,m,degree⟩:=low.1
  have bounds:=Finset.mem_Icc.mp degree
  have shellMem:z∈shell Q (positiveOwners d) D.labels.1:=by
    by_contra outside;have high:=six z (Finset.mem_sdiff.mpr ⟨m,outside⟩);omega
  change z∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) at shellMem
  rw [←R.labels.2.1] at shellMem
  obtain ⟨j,_,e⟩:=Finset.mem_image.mp shellMem
  let a:=W.perm.symm j
  have same:v (W.perm a)=z:=by simpa [a] using e
  have eq:=local_degree P hk R A W none a
  rw [same] at eq
  refine ⟨a,?_⟩;rw [same];omega
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
