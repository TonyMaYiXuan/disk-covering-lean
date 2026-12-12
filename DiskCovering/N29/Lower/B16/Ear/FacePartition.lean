module

public import DiskCovering.N29.Lower.B16.SingleEarAccount
public import DiskCovering.N29.Lower.B15.ClusterPayment
meta import DiskCovering.N29.Lower.B16.SingleEarAccount

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed body demand identity η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea
open B15.Classification.AnnularPrice.Cluster (outerFace row_one outer_injective Frame aggregate_at charged Tariff)
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

/-- Cutting the ear keeps precisely the original central faces and the shell-side SSO faces.
Their order and the labels of their supporters are inherited from the given shell patch. -/
theorem split_body (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (hn : n=29) (q13 : Q.card=13) (wide : P.size=10 ∨ P.size=11) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (R : Compressed D hb i) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    let C:=onBlock D.labels.1 Q;let S:=Finset.univ.image (outerFace P)
    C.card+P.size=24 ∧ Function.Injective (outerFace P) ∧ Disjoint C S ∧ C∪S=body D hb i ∧
      demand R T=(∑ f∈C,area T d f)+∑ j,charged η T (outerFace P j) := by
  let O:=positiveOwners d
  let C:=onBlock D.labels.1 Q
  let S:=Finset.univ.image (outerFace P)
  let B:=body D hb i
  have hc : C.card+P.size=24 := by have c:=P.face_count;change C.card+P.size+2=2*Q.card at c;omega
  have cycle : B15.Classification.AnnularPrice.Cluster.Frame P.size := by
    rcases wide with ten|eleven
    · rw [ten];unfold B15.Classification.AnnularPrice.Cluster.Frame Function.Injective;native_decide
    · rw [eleven];unfold B15.Classification.AnnularPrice.Cluster.Frame Function.Injective;native_decide
  have inj:=outer_injective P A cycle
  have hs : S.card=P.size := by simp [S,Finset.card_image_of_injective _ inj]
  have core0 (f) (m:f∈C) : Disjoint f O := Finset.disjoint_left.mpr
    (fun j hj=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp m).2 hj))
  have shell1 (f) (m:f∈S) : f∈D.labels.1 ∧ (f∩O).card=1 := by
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m;exact Finset.mem_filter.mp (row_one P A j)
  have account:=identity M hn one R T pos (η:ℝ)
  have hb24 : B.card=24 := account.1
  have e3 : ((triangle D hb i)∩O).card=3 := by
    have fac:=Finset.mem_filter.mp (one.2.1.symm ▸ Finset.mem_singleton_self (triangle D hb i) :
      triangle D hb i∈B17.K10.Classification.SeventeenTen.BridgeEars.allOwner D)
    rw [Finset.inter_eq_left.mpr fac.2,(D.incidences.faces _ fac.1).1]
  have dis : Disjoint C S := Finset.disjoint_left.mpr (fun f c s=>by
    have z:=(shell1 f s).2;rw [Finset.disjoint_iff_inter_eq_empty.mp (core0 f c)] at z;simp at z)
  have part : C∪S=B := by
    apply Finset.eq_of_subset_of_card_le
    · intro f h
      have small : f∈D.labels.1 ∧ (f∩O).card≤1 := by
        rcases Finset.mem_union.mp h with c|s
        · exact ⟨(Finset.mem_filter.mp c).1,by rw [Finset.disjoint_iff_inter_eq_empty.mp (core0 f c),Finset.card_empty]; omega⟩
        · exact ⟨(shell1 f s).1,(shell1 f s).2.le⟩
      have oneOrZero:=small.2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun e=>by subst f;omega,small.1⟩,
        fun s=>by have two:=(Finset.mem_filter.mp s).2;change (f∩O).card=2 at two;omega⟩
    · rw [hb24,Finset.card_union_of_disjoint dis,hs,hc]
  have central : (∑ f∈C,charged η T f)=∑ f∈C,area T d f := by
    apply Finset.sum_congr rfl;intro f c
    have empty : f∩positiveOwners d=∅ := Finset.disjoint_iff_inter_eq_empty.mp (core0 f c)
    simp [charged,ownerAngle,empty]
  have shell : (∑ f∈S,charged η T f)=∑ j,charged η T (outerFace P j) := by
    dsimp only [S];rw [Finset.sum_image];intro x _ y _ h;exact inj h
  have net : demand R T=∑ f∈B,charged η T f := account.2
  rw [←part,Finset.sum_union dis,central,shell] at net
  exact ⟨hc,inj,dis,part,net⟩
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar
