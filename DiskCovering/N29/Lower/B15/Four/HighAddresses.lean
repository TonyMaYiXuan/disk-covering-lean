module

public import DiskCovering.N29.Lower.B15.Four.RepairData
public import DiskCovering.N29.Lower.B15.Four.HighStar
public import DiskCovering.N29.Lower.B15.Four.WitnessRouted
meta import DiskCovering.N29.Lower.B15.Four.RepairData
meta import DiskCovering.N29.Lower.B15.Four.HighStar
meta import DiskCovering.N29.Lower.B15.Four.WitnessRouted

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (AreaBounds Reading total)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem degrees_of_embedding {G : FaceSet 14} (b : Fin 14 ↪ Fin n)
    (placed : G.image (fun f=>f.image b)=central D Q)
    (deep : ∀ j,b (deepId j)∈deepSet D Q)
    (A : Autonomous d mark r D.labels Q) (all : Q∪positiveOwners d=Finset.univ)
    (cap : ∀ z∈deepSet D Q,(neighbors D.labels.1 z).card≤10) (j : Fin 4) : degree G j≤10:=by
  have inj := Finset.image_injective b.injective
  let z:=b (deepId j)
  have bound:=cap z (deep j)
  have eq:= (block_degree D A all (deep j)).2
  have incl : (G.filter (fun f=>deepId j∈f)).image (fun f=>f.image b)⊆(central D Q).filter (fun f=>z∈f):=by
    intro f fm
    obtain ⟨g,gm,rfl⟩:=Finset.mem_image.mp fm
    obtain ⟨gg,jm⟩:=Finset.mem_filter.mp gm
    exact Finset.mem_filter.mpr ⟨placed ▸ Finset.mem_image_of_mem _ gg,Finset.mem_image_of_mem _ jm⟩
  have c:=Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ inj,eq] at c
  exact c.trans bound

theorem extra_degree : degree (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells 288) 0=11:=by native_decide

theorem old_degrees (i : Fin 19) : ∃ j : Fin 4,11≤degree (cells (Tariff.Repair.oldHigh.get i)) j:=
  (by native_decide : ∀ k : Fin 19,∃ j : Fin 4,11≤degree (cells (Tariff.Repair.oldHigh.get k)) j) i

def DegreeLimits (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (_v : Fin m→Fin n):Prop:=
  ∀ _sz : m=10,(∀ z∈deepSet D Q,(neighbors D.labels.1 z).card≤10) ∧
    (∀ i (_B : Reading i D Q) (j : Fin 4),degree (cells i) j≤10) ∧
    (∀ i (_B : Supplemental i D Q) (j : Fin 4),degree (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells i) j≤10) ∧
    (∀ i : Fin 19,¬Nonempty (Reading (Tariff.Repair.oldHigh.get i) D Q)) ∧
    ¬Nonempty (Supplemental 288 D Q)

theorem bounded {v : Fin m→Fin n} (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (hb : (positiveOwners d).card=15) (q14 : Q.card=14)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (szP : P.size=m)
    (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) (areas : AreaBounds D Q v) :
    DegreeLimits D Q v:=by
  intro sz
  have total:=P.face_count
  have sixteen : (central D Q).card=16:=by change (central D Q).card+P.size+2=2*Q.card at total;omega
  have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,q14,hb,Finset.card_univ,Fintype.card_fin,hn])
  have high (z) (zm : z∈deepSet D Q) := Tariff.HighStar.max_degree M A all sixteen stokes (areas.tenLower sz) zm
  have old (i) (B : Reading i D Q) := degrees_of_embedding B.site B.faces B.deep A all high
  have add (i) (B : Supplemental i D Q) := degrees_of_embedding B.site B.faces B.deep A all high
  refine ⟨high,old,add,?_,?_⟩
  · rintro i ⟨B⟩
    obtain ⟨j,deg⟩:=old_degrees i
    have cap:=old _ B j
    omega
  · rintro ⟨B⟩
    have h:=add _ B 0
    rw [extra_degree] at h
    omega

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
