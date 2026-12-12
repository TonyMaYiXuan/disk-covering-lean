module

public import DiskCovering.N29.Lower.B15.ThreeEarExit
public import DiskCovering.N29.Lower.B15.Four.IndexRead
meta import DiskCovering.N29.Lower.B15.ThreeEarExit
meta import DiskCovering.N29.Lower.B15.Four.IndexRead

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten (shellId)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped BigOperators Classical
def shellRows (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id):=(cells i).filter (fun f=>f⊆Finset.univ.image shellId)
def rowCount (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id):=(shellRows i).card

/-- Counting only the combinatorial source face arrays. -/
def histogram : Array ℕ:=(List.finRange 6188).foldl (fun a i=>
    let k:=rowCount i
    a.set! k (a.getD k 0+1)) (Array.replicate 7 0)

theorem counts_exact : histogram=#[307,1444,2518,1567,340,12,0] := by native_decide

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem paid_addresses {v : Fin 10→Fin n} {i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id} (B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading i D Q) (E : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Actual D Q v)
    (few : Few D Q v) : rowCount i≤2:=by
  let F:=(central D Q).filter (fun f=>f⊆shellSet D Q)
  have inc : (shellRows i).image (fun f=>f.image B.site)⊆F:=by
    intro f hf
    obtain ⟨g,gm,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨cell,outer⟩:=Finset.mem_filter.mp gm
    apply Finset.mem_filter.mpr
    refine ⟨B.faces ▸ Finset.mem_image_of_mem _ cell,?_⟩
    intro a ai
    obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp ai
    obtain ⟨t,_,eq⟩:=Finset.mem_image.mp (outer jm)
    exact eq ▸ B.rim t
  have cap:=Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ (Finset.image_injective B.site.injective)] at cap
  have eq : (starts D Q v).card=F.card:=(E rfl).1.2.2.1
  change (shellRows i).card≤2
  exact cap.trans (eq ▸ few rfl)

def Paid (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n):Prop:=
  ∀ sz : m=10,∀ Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q (fun j=>v (finCongr sz.symm j)),∀ H : Hit,
  lookup Z.plan.faces=some H → rowCount H.1≤2

theorem linked {v : Fin m→Fin n} (E : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Actual D Q v) (few : Few D Q v) : Paid D Q v:=by
  intro sz
  subst m
  intro Z H h
  obtain ⟨B⟩:=placed Z h
  exact paid_addresses B E few

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars
