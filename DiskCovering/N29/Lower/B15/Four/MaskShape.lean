module

public import DiskCovering.N29.Lower.B15.Four.RepairFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet Orientation PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading area)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id)
open Index.Domain.Witness DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators

def deepLabels : Finset (Fin 14):=Finset.univ.image deepId

structure Embedded {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (G : FaceSet 14) where
  site : Fin 14 ↪ Fin n
  deep : ∀ j,site (deepId j)∈deepSet D Q
  faces : G.image (fun f=>f.image site)=central D Q

def boundary (G : FaceSet 14) (f : Finset (Fin 14)):=(boundarySides G f).card
def num (C f : Finset (Fin 14)):=(f∩C).card
def roof (G : FaceSet 14) (C f : Finset (Fin 14)) : ℚ:=
  if num C f=0 then 13/10+boundary G f*(2743/5000)
  else if boundary G f=1 then 249/100
  else if num C f=1 then 2081/1000
  else if num C f=2 then 2763/1000 else 3374/1000

def validFace (G : FaceSet 14) (C f : Finset (Fin 14)) : Prop:=
  (0<num C f → boundary G f≤1) ∧ (boundary G f=1 → num C f≤1)
instance (G : FaceSet 14) (C f : Finset (Fin 14)) : Decidable (validFace G C f):=by unfold validFace;infer_instance

def threshold : ℚ:=2*(314159/100000)*(99/8+77/100)-15*(38967/10000)
def credit (C : Finset (Fin 14)) : ℚ:=66/100*(2*(314159/100000))*C.card
def accepts (G : FaceSet 14) (C : Finset (Fin 14)) : Bool:=decide (
  C⊆deepLabels ∧ (∀ f∈G,validFace G C f) ∧ (∑ f∈G,roof G C f)<threshold+credit C)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {G : FaceSet 14}

def original {i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id} (B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading i D Q) : Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.cells i):=⟨B.site,B.deep,B.faces⟩
def extra {i : Index.Supplement.Slot} (B : Supplemental i D Q) : Embedded D Q (Index.Supplement.cells i):=⟨B.site,B.deep,B.faces⟩

theorem member (B : Embedded D Q G) {f : Finset (Fin 14)} (fm : f∈G) : f.image B.site∈central D Q:=
  B.faces ▸ Finset.mem_image_of_mem _ fm

theorem three (B : Embedded D Q G) {f : Finset (Fin 14)} (fm : f∈G) : f.card=3:=by
  have h:=(D.incidences.faces _ (Finset.mem_filter.mp (member B fm)).1).1
  rwa [Finset.card_image_of_injective _ B.site.injective] at h

theorem deepPoint (B : Embedded D Q G) {C : Finset (Fin 14)} (take : C⊆deepLabels) {z : Fin 14}
    (zm : z∈C) : B.site z∈deepSet D Q:=by
  obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (take zm)
  exact eq ▸ B.deep j

theorem pay_eq (B : Embedded D Q G) (A : Autonomous d mark r D.labels Q)
    (T : Orientation D.labels) {f : Finset (Fin 14)} (fm : f∈G) :
    pay T (f.image B.site)=DiskCovering.N29.Lower.Classification.OriginalArea.area T d (f.image B.site):=by
  have no : Disjoint (f.image B.site) (positiveOwners d):=Finset.disjoint_left.mpr
    (fun j hj=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp (member B fm)).2 hj))
  simp [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp no]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
