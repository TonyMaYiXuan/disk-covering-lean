module

public import DiskCovering.N29.Lower.B15.Four.AlternatingExit
public import DiskCovering.N29.Lower.B15.Four.MaskDirectory
meta import DiskCovering.N29.Lower.B15.Four.AlternatingExit
meta import DiskCovering.N29.Lower.B15.Four.MaskDirectory

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (active)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (offset)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index Index.Domain Index.Domain.Witness
open scoped Classical BigOperators
noncomputable section
abbrev Sites:=Finset.univ.image shellId
def eligible (i : Entry):=decide ((shellRows (Index.Domain.Witness.graph i)).card≤2 ∧ Tariff.Mask.Book.code i=0)
def old := (List.finRange 6188).filter (fun i=>eligible (Tariff.Mask.Book.originalId i))
def additional := (List.finRange 302).filter (fun i=>eligible (Tariff.Mask.Book.supplementaryId i))

set_option maxHeartbeats 0 in
theorem sizes : old.length=1237 ∧ additional.length=96:=by native_decide

theorem rim_iff : ∀ (p : Pose) (j : Fin 14),DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel p.1 p.2.1 p.2.2 j∈Sites ↔ j∈Sites:=by native_decide
theorem same_ears (G : FaceSet 14) (p : Pose) :
    (shellRows (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit G p.1 p.2.1 p.2.2)).card=(shellRows G).card:=by
  let v:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel p.1 p.2.1 p.2.2
  let F:=fun f : Finset (Fin 14)=>f.image v
  have inj : Function.Injective F:=Finset.image_injective (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel_injective _ _ _)
  have iff (f) : F f⊆Sites ↔ f⊆Sites:=by
    constructor
    · intro q j h;exact (rim_iff p j).mp (q (Finset.mem_image_of_mem v h))
    · intro q u h;obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp h;exact (rim_iff p j).mpr (q jm)
  have eq : shellRows (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit G p.1 p.2.1 p.2.2)=(shellRows G).image F:=by
    ext f
    constructor
    · intro m;obtain ⟨fm,outer⟩:=Finset.mem_filter.mp m
      obtain ⟨g,gm,rfl⟩:=Finset.mem_image.mp fm
      exact Finset.mem_image_of_mem F (Finset.mem_filter.mpr ⟨gm,(iff g).mp outer⟩)
    · intro m;obtain ⟨g,gm,rfl⟩:=Finset.mem_image.mp m
      obtain ⟨real,outer⟩:=Finset.mem_filter.mp gm
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem F real,(iff g).mpr outer⟩
  rw [eq,Finset.card_image_of_injective _ inj]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : S→Fin n}

/-- One witness includes the complete constructive recipe, the actual directory
row, its original pose and the fourteen physical sites of that same row. -/
structure Source (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : S→Fin n) where
  cut : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v
  id : Entry
  pose : Pose
  primitive : Index.Domain.Witness.read cut.plan.k cut.plan.offset cut.plan.width (List.ofFn cut.plan.counts) cut.plan.ears=some (id,pose)
  named : assigned (id,pose)=cut.plan.faces
  active : eligible id=true
  physical : Fin 14 ↪ Fin n
  start : S
  shell : ∀ j,physical (shellId j)=v (Port.Align.shift pose.1 start j)
  outer : ∀ j,physical (shellId j)∈shellSet D Q
  deep : ∀ j,physical (deepId j)∈deepSet D Q
  faces : (Index.Domain.Witness.graph id).image (fun f=>f.image physical)=central D Q

theorem Source.chosen (E : Source D Q v) :
    (∃ i∈old,Tariff.Mask.Book.originalId i=E.id ∧ ∃ B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading i D Q,
      B.site=E.physical ∧ (∀ j,B.price (B.site (deepId j))=weight i j)) ∨
    (∃ j∈additional,Tariff.Mask.Book.supplementaryId j=E.id ∧ ∃ B : Supplemental j D Q,B.site=E.physical):=by
  by_cases orig : E.id.val<6188
  · let i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id:=⟨E.id.val,orig⟩
    have id : Tariff.Mask.Book.originalId i=E.id:=Fin.ext rfl
    have counted : i∈old:=List.mem_filter.mpr ⟨List.mem_finRange i,by rw [id];exact E.active⟩
    have faces : (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.cells i).image (fun f=>f.image E.physical)=central D Q:=by
      simpa only [Index.Domain.Witness.graph,dite_eq_left orig,i] using E.faces
    let B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading i D Q:=⟨E.physical,E.outer,E.deep,faces⟩
    exact Or.inl ⟨i,counted,id,B,rfl,B.bills⟩
  · let j : Index.Supplement.Slot:=⟨E.id.val-6188,by have:=E.id.isLt;omega⟩
    have id : Tariff.Mask.Book.supplementaryId j=E.id:=Fin.ext (by dsimp [Tariff.Mask.Book.supplementaryId,j];omega)
    have counted : j∈additional:=List.mem_filter.mpr ⟨List.mem_finRange j,by rw [id];exact E.active⟩
    have faces : (Index.Supplement.cells j).image (fun f=>f.image E.physical)=central D Q:=by
      simpa only [Index.Domain.Witness.graph,dite_eq_right orig,j] using E.faces
    exact Or.inr ⟨j,counted,id,⟨E.physical,E.outer,E.deep,faces⟩,rfl⟩

theorem route (Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v) (ok : Required Z.plan.faces) (remaining : Tariff.Mask.Book.Remaining D Q) :
    Nonempty (Source D Q v):=by
  obtain ⟨⟨i,p⟩,indexed,eq⟩:=whole all_verified Z.plan Z.valid ok
  let ρ : Fin 14 ↪ Fin 14:=⟨DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel p.1 p.2.1 p.2.2,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel_injective _ _ _⟩
  let b:=ρ.trans Z.label
  have lo (j : S) : b (shellId j)=Z.label (shellId (if p.1 then p.2.1-j else p.2.1+j)):=by
    simp [b,ρ,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel,shellId,j.isLt]
  have hi (j : Fin 4) : b (deepId j)=Z.label (deepId (rename p.2.2 j)):=by simp [b,ρ,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel,deepId]
  have dd (j) : b (deepId j)∈deepSet D Q:=(hi j).symm ▸ Z.deep _
  have ss (j) : b (shellId j)∈shellSet D Q:=by rw [lo,Z.shell];exact Z.rim _
  have faces : (Index.Domain.Witness.graph i).image (fun f=>f.image b)=central D Q:=by
    have actual:=Z.cells
    rw [←eq] at actual
    rw [assigned,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit,Finset.image_image] at actual
    rw [←actual]
    apply Finset.image_congr
    intro f _
    simp only [Function.comp_apply,Finset.image_image]
    rfl
  have ears : (shellRows (Index.Domain.Witness.graph i)).card≤2:=by
    rw [←same_ears _ p]
    change (shellRows (assigned (i,p))).card≤2
    rw [eq];exact ok.2.2
  have zero : Tariff.Mask.Book.code i=0:=by
    by_cases original : i.val<6188
    · let a : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id:=⟨i.val,original⟩
      have e : Tariff.Mask.Book.originalId a=i:=Fin.ext rfl
      have placed : (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.cells a).image (fun f=>f.image b)=central D Q:=by simpa only [Index.Domain.Witness.graph,dite_eq_left original,a] using faces
      rw [←e];exact remaining.1 a ⟨b,ss,dd,placed⟩
    · let a : Index.Supplement.Slot:=⟨i.val-6188,by omega⟩
      have e : Tariff.Mask.Book.supplementaryId a=i:=Fin.ext (by dsimp [Tariff.Mask.Book.supplementaryId,a];omega)
      have placed : (Index.Supplement.cells a).image (fun f=>f.image b)=central D Q:=by simpa only [Index.Domain.Witness.graph,dite_eq_right original,a] using faces
      rw [←e];exact remaining.2 a ⟨b,ss,dd,placed⟩
  refine ⟨⟨Z,i,p,indexed,eq,decide_eq_true ⟨ears,zero⟩,b,Z.start+p.2.1,?_,ss,dd,faces⟩⟩
  intro j
  rw [lo,Z.shell]
  apply congrArg v
  exact (by decide : ∀ (c a j : S) (f : Bool),c+(if f then a-j else a+j)=Port.Align.shift f (c+a) j) Z.start _ j p.1

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory
