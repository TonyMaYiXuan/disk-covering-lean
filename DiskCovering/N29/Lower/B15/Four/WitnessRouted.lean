module

public import DiskCovering.N29.Lower.B15.Four.WitnessWhole
meta import DiskCovering.N29.Lower.B15.Four.WitnessWhole

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
theorem verifiedPath : skeleton 0=true:=by native_decide
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
theorem verifiedClaw : skeleton 1=true:=by native_decide
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
theorem verifiedTail : skeleton 2=true:=by native_decide
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
theorem verifiedDiamond : skeleton 3=true:=by native_decide
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading)
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (price)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
theorem all_verified : all=true:=by
  apply List.all_eq_true.mpr
  intro k _
  change skeleton k=true
  fin_cases k
  · exact verifiedPath
  · exact verifiedClaw
  · exact verifiedTail
  · exact verifiedDiamond

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

structure Supplemental (j : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.Slot) (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) where
  site : Fin 14 ↪ Fin n
  rim : ∀ q,site (shellId q)∈shellSet D Q
  deep : ∀ q,site (deepId q)∈deepSet D Q
  faces : (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells j).image (fun f=>f.image site)=central D Q

private theorem place_orbit {v : Fin 10→Fin n} (Z : Named D Q v) (G : FaceSet 14) {p : Pose}
    (eq : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit G p.1 p.2.1 p.2.2=Z.plan.faces) :
    ∃ b : Fin 14 ↪ Fin n, (∀ q,b (shellId q)∈shellSet D Q) ∧
      (∀ q,b (deepId q)∈deepSet D Q) ∧ G.image (fun f=>f.image b)=central D Q := by
  let ρ : Fin 14 ↪ Fin 14:=⟨DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel p.1 p.2.1 p.2.2,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel_injective _ _ _⟩
  let b:=ρ.trans Z.label
  have hi (i : Fin 4) : b (deepId i)=Z.label (deepId (rename p.2.2 i)):=by simp [b,ρ,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel,deepId]
  have rim (i : Fin 10) : b (shellId i)∈shellSet D Q:=by
    let q:=if p.1 then p.2.1-i else p.2.1+i
    have same : b (shellId i)=Z.label (shellId q):=by simp [b,ρ,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel,shellId,i.isLt,q]
    rw [same,Z.shell];exact Z.rim _
  refine ⟨b,rim,fun i=>(hi i).symm ▸ Z.deep _,?_⟩
  have mm:=Z.cells
  rw [←eq] at mm
  change G.image (fun f=>f.image (fun x=>Z.label (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel p.1 p.2.1 p.2.2 x)))=_
  simpa only [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit,Finset.image_image,Function.comp_def] using mm

theorem extra {v : Fin 10→Fin n} (Z : Named D Q v) {j : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.Slot} {p : Pose}
    (eq : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells j) p.1 p.2.1 p.2.2=Z.plan.faces) : Nonempty (Supplemental j D Q) := by
  obtain ⟨b,rim,deep,faces⟩ := place_orbit Z (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells j) eq
  exact ⟨⟨b,rim,deep,faces⟩⟩

def Classified (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n):Prop:=
  ∀ sz : m=10,∀ Z : Named D Q (fun j=>v (finCongr sz.symm j)),
    (∃ H : Hit,lookup Z.plan.faces=some H ∧ ∃ B : Reading H.1 D Q,∀ j,B.price (B.site (deepId j))=weight H.1 j) ∨
    ∃ j : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.Slot,∃ p : Pose,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells j) p.1 p.2.1 p.2.2=Z.plan.faces ∧ Nonempty (Supplemental j D Q)

theorem original {v : Fin m→Fin n} (A : Admitted D Q v) : Classified D Q v:=by
  intro sz Z
  obtain ⟨⟨i,p⟩,_,matched⟩:=whole all_verified Z.plan Z.valid (A sz Z)
  by_cases old : i.val<6188
  · let H : Hit:=(⟨i.val,old⟩,p)
    have verified : forward H=Z.plan.faces:=by simpa only [assigned,graph,dite_eq_left old,forward,H] using matched
    obtain ⟨H',found⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.witness H verified
    obtain ⟨B⟩:=placed Z found
    exact Or.inl ⟨H',found,B,B.bills⟩
  · let j : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.Slot:=⟨i.val-6188,by omega⟩
    have eq : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells j) p.1 p.2.1 p.2.2=Z.plan.faces:=by
      simpa only [assigned,graph,dite_eq_right old,j] using matched
    exact Or.inr ⟨j,p,eq,extra Z eq⟩

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
