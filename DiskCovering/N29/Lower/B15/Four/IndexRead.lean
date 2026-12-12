module

public import DiskCovering.N29.Lower.B15.Four.Index

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id price)
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n}

/-- A single physical embedding and all four signed tariffs on the deep
vertices of the returned original source graph. -/
structure Reading (i : Id) (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) where
  site : Fin 14 ↪ Fin n
  rim : ∀ j,site (shellId j)∈shellSet D Q
  deep : ∀ j,site (deepId j)∈deepSet D Q
  faces : (cells i).image (fun f=>f.image site)=central D Q

def Reading.price {i : Id} (B : Reading i D Q) (z : Fin n):ℤ:=
  ∑ j : Fin 4,if B.site (deepId j)=z then weight i j else 0

theorem Reading.bills {i : Id} (B : Reading i D Q) (j : Fin 4) :
    B.price (B.site (deepId j))=weight i j:=by
  have inj : Function.Injective deepId:=fun x y h=>Fin.ext (by
    have e:=congrArg Fin.val h;dsimp only [deepId] at e;omega)
  simp [Reading.price,B.site.injective.eq_iff,inj.eq_iff]

private theorem face_image (Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v) (G : FaceSet 14) (f : Bool) (a : Fin 10) (p : Fin 24)
    (eq : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit G f a p=Z.plan.faces) :
    G.image (fun t => t.image (fun j => Z.label (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel f a p j)))=central D Q := by
  have mm := Z.cells
  rw [←eq,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit,Finset.image_image] at mm
  simpa only [Function.comp_def,Finset.image_image] using mm

private theorem placed_of_orbit (Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v) (idx : Id) (f : Bool) (a : Fin 10) (p : Fin 24)
    (eq : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit (cells idx) f a p=Z.plan.faces) : Nonempty (Reading idx D Q) := by
  let ρ : Fin 14 ↪ Fin 14:=⟨DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel f a p,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel_injective f a p⟩
  let b:=ρ.trans Z.label
  have hi (j : Fin 4) : b (deepId j)=Z.label (deepId (rename p j)):=by simp [b,ρ,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel,deepId]
  have rim (j : Fin 10) : b (shellId j)∈shellSet D Q:=by
    let q:=if f then a-j else a+j
    have same : b (shellId j)=Z.label (shellId q):=by simp [b,ρ,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel,shellId,j.isLt,q]
    rw [same,Z.shell];exact Z.rim _
  exact ⟨⟨b,rim,fun j=>(hi j).symm ▸ Z.deep _,face_image Z (cells idx) f a p eq⟩⟩

theorem placed (Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v) {H : Hit} (found : lookup Z.plan.faces=some H) : Nonempty (Reading H.1 D Q) := by
  obtain ⟨idx,f,a,p⟩:=H
  exact placed_of_orbit Z idx f a p (@lookup_sound Z.plan.faces (idx,f,a,p) found)

theorem positive_address {i : Id} (B : Reading i D Q) (excluded : ¬DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Realizes D Q) : 0< i.val:=by
  by_contra! z
  have eq : i=0:=Fin.ext (by omega)
  subst i
  exact excluded ⟨B.site,B.deep,by rw [←first.1];exact B.faces⟩

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index
