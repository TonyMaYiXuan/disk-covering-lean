module

public import DiskCovering.N29.Lower.B17.Central.Checked
public import DiskCovering.N29.Lower.B17.Central.Requirements
meta import DiskCovering.N29.Lower.B17.Central.Checked
meta import DiskCovering.N29.Lower.B17.Central.Requirements

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q D.labels.1}

theorem high_vertices : ∀ p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose,
    let hi:=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.permute p 10
    let lo:=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.permute p 11
    let s:=largeStar.image (fun f=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding p))
    10≤hi.val ∧ 10≤lo.val ∧ hi≠lo ∧ atVertex s hi=10 ∧ atVertex s lo=4 := by native_decide

def High (L : Labels D Q P hb) : Prop :=
  ∃ p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose,largeStar.image (fun f=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding p))=L.faces ∧
    largeStar.image (fun f=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.sites L p))=onBlock D.labels.1 Q ∧
    ∃ x y : Fin n,x≠y ∧ x∈Q \ shell Q (positiveOwners d) D.labels.1 ∧ y∈Q \ shell Q (positiveOwners d) D.labels.1 ∧
      (neighbors D.labels.1 x).card=10 ∧ (neighbors D.labels.1 y).card=4

theorem realize_high (L : Labels D Q P hb) (sz : P.size=10) (deep : K10.Classification.SeventeenTen.Inner D Q)
    (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (hit : largeStar.image (fun f=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding p))=L.faces) : High L := by
  have eq:=L.real.1
  rw [←hit] at eq
  obtain ⟨a,b,_,deepEq,_,_,_,_,_,degree⟩:=deep
  obtain ⟨xh,yh,ne,xdeg,ydeg⟩:=high_vertices p
  let x:=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.permute p 10
  let y:=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.permute p 11
  have inner (i : Site) (hi : 10≤ i.val) := L.rest_at i (by omega)
  have count (i : Site) (hi : 10≤ i.val) : atVertex L.faces i=(neighbors D.labels.1 (L.core i)).card := by
    have deg:=(degree (L.core i) (deepEq ▸ inner i hi)).2
    have eq : atVertex L.faces i=((onBlock D.labels.1 Q).filter (fun f=>L.core i∈f)).card := by
      simpa [atEdge,atVertex] using edge_count L ({i}:Face)
    exact eq.trans deg
  refine ⟨p,hit,by simpa only [Finset.image_image,Function.comp_def,Finset.map_map,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.sites] using eq,
    L.core x,L.core y,L.core.injective.ne ne,inner _ xh,inner _ yh,?_,?_⟩
  · rw [←count x xh,←hit];exact xdeg
  · rw [←count y yh,←hit];exact ydeg

def Indexed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) : Prop := ∃ (P : ShellPatch (positiveOwners d) Q D.labels.1) (L : Labels D Q P hb),
    P.size=10 ∧ OriginalShellAngles L ∧ required L.faces ∧ ((∃ k p,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.agrees L k p ∧ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.RealizedShape L cover k p) ∨ High L)

theorem original (D : PhysicalDiagram d mark r) {cover : covers n d r} (deep : K10.Classification.SeventeenTen.Inner D Q)
    (short : TenRoute D Q hb cover) : Indexed D Q hb cover := by
  obtain ⟨R,L,sz,turn,nf,ne,tri,_,_,four,_⟩:=short
  have system:=original_required L sz deep nf ne tri four
  refine ⟨R,L,sz,turn,system,?_⟩
  rcases classified system with ⟨k,p,h⟩|⟨p,h⟩
  · exact Or.inl ⟨k,p,h,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.actual L cover k p h⟩
  · exact Or.inr (realize_high L sz deep p h)

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
