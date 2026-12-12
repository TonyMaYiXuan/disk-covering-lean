module

public import DiskCovering.N29.Lower.B16.Ear.Ten334Ledger
meta import DiskCovering.N29.Lower.B16.Ear.Ten334Ledger

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore (Inner coreRow coreSet dd lift rimRowId supp table_format)
open DiskCovering.N29.Lower.Classification (Autonomous Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed demand η)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}
variable {H : Observed D Q hb P i R}

def Placement.point (B : Placement H) (v : V) := if h:v.val<13 then B.lab ⟨v.val,h⟩
  else P.supporter (B.rim ⟨v.val-13,by omega⟩)
def Placement.draw (B : Placement H) (f : Face) := (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore.raw f).image B.point

theorem embedded (B : Placement H) (j : Inner) : B.point (lift j)=B.lab j:=by simp [Placement.point,lift,j.isLt]
theorem provided (B : Placement H) (j : Fin 10) : B.point (supp j)=P.supporter (B.rim j):=by simp [Placement.point,supp]

theorem interior (B : Placement H) (f : Fin 14) : B.draw (coreRow f)=(coreSet f).image B.lab:=by
  rw [Placement.draw,←table_format.2.1 f,Finset.image_image]
  apply Finset.image_congr;intro j _;exact embedded B j

theorem exterior (B : Placement H) (j : Fin 10) : B.draw (rimRowId j)=outerFace P (B.rim j):=by
  rw [Placement.draw,table_format.2.2.1 j]
  simp only [Finset.image_insert,Finset.image_singleton,embedded,provided,B.shell,outerFace,B.next]

theorem listed (B : Placement H) : Finset.univ.image (fun f : Fin 14=>B.draw (coreRow f))=onBlock D.labels.1 Q:=by
  simpa only [interior] using B.faces
theorem unique (B : Placement H) : Function.Injective (fun f : Fin 14=>B.draw (coreRow f)):=by
  intro f g eq
  change B.draw (coreRow f)=B.draw (coreRow g) at eq
  rw [interior,interior] at eq
  exact table_format.1 (Finset.image_injective B.lab.injective eq)

theorem faces_real (B : Placement H) (f : Face) : B.draw f∈D.labels.1:=by
  have choices : ∀ k : Face,(∃ t,k=coreRow t) ∨ ∃ j,k=rimRowId j:=by native_decide
  rcases choices f with ⟨t,rfl⟩|⟨j,rfl⟩
  · have m : B.draw (coreRow t)∈onBlock D.labels.1 Q:=(listed B) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
    exact (Finset.mem_filter.mp m).1
  · rw [exterior];exact P.outside _

theorem readings (B : Placement H) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (A : Autonomous d m r D.labels Q) :
    (∀ j : Fin 3,(∑ f : Fin 14,if dd j∈coreSet f then
       DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (B.draw (coreRow f)) (B.point (lift (dd j))) else 0)=2*Real.pi) ∧
    (∀ j : Fin 10,ownerAngle d (B.draw (rimRowId j))=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (B.draw (rimRowId j)) (B.point (supp j))) ∧
    demand R T=(∑ f : Fin 14,area T d (B.draw (coreRow f)))+
      ∑ j : Fin 10,charged η T (B.draw (rimRowId j)) := by
  constructor
  · intro j
    have m (f : Fin 14) : H.site (B.perm j)∈B.draw (coreRow f) ↔ dd j∈coreSet f:=by
      rw [interior,←B.deep]
      constructor
      · intro h;obtain ⟨k,m,e⟩:=Finset.mem_image.mp h;exact B.lab.injective e ▸ m
      · exact Finset.mem_image_of_mem B.lab
    have sum:=(H.stars (B.perm j)).2
    rw [Finset.sum_filter,←listed B,Finset.sum_image (unique B).injOn] at sum
    simp only [embedded,B.deep,m] at sum ⊢
    exact sum
  constructor
  · intro j;rw [exterior,ownerAngle,(outer_clip P A _).2,Finset.sum_singleton,provided]
  · have sum:=H.outside_fee T pos
    rw [←listed B,Finset.sum_image (unique B).injOn] at sum
    simp only [exterior]
    rw [B.rim.sum_comp (fun j=>charged η T (outerFace P j))]
    exact sum

end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
