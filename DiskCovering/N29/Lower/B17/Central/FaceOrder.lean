module

public import DiskCovering.N29.Lower.B17.Central.OuterOrder
meta import DiskCovering.N29.Lower.B17.Central.OuterOrder

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Bridge.Classification.SeventeenBridgeCorner B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q D.labels.1}

def wordAt (k : Fin 471) := DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.patterns[k.val]?.getD 0
def faceAt (k : Fin 471) (i : Fin 12) := (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.triples[DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.numberAt (wordAt k) i.val]?).getD ∅
theorem original_faces : ∀ k : Fin 471,Function.Injective (faceAt k) ∧
    Finset.univ.image (faceAt k)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.unpack (wordAt k) := by native_decide

def central (L : Labels D Q P hb) (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (i : Fin 12) :=
  (faceAt k i).map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.sites L p)

def shellFace (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=10) (i : Fin 10) :=
  let j:=finCongr sz.symm i
  ({P.vertices j,P.vertices (finRotate P.size j),P.supporter j}:Finset (Fin n))

theorem central_image (L : Labels D Q P hb) (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (real : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.agrees L k p) :
    Finset.univ.image (central L k p)=onBlock D.labels.1 Q := by
  change Finset.univ.image ((fun f=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.sites L p)) ∘ faceAt k)=_
  rw [←Finset.image_image,(original_faces k).2]
  exact DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.transport L k p real

theorem central_injective (L : Labels D Q P hb) (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) :
    Function.Injective (central L k p) := by
  intro i j eq;apply (original_faces k).1
  ext u
  have iff : (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.sites L p) u∈central L k p i ↔ (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.sites L p) u∈central L k p j := by rw [eq]
  simpa [central] using iff

theorem shell_original (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=10)
    (full : Q=Finset.univ\positiveOwners d) :
    Function.Injective (shellFace P sz) ∧ ∀ i,shellFace P sz i∈row D 1 := by
  let V:=P.vertices
  let f:=fun j : Fin P.size=>({V j,V (finRotate P.size j),P.supporter j}:Finset (Fin n))
  have q (j : Fin P.size) : V j∈Q := (Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have no (j : Fin P.size) : V j∉positiveOwners d := by
    have member : V j ∈ Finset.univ \ positiveOwners d :=
      (congrArg (fun (A : Finset (Fin n)) => V j ∈ A) full).mp (q j)
    exact (Finset.mem_sdiff.mp member).2
  have own (j) : P.supporter j∈positiveOwners d:=P.genuine_owner j
  have part (j) : (f j).filter (·∉positiveOwners d)=({j,finRotate P.size j}:Finset (Fin P.size)).image V := by
    have excluded : ¬ (P.supporter j ∉ positiveOwners d) := fun h => h (own j)
    simp only [f,Finset.filter_insert,Finset.filter_singleton,Finset.image_insert,
      Finset.image_singleton,ite_eq_left (no j),ite_eq_left (no (finRotate P.size j)),
      ite_eq_right excluded,Finset.insert_empty]
  have pairs {b : ℕ} (s : b=10) : Function.Injective (fun j : Fin b=>({j,finRotate b j}:Finset (Fin b))) := by
    subst b;decide
  constructor
  · intro i j eq
    have h:=congrArg (fun f : Finset (Fin n)=>f.filter (·∉positiveOwners d)) eq
    change (f (finCongr sz.symm i)).filter _=(f (finCongr sz.symm j)).filter _ at h
    rw [part,part] at h
    exact (finCongr sz.symm).injective (pairs sz (Finset.image_injective P.vertices.injective h))
  · intro i;let j:=finCongr sz.symm i
    refine Finset.mem_filter.mpr ⟨P.outside j,?_⟩
    have only : (f j)∩positiveOwners d={P.supporter j} := by
      ext u
      simp only [f,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|id,uo⟩
        · exact (no _ uo).elim
        · exact (no _ uo).elim
        · exact id
      · rintro rfl;exact ⟨Or.inr (Or.inr rfl),own j⟩
    rw [show shellFace P sz i=f j from rfl,only,Finset.card_singleton]

end

def select {n : ℕ} (out : Fin 17→Finset (Fin n)) (seam : Fin 10→Finset (Fin n)) (inside : Fin 12→Finset (Fin n))
    (j : Fin 39) := if h : j.val<17 then out ⟨j.val,h⟩ else if k : j.val<27 then seam ⟨j.val-17,by omega⟩ else inside ⟨j.val-27,by omega⟩

theorem selected {n : ℕ} (out : Fin 17→Finset (Fin n)) (seam : Fin 10→Finset (Fin n)) (inside : Fin 12→Finset (Fin n)) :
    Finset.univ.image (select out seam inside)=Finset.univ.image out ∪ Finset.univ.image seam ∪ Finset.univ.image inside := by
  ext v;constructor
  · intro h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    unfold select;split
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · split
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro h;rcases Finset.mem_union.mp h with ab|c
    · rcases Finset.mem_union.mp ab with a|b
      · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp a
        exact Finset.mem_image.mpr ⟨⟨j.val,by omega⟩,Finset.mem_univ _,by simp [select,j.isLt]⟩
      · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp b
        exact Finset.mem_image.mpr ⟨⟨17+j.val,by omega⟩,Finset.mem_univ _,by simp [select,show ¬17+j.val<17 by omega,show 17+j.val<27 by omega]⟩
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp c
      exact Finset.mem_image.mpr ⟨⟨27+j.val,by omega⟩,Finset.mem_univ _,by simp [select,show ¬27+j.val<17 by omega,show ¬27+j.val<27 by omega]⟩

end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
