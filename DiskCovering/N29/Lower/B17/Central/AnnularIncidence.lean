module

public import DiskCovering.N29.Lower.B17.Central.AnnularFrame

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open DiskCovering.N29.Lower.Classification (PairLabels PhysicalDiagram Rim ShellPatch cycleNext positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}

/-- All owner-shell edges of the annular frame have zero or two true
incident triangles. Ear-only and central triangles have no mixed edge. -/
theorem even (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=10)
    (L : Labels D Q P hb) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (F : Frame) (B : Bound E P sz F)
    (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (full : Q=Finset.univ\positiveOwners d)
    (setEq : Finset.univ.image (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.faces E L sz k p)=D.labels.1)
    (inj : Function.Injective (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.faces E L sz k p)) (i : Slot) (x : ShellSlot) :
    let edge : Finset (Fin 29):={o i,sh x}
    let count:=(Finset.univ.filter (fun j=>edge⊆rows (origins D hb) F k p j)).card
    count=0 ∨ count=2 := by
  let e : Finset (Fin 29):={o i,sh x}
  let real:=e.map L.centers
  let fs:=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.faces E L sz k p
  let R:=Finset.univ.filter (fun j=>e⊆rows (origins D hb) F k p j)
  let H:=D.labels.1.filter (fun f=>real⊆f)
  have same (j : Fin 39) : e⊆rows (origins D hb) F k p j ↔ real⊆fs j := by
    rw [show fs j=(rows (origins D hb) F k p j).map L.centers from (mapped P sz L E F B k p j).symm]
    simp [real]
  have ext : R.image fs=H := by
    ext f;constructor
    · intro m;obtain ⟨j,ok,rfl⟩:=Finset.mem_image.mp m
      exact Finset.mem_filter.mpr ⟨setEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j),(same j).mp (Finset.mem_filter.mp ok).2⟩
    · intro m;obtain ⟨fmem,sub⟩:=Finset.mem_filter.mp m
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (setEq.symm ▸ fmem)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(same j).mpr sub⟩,rfl⟩
  have count : R.card=H.card:=by rw [←ext,Finset.card_image_of_injective _ inj]
  have different : o i≠sh x:=(by decide : ∀ i : Slot,∀ x : ShellSlot,o i≠sh x) i x
  have two : real.card=2:=by simp [real,e,different]
  have deep : L.centers (sh x)∈Q:=by
    rw [sh,inner,L.inner_at]
    exact (congrArg (fun (S : Finset (Fin n)) => L.core (Fin.castAdd 2 x) ∈ S) L.core_set).mp
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have no : real∉rimEdges D.labels.2 := by
    intro hit
    rw [←D.listed.2.2,rimEdges,PairLabels,Finset.image_image] at hit
    obtain ⟨u,_,id⟩:=Finset.mem_image.mp hit
    change ({D.owner u,D.owner (cycleNext u)} : Finset (Fin n)) = real at id
    have side : L.centers (sh x)∈({D.owner u,D.owner (cycleNext u)}:Finset (Fin n)) := by
      rw [id]
      exact Finset.mem_map.mpr ⟨sh x,by simp [e],rfl⟩
    have notOwner : L.centers (sh x) ∈ Finset.univ \ positiveOwners d :=
      (congrArg (fun (S : Finset (Fin n)) => L.centers (sh x) ∈ S) full).mp deep
    have out := (Finset.mem_sdiff.mp notOwner).2
    simp only [Finset.mem_insert,Finset.mem_singleton] at side
    have own (j : Fin (positiveOwners d).card) : D.owner j ∈ positiveOwners d :=
      (congrArg (fun (S : Finset (Fin n)) => D.owner j ∈ S) D.listed.2.1).mp
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rcases side with atFirst|atNext
    · exact out (atFirst.symm ▸ own u)
    · exact out (atNext.symm ▸ own (cycleNext u))
  change R.card=0 ∨ R.card=2
  rw [count]
  by_cases non : H.Nonempty
  · obtain ⟨f,h⟩:=non
    obtain ⟨m,sub⟩:=Finset.mem_filter.mp h
    have bound:=D.incidences.recurs.edge_incidence m sub two
    change H.card=(if real∈rimEdges D.labels.2 then 1 else 2) at bound
    exact Or.inr (by simpa only [ite_eq_right no] using bound)
  · exact Or.inl (by rw [Finset.not_nonempty_iff_eq_empty.mp non,Finset.card_empty])

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
