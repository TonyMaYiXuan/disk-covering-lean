module

public import DiskCovering.N29.Lower.B17.Central.Network
public import DiskCovering.N29.Lower.B17.Central.SourceRodProbe

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {L : Labels D Q P hb} {fs : Fin 39→Finset (Fin n)}

def raw (e : Fin 85 × Fin 85) : Nat × Nat := (e.1.val,e.2.val)

theorem by_sites (N : Physical D L fs) (rows : Fin 39→Finset (Fin 29))
    (same : ∀ j,(rows j).map L.centers=fs j) :
    Finset.univ.image (raw ∘ edge N.ports)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.rods rows := by
  have labels (j) : (rows j)=Finset.univ.image (N.ports j) := by
    apply Finset.map_injective L.centers
    rw [same,←N.sites j]
    simp [Finset.map_eq_image,Finset.image_image,Function.comp_def]
  have own (i : Fin 17) (s : Fin 2) :
      (owner i s).val=(if s=0 then i.val else (i.val+1)%17) :=
    (by decide : ∀ i : Fin 17,∀ s : Fin 2,(owner i s).val=(if s=0 then i.val else (i.val+1)%17)) i s
  ext e;constructor
  · intro h;obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp h
    rcases z with ⟨i,k⟩|⟨j,k⟩
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
      by_cases kz : k=0 <;> simp [raw,edge,anchor,center,own,kz]
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨N.ports j k,?_,rfl⟩⟩
      rw [labels];exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · intro mem;rcases Finset.mem_union.mp mem with anchorRod|faceRod
    · obtain ⟨i,hi,pair⟩:=Finset.mem_biUnion.mp anchorRod
      let j : Fin 17:=⟨i,Finset.mem_range.mp hi⟩
      rcases Finset.mem_insert.mp pair with id|id
      · exact Finset.mem_image.mpr ⟨.inl (j,0),Finset.mem_univ _,by simpa [raw,edge,anchor,center,own,j] using id.symm⟩
      · have eq:=Finset.mem_singleton.mp id
        exact Finset.mem_image.mpr ⟨.inl (j,1),Finset.mem_univ _,by simpa [raw,edge,anchor,center,own,j] using eq.symm⟩
    · obtain ⟨j,_,hit⟩:=Finset.mem_biUnion.mp faceRod
      obtain ⟨v,inside,eq⟩:=Finset.mem_image.mp hit
      rw [labels] at inside
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp inside
      exact Finset.mem_image.mpr ⟨.inr (j,i),Finset.mem_univ _,eq⟩

theorem as_source (N : Physical D L fs) (w : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.Word)
    (same : ∀ j,(DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.row w j).map L.centers=fs j) :
    Finset.univ.image (raw ∘ edge N.ports)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.rods (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.row w) :=
  by_sites N _ same

/-- A row match on either source sample pays exactly the 151 listed source edges. -/
theorem original_pair (N : Physical D L fs) :
    ((∀ j,(DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.row DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.zeroWord j).map L.centers=fs j) →
      Finset.univ.image (raw ∘ edge N.ports)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.unpack DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.zeroEdges) ∧
    ((∀ j,(DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.row DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.singleWord j).map L.centers=fs j) →
      Finset.univ.image (raw ∘ edge N.ports)=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.unpack DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.singleEdges) := by
  exact ⟨fun m=>(as_source N _ m).trans DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.represented.1,
    fun m=>(as_source N _ m).trans DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods.represented.2.1⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
