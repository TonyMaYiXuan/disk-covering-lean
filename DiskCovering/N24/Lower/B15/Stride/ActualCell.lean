module

public import DiskCovering.N24.Lower.B15.Stride.Tree
public import DiskCovering.N24.Lower.B15.Stride.ActualFrame

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B14 DiskCovering.N24.Lower.B15.Rings
open scoped Classical

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (hb : D.B=15) (a : Action) (L : Labels D C) (g : Core)

/-- Follow the actual prefix angles through the frozen bisections. At the leaf
the original centers and their energy are reconstructed in those same labels. -/
theorem actual_cell (hr : R≤comparisonRadius) (classified : (family D C L).image vertices=pattern g a)
    {index : ℕ} (entry : Rings.LayoutData.Layout.Data.stride[index]?=some (g.val*390625+digits 5 (widthAt D C H a))) :
    ∃ (c : Cell) (F : Frame D C H hb a L g c),Cells.Realizes (Cells.m c) (Cells.vertex c) F.phase := by
  let k:=Tree.lookup entry
  let seed:=Tree.seed k
  have num:=Tree.seed_key entry
  change 390625*cellWord seed 0+cellWord seed 1=g.val*390625+digits 5 (widthAt D C H a) at num
  have small : digits 5 (widthAt D C H a)<390625 := by
    have v:=Nat.ofDigits_lt_base_pow_length (b:=5) (l:=List.ofFn (widthAt D C H a)) (by decide)
      (fun x hx=>by obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact codeWidth D C H hb a hr j)
    simpa only [digits,List.length_ofFn,Nat.reducePow] using v
  have bound:=(Cells.parameters seed).1
  have id : cellWord seed 0=g.val := by omega
  have code : cellWord seed 1=digits 5 (widthAt D C H a) := by omega
  have core : modelCore (cellModel seed)=g := Fin.ext ((Cells.parameters seed).2.1.trans id)
  obtain ⟨F⟩:=actual_frame D C H hb a L g seed hr classified core (width_of_code D C H hb a seed hr code)
  obtain ⟨f,tag,word,dim,leaf⟩:=Tree.select k F.phase F.chamber
  have g' : modelCore (cellModel f)=g := Fin.ext ((Cells.parameters f).2.1.trans (tag.trans id))
  obtain ⟨E⟩:=actual_frame D C H hb a L g f hr classified g' (width_of_code D C H hb a f hr (word.trans code))
  have angle : E.phase=F.phase:=E.actual_phase.trans ((same_phase D C H a dim word).trans F.actual_phase.symm)
  exact ⟨f,E,angle.symm ▸ leaf⟩

end
end DiskCovering.N24.Lower.B15.Stride
