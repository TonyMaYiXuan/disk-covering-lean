module

public import DiskCovering.N17.Lower.Classification.MixedWordReindex
meta import DiskCovering.N17.Lower.Classification.MixedWordReindex
public import DiskCovering.N17.Lower.Classification.Kernel6
meta import DiskCovering.N17.Lower.Classification.Kernel6
public import DiskCovering.N17.Lower.Classification.BareCoreAlignment
meta import DiskCovering.N17.Lower.Classification.BareCoreAlignment

@[expose] public section

/-! Align the proved actual III kernels with an actual normalized collar.
The alignment only changes the cyclic cut of the whole collar.  A
reversal of the inner labels already present in `NormalizedMixedWord`
is accounted for by finite identities of vertex sets, never by a
symmetry assumption on point coordinates.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N17.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open DiskCovering.N17.Lower.Classification.MixedWordIndex

namespace KernelWordIndices

def normalize {n : ℕ} (reversed : Bool) (i : Fin n) : Fin n :=
  ⟨if reversed then n-1-i.val else i.val,by
    split_ifs <;> have := i.isLt <;> omega⟩

def add {n : ℕ} (pivot i : Fin n) : Fin n :=
  ⟨(pivot.val+i.val)%n,Nat.mod_lt _ (by have := pivot.isLt; omega)⟩

def fan4 (k : Fin 2) : Finset (Fin 4) :=
  {0,⟨k.val+1,by omega⟩,⟨k.val+2,by omega⟩}

def fan5 (k : Fin 3) : Finset (Fin 5) :=
  {0,⟨k.val+1,by omega⟩,⟨k.val+2,by omega⟩}

def oldFan4 (pivot : Fin 4) (k : Fin 2) : Finset (Fin 4) :=
  {pivot,(finRotate 4)^[k.val+1] pivot,(finRotate 4)^[k.val+2] pivot}

def oldFan5 (pivot : Fin 5) (k : Fin 3) : Finset (Fin 5) :=
  {pivot,(finRotate 5)^[k.val+1] pivot,(finRotate 5)^[k.val+2] pivot}

theorem four_alignment : ∀ (oldPivot : Fin 4) (reversed : Bool),
    ∃ pivot : Fin 4,∀ k : Fin 2,∃ l : Fin 2,
      (fan4 k).image (add pivot)=(oldFan4 oldPivot l).image (normalize reversed) := by
  native_decide

theorem five_alignment : ∀ (oldPivot : Fin 5) (reversed : Bool),
    ∃ pivot : Fin 5,∀ k : Fin 3,∃ l : Fin 3,
      (fan5 k).image (add pivot)=(oldFan5 oldPivot l).image (normalize reversed) := by
  native_decide

theorem normalize_six : ∀ (reversed : Bool) (i : Fin 6),
    normalize reversed i=
      DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral (if reversed then 5 else 0) reversed i := by
  native_decide

theorem six_core_bounds : ∀ (core : Fin 4) (row : List ℕ),
    row∈DiskCovering.N17.Lower.Classification.BareRoles.coreFaces ⟨11,core.val,[]⟩ → ∀ v∈row,11≤v ∧ v<17 := by
  intro core row hr
  fin_cases core <;> simp only [DiskCovering.N17.Lower.Classification.BareRoles.coreFaces] at hr
    <;> norm_num at hr
    <;> rcases hr with rfl | rfl | rfl | rfl
    <;> intro v hv <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    <;> rcases hv with rfl | rfl | rfl <;> norm_num

theorem four_core_bounds : ∀ row∈DiskCovering.N17.Lower.Classification.BareRoles.coreFaces ⟨13,0,[]⟩,
    ∀ v∈row,13≤v ∧ v<17 := by
  intro row hr
  norm_num [DiskCovering.N17.Lower.Classification.BareRoles.coreFaces] at hr
  rcases hr with rfl | rfl <;> intro v hv
    <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    <;> rcases hv with rfl | rfl | rfl <;> norm_num

theorem four_rows : ∀ row∈DiskCovering.N17.Lower.Classification.BareRoles.coreFaces ⟨13,0,[]⟩,
    ∃ k : Fin 2,row.toFinset=(fan4 k).image (fun i => 13+i.val) := by
  intro row hr
  norm_num [DiskCovering.N17.Lower.Classification.BareRoles.coreFaces] at hr
  rcases hr with rfl | rfl
  · exact ⟨0,by native_decide⟩
  · exact ⟨1,by native_decide⟩

end KernelWordIndices

noncomputable section

open scoped Classical

namespace SupportedCycle.NormalizedMixedWord
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G} {R : G.OuterRingData}
  (N : S.NormalizedMixedWord R)

/-- Undo exactly the existing normalization of the inner cycle labels. -/
theorem inner_normalization {n : ℕ} (hn : S.cycle.length=n) :
    ∃ reversed : Bool,∀ i : Fin n,
      N.innerLabel ((finCongr hn).symm (DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize reversed i))=
        (finCongr hn).symm i := by
  rcases N.innerLabel_identity_or_reverse with hi | hi
  · refine ⟨false,?_⟩
    intro i
    rw [hi]
    rfl
  · refine ⟨true,?_⟩
    intro i
    rw [hi]
    apply Fin.ext
    change S.cycle.length-1-(n-1-i.val)=i.val
    rw [hn]
    have := i.isLt
    omega

theorem atPivot_innerSite {n : ℕ} (hn : S.cycle.length=n) (pivot i : Fin n) :
    (N.atInnerPivot ((finCongr hn).symm pivot)).innerSite ((finCongr hn).symm i)=
      N.innerSite ((finCongr hn).symm (DiskCovering.N17.Lower.Classification.KernelWordIndices.add pivot i)) := by
  change S.cycle.vertex
    (N.innerLabel (turn S.cycle.length pivot.val ((finCongr hn).symm i)))=_
  apply congrArg S.cycle.vertex
  apply congrArg N.innerLabel
  apply Fin.ext
  rw [turn_apply,finRotate_iterate_val]
  change (i.val+pivot.val)%S.cycle.length=(pivot.val+i.val)%n
  rw [hn,Nat.add_comm]

theorem aligned_face {n : ℕ} (hn : S.cycle.length=n) (reversed : Bool)
    (hundo : ∀ i : Fin n,
      N.innerLabel ((finCongr hn).symm (DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize reversed i))=
        (finCongr hn).symm i)
    (pivot : Fin n) (canonical original : Finset (Fin n))
    (halign : canonical.image (DiskCovering.N17.Lower.Classification.KernelWordIndices.add pivot)=
      original.image (DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize reversed))
    (f : G.Face) (hf : f.val=original.image (S.siteOfLength hn)) :
    f.val=canonical.image
      (fun i => (N.atInnerPivot ((finCongr hn).symm pivot)).innerSite ((finCongr hn).symm i)) := by
  have hpoint (i : Fin n) :
      N.innerSite ((finCongr hn).symm (DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize reversed i))=
        S.siteOfLength hn i := by
    change S.cycle.vertex (N.innerLabel ((finCongr hn).symm
      (DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize reversed i)))=_
    rw [hundo]
    rfl
  calc
    f.val=original.image (S.siteOfLength hn) := hf
    _=(original.image (DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize reversed)).image
        (fun i => N.innerSite ((finCongr hn).symm i)) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro i hi
      exact (hpoint i).symm
    _=(canonical.image (DiskCovering.N17.Lower.Classification.KernelWordIndices.add pivot)).image
        (fun i => N.innerSite ((finCongr hn).symm i)) := by rw [halign]
    _=canonical.image
        (fun i => (N.atInnerPivot ((finCongr hn).symm pivot)).innerSite ((finCongr hn).symm i)) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro i hi
      exact (N.atPivot_innerSite hn pivot i).symm

/-- All three canonical pentagonal fan faces are actual original faces
after a cyclic cut of the complete actual mixed collar. -/
theorem pentagonal_kernel_aligned (hn : S.cycle.length=5) :
    ∃ pivot : Fin S.cycle.length,∀ k : Fin 3,∃ f : G.Face,
      f.val=(DiskCovering.N17.Lower.Classification.KernelWordIndices.fan5 k).image
        (fun i => (N.atInnerPivot pivot).innerSite ((finCongr hn).symm i)) := by
  obtain ⟨oldPivot,hkernel⟩ := S.pentagonal_kernel hn
  obtain ⟨reversed,hundo⟩ := N.inner_normalization hn
  obtain ⟨pivot,halign⟩ := DiskCovering.N17.Lower.Classification.KernelWordIndices.five_alignment oldPivot reversed
  refine ⟨(finCongr hn).symm pivot,?_⟩
  intro k
  obtain ⟨l,hl⟩ := halign k
  have hm : (DiskCovering.N17.Lower.Classification.KernelWordIndices.oldFan5 oldPivot l).image (S.siteOfLength hn)∈
      (innerVoronoiFaces G.centers).image Subtype.val := by
    rw [hkernel]
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
  obtain ⟨f,hf,hval⟩ := Finset.mem_image.mp hm
  exact ⟨f,N.aligned_face hn reversed hundo pivot _ _ hl f hval⟩

theorem quadrilateral_kernel_aligned (hn : S.cycle.length=4) :
    ∃ pivot : Fin S.cycle.length,∀ k : Fin 2,∃ f : G.Face,
      f.val=(DiskCovering.N17.Lower.Classification.KernelWordIndices.fan4 k).image
        (fun i => (N.atInnerPivot pivot).innerSite ((finCongr hn).symm i)) := by
  obtain ⟨oldPivot,hkernel⟩ := S.quadrilateral_kernel hn
  obtain ⟨reversed,hundo⟩ := N.inner_normalization hn
  obtain ⟨pivot,halign⟩ := DiskCovering.N17.Lower.Classification.KernelWordIndices.four_alignment oldPivot reversed
  refine ⟨(finCongr hn).symm pivot,?_⟩
  intro k
  obtain ⟨l,hl⟩ := halign k
  have hm : (DiskCovering.N17.Lower.Classification.KernelWordIndices.oldFan4 oldPivot l).image (S.siteOfLength hn)∈
      (innerVoronoiFaces G.centers).image Subtype.val := by
    rw [hkernel]
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
  obtain ⟨f,hf,hval⟩ := Finset.mem_image.mp hm
  exact ⟨f,N.aligned_face hn reversed hundo pivot _ _ hl f hval⟩

/-- The three dihedral six-point kernel types give four rotation types
when the original exterior orientation is retained.  The conclusion
reads the literal `BareRoles.coreFaces` rows of that fourth-branch table. -/
theorem hexagonal_kernel_aligned (hn : S.cycle.length=6) :
    ∃ core : Fin 4,∃ pivot : Fin S.cycle.length,
      ∀ row∈DiskCovering.N17.Lower.Classification.BareRoles.coreFaces ⟨11,core.val,[]⟩,∃ f : G.Face,
        f.val=row.toFinset.image (fun v =>
          (N.atInnerPivot pivot).innerSite
            ((finCongr hn).symm ⟨(v-11)%6,Nat.mod_lt _ (by norm_num)⟩)) := by
  obtain ⟨kind,shift,reflected,hkernel⟩ := S.hexagonal_kernel hn
  obtain ⟨reversed,hundo⟩ := N.inner_normalization hn
  obtain ⟨core,pivot,halign⟩ := DiskCovering.N17.Lower.Classification.BareRoles.core_rotation_complete kind shift reflected reversed
  let point : ℕ → Fin 17 := fun v =>
    N.innerSite ((finCongr hn).symm ⟨(v-11)%6,Nat.mod_lt _ (by norm_num)⟩)
  have hnormalize (i : Fin 6) :
      point (11+(DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral (if reversed then 5 else 0) reversed i).val)=
        S.siteOfLength hn i := by
    let ni := DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral (if reversed then 5 else 0) reversed i
    have he : (⟨(11+ni.val-11)%6,Nat.mod_lt _ (by norm_num)⟩ : Fin 6)=ni := by
      apply Fin.ext
      simp only [Nat.add_sub_cancel_left,Nat.mod_eq_of_lt ni.isLt]
    change N.innerSite ((finCongr hn).symm
      ⟨(11+ni.val-11)%6,Nat.mod_lt _ (by norm_num)⟩)=_
    rw [he]
    have hni : ni=DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize reversed i :=
      (DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize_six reversed i).symm
    rw [hni]
    change S.cycle.vertex
      (N.innerLabel ((finCongr hn).symm (DiskCovering.N17.Lower.Classification.KernelWordIndices.normalize reversed i)))=_
    rw [hundo]
    rfl
  have hactual : (innerVoronoiFaces G.centers).image Subtype.val=
      (DiskCovering.N17.Lower.Classification.BareRoles.normalizedOldCore kind shift reflected reversed).image
        (fun fs => fs.image point) := by
    rw [hkernel]
    simp only [DiskCovering.N17.Lower.Classification.BareRoles.normalizedOldCore,Finset.image_image]
    apply Finset.image_congr
    intro k hk
    simp only [Function.comp_apply, Finset.image_image]
    apply Finset.image_congr
    intro i hi
    exact (hnormalize (DiskCovering.N17.Lower.Classification.Kernel6Certificate.dihedral shift reflected i)).symm
  rw [halign] at hactual
  refine ⟨core,(finCongr hn).symm pivot,?_⟩
  intro row hrow
  let rotated := row.toFinset.image (fun v => 11+(pivot.val+(v-11))%6)
  have hr : rotated∈DiskCovering.N17.Lower.Classification.BareRoles.rotatedBareCore core pivot := by
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨row,hrow,rfl⟩
  have hm : rotated.image point∈(innerVoronoiFaces G.centers).image Subtype.val := by
    rw [hactual]
    exact Finset.mem_image.mpr ⟨rotated,hr,rfl⟩
  obtain ⟨f,hf,hval⟩ := Finset.mem_image.mp hm
  refine ⟨f,hval.trans ?_⟩
  change (row.toFinset.image (fun v => 11+(pivot.val+(v-11))%6)).image point=_
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v hv
  let vi : Fin 6 := ⟨(v-11)%6,Nat.mod_lt _ (by norm_num)⟩
  calc
    point (11+(pivot.val+(v-11))%6)=
        N.innerSite ((finCongr hn).symm (DiskCovering.N17.Lower.Classification.KernelWordIndices.add pivot vi)) := by
      apply congrArg N.innerSite
      apply congrArg (finCongr hn).symm
      apply Fin.ext
      change (11+(pivot.val+(v-11))%6-11)%6=(pivot.val+(v-11)%6)%6
      simp only [Nat.add_sub_cancel_left,Nat.mod_mod]
      exact (Nat.add_mod_mod _ _ _).symm
    _=(N.atInnerPivot ((finCongr hn).symm pivot)).innerSite ((finCongr hn).symm vi) :=
      (N.atPivot_innerSite hn pivot vi).symm

end SupportedCycle.NormalizedMixedWord

end
end DiskCovering.N17.Lower.Classification
