module

public import DiskCovering.N27.Lower.Classification.SupportWordCensus
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport

@[expose] public section

/-! A canonical support word lives on ONE 27-label physical map.
Owners use the global dihedral frame, shell vertices use the matching
vertex frame (including the reflected +1), and deep labels stay fixed.
Pullback through the original site27 equivalence gives the exact Relabel
consumed by all original source families. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Classification.SupportWordEncoding Classification.SupportWordCensus DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def addMap {a b c d : ℕ} (f : Fin a → Fin c) (g : Fin b → Fin d) :
    Fin (a+b) → Fin (c+d) :=
  fun v => Fin.addCases (motive := fun _ => Fin (c+d))
    (fun i => (f i).castAdd d) (fun i => Fin.natAdd c (g i)) v

@[simp] theorem addMap_left {a b c d : ℕ} (f : Fin a → Fin c) (g : Fin b → Fin d)
    (i : Fin a) : addMap f g (i.castAdd b) = (f i).castAdd d := by
  simp only [addMap,Fin.addCases_left]

@[simp] theorem addMap_right {a b c d : ℕ} (f : Fin a → Fin c) (g : Fin b → Fin d)
    (i : Fin b) : addMap f g (Fin.natAdd a i) = Fin.natAdd c (g i) := by
  simp only [addMap,Fin.addCases_right]

theorem addMap_injective {a b c d : ℕ} {f : Fin a → Fin c} {g : Fin b → Fin d}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (addMap f g) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j he
      have hv := congrArg Fin.val he
      simp only [addMap_left] at hv
      change (f i).val = (f j).val at hv
      exact congrArg (Fin.castAdd b) (hf (Fin.ext hv))
    · intro j he
      have hv := congrArg Fin.val he
      simp only [addMap_left,addMap_right] at hv
      change (f i).val = c+(g j).val at hv
      have hi := (f i).isLt
      omega
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j he
      have hv := congrArg Fin.val he
      simp only [addMap_left,addMap_right] at hv
      change c+(g i).val = (f j).val at hv
      have hj := (f j).isLt
      omega
    · intro j he
      have hv := congrArg Fin.val he
      simp only [addMap_right] at hv
      change c+(g i).val = c+(g j).val at hv
      have he' : g i = g j := Fin.ext (by omega)
      exact congrArg (Fin.natAdd a) (hg he')

theorem owner_cast {a b : ℕ} [NeZero a] [NeZero b] (h : a = b)
    (base : Fin a) (reverse : Bool) (i : Fin b) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse (Fin.cast h.symm i) =
      Fin.cast h.symm (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner (Fin.cast h base) reverse i) := by
  subst b
  rfl

variable {R : ℝ} (C : ActualCompetitor R) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

def permutation (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) :
    Classification.ActualPhaseNetwork.Label C D → Classification.ActualPhaseNetwork.Label C D :=
  addMap (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse)
    (addMap (shellVertex f.shift f.reverse) (id : Fin C.blockDeep.card → Fin C.blockDeep.card))

theorem permutation_injective (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) :
    Function.Injective (permutation C D f base reverse) :=
  addMap_injective (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owners_bijective hB base reverse).1
    (addMap_injective
      (shellVertex_injective (Classification.ShellChordFilling.shell_size_le_twelve C D) f.shift f.reverse)
      Function.injective_id)

def physical (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) (i : Fin 27) : Fin C.siteCount :=
  Classification.ActualPhaseNetwork.site C D (permutation C D f base reverse (Fin.cast hsize.symm i))

theorem physical_injective (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) :
    Function.Injective (physical C D hsize f base reverse) :=
  (Classification.ActualPhaseNetwork.site_injective C D).comp
    ((permutation_injective C D hB f base reverse).comp (finCongr hsize.symm).injective)

theorem physical_owner (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) (i : Fin C.ownerCycle.count) :
    physical C D hsize f base reverse (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val) =
      C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse i) := by
  have he : Fin.cast hsize.symm (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val) =
      Classification.ActualPhaseNetwork.ownerLabel C D i := by
    apply Fin.ext
    change (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val).val = i.val
    exact DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by have := i.isLt; omega)
  simp only [physical,he,permutation,Classification.ActualPhaseNetwork.ownerLabel,addMap_left,
    Classification.ActualPhaseNetwork.site,Fin.addCases_left]

theorem physical_shell (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) (i : Fin D.size) :
    physical C D hsize f base reverse (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+i.val)) =
      D.vertex (shellVertex f.shift f.reverse i) := by
  have he : Fin.cast hsize.symm (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+i.val)) =
      Classification.ActualPhaseNetwork.shellLabel C D i := by
    apply Fin.ext
    change (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+i.val)).val = C.ownerCycle.count+i.val
    exact DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by have := i.isLt; omega)
  simp only [physical,he,permutation,Classification.ActualPhaseNetwork.shellLabel,addMap_right,addMap_left,
    Classification.ActualPhaseNetwork.site,Fin.addCases_right,Classification.CentralBlockLabels.site_shell]

theorem physical_deep (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) (i : Fin C.blockDeep.card) :
    physical C D hsize f base reverse
      (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+D.size+i.val)) = Classification.CentralBlockLabels.deep C i := by
  have he : Fin.cast hsize.symm
      (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+D.size+i.val)) =
        Classification.ActualPhaseNetwork.deepLabel C D i := by
    apply Fin.ext
    change (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+D.size+i.val)).val =
      C.ownerCycle.count+(D.size+i.val)
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by have := i.isLt; omega)]
    omega
  simp only [physical,he,permutation,Classification.ActualPhaseNetwork.deepLabel,addMap_right,
    id_eq,Classification.ActualPhaseNetwork.site,Fin.addCases_right,Classification.CentralBlockLabels.site_deep]

def label (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0) (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) (i : Fin 27) : Fin 27 :=
  (Classification.ActualPhaseNetwork.site27Equiv C D hsize ha).symm (physical C D hsize f base reverse i)

theorem site_label (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0) (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) (i : Fin 27) :
    Classification.ActualPhaseNetwork.site27 C D hsize (label C D hsize ha f base reverse i) =
      physical C D hsize f base reverse i :=
  (Classification.ActualPhaseNetwork.site27Equiv C D hsize ha).apply_symm_apply _

theorem label_injective (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0) (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool) :
    Function.Injective (label C D hsize ha f base reverse) :=
  (Classification.ActualPhaseNetwork.site27Equiv C D hsize ha).symm.injective.comp
    (physical_injective C D hsize hB f base reverse)

def word (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size) : List ℕ :=
  List.ofFn (sourceWord C.ownerCycle.count D.size f.index)

@[simp] theorem word_length (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size) :
    (word C D f).length = D.size := List.length_ofFn

theorem source_support (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (j : Fin (word C D f).length) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.support C.ownerCycle.count (word C D f) j =
      (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index
        (Fin.cast (word_length C D f) j)).val := by
  unfold DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.support word
  rw [list_prefix_ofFn]
  rfl

/-- The image of each canonical OII triple is the original outsideFace;
this retains the original single nearest-point witness for all its arms. -/
theorem face_image {n : ℕ} (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool)
    (hface : ∀ i, (D.outsideFace (shellEdge f.shift f.reverse i)).val =
      {D.vertex (shellVertex f.shift f.reverse i),
        D.vertex (shellVertex f.shift f.reverse (finRotate D.size i)),
        C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse
          (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i))})
    (j : Fin (word C D f).length) :
    (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.face (n+1) (word C D f) j).image (physical C D hsize f base reverse) =
      (D.outsideFace (shellEdge f.shift f.reverse (Fin.cast (word_length C D f) j))).val := by
  let i : Fin D.size := Fin.cast (word_length C D f) j
  have hi : i.val = j.val := rfl
  have hnext : (j.val+1)%(word C D f).length = (finRotate D.size i).val := calc
    _ = (i.val+1)%D.size := congrArg₂ (fun k m : ℕ => (k+1)%m) hi.symm (word_length C D f)
    _ = _ := (shellNext_val (Classification.ShellChordFilling.shell_size_le_twelve C D) i).symm
  have hs : DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.support (n+1) (word C D f) j =
      (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i).val := by
    rw [← hcount]
    exact source_support C D f j
  have hfirst : physical C D hsize f base reverse (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label ((n+1)+j.val)) =
      D.vertex (shellVertex f.shift f.reverse i) := by
    rw [← hcount]
    exact physical_shell C D hsize f base reverse i
  have hsecond : physical C D hsize f base reverse
      (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label ((n+1)+(j.val+1)%(word C D f).length)) =
        D.vertex (shellVertex f.shift f.reverse (finRotate D.size i)) := by
    rw [hnext,← hcount]
    exact physical_shell C D hsize f base reverse (finRotate D.size i)
  have howner : physical C D hsize f base reverse
      (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.support (n+1) (word C D f) j)) =
        C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse
          (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i)) := by
    rw [hs]
    exact physical_owner C D hsize f base reverse _
  simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.face,Finset.image_insert,Finset.image_singleton]
  rw [hfirst,hsecond,howner]
  exact (hface i).symm

def relabel {n : ℕ} (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0) (hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17)
    (f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size)
    (base : Fin C.ownerCycle.count) (reverse : Bool)
    (hface : ∀ i, (D.outsideFace (shellEdge f.shift f.reverse i)).val =
      {D.vertex (shellVertex f.shift f.reverse i),
        D.vertex (shellVertex f.shift f.reverse (finRotate D.size i)),
        C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse
          (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i))}) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.graph (n+1) (word C D f))
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse where
  label := label C D hsize ha f base reverse
  injective := label_injective C D hsize ha hB f base reverse
  owner := by
    intro i
    apply Classification.ActualPhaseNetwork.site27_injective C D hsize
    rw [site_label,DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.owner_label]
    have ho := (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.realization C D hcount hsize).owner_eq
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner (Fin.cast hcount base) reverse i)
    have hphys := physical_owner C D hsize f base reverse
      (DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex C hcount i)
    change physical C D hsize f base reverse (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val) = _ at hphys
    rw [hphys]
    change C.ownerCycle.owner (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse (Fin.cast hcount.symm i)) = _
    rw [owner_cast hcount]
    exact ho.symm
  edge := by
    intro a b he
    obtain ⟨hne,j,hja,hjb⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.edge_sound (n+1) (word C D f) a b he
    apply (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.edge_iff C D hcount hsize _ _).mpr
    rw [site_label,site_label]
    let F := D.outsideFace (shellEdge f.shift f.reverse (Fin.cast (word_length C D f) j))
    have hFa : physical C D hsize f base reverse a ∈ F.val := by
      rw [← face_image C D hcount hsize f base reverse hface j]
      exact Finset.mem_image.mpr ⟨a,hja,rfl⟩
    have hFb : physical C D hsize f base reverse b ∈ F.val := by
      rw [← face_image C D hcount hsize f base reverse hface j]
      exact Finset.mem_image.mpr ⟨b,hjb,rfl⟩
    exact ⟨fun h => hne (physical_injective C D hsize hB f base reverse h),
      C.faceWitness F,C.faceWitness_nearest F hFa,C.faceWitness_nearest F hFb⟩

/-- Actual entrance for all four original OII word domains, ready for
the original inherited-source maps and the common continuous consumers. -/
theorem actual_relabel {n : ℕ} (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block) :
    ∃ f : Classification.SupportWordCensus.Frame C.ownerCycle.count D.size,
      ∃ base : Fin C.ownerCycle.count, ∃ reverse : Bool,
        Nonempty (DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.graph (n+1) (word C D f))
          (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount base) reverse) := by
  have hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17 := by
    rw [C.ownerCycle_count]
    rcases hp with h | h | h | h <;> omega
  obtain ⟨f,base,reverse,_,_,hface⟩ := Classification.SupportWordCensus.actual_original_word C D hp hdeep
  exact ⟨f,base,reverse,⟨relabel C D hcount hsize ha hB f base reverse hface⟩⟩









end
end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget
