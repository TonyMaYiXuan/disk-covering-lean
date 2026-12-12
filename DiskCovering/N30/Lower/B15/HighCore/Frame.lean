module

public import DiskCovering.N30.Lower.B15.PositiveCells.FourEdges

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighCore
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B15.PositiveCells PositiveCells.FourCensus
open scoped Classical BigOperators
noncomputable section

def rimPair (i : Fin 11) : Finset (Fin 11) := {i,i+1}
def perimeter := Finset.univ.image rimPair
private theorem rim_inj : Function.Injective rimPair := by decide +kernel
theorem perimeter_card : perimeter.card=11:=by simp [perimeter,Finset.card_image_of_injective _ rim_inj]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure Frame where
  shell : Fin 11 ↪ Fin D.m
  deep : Fin 4 ↪ Fin D.m
  shells : Finset.univ.image shell=shellSites D.center
  depths : Finset.univ.image deep=deepSites D.center
  rim : DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs D.center (interiorSites D.center)=perimeter.image (Finset.map shell)

namespace Frame
variable {D} (X : Frame D)

theorem shallow (i : Fin 11) : X.shell i∈shellSites D.center:=X.shells ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem low (i : Fin 4) : X.deep i∈deepSites D.center:=X.depths ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem separate (i : Fin 4) (j : Fin 11) : X.deep i≠X.shell j:=
  fun eqn=>(Finset.mem_sdiff.mp (X.low i)).2 (eqn.symm ▸ X.shallow j)

theorem shell_end (x : Fin D.m) (h : x∈shellSites D.center) : ∃ i,X.shell i=x:=by
  rw [←X.shells] at h
  obtain ⟨i,_,e⟩:=Finset.mem_image.mp h;exact ⟨i,e⟩

theorem deep_end (x : Fin D.m) (h : x∈deepSites D.center) : ∃ i,X.deep i=x:=by
  rw [←X.depths] at h
  obtain ⟨i,_,e⟩:=Finset.mem_image.mp h;exact ⟨i,e⟩

theorem interior (x : Fin D.m) (h : x∈interiorSites D.center) : (∃ i,X.shell i=x) ∨ (∃ i,X.deep i=x):=by
  by_cases sh : x∈shellSites D.center
  · exact Or.inl (X.shell_end x sh)
  · exact Or.inr (X.deep_end x (Finset.mem_sdiff.mpr ⟨h,sh⟩))

end Frame

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (sz : P.size=11) (b : ℕ) (rev : Bool)

def index : Fin 11≃Fin P.size :=
  Equiv.ofBijective (fun i=>PositiveCells.ShellFan.shifted M P b rev i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h=>Fin.ext
      (PositiveCells.ShellFan.shifted_inj M P b rev (by omega) (by omega) h),by simp [sz]⟩)

private theorem wrap (t : ℕ) :
    PositiveCells.ShellFan.shifted M P b rev (t%P.size)=PositiveCells.ShellFan.shifted M P b rev t:=by
  have eqn : PositiveCells.ShellFan.shellAt M P (t%P.size+b)=PositiveCells.ShellFan.shellAt M P (t+b):=by
    apply Fin.ext
    exact Nat.mod_add_mod _ _ _
  simp only [PositiveCells.ShellFan.shifted,eqn]

theorem index_step (i : Fin 11) :
    if rev then finRotate P.size (index M P sz b rev (i+1))=index M P sz b rev i
      else index M P sz b rev (i+1)=finRotate P.size (index M P sz b rev i) := by
  have e : (i+1).val=(i.val+1)%P.size:=by simp [Fin.val_add,sz]
  change (if rev then finRotate _ (PositiveCells.ShellFan.shifted _ _ b rev (i+1).val)=_ else PositiveCells.ShellFan.shifted _ _ b rev (i+1).val=_)
  rw [e,wrap]
  exact PositiveCells.ShellFan.shifted_step M P b rev i.val

def shells : Fin 11 ↪ Fin M.diagram.m:=(index M P sz b rev).toEmbedding.trans P.vertex

theorem all_shells (whole : originalBlock M.root=interiorSites M.diagram.center) :
    Finset.univ.image (shells M P sz b rev)=shellSites M.diagram.center := by
  have eq : Finset.image (⇑P.vertex) Finset.univ=shellSites M.diagram.center:=
    P.vertex_image.trans (by rw [whole]; exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  rw [←eq]
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (index M P sz b rev i))
  · intro h
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨i,e⟩:=(index M P sz b rev).surjective j
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg _ e⟩

theorem original_rim (whole : originalBlock M.root=interiorSites M.diagram.center) :
    DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (interiorSites M.diagram.center)=
      perimeter.image (Finset.map (shells M P sz b rev)) := by
  rw [←whole]
  let S:=shells M P sz b rev
  let A:=perimeter.image (Finset.map S)
  let B:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (originalBlock M.root)
  have sub : A⊆B:=by
    intro t ht
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hw
    have pair (j : Fin P.size) : {P.vertex j,P.vertex (finRotate P.size j)}∈B:=by
      apply Finset.mem_image.mpr
      refine ⟨(P.vertex j,P.vertex (finRotate P.size j)),?_,rfl⟩
      rw [P.rim_complete];exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have step:=index_step M P sz b rev i
    change (rimPair i).map S∈B
    simp only [rimPair,Finset.map_insert,Finset.map_singleton]
    change {P.vertex (index M P sz b rev i),P.vertex (index M P sz b rev (i+1))}∈B
    rcases rev with _ | _
    · simp only [Bool.false_eq_true,ite_false] at step
      rw [step];exact pair _
    · simp only [ite_true] at step
      rw [Finset.pair_comm,←step];exact pair _
  have ca : A.card=11:=by rw [←perimeter_card];exact Finset.card_image_of_injective _ (Finset.map_injective S)
  have cb : B.card=11:=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs_card M.diagram.normalizedCover P).trans sz
  exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm

def frame (whole : originalBlock M.root=interiorSites M.diagram.center) {v : Fin 4 ↪ Fin M.diagram.m}
    (A : MotherProfile M.diagram v) : Frame M.diagram where
  shell:=shells M P sz b rev
  deep:=A.rename.toEmbedding.trans v
  shells:=all_shells M P sz b rev whole
  depths:=by
    rw [←A.whole]
    ext x
    constructor
    · rintro h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (A.rename i))
    · rintro h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨j,e⟩:=A.rename.surjective i
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg v e⟩
  rim:=original_rim M P sz b rev whole

end
end DiskCovering.N30.Lower.B15.HighCore
