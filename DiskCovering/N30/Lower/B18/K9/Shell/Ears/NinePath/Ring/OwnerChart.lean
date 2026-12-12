module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.InstalledMesh

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram} {A : TwoCuts M.diagram span}
variable (C : Slots M P whole A)

def outer (j : Fin 18):=path M.diagram C.owner j.val

def outerEquiv (hb : M.diagram.B=18) : Fin 18 ≃ Fin M.diagram.B:=
  (Equiv.addLeft (C.owner.cast hb)).trans (finCongr hb.symm)

private theorem outer_eq (hb : M.diagram.B=18) (j : Fin 18) : outer C j=outerEquiv C hb j:=by
  apply Fin.ext
  simp only [outer,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,outerEquiv,Equiv.trans_apply,
    finCongr_apply,Fin.val_cast,hb]
  rfl

theorem outer_bijective (hb : M.diagram.B=18) : Function.Bijective (outer C):=by
  have e : outer C=outerEquiv C hb:=funext (outer_eq C hb)
  rw [e];exact (outerEquiv C hb).bijective

theorem shift (hb : M.diagram.B=18) (j : Fin 18) :
    N M.diagram (outer C j)=outer C (j+1):=by
  apply Fin.ext
  rw [N,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  simp only [outer,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]
  rfl

theorem near (hb : M.diagram.B=18) :
    (A.i=outer C 16 ∧ A.j=outer C 0) ∨ (A.j=outer C 16 ∧ A.i=outer C 0):=by
  let D:=M.diagram
  have z : outer C 0=C.owner:=rfl
  have two : N D (N D (outer C 16))=C.owner:=by
    rw [shift C hb,shift C hb,show (16+1+1:Fin 18)=0 by decide,z]
  have inj:=D.boundary.next_injective.comp D.boundary.next_injective
  rcases C.touch with ⟨eq,atJ⟩|⟨eq,atI⟩
  · exact Or.inl ⟨inj (eq.trans (atJ.symm.trans two.symm)),atJ.symm.trans z.symm⟩
  · exact Or.inr ⟨inj (eq.trans (atI.symm.trans two.symm)),atI.symm.trans z.symm⟩

theorem outer_live (hb : M.diagram.B=18) (j : Fin 18) :
    outer C j∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.kept M.diagram A ↔ j∈live:=by
  have inj {x y : Fin 18} : outer C x=outer C y ↔ x=y:=(outer_bijective C hb).1.eq_iff
  rcases near C hb with ⟨h,k⟩|⟨h,k⟩
  · simp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.kept,live,h,k,shift C hb,Finset.mem_sdiff,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton,inj,
      show (16+1:Fin 18)=17 by decide,zero_add]
    tauto
  · simp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.kept,live,h,k,shift C hb,Finset.mem_sdiff,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton,inj,
      show (16+1:Fin 18)=17 by decide,zero_add]

theorem outer_next (hb : M.diagram.B=18) (j : Fin 18) :
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.right M.diagram A (outer C j)=outer C (after j):=by
  have inj {x y : Fin 18} : outer C x=outer C y ↔ x=y:=(outer_bijective C hb).1.eq_iff
  rcases near C hb with ⟨h,k⟩|⟨h,k⟩
  all_goals
    by_cases o : j=0
    · subst j; simp [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.right,h,k,inj,after,shift C hb]
    · by_cases w : j=16
      · subst j; simp [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.right,h,k,inj,after,shift C hb]
      · simp [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.right,h,k,inj,after,shift C hb,o,w]

theorem raw_boundary (hb : M.diagram.B=18) (v : Fin M.diagram.B→Fin M.diagram.B→ℝ) :
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.ringSum M.diagram A v=∑j∈live,v (outer C j) (outer C (after j)):=by
  rw [reindex]
  have bij:=outer_bijective C hb
  have image : live.image (outer C)=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.kept M.diagram A:=by
    ext j
    obtain ⟨i,rfl⟩:=bij.2 j
    rw [outer_live C hb]
    constructor
    · intro h
      obtain ⟨k,hk,e⟩:=Finset.mem_image.mp h
      exact (bij.1 e) ▸ hk
    · intro h
      exact Finset.mem_image.mpr ⟨i,h,rfl⟩
  rw [←image,Finset.sum_image (fun i _ j _=>bij.1.eq_iff.mp)]
  exact Finset.sum_congr rfl (fun j _=>by rw [outer_next C hb])

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
