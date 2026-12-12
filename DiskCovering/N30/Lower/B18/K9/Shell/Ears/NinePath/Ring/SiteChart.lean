module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram} {A : TwoCuts M.diagram span}
variable {C : Slots M P whole A} {hk : P.size=9} (K : CoreChart C hk)

def shellSite (i : Fin 9):=P.vertex (Classification.TwoFanTours.index hk C.shell i)
def source (v : ℕ) : Fin M.diagram.m:=
  if v<18 then O M.diagram (path M.diagram C.owner v)
  else if v<27 then shellSite (C:=C) (hk:=hk) (Fin.ofNat 9 (v-18)) else K.deep (Fin.ofNat 3 (v-27))

theorem shell_source (i : Fin 9) : source K (Mesh.s i)=shellSite (C:=C) (hk:=hk) i:=by
  have n : Fin.ofNat 9 (18+i.val-18)=i:=Fin.ext (by simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt])
  simp only [source,Mesh.s,ite_eq_right (by omega : ¬18+i.val<18),ite_eq_left (by omega : 18+i.val<27),n]

theorem deep_source (j : Fin 3) : source K (Mesh.d j)=K.deep j:=by
  have n : Fin.ofNat 3 (27+j.val-27)=j:=Fin.ext (by simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt])
  simp only [source,Mesh.d,ite_eq_right (by omega : ¬27+j.val<18),ite_eq_right (by omega : ¬27+j.val<27),n]

private theorem mark0 : Classification.TwoFanTours.index hk C.shell 0=C.shell:=by simp [Classification.TwoFanTours.index]
private theorem mark1 : Classification.TwoFanTours.index hk C.shell 1=finRotate P.size C.shell:=by
  have h:=Classification.TwoFanTours.index_next hk C.shell (0:Fin 9)
  simpa only [show finRotate 9 0=(1:Fin 9) by decide,mark0] using h

private theorem at0 (i : Fin 9) : Classification.TwoFanTours.index hk C.shell i=C.shell ↔ i=0:=by
  calc _ ↔ Classification.TwoFanTours.index hk C.shell i=Classification.TwoFanTours.index hk C.shell 0:=by rw [mark0]
       _ ↔ i=0:=(Classification.TwoFanTours.index_injective hk C.shell).eq_iff

private theorem at1 (i : Fin 9) : Classification.TwoFanTours.index hk C.shell i=finRotate P.size C.shell ↔ i=1:=by
  calc _ ↔ Classification.TwoFanTours.index hk C.shell i=Classification.TwoFanTours.index hk C.shell 1:=by rw [mark1]
       _ ↔ i=1:=(Classification.TwoFanTours.index_injective hk C.shell).eq_iff

theorem width_at (i : Fin 9) :
    width M P whole (Classification.TwoFanTours.index hk C.shell i)=Mesh.w K.g i:=by
  rw [width_word C]
  simp only [at0,at1,Mesh.w,K.ordinary]

private theorem slot_next (k : ℕ) : Mesh.slot (k+1)=finRotate 9 (Mesh.slot k):=by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (k+1+1)%9=((k+1)%9+1)%9
  omega

theorem partial_at (two : ears M.diagram=2) (i : Fin 9) (n : ℕ) (bound : n≤Mesh.w K.g i) :
    Planar.B18Actual.RunGeometry.offset M P whole (Classification.TwoFanTours.index hk C.shell i) n=Mesh.prefixSteps K.g i n:=by
  let I:=Classification.TwoFanTours.index hk C.shell i
  apply Finset.sum_congr rfl
  intro j member
  have lt:=Finset.mem_range.mp member
  have real : j<width M P whole I:=(width_at K i).symm ▸ (lt_of_lt_of_le lt bound)
  dsimp only [Planar.B18Actual.RunGeometry.cost]
  rw [dite_eq_left real,original_jump C two]
  simp only [Mesh.step,width_at K,at0,at1]

theorem base_at (two : ears M.diagram=2) (k : ℕ) :
    Planar.B18Actual.RunGeometry.first M P (Classification.TwoFanTours.index hk C.shell (Mesh.slot k))=path M.diagram C.owner (Mesh.start K.g k):=by
  let I:=Classification.TwoFanTours.index hk C.shell
  induction k with
  | zero=>
    have init : Mesh.slot 0=1:=by decide
    have idx : B15.PositiveCells.ShellFan.index M P C.shell=C.owner:=M.diagram.boundary.owner_injective
      ((DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _).trans C.support)
    simp only [init,mark1,Planar.B18Actual.RunGeometry.first,previous,Equiv.symm_apply_apply,Mesh.start,Finset.range_zero,
      Finset.sum_empty,idx,path,Function.iterate_zero,id_eq]
  | succ k ih=>
    let i:=Mesh.slot k
    have nex : Classification.TwoFanTours.index hk C.shell (Mesh.slot (k+1))=finRotate P.size (I i):=by rw [slot_next,Classification.TwoFanTours.index_next]
    have first : Planar.B18Actual.RunGeometry.first M P (finRotate P.size (I i))=B15.PositiveCells.ShellFan.index M P (I i):=
      congrArg (B15.PositiveCells.ShellFan.index M P) ((finRotate P.size).symm_apply_apply (I i))
    have run:=Planar.B18Actual.RunGeometry.serial_at_of_span M P whole span (I i) (width M P whole (I i)) le_rfl
    change serial M P whole (I i) ⟨width M P whole (I i),_⟩ = _ at run
    rw [last_serial] at run
    have w:=width_at K i
    change width M P whole (I i)=_ at w
    have offset:=partial_at K two i (Mesh.w K.g i) le_rfl
    rw [w] at run
    change _=path M.diagram (Planar.B18Actual.RunGeometry.first M P (I i))
      (Planar.B18Actual.RunGeometry.offset M P whole (I i) (Mesh.w K.g i)) at run
    rw [offset,ih] at run
    rw [nex,first,run,B15.PositiveCells.ShellFan.path_add M,Mesh.start,Mesh.start,Finset.sum_range_succ]

theorem serial_at (hb : M.diagram.B=18) (two : ears M.diagram=2) (k j : ℕ)
    (bound : j≤Mesh.w K.g (Mesh.slot k)) :
    let i:=Classification.TwoFanTours.index hk C.shell (Mesh.slot k)
    let idx:=⟨j,by have :=length_three M P whole i;have W:=width_at K (Mesh.slot k); change width M P whole i=_ at W;unfold width at W;omega⟩
    O M.diagram (Classification.EighteenFan.OuterPairs.site M P whole i idx)=source K (Mesh.rim K.g k j):=by
  let i:=Mesh.slot k
  let a:=Classification.TwoFanTours.index hk C.shell i
  have real : j≤width M P whole a:=(width_at K i).symm ▸ bound
  have actual:=Planar.B18Actual.RunGeometry.serial_at_of_span M P whole span a j real
  rw [partial_at K two i j bound,base_at K two k,B15.PositiveCells.ShellFan.path_add M] at actual
  let e:=Mesh.start K.g k+Mesh.prefixSteps K.g i j
  have periodic : path M.diagram C.owner e=path M.diagram C.owner (e%18):=by
    apply Fin.ext
    simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Nat.add_mod_mod]
  have lim : e%18<18:=Nat.mod_lt _ (by decide)
  change O M.diagram (Classification.EighteenFan.OuterPairs.site M P whole a ⟨j,_⟩)=source K (e%18)
  rw [source,ite_eq_left lim]
  exact congrArg (O M.diagram) (actual.trans periodic)

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
