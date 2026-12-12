module

public import DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.CoreBands
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Network

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile (count edge shellVertex)
open DiskCovering.N30.Lower.Classification (StrictModel)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open PathNet.Classification.SixteenProfile DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (W : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Word M P)

/-- Expansion of the oriented fan tour back to the ten actual shell sites. -/
structure Frame {r : ℕ} (T : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) r) (s : Fin 4) where
  offset : Fin r
  rim : OrientedRim M P
  site_eq : ∀ i : Fin r,rim.edge (ten (shellVertex s i.val))=T.site (rotateAt offset i)
  ear : s≠0 → ∃ f : M.diagram.Face,
    f.val={P.vertex (rim.edge (ten (s.val-1))),P.vertex (rim.edge (ten s.val)),P.vertex (rim.edge (ten (s.val+1)))}
  size : count s=r

theorem bareFrame (T : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) 10) (nt : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P=∅) (b : Fin 10) :
    ∃ F : Frame M P T 0,F.offset=b := by
  let e:=fun j=>T.site (rotateAt b j)
  have bij : Function.Bijective T.site:=⟨T.inj,fun i=>(T.covered i).mp (by rw [nt];simp)⟩
  have step (j : Fin 10) : e (finRotate 10 j)=finRotate P.size (e j):=by
    change T.site (rotateAt b (finRotate 10 j))=_
    rw [rotateAt_next,←T.next]
    simp only [DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.advance,nt,Finset.notMem_empty,ite_false,e]
  let R : OrientedRim M P:=⟨e,bij.comp (rotateAt_bijective b),step⟩
  refine ⟨⟨b,R,?_,fun no=>(no rfl).elim,rfl⟩,rfl⟩
  intro j
  have eq : ten (shellVertex 0 j.val)=j:=by apply Fin.ext; simp [ten,shellVertex,count,Nat.mod_eq_of_lt j.isLt]
  rw [eq]

def chart (e : Fin 3) : Fin 4 := ⟨e.val+1,by omega⟩
def base (e : Fin 3) : Fin 9 := ⟨e.val,by omega⟩
def insertAt (e : Fin 3) (j : Fin 9) : Fin 10 := ten (shellVertex (chart e) j.val)

/-- At the new tip there is no compressed vertex. Every other point of the
ten-cycle has one definite inverse on the nine-cycle. -/
def keep (e : Fin 3) (i : Fin 10) : Option (Fin 9) :=
  if i.val=e.val+1 then none
  else some ⟨(if i.val≤e.val then i.val else i.val-1)%9,by omega⟩

private theorem arithmetic : ∀ e : Fin 3,
    (keep e (ten (e.val+1))=none) ∧
    (∀ i : Fin 9,keep e (insertAt e i)=some i) ∧
    (∀ i : Fin 10,keep e i=none → keep e (finRotate 10 i)=some (finRotate 9 (base e))) ∧
    (∀ i : Fin 10,keep e i=some (base e) → keep e (finRotate 10 i)=none) ∧
    (∀ (i : Fin 10) (j : Fin 9),keep e i=some j → j≠base e → keep e (finRotate 10 i)=some (finRotate 9 j)) ∧
    keep e (ten e.val)=some (base e) ∧ keep e (ten (e.val+2))=some (finRotate 9 (base e)) := by
  decide +kernel

theorem earFrame (T : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) 9) (hk : P.size=10)
    (U : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.OnePairing M P W) (b : Fin 9) (e : Fin 3)
    (atBase : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.index T (rotateAt b (⟨e.val,by omega⟩:Fin 9))=U.base) :
    ∃ s : Fin 4,s.val=e.val+1 ∧ ∃ F : Frame M P T s,F.offset=b := by
  let q:=fun i=>T.site (rotateAt b i)
  have qbij := rotateAt_bijective b
  have inj : Function.Injective q:=T.inj.comp qbij.1
  have pre : q (base e)=U.base.val:=congrArg Subtype.val atBase
  have before : finRotate P.size (q (base e))=U.tip:=by rw [pre,U.before]
  have next (i : Fin 9) : q (finRotate 9 i)=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.advance (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) (q i):=by
    change T.site (rotateAt b (finRotate 9 i))=_
    rw [rotateAt_next,←T.next]
  have after : q (finRotate 9 (base e))=finRotate P.size U.tip:=by
    rw [next,DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.advance,U.tip_set,before,ite_eq_left (Finset.mem_singleton_self _)]
  let edge:=fun i : Fin 10=>(keep e i).elim U.tip q
  obtain ⟨tip,inverse,start,stop,regular,left,right⟩:=arithmetic e
  have step (i : Fin 10) : edge (finRotate 10 i)=finRotate P.size (edge i):=by
    cases h : keep e i with
    | none => simp only [edge,h,start i h,Option.elim_none,Option.elim_some,after]
    | some j =>
      by_cases eq : j=base e
      · subst j
        simp only [edge,h,stop i h,Option.elim_none,Option.elim_some,before]
      · have miss : finRotate P.size (q j)∉DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P:=by
          rw [U.tip_set,Finset.mem_singleton]
          exact fun bad=>eq (inj ((finRotate P.size).injective (bad.trans before.symm)))
        simp only [edge,h,regular i j h eq,Option.elim_some,next,DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.advance,ite_eq_right miss]
  have surj : Function.Surjective edge:=by
    intro v
    by_cases h : v=U.tip
    · exact ⟨ten (e.val+1),by simp [edge,tip,h]⟩
    · obtain ⟨j,hj⟩:=(T.covered v).mp (by rwa [U.tip_set,Finset.mem_singleton])
      obtain ⟨i,hi⟩:=qbij.2 j
      exact ⟨insertAt e i,by simp only [edge,inverse,Option.elim_some,q,hi,hj]⟩
  let R : OrientedRim M P:=⟨edge,(Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj,by simp [hk]⟩,step⟩
  refine ⟨chart e,rfl,⟨b,R,?_,?_,?_⟩,rfl⟩
  · intro i
    change (keep e (insertAt e i)).elim U.tip q=q i
    rw [inverse];rfl
  · intro _
    refine ⟨P.insideFace U.base.val,?_⟩
    change _={P.vertex (edge (ten (e.val+1-1))),P.vertex (edge (ten (e.val+1))),P.vertex (edge (ten (e.val+1+1)))}
    rw [U.ear_labels]
    simp only [Nat.add_sub_cancel,edge,left,tip,right,Option.elim_some,Option.elim_none,pre,after]
  · have ne : chart e≠0:=fun h=>by have v:=congrArg Fin.val h;change e.val+1=0 at v;omega
    simp [count,ne]

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
