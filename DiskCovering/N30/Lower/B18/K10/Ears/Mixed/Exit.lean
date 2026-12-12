module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Rows

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedExit
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.Mothers.OneEar B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars
open K9.Shell.Ears.TwoEars.Fan TwoEars.Fan B16.StarFaceGeometry Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanOriginal DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRealEdges
open DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRows DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedMount DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRing
open scoped Classical BigOperators

def quote : ℚ:=Stars.B18Actual.TenStarZero.floor 830000-16*1.6514-2.3345+0.1789

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
include P whole in
theorem settle (hb : M.diagram.B=18) (plain : Book false) {span : MixedSpan D} (A : Cut D span)
    (backward : Bool)
    (fan : -4.698≤∑k∈Finset.range 3,earned D (path D A.i ((if backward then 2 else 15)+k)))
    (mixed : -4.06≤cutBill D A+earned D (path D A.i (if backward then 17 else 2))+
      V D 3 (path D A.i (if backward then 17 else 3))) : (quote:ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  have h:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRing.physical M P whole hb plain A backward fan mixed
  have turn:=Stars.B18Actual.TenStarZero.lower_price 830000
  unfold quote DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRing.debt at *
  push_cast at *
  norm_num at turn
  linarith only [turn,h]

theorem physical (hb : M.diagram.B=18) (one : ears D=1) (plain : Book false) (marked : Book true)
    (s a : Fin P.size) (two : width M P whole s=2) (cnt : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (trip : Planar.B18Actual.RunGeometry.steps M P whole a=3) (ordinary : ∀j,jump M P whole a j=1)
    (j0 j1 : Fin (width M P whole s)) (h0:j0.val=0) (h1:j1.val=1)
    (depth : Nat) (verified : DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain.check depth DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain.initial=true) :
    ((jump M P whole s j0=2 ∧ Planar.B18Actual.RunGeometry.first M P a=path D (left M P whole s j0) 15) ∨
      (jump M P whole s j1=2 ∧ Planar.B18Actual.RunGeometry.first M P a=path D (left M P whole s j1) 2)) →
    (quote:ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  intro touch
  by_contra! cheap
  have turn:=Stars.B18Actual.TenStarZero.lower_price 830000
  have ceiling : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20)<8.30*(2*Real.pi)-16*1.6514-2.3345+0.179:=by
    unfold quote at cheap;push_cast at cheap;norm_num at turn;linarith only [cheap,turn]
  have few:ears D≤1:=by omega
  let p:=Fans.Four.B18Actual.FourFanWalk.idx M P whole s
  let core:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.center M P whole s
  have radii (k : Nat):length (core k)=outerRadius D (p k):=scale_length _
  let first:Fin (width M P whole s):=⟨0,by omega⟩
  let last:Fin (width M P whole s):=⟨1,by omega⟩
  have eq0:j0=first:=Fin.ext h0
  have eq1:j1=last:=Fin.ext h1
  let o:=Planar.B18Actual.RunGeometry.first M P a
  have i0:p 0=left M P whole s first:=idx_at M P whole s first.isLt.le
  have i1:p 1=left M P whole s last:=idx_at M P whole s last.isLt.le
  have flow:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedMount.physical M P whole s hb few cnt two first last rfl rfl depth verified
  have r0:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRows.account M P whole s hb one 0 first.isLt
  have r1:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRows.account M P whole s hb one 1 last.isLt
  have total:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRows.sum_rows M P whole s two
  have weight : jump M P whole s first+jump M P whole s last=3:=by
    rw [Planar.B18Actual.RunGeometry.sum_steps] at cnt
    rw [←(finCongr two.symm).sum_comp (fun j=>jump M P whole s j),Fin.sum_univ_two] at cnt
    exact cnt
  have fan:=three M P whole a few trip ordinary
  have applyFan {i : Fin M.diagram.B} {m : Nat} (g : o=path D i m) :
      -4.698≤∑k∈Finset.range 3,earned D (path D i (m+k)):=by
    change -4.698≤∑k∈Finset.range 3,earned D (path D o k) at fan
    simpa only [g,B15.PositiveCells.ShellFan.path_add] using fan
  have after (i : Fin M.diagram.B) : path D i 2=N D (N D i):=by rw [path_step D i 1,path_step D i 0]; rfl
  have after3 (i : Fin M.diagram.B) : path D i 3=N D (N D (N D i)):=by rw [path_step D i 2,after]
  rw [eq0,eq1] at touch
  rcases touch with ⟨cut,start⟩|⟨cut,start⟩
  · obtain ⟨A,name,_,firstFee,end0⟩:=r0.2 cut
    obtain ⟨lastFee,end1⟩:=r1.1 (by dsimp only [first,last] at cut weight; omega)
    have pos : o=path D A.i 15:=by rw [name];exact start
    have near : outerRadius D A.i<3.714:=by
      have h:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarAttached.physical M P whole hb plain marked A a few trip ordinary 13 0 (by decide) (by decide) pos ceiling
      simpa using h
    have q0 : p 0=A.i:=i0.trans name.symm
    have q1 : p 1=path D A.i 2:=by rw [after,name];exact end0
    have q2 : p 2=path D A.i 3:=by rw [after3,←after A.i,←q1,i1];exact end1
    have cost:=flow.1 cut (by change length (core 0)≤_;rw [radii,q0];exact near.le)
    rw [←total,firstFee,lastFee,←i1,q1] at cost
    change -4.06≤cutBill D A+earned D (path D A.i 2)+DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.potential 3 (length (core 2)) at cost
    rw [radii,q2] at cost
    exact (not_lt_of_ge (settle M P whole hb plain A false (applyFan pos) cost)) cheap
  · obtain ⟨A,name,_,lastFee,end1⟩:=r1.2 cut
    obtain ⟨firstFee,end0⟩:=r0.1 (by dsimp only [first,last] at cut weight; omega)
    have pos : o=path D A.i 2:=by rw [name];exact start
    have near : outerRadius D (N D (N D A.i))<3.714:=by
      have h:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarAttached.physical M P whole hb plain marked A a few trip ordinary 0 13 (by decide) (by decide) pos ceiling
      simpa using h
    have q2 : p 2=N D (N D A.i):=by rw [name];exact end1
    have q0 : left M P whole s first=path D A.i 17:=by
      have h : N D (left M P whole s first)=A.i:=end0.symm.trans (i1.trans name.symm)
      rw [←h];apply Fin.ext
      simp only [Classification.ShortSeparator.path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,N,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hb]
      have valid:=lt_of_lt_of_eq (left M P whole s first).isLt hb;omega
    have cost:=flow.2 cut (by change length (core 2)≤_;rw [radii,q2];exact near.le)
    rw [←total,firstFee,lastFee,q0] at cost
    change -4.06≤earned D (path D A.i 17)+cutBill D A+DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.potential 3 (length (core 0)) at cost
    rw [radii,i0,q0] at cost
    have swap : -4.06≤cutBill D A+earned D (path D A.i 17)+V D 3 (path D A.i 17):=by
      dsimp only [V];linarith only [cost]
    exact (not_lt_of_ge (settle M P whole hb plain A true (applyFan pos) swap)) cheap

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedExit
