module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Physical
public import DiskCovering.N30.Lower.Classification.B16Profile.Runs
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Physical
meta import DiskCovering.N30.Lower.Classification.B16Profile.Runs

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile B16Profile.SixteenProfile B16Profile.SixteenProfile.Rim DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem tips_empty (whole : originalBlock M.root=interiorSites M.diagram.center)
    (free : shellTriangles M.diagram=∅) : B16Profile.SixteenProfile.Shell.tips M P=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  let k:=(finRotate P.size).symm i
  have rot : finRotate P.size k=i:=(finRotate P.size).apply_symm_apply i
  have mem:= (B16Profile.SixteenProfile.Shell.rim_inside M P k).2
  rw [rot] at mem
  have e:=B16Profile.SixteenProfile.Shell.unique_inside M P hi (by change _⊆interiorSites M.diagram.center; rw [←whole]; exact P.inside_subset k)
    (by change _⊆interiorSites M.diagram.center; rw [←whole]; exact P.inside_subset i) mem (B16Profile.SixteenProfile.Shell.rim_inside M P i).1
  have same:=B17Profile.Path.SeventeenProfile.inside_injective M P whole free e
  exact P.consecutive_ne M.diagram.normalizedCover k (congrArg P.vertex (same.trans rot.symm))

structure OriginalRim (hk : P.size=9) where
  W : Word M P
  T : Tour (B16Profile.SixteenProfile.Shell.tips M P) 9
  site : ∀ i,T.site i=i.cast hk.symm
  inner : ∀ i,W.inner i=P.insideFace i.val
  no_tip : B16Profile.SixteenProfile.Shell.tips M P=∅

theorem original (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center)
    (free : shellTriangles M.diagram=∅) : Nonempty (OriginalRim M P hk) := by
  have empty:=tips_empty M P whole free
  choose d dep faces using B17Profile.Path.SeventeenProfile.third M P whole free
  let W : Word M P:=⟨fun i=>P.insideFace i.val,fun i=>d i.val,fun i=>dep i.val,
    fun i=>by simpa [finish,empty] using faces i.val,fun _ _=>rfl⟩
  have next {n : ℕ} (h : n=9) (i : Fin 9) : finRotate n (i.cast h.symm)=(finRotate 9 i).cast h.symm:=by subst n;rfl
  let T : Tour (B16Profile.SixteenProfile.Shell.tips M P) 9:=⟨fun i=>i.cast hk.symm,fun _ _ e=>Fin.ext (congrArg (Fin.val : Fin P.size→ℕ) e),
    fun i=>⟨fun _=>⟨i.cast hk,Fin.ext rfl⟩,fun _=>by rw [empty];simp⟩,
    fun i=>by simpa [advance,empty] using next hk i⟩
  exact ⟨⟨W,T,fun _=>rfl,fun _=>rfl,empty⟩⟩

variable {M P} {hk : P.size=9} (R : OriginalRim M P hk)
theorem faithful (whole : originalBlock M.root=interiorSites M.diagram.center) (free : shellTriangles M.diagram=∅) :
    Function.Injective R.W.inner := by
  intro i j e
  rw [R.inner,R.inner] at e
  exact Subtype.ext (B17Profile.Path.SeventeenProfile.inside_injective M P whole free e)

theorem residue_eq (free : shellTriangles M.diagram=∅) :
    residue M P R.W=DiskCovering.N30.Lower.Classification.EighteenEar.residual M P := by
  have e : fans M P R.W=DiskCovering.N30.Lower.Classification.TwoDeepEdge.used M.diagram P:=by
    ext f
    constructor
    · intro hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
      rw [R.inner];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
      let j : Index M P:=⟨i,by rw [R.no_tip];simp⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,R.inner j⟩
  simp only [residue,free,Finset.empty_union,e,DiskCovering.N30.Lower.Classification.EighteenEar.residual]

private theorem mask : ∀ a : Fin 9→Bool,5<(marked a).card → (switches a).card≤2 →
    ∃ k : Fin 9,∀ j : Fin 6,a (k+atIndex j)=true := by native_decide

theorem at_most_five (hb : M.diagram.B≤18) (whole : originalBlock M.root=interiorSites M.diagram.center)
    (x : Fin M.diagram.m) (two : (border R.W R.T x).card≤2) : (fiber M P R.W x).card≤5 := by
  let w:=fun i=>decide (R.W.apex (index R.T i)=x)
  have cuts : switches w=border R.W R.T x:=by
    ext i
    simp only [switches,border,Finset.mem_filter,Finset.mem_univ,true_and,w]
    by_cases a : R.W.apex (index R.T i)=x <;> simp [a]
  have how : (marked w).card=(fiber M P R.W x).card:=by
    simpa only [marked,w,decide_eq_true_eq] using tour_frequency M P R.W R.T x
  by_contra! many
  obtain ⟨k,all⟩:=mask w (how.symm ▸ many) (cuts.symm ▸ two)
  apply forbidden M P hk (R.T.site k) hb whole x
  intro j
  have e : R.W.apex (index R.T (k+atIndex j))=x:=of_decide_eq_true (all j)
  have lab:=consecutive R.W R.T (k+atIndex j)
  rw [e,R.inner] at lab
  have site : DiskCovering.N30.Lower.Classification.TwoFanTours.index hk (R.T.site k) (atIndex j)=R.T.site (k+atIndex j):=by
    rw [R.site,R.site];simp [DiskCovering.N30.Lower.Classification.TwoFanTours.index]
  rw [faceAt,site]
  change x∈(P.insideFace (index R.T (k+atIndex j)).val).val
  rw [lab];simp

end
end DiskCovering.N30.Lower.Classification.EighteenFan
