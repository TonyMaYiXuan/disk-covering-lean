module

public import DiskCovering.N30.Lower.Classification.B16Profile.RimLabels

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

abbrev Index := {i : Fin P.size // i∉tips M P}

def finish (i : Fin P.size) : Fin P.size :=
  let d:=finRotate P.size
  if d i∈tips M P then d (d i) else d i

def endpoint (i : Fin P.size) : Finset (Fin P.size) := {i,finish M P i}

structure Word where
  inner : Index M P → M.diagram.Face
  apex : Index M P → Fin M.diagram.m
  depth : ∀ i,apex i∈deepSites M.diagram.center
  labels : ∀ i,(inner i).val={P.vertex i.val,P.vertex (finish M P i.val),apex i}
  regular : ∀ i,finRotate P.size i.val∉tips M P → inner i=P.insideFace i.val

theorem exists_word (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) : Nonempty (Word M P) := by
  have build (i : Index M P) : ∃ f : M.diagram.Face,∃ z∈deepSites M.diagram.center,
      f.val={P.vertex i.val,P.vertex (finish M P i.val),z} ∧
      (finRotate P.size i.val∉tips M P → f=P.insideFace i.val) := by
    by_cases h : finRotate P.size i.val∈tips M P
    · obtain ⟨f,z,hz,lab⟩:=across M P hn hb whole hk i h
      exact ⟨f,z,hz,(by rw [finish,ite_eq_left h]; exact lab),fun off=>(off h).elim⟩
    · obtain ⟨z,hz,lab⟩:=true_third M P whole hk i i.property h (actual_shell_count M hn hb P whole hk).1
      exact ⟨P.insideFace i,z,hz,(by rw [finish,ite_eq_right h]; exact lab),fun _=>rfl⟩
  choose g v d lab regular using build
  exact ⟨⟨g,v,d,lab,regular⟩⟩

theorem endpoints_ne (hk : P.size=10) (i : Fin P.size) : i≠finish M P i := by
  have finite (k : ℕ) (h : k=10) : ∀ t : Fin k,t≠finRotate k t ∧ t≠finRotate k (finRotate k t):=by subst k; decide +kernel
  unfold finish; dsimp only
  split <;> first | exact (finite P.size hk i).2 | exact (finite P.size hk i).1

theorem pair_injective (hk : P.size=10) : Function.Injective (endpoint M P) := by
  have finite (k : ℕ) (h : k=10) : ∀ i j a b : Fin k,
      (a=finRotate k i ∨ a=finRotate k (finRotate k i)) →
      (b=finRotate k j ∨ b=finRotate k (finRotate k j)) →
      ({i,a}:Finset _ )={j,b} → i=j:=by subst k; decide +kernel
  have whereEnds (i : Fin P.size) : finish M P i=finRotate P.size i ∨
      finish M P i=finRotate P.size (finRotate P.size i):=by unfold finish; dsimp only; split <;> simp
  exact fun i j e=>finite P.size hk i j _ _ (whereEnds i) (whereEnds j) e

theorem inner_pair (W : Word M P) (i : Index M P) :
    (W.inner i).val∩shellSites M.diagram.center=(endpoint M P i).image P.vertex := by
  let sh:=shellSites M.diagram.center
  have s (x : Fin P.size) : P.vertex x∈sh:=(Finset.mem_inter.mp (P.vertex_mem x)).2
  have no : W.apex i∉sh:=(Finset.mem_sdiff.mp (W.depth i)).2
  rw [W.labels]
  ext x
  simp only [endpoint,Finset.image_insert,Finset.image_singleton,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,mem⟩
    exact h.elim Or.inl (fun q=>q.elim Or.inr (fun e=>(no (e ▸ mem)).elim))
  · rintro (rfl|rfl); exact ⟨Or.inl rfl,s _⟩; exact ⟨Or.inr (Or.inl rfl),s _⟩

theorem inner_injective (W : Word M P) (hk : P.size=10) : Function.Injective W.inner := by
  intro i j eq
  have e:=(inner_pair M P W i).symm.trans ((congrArg (fun f : M.diagram.Face=>f.val∩shellSites M.diagram.center) eq).trans
    (inner_pair M P W j))
  exact Subtype.ext (pair_injective M P hk (Finset.image_injective P.vertex.injective e))

theorem reaches (W : Word M P) (i : Index M P) :
    VoronoiAdjacent M.diagram.center (W.apex i) (P.vertex i.val) ∧
    VoronoiAdjacent M.diagram.center (W.apex i) (P.vertex (finish M P i.val)) := by
  have apart (j : Fin P.size) : W.apex i≠P.vertex j:=
    fun eq=>(Finset.mem_sdiff.mp (W.depth i)).2 (eq.symm ▸ (Finset.mem_inter.mp (P.vertex_mem j)).2)
  have touch : W.apex i∈(W.inner i).val:=by rw [W.labels]; simp
  exact ⟨DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent M.diagram _ (apart _) touch (by rw [W.labels]; simp),
    DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent M.diagram _ (apart _) touch (by rw [W.labels]; simp)⟩

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
