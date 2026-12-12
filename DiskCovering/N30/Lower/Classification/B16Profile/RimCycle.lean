module

public import DiskCovering.N30.Lower.Classification.B16Profile.RimCensus

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
open scoped Classical
noncomputable section

def advance {k : ℕ} (T : Finset (Fin k)) (i : Fin k) : Fin k :=
  if finRotate k i∈T then finRotate k (finRotate k i) else finRotate k i

/-- The actual order of shell vertices after skipping the sole tip, if present. -/
structure Tour {k : ℕ} (T : Finset (Fin k)) (r : ℕ) where
  site : Fin r → Fin k
  inj : Function.Injective site
  covered : ∀ i,i∉T ↔ ∃ j,site j=i
  next : ∀ j,advance T (site j)=site (finRotate r j)

def following (t : Fin 10) (j : Fin 9) : Fin 10 := t + j.succ

private theorem around : ∀ t : Fin 10,Function.Injective (following t) ∧
    (∀ i : Fin 10,i≠t ↔ ∃ j,following t j=i) ∧
    (∀ j,advance {t} (following t j)=following t (finRotate 9 j)) := by decide +kernel

theorem tour_on {k : ℕ} (hk : k=10) (T : Finset (Fin k)) (le : T.card≤1) :
    Nonempty (Tour T (10-T.card)) := by
  subst k
  rcases Nat.eq_zero_or_pos T.card with zero|pos
  · obtain rfl:=Finset.card_eq_zero.mp zero
    simp only [Finset.card_empty, Nat.sub_zero]
    refine ⟨⟨id,Function.injective_id,?_,?_⟩⟩
    · intro i; simp
    · intro j
      change advance ∅ j = finRotate 10 j
      rw [advance, ite_eq_right (Finset.notMem_empty _)]
  · obtain ⟨t,rfl⟩:=Finset.card_eq_one.mp (by omega : T.card=1)
    rw [Finset.card_singleton]
    obtain ⟨inj,cover,step⟩:=around t
    exact ⟨⟨following t,inj,fun i=>by simpa using cover i,step⟩⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)

theorem tour (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) :
    Nonempty (Tour (tips M P) (10-(shellTriangles M.diagram).card)) := by
  have c:=count M P hn hb whole hk
  rw [←c.1]; exact tour_on hk _ c.2

variable {M P}
def index {r : ℕ} (T : Tour (tips M P) r) (j : Fin r) : Index M P :=
  ⟨T.site j,(T.covered _).mpr ⟨j,rfl⟩⟩

theorem index_bijective {r : ℕ} (T : Tour (tips M P) r) : Function.Bijective (index T) :=
  ⟨fun _ _ e=>T.inj (congrArg Subtype.val e),fun i=>by
    obtain ⟨j,e⟩:=(T.covered i.val).mp i.property; exact ⟨j,Subtype.ext e⟩⟩

theorem consecutive {r : ℕ} (T : Tour (tips M P) r) (j : Fin r) :
    (W.inner (index T j)).val={P.vertex (T.site j),P.vertex (T.site (finRotate r j)),W.apex (index T j)} := by
  rw [W.labels]
  change {P.vertex (T.site j),P.vertex (advance (tips M P) (T.site j)),_}=_
  rw [T.next]

theorem direction {r : ℕ} (T : Tour (tips M P) r) (j : Fin r) :
    VoronoiAdjacent M.diagram.center (W.apex (index T j)) (P.vertex (T.site j)) ∧
    VoronoiAdjacent M.diagram.center (W.apex (index T j)) (P.vertex (T.site (finRotate r j))) := by
  have h:=reaches M P W (index T j)
  change _ ∧ VoronoiAdjacent _ _ (P.vertex (advance (tips M P) (T.site j))) at h
  rwa [T.next] at h

private theorem deep_junction {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {x y p q : Fin D.m} (xy : x ≠ y) (xp : VoronoiAdjacent D.center x p)
    (yp : VoronoiAdjacent D.center y p) (xq : VoronoiAdjacent D.center x q) (yq : VoronoiAdjacent D.center y q)
    (dx : x ∈ deepSites D.center) (dy : y ∈ deepSites D.center) (sp : p ∈ shellSites D.center)
    (sq : q ∈ shellSites D.center) (t : D.Face) (deep : t.val = deepSites D.center) : p = q := by
  have tx : x ∈ t.val := deep.symm ▸ dx
  have ty : y ∈ t.val := deep.symm ▸ dy
  have ab := DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t xy tx ty
  obtain ⟨f, hf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points ab yp xp.symm
  obtain ⟨g, hg⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points ab yq xq.symm
  have pf : p ∈ f.val := by rw [hf]; simp
  have qg : q ∈ g.val := by rw [hg]; simp
  have tf : t ≠ f := fun e => (Finset.mem_sdiff.mp (deep ▸ (e.symm ▸ pf))).2 sp
  have tg : t ≠ g := fun e => (Finset.mem_sdiff.mp (deep ▸ (e.symm ▸ qg))).2 sq
  have eq : f = g := by
    by_contra ne
    let faces := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pairFaces D.center Finset.univ x y
    have t0 : t ∈ faces := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨Finset.subset_univ _, tx, ty⟩
    have t1 : f ∈ faces := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨Finset.subset_univ _, by rw [hf]; simp, by rw [hf]; simp⟩
    have t2 : g ∈ faces := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨Finset.subset_univ _, by rw [hg]; simp, by rw [hg]; simp⟩
    have s : ({t, f, g} : Finset D.Face) ⊆ faces :=
      Finset.insert_subset t0 (Finset.insert_subset t1 (Finset.singleton_subset_iff.mpr t2))
    have count := (Finset.card_le_card s).trans (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two D.normalizedCover Finset.univ xy)
    simp [tf, tg, ne] at count
  rw [eq, hg, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at pf
  exact (pf.resolve_left xp.1.symm).resolve_left yp.1.symm

/-- An unordered pair of different adjacent apex colours occurs at most once
on a full tour surrounding a true deep triangle. The shared shell label is
the only possible second triangle on the corresponding deep edge. -/
theorem unique_change {r : ℕ} (T : Tour (tips M P) r) (t : M.diagram.Face)
    (deep : t.val=deepSites M.diagram.center) {i j : Fin r}
    (ne : W.apex (index T i)≠W.apex (index T (finRotate r i)))
    (e : ({W.apex (index T i),W.apex (index T (finRotate r i))}:Finset _)=
      {W.apex (index T j),W.apex (index T (finRotate r j))}) : i=j := by
  let c:=fun j=>W.apex (index T j)
  let q:=finRotate r
  let v:=fun j=>P.vertex (T.site (q j))
  have touch (k : Fin r) {a : Fin M.diagram.m} (h : a∈({c k,c (q k)}:Finset _)) :
      VoronoiAdjacent M.diagram.center a (v k):=by
    rcases Finset.mem_insert.mp h with eq|eq
    · exact eq.symm ▸ (direction W T k).2
    · exact (Finset.mem_singleton.mp eq).symm ▸ (direction W T (q k)).1
  have p : c i ∈ ({c j, c (q j)} : Finset _) := by
    change W.apex (index T i) ∈ ({W.apex (index T j), W.apex (index T (finRotate r j))} : Finset _)
    rw [← e]; simp
  have b : c (q i) ∈ ({c j, c (q j)} : Finset _) := by
    change W.apex (index T (finRotate r i)) ∈ ({W.apex (index T j), W.apex (index T (finRotate r j))} : Finset _)
    rw [← e]; simp
  have e' := deep_junction M.diagram ne (direction W T i).2 (direction W T (q i)).1
    (touch j p) (touch j b) (W.depth _) (W.depth _)
    (Finset.mem_inter.mp (P.vertex_mem _)).2 (Finset.mem_inter.mp (P.vertex_mem _)).2 t deep
  exact q.injective (T.inj (P.vertex.injective e'))

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
