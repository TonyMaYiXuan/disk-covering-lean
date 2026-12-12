module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Rods
public import DiskCovering.N30.Lower.Classification.EighteenEar.Roles
public import DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.Ear
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanRoleData TwoFan.Prices.Radial TwoFan.Radial.Prices
open scoped Classical BigOperators
noncomputable section

private theorem moved {k : ℕ} (hk : k=9) (b : Fin k) (i : Fin 9) :
    DiskCovering.N30.Lower.Classification.TwoFanTours.index hk (finRotate k b) i=DiskCovering.N30.Lower.Classification.TwoFanTours.index hk b (finRotate 9 i) := by
  subst k
  apply Fin.ext
  simp only [DiskCovering.N30.Lower.Classification.TwoFanTours.index, Fin.val_cast, Fin.val_add, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  omega

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem contradiction (size : P.size=9) (b : Fin P.size) (hb : M.diagram.B≤18)
    (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1)
    (e : M.diagram.Face) (labels : e.val={vertex P size b 0,vertex P size b 1,vertex P size b 2}) : False := by
  let D:=M.diagram
  let j:=index size (finRotate P.size b)
  let W:=fun i : Fin 9=>carrier P (j i)
  let V:=fun i : Fin 9=>P.vertex (j i)
  let o:=fun i : Fin 9=>owner D P (j i)
  let a:=fun i : Fin 9=>D.halfArc (o i)
  let g:=fun i : Fin 9=>DiskCovering.Geometry.Basic.SignedAngle.value (W i) (W (next i))
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have h2:=pow_le_pow_left₀ D.radius_nonneg hU.le 2
  have spin (i : Fin 9) : next i=finRotate 9 i:=by fin_cases i <;> rfl
  have shift (i : Fin 9) : W i=raw P size b (finRotate 9 i):=congrArg (carrier P) (moved size b i)
  have svi (i : Fin 9) : V i=vertex P size b (finRotate 9 i):=congrArg P.vertex (moved size b i)
  have jump (i : Fin 9) : j (next i)=finRotate P.size (j i):=by
    rw [spin]; exact index_next size _ i
  obtain ⟨r,C⟩:=encode (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.reindex P size (finRotate P.size b)
    (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.physical P size hU (by omega) hw))
  change Coding o r at C
  have u : Function.Injective V:=P.vertex.injective.comp (index_injective size _)
  have p8 : V 8∈e.val:=by rw [svi,labels]; change vertex P size b 0∈_; simp
  have p0 : V 0∈e.val:=by rw [svi,labels]; change vertex P size b 1∈_; simp
  have p1 : V 1∈e.val:=by rw [svi,labels]; change vertex P size b 2∈_; simp
  have forbidden : r≠9:=by
    intro eq
    subst r
    have ow : o 8=o 0:=C.repeated_eq (by decide)
    have same : P.support (j 8)=P.support (j 0):=
      (owner_id D P _).symm.trans ((congrArg D.boundary.owner ow).trans (owner_id D P _))
    have adj8:=P.support_left_adj D.normalizedCover (originalBlock_subset M.root) (j 8)
    have adj0:=P.support_left_adj D.normalizedCover (originalBlock_subset M.root) (j 0)
    have adj1:=P.support_right_adj D.normalizedCover (originalBlock_subset M.root) (j 0)
    rw [←jump 0] at adj1
    rw [same] at adj8
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points adj8 adj0 adj1
      (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D e (u.ne (by decide : (8:Fin 9)≠0)) p8 p0)
      (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D e (u.ne (by decide : (8:Fin 9)≠1)) p8 p1)
      (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D e (u.ne (by decide : (0:Fin 9)≠1)) p0 p1)
  have masses {m : ℕ} (s : Fin m→Fin 9) (si : Function.Injective (fun i=>group r (s i))) :
      Real.pi-(18-(m:ℝ))*0.219806≤∑ i,a (s i):=by
    have mem (i : Fin 9) : group r i∈active r:=by
      have table : ∀ t : Fin 10,∀ x : Fin 9,group t x∈active t:=by decide +kernel
      exact table r i
    have inj : Function.Injective (fun i=>o (s i)):=by
      intro i k eq
      apply si
      exact C.injective (mem _) (mem _) ((C.representative _).trans (eq.trans (C.representative _).symm))
    let picked:=Finset.univ.image (fun i=>o (s i))
    have h:=budget D hU picked
    dsimp only [picked] at h; rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, Finset.sum_image inj.injOn] at h
    have bd : (D.B:ℝ)≤18:=by exact_mod_cast hb
    change _≤∑ i,D.halfArc (o (s i))
    linarith only [h,bd]
  apply domain_excluded (r:=r)
  apply Rods.domain
  refine ⟨a,g,W,fun i=>D.center (V i),fun i=>D.center (D.boundary.owner (o i)),
    (fun i=>⟨(D.halfArc_pos _).le,half_cap D hU _⟩),?_,masses,?_,?_,(fun i=>physical_radius D hU _),
    ?_,?_,?_,?_,?_,forbidden⟩
  · intro i k eq
    exact congrArg D.halfArc ((C.representative i).symm.trans ((congrArg o eq).trans (C.representative k)))
  · have circle:=(angular_data P size b hU hw).2.1
    have folded:=B17Profile.SevenArc.SeventeenProfile.wrapped P size b hU
    have abs:=le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.value (raw P size b 8) (raw P size b 2))
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value] at abs
    have row (i : Fin 9) : g i=gap P size b (finRotate 9 i):=by
      dsimp only [g,gap]
      rw [shift,shift,spin]
    have total (v : Fin 9→ℝ) : (∑ i,v i)=v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8:=by
      simp [Fin.sum_univ_succ]; ring
    rw [total] at circle
    simp only [row,shift]
    change 2*Real.pi≤gap P size b 2+gap P size b 3+gap P size b 4+gap P size b 5+gap P size b 6+
      gap P size b 7+DiskCovering.Geometry.Basic.VectorAngle.angle (raw P size b 8) (raw P size b 2)
    linarith only [circle,folded,abs]
  · intro i
    exact (le_abs_self _).trans (DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _).le
  · intro i
    change sqDist (carrier P (j i)) (D.center (D.boundary.owner (owner D P (j i))))≤_
    rw [owner_id]
    exact (carrier_rods D P (j i)).2.2.trans h2
  · intro i
    change sqDist (carrier P (j i)) (D.center (P.vertex (j (next i))))≤_
    rw [jump]; exact (carrier_rods D P (j i)).2.1.trans h2
  · intro i; exact (carrier_rods D P (j i)).1.trans h2
  · have hit:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods e p8) (D.witness_rods e p1)
    change length (vsub (D.center (V 8)) (D.center (V 1)))≤2*D.rho at hit
    linarith only [hit,hU]
  · intro ne; exact congrArg (fun t=>D.center (D.boundary.owner t)) (C.repeated_eq ne)

/-- The nine-shell original block has no true all-shell triangle, at every
allowed number of deep sites and at all eighteen-owner ear counts. -/
theorem no_shell_face (size : P.size=9) (hb : M.diagram.B≤18)
    (whole : originalBlock M.root=interiorSites M.diagram.center) : B17Profile.SeventeenProfile.shellTriangles M.diagram=∅ := by
  let D:=M.diagram
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [whole]; exact Finset.sdiff_subset
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have hw:=signed_carrier_winding D M.root hU sub P
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have shell:=(Finset.mem_filter.mp he).2
  have all : e.val⊆originalBlock M.root∩shellSites D.center:=by
    intro t ht
    exact Finset.mem_inter.mpr ⟨whole.symm ▸ (Finset.mem_filter.mp (shell ht)).1,shell ht⟩
  obtain ⟨b,labels⟩:=DiskCovering.N30.Lower.Classification.TwoFanEars.locate P size (DiskCovering.N30.Lower.Classification.TwoDeepEdge.short_order size P.vertex (VoronoiAdjacent D.center)
    (DiskCovering.N30.Lower.Classification.NineRimChords.short_chords D hU P size hw)) e all
  have id0 : DiskCovering.N30.Lower.Classification.TwoFanTours.index size b 0=b:=by simp [DiskCovering.N30.Lower.Classification.TwoFanTours.index]
  have id1 : index size b 1=finRotate P.size b:=(index_next size b 0).trans (congrArg (finRotate P.size) id0)
  have id2 : index size b 2=finRotate P.size (finRotate P.size b):=
    (index_next size b 1).trans (congrArg (finRotate P.size) id1)
  exact contradiction M P size b hb hw e (by simpa only [vertex,id0,id1,id2] using labels)

end
end DiskCovering.N30.Lower.Classification.EighteenEar
