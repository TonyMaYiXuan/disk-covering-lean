module

public import DiskCovering.N29.Lower.B18.ChordPhysical
public import DiskCovering.N29.Lower.Classification.EightShellCone

@[expose] public section

namespace DiskCovering.N29.Lower.B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord (q support)
open DiskCovering.N29.Lower.Classification (Approximation Autonomous DiagramLabels FaceSet Rim block_shell_labels dist_le_length_sub face_shoelace_le ownerShell positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (shell)
open Geometry.Basic (cross dot length sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.CentralPatch.CentralPatchBoundary Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Set
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section

abbrev Lifts (m : ℕ) := Fin m → Icc (-Real.pi) Real.pi

def NineLabels {n m : ℕ} (S O : Finset (Fin n)) (F : FaceSet n) (v o : Fin m→Fin n) : Prop :=
  Function.Injective v ∧ Finset.univ.image v=S ∧ (∀ i,o i∈O) ∧
    ∀ i,({v i,v (finRotate m i),o i}:Finset (Fin n))∈F

def NineGeometry {n m : ℕ} (d : Fin n→Point) (v : Fin m→Fin n) (a : Lifts m) : Prop :=
  (∑ i,(a i).val)=2*Real.pi ∧
  (∀ i,cross (d (v i)) (d (v (finRotate m i))) =
    length (d (v i))*length (d (v (finRotate m i)))*Real.sin (a i).val) ∧
  (∀ i,dot (d (v i)) (d (v (finRotate m i))) =
    length (d (v i))*length (d (v (finRotate m i)))*Real.cos (a i).val)

private theorem lift_closed {n m : ℕ} (v : Fin m→Fin n) :
    IsClosed {p : ((Fin n→Point)×ℝ) × Lifts m | NineGeometry p.1.1 v p.2} := by
  unfold NineGeometry
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
  apply IsClosed.inter
  · exact isClosed_iInter (fun i => isClosed_eq (by fun_prop [cross]) (by fun_prop [length,sqNorm]))
  · exact isClosed_iInter (fun i => isClosed_eq (by fun_prop [dot]) (by fun_prop [length,sqNorm]))

theorem sample_area {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (root : InteriorVertex e) (hs : root.val ∉ shellSites e)
    (hd : deepSites e ⊆ originalBlock root) (P : Data e (originalBlock root))
    (hmin : 3≤(originalBlock root).card) :
    (∑ i,cross (e (P.vertex i)) (e (P.vertex (finRotate P.size i)))) ≤ ((2*(originalBlock root).card-P.size-2 : ℕ):ℝ)*(26/10)*ρ^2 := by
  classical
  let F := faces e (originalBlock root)
  let E := fun f : VoronoiFace e => directedEdges (positiveTriangle f)
  let flux := fun a : Fin n × Fin n => cross (e a.1) (e a.2)
  have img : F.image Subtype.val=Geometry.CentralPatch.CentralPatchEuler.faceSets e (originalBlock root) := by
    ext a
    constructor
    · intro ha
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
    · intro ha
      obtain ⟨hf,hQ⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_image.mpr ⟨⟨a,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ⟩,rfl⟩
  have size := Geometry.CentralPatch.CentralPatchEuler.face_count h root hs hd (by omega) P
  rw [←img,Finset.card_image_of_injective _ Subtype.val_injective] at size
  have card : F.card=2*(originalBlock root).card-P.size-2 := by omega
  have calcA := sum_faces_eq_boundary F E flux
    (fun f _ g _ a h₁ h₂ => directed_edge_unique h f g a h₁ h₂)
    (fun a _ => by dsimp [flux,cross]; ring)
  change (∑ f ∈ F,∑ a ∈ E f,flux a) = ∑ a ∈ rim e (originalBlock root),flux a at calcA
  rw [P.rim_complete,Finset.sum_image] at calcA
  · calc
      _ = ∑ f ∈ F,∑ a ∈ E f,flux a := calcA.symm
      _ ≤ ∑ _f ∈ F,(26/10:ℝ)*ρ^2 := Finset.sum_le_sum (fun f _ => face_shoelace_le h f)
      _ = _ := by rw [Finset.sum_const,card,nsmul_eq_mul]; norm_num; ring
  · intro i _ j _ he
    exact P.vertex.injective (congrArg Prod.fst he)

def FaceArea {n m : ℕ} (d : Fin n→Point) (r : ℝ) (p : ℕ) (v : Fin m→Fin n) : Prop :=
  (∑ i,cross (d (v i)) (d (v (finRotate m i)))) ≤ ((2*p-m-2 : ℕ):ℝ)*(26/10)*r^2

private theorem area_closed {n m : ℕ} (p : ℕ) (v : Fin m→Fin n) :
    IsClosed {z : ((Fin n→Point)×ℝ) × Lifts m | FaceArea z.1.1 z.1.2 p v} := by
  unfold FaceArea
  exact isClosed_le (by fun_prop [cross]) (by fun_prop)

/-- A physical nine-shell directed cycle with sum exactly 2π on the
original weak diagram. Its original exterior supporters may repeat. -/
theorem original_cycle_with_geometry {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n < (positiveOwners d).card+Q.card+4)
    (hsize : (shell Q (positiveOwners d) K.1).card=b)
    (Pred : (m : ℕ) → (Fin m→Fin n) → Prop)
    (Extra : (m : ℕ) → (Fin n→Point) → ℝ → (Fin m→Fin n) → (Fin m→Fin n) → Prop)
    (closedExtra : ∀ v o,IsClosed {s : (Fin n→Point) × ℝ | Extra b s.1 s.2 v o})
    (sample : ∀ {ε : ℝ} {e : Fin n→Point} (_C : BoundaryCycle e) (root : InteriorVertex e)
      (P : Data e (originalBlock root)), Approximation d e mark r ε →
      (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε)≤1 → voronoiFaces e=K.1 →
      originalBlock root=Q → deepSites e⊆originalBlock root →
      root.val∉shellSites e → Pred P.size P.support ∧ Extra P.size e (r+2*ε) P.vertex P.support) :
    ∃ (v o : Fin b→Fin n) (a : Lifts b),
      NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧ Pred b o ∧ Extra b d r v o := by
  let S := shell Q (positiveOwners d) K.1
  let L := {p : (Fin b→Fin n) × (Fin b→Fin n) // NineLabels S (positiveOwners d) K.1 p.1 p.2 ∧ Pred b p.2}
  let X := ⋃ p : L, Prod.fst '' {z : ((Fin n→Point)×ℝ) × Lifts b | NineGeometry z.1.1 p.val.1 z.2 ∧ FaceArea z.1.1 z.1.2 Q.card p.val.1 ∧ Extra b z.1.1 z.1.2 p.val.1 p.val.2}
  have closed : IsClosed X := isClosed_iUnion_of_finite (fun p =>
    isClosedMap_fst_of_compactSpace _ ((lift_closed p.val.1).inter
      ((area_closed Q.card p.val.1).inter
        ((closedExtra p.val.1 p.val.2).preimage continuous_fst))))
  have mem : (d,r) ∈ X := by
    apply closed.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro t ht
    let η := min (t/4) (((100/451:ℝ)-r)/2)
    have ηpos : 0<η := lt_min (by positivity)
      (by linarith [hu.trans_lt (by norm_num [Root.cap] : (Root.cap:ℝ)<100/451)])
    obtain ⟨ε,h₀,hε,hρ,e,C,root,ha,hF,_,hs,_,hQ⟩ := A.samples η ηpos
    have hεt : ε<t/4 := hε.trans_le (min_le_left _ _)
    have hεr : ε<((100/451:ℝ)-r)/2 := hε.trans_le (min_le_right _ _)
    have small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε) ≤ 1 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]; linarith
    have hpart : (interiorSites e).card+(positiveOwners d).card=n := by
      simpa [interiorSites,ha.boundary_labels] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unitBoundaryCells e))
    have blockCount : (originalBlock root).card = Q.card := congrArg Finset.card hQ
    have hd := all_deep_in_originalBlock ha.normalized ha.privatePoints root (by omega)
    have size_min : 10 ≤ (originalBlock root).card := by rw [blockCount]; exact A.ten
    obtain ⟨P⟩ := Geometry.CentralPatch.CentralPatchBoundary.exists_data ha.normalized root hs hd (by omega)
    have bind : S = originalBlock root ∩ shellSites e := by
      change ownerShell Q _ _ = _
      rw [←hQ]
      exact block_shell_labels ha C (by linarith) hF root
    have pSize : P.size=b := P.size_eq_shell_card.trans ((congrArg Finset.card bind.symm).trans hsize)

    have wind := Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one ha.normalized (by
      norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith) C (originalBlock_subset root) P
      (fun f hf i hi => DiskCovering.N29.Lower.Classification.ShellCone.exterior_far ha.normalized (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith) root hd hf hi)
    simp only [Geometry.Basic.SignedAngle.turn,← Finset.sum_div] at wind
    let a (i : Fin P.size) : Icc (-Real.pi) Real.pi := ⟨DiskCovering.N29.Lower.Classification.EightShellCone.delta P i,by
      have h : |DiskCovering.N29.Lower.Classification.EightShellCone.delta P i|≤Real.pi :=
        (Geometry.Basic.SignedAngle.abs_value _ _).le.trans (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2
      exact abs_le.mp h⟩
    have dataP : ∃ (v o : Fin P.size→Fin n) (α : Lifts P.size),
        (NineLabels S (positiveOwners d) K.1 v o ∧ Pred P.size o) ∧ NineGeometry e v α ∧ FaceArea e (r+2*ε) Q.card v ∧ Extra P.size e (r+2*ε) v o := by
      refine ⟨P.vertex,P.support,a,⟨⟨P.vertex.injective,P.vertex_image.trans bind.symm,
        fun i => ha.boundary_labels ▸ P.support_outer i,?_⟩,(sample C root P ha small hF hQ hd hs).1⟩,⟨?_,?_,?_⟩,?_,(sample C root P ha small hF hQ hd hs).2⟩
      · intro i; rw [← P.outside_vertices i,← hF]; exact (P.outsideFace i).property
      · simpa only [a,DiskCovering.N29.Lower.Classification.EightShellCone.delta,one_mul] using
          (div_eq_iff (show 2*Real.pi≠0 by positivity)).mp wind
      · intro i; exact Geometry.Basic.SignedAngle.cross_value _ _
      · intro i; exact Geometry.Basic.SignedAngle.gram_value _ _
      · simpa only [FaceArea,hQ] using sample_area ha.normalized root hs hd P (by omega)
    rw [pSize] at dataP
    obtain ⟨v,o,α,hL,ha'⟩ := dataP
    refine ⟨(e,r+2*ε),mem_iUnion.mpr ⟨(⟨(v,o),hL⟩ : L),((e,r+2*ε),α),ha',rfl⟩,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    constructor
    · exact (dist_pi_lt_iff ht).mpr (fun i =>
        (dist_le_length_sub _ _).trans_lt (by linarith [ha.moved i]))
    · change dist r (r+2*ε)<t
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  obtain ⟨p,⟨⟨e,ρ⟩,a⟩,hP,he⟩ := mem_iUnion.mp mem
  change (e,ρ)=(d,r) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨p.val.1,p.val.2,a,p.property.1,hP.1,hP.2.1,p.property.2,hP.2.2⟩


theorem original_cycle_with_pred {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n < (positiveOwners d).card+Q.card+4)
    (hsize : (shell Q (positiveOwners d) K.1).card=b)
    (Pred : (m : ℕ) → (Fin m→Fin n) → Prop)
    (sample : ∀ {ε : ℝ} {e : Fin n→Point} (_C : BoundaryCycle e) (root : InteriorVertex e)
      (P : Data e (originalBlock root)), Approximation d e mark r ε →
      (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε)≤1 → voronoiFaces e=K.1 →
      originalBlock root=Q → deepSites e⊆originalBlock root →
      root.val∉shellSites e → Pred P.size P.support) :
    ∃ (v o : Fin b→Fin n) (a : Lifts b),
      NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧ Pred b o := by
  obtain ⟨v,o,a,hP,hG,hA,hL,_⟩ := original_cycle_with_geometry A hu hattach hsize Pred
    (fun _ _ _ _ _ => True) (fun _ _ => isClosed_univ) (fun C root P ha small hF hQ hd hs =>
      ⟨sample C root P ha small hF hQ hd hs,trivial⟩)
  exact ⟨v,o,a,hP,hG,hA,hL⟩

theorem original_nine_with_pred {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n < (positiveOwners d).card+Q.card+4)
    (h9 : (shell Q (positiveOwners d) K.1).card=9)
    (Pred : (m : ℕ) → (Fin m→Fin n) → Prop)
    (sample : ∀ {ε : ℝ} {e : Fin n→Point} (_C : BoundaryCycle e) (root : InteriorVertex e)
      (P : Data e (originalBlock root)), Approximation d e mark r ε →
      (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε)≤1 → voronoiFaces e=K.1 →
      originalBlock root=Q → deepSites e⊆originalBlock root →
      root.val∉shellSites e → Pred P.size P.support) :
    ∃ (v o : Fin 9→Fin n) (a : Lifts 9),
      NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧ Pred 9 o :=
  original_cycle_with_pred A hu hattach h9 Pred sample


theorem original_nine_with_area {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n < (positiveOwners d).card+Q.card+4)
    (h9 : (shell Q (positiveOwners d) K.1).card=9) :
    ∃ (v o : Fin 9→Fin n) (a : Lifts 9),
      NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v := by
  obtain ⟨v,o,a,hL,hG,hA,_⟩ := original_nine_with_pred A hu hattach h9
    (fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial)
  exact ⟨v,o,a,hL,hG,hA⟩

theorem original_nine {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n < (positiveOwners d).card+Q.card+4)
    (h9 : (shell Q (positiveOwners d) K.1).card=9) :
    ∃ (v o : Fin 9→Fin n) (a : Lifts 9),
      NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧ NineGeometry d v a := by
  obtain ⟨v,o,a,hL,hG,_⟩ := original_nine_with_area A hu hattach h9
  exact ⟨v,o,a,hL,hG⟩

end
end DiskCovering.N29.Lower.B18.K9.Classification.Eighteen.Chord
