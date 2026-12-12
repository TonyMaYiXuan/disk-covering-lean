module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ring
public import DiskCovering.N30.Lower.B16.StarFaceGeometry
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ring

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners

open DiskCovering.N30.Lower.Classification Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Classification.EighteenFan.Dominant
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {hk : P.size=9} {a b : ℕ} (T : Marking M P hk a b)
variable (whole : originalBlock M.root=interiorSites M.diagram.center)

/-- Inner triangles, outside faces on shell edges, one SOO per receival,
and one extra OOO at each cut. -/
abbrev FaceSlot := Fin 13 ⊕ (Fin 9 ⊕
  (Port M P whole ⊕ ↥(Planar.B18Actual.RunGeometry.marked M P whole)))

theorem face_slots (hb : M.diagram.B=18) (few : ears M.diagram≤1) :
    Fintype.card (FaceSlot (P:=P) whole) = 40 := by
  let A := Port M P whole
  let Z := Planar.B18Actual.RunGeometry.marked M P whole
  have jump_bill (p : A) : jump M P whole p.1 p.2 = 1 + (if p ∈ Z then 1 else 0) := by
    rcases jump_shape M P whole few p.1 p.2 with ⟨one,_,_⟩|⟨two,_,_⟩ <;>
      simp [Z,Planar.B18Actual.RunGeometry.marked, *]
  have n : (∑ p : A, jump M P whole p.1 p.2) = M.diagram.B :=
    (Fintype.sum_sigma _).trans (runs M P whole few).total
  simp_rw [jump_bill] at n
  simp [Finset.sum_add_distrib,Finset.sum_ite_mem] at n
  change Fintype.card (Fin 13 ⊕ (Fin 9 ⊕ (A ⊕ ↥Z))) = 40
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  omega

def originalFace : FaceSlot (P:=P) whole → M.diagram.Face
  | .inl i => (contains T i).choose
  | .inr (.inl i) => P.outsideFace (Classification.TwoFanTours.index hk T.base i)
  | .inr (.inr (.inl p)) => atom M P whole p.1 p.2
  | .inr (.inr (.inr q)) => Classification.BoundaryFacePrices.face M.diagram (left M P whole q.val.1 q.val.2)

theorem central_incident (i : Fin 13) (j : Fin 3) :
    siteAt T (Classification.EighteenFan.Dominant.Triangle.face a b i j) ∈ (originalFace T whole (.inl i)).val :=
  (contains T i).choose_spec j

theorem siteAt_injective : Function.Injective (siteAt T) := by
  have ss : Function.Injective (Classification.TwoFanTours.vertex P hk T.base) :=
    P.vertex.injective.comp (Classification.TwoFanTours.index_injective hk T.base)
  have dis (i : Fin 9) (j : Fin 3) : Classification.TwoFanTours.vertex P hk T.base i ≠ T.site j :=
    fun e => (Finset.mem_sdiff.mp (T.site_deep j)).2 (e ▸ (Finset.mem_inter.mp (P.vertex_mem _)).2)
  intro u v h
  unfold siteAt at h
  split_ifs at h with hu hv hv
  · exact Fin.ext (Fin.mk.inj (ss h))
  · exact (dis _ _ h).elim
  · exact (dis _ _ h.symm).elim
  · apply Fin.ext
    have subtract := congrArg Fin.val (T.site_injective h)
    change u.val - 9 = v.val - 9 at subtract
    omega

theorem siteAt_interior (v : Fin 12) : siteAt T v ∈ interiorSites M.diagram.center := by
  unfold siteAt
  split
  · exact originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem _)).1
  · exact (Finset.mem_sdiff.mp (T.site_deep _)).1

def tripleSet (a b : ℕ) (i : Fin 13) := Finset.univ.image (Classification.EighteenFan.Dominant.Triangle.face a b i)

private theorem shape_data : ∀ p ∈ ([(2,3),(2,4),(3,3)] : List (ℕ × ℕ)),
    (∀ i, (tripleSet p.1 p.2 i).card=3) ∧ Function.Injective (tripleSet p.1 p.2) := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem central_set (shapes : (a,b) ∈ ([(2,3),(2,4),(3,3)] : List (ℕ × ℕ))) (i : Fin 13) :
    (originalFace T whole (.inl i)).val = (tripleSet a b i).image (siteAt T) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
    exact central_incident T whole i k
  · rw [Finset.card_image_of_injective _ (siteAt_injective T),(shape_data _ shapes).1 i]
    exact (originalFace T whole (.inl i)).card.le

def rank : FaceSlot (P:=P) whole → ℕ
  | .inl _ => 3
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 0

theorem rank_eq (shapes : (a,b) ∈ ([(2,3),(2,4),(3,3)] : List (ℕ × ℕ)))
    (few : ears M.diagram≤1) (u : FaceSlot (P:=P) whole) :
    ((originalFace T whole u).val ∩ interiorSites M.diagram.center).card = rank (P:=P) whole u := by
  rcases u with i | (i | (p | q))
  · have inside : (originalFace T whole (.inl i)).val ⊆ interiorSites M.diagram.center := by
      rw [central_set T whole shapes]
      intro v h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact siteAt_interior T j
    rw [Finset.inter_eq_left.mpr inside]
    exact (originalFace T whole (.inl i)).card
  · have h := (two_iff_rim M P whole (P.outsideFace (Classification.TwoFanTours.index hk T.base i))).mpr ⟨_,rfl⟩
    have hcard : ((P.outsideFace (Classification.TwoFanTours.index hk T.base i)).val ∩ originalBlock M.root).card =
        ((P.outsideFace (Classification.TwoFanTours.index hk T.base i)).val ∩ interiorSites M.diagram.center).card :=
      congrArg (fun S => ((P.outsideFace (Classification.TwoFanTours.index hk T.base i)).val ∩ S).card) whole
    exact hcard.symm.trans h
  · exact (Finset.mem_filter.mp (atom_incidence M P whole p.1 p.2).2.1).2
  · have marked : jump M P whole q.val.1 q.val.2=2 := (Finset.mem_filter.mp q.property).2
    obtain ⟨_,_,ear⟩ := (jump_shape M P whole few q.val.1 q.val.2).resolve_left
      (fun one => (by omega : ¬ jump M P whole q.val.1 q.val.2=1) one.1)
    exact (Finset.mem_filter.mp ((pure_iff _ _).mp ear.pure)).2

/-- The forty joint slots in the original numbered wire system exhaust the
physical diagram. The size calculation is used only after face injectivity. -/
theorem face_bijective (hn : M.diagram.m=30) (hb : M.diagram.B=18)
    (shapes : (a,b) ∈ ([(2,3),(2,4),(3,3)] : List (ℕ × ℕ))) (few : ears M.diagram≤1) :
    Function.Bijective (originalFace T whole) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v same
    have r := congrArg (fun f : M.diagram.Face => (f.val ∩ interiorSites M.diagram.center).card) same
    simp only [rank_eq T whole shapes few] at r
    rcases u with i | (i | (p | q)) <;> rcases v with j | (j | (p' | q')) <;>
      simp [rank] at r
    · have e := congrArg (fun f : M.diagram.Face => f.val) same
      simp only [central_set T whole shapes] at e
      exact congrArg Sum.inl ((shape_data _ shapes).2 ((Finset.image_injective (siteAt_injective T)) e))
    · have e := (Classification.TwoFanTours.index_injective hk T.base) ((rim_faces_injective M P) same)
      exact congrArg (fun k => Sum.inr (Sum.inl k)) e
    · have e := (entries M P whole).injective (Subtype.ext same)
      exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inl k))) e
    · have lim := (Planar.B18Actual.RunGeometry.ear_count M P whole few).trans_le few
      have e : q = q' := Subtype.ext (Finset.card_le_one.mp lim q.val q.property q'.val q'.property)
      exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) e
  · have e := (diagram_faces M.diagram).2
    have eq : Fintype.card M.diagram.Face = M.diagram.faces.card := Fintype.card_coe _
    rw [face_slots whole hb few,eq]
    omega

def numbering (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (few : ears M.diagram≤1) :
    FaceSlot (P:=P) whole ≃ M.diagram.Face :=
  Equiv.ofBijective (originalFace T whole) (face_bijective T whole hm hb shape few)

theorem sum_original (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (few : ears M.diagram≤1)
    (f : M.diagram.Face→ℝ) : (∑s : FaceSlot (P:=P) whole,f (originalFace T whole s))=∑t,f t :=
  (numbering T whole hm hb shape few).sum_comp f

/-- All forty original face slots pay every interior angle once. The ordinary
and skipped owner atoms retain separate slots in the one-ear case. -/
theorem complete_angle (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (few : ears M.diagram≤1)
    (i : Fin 12) : (∑s : FaceSlot (P:=P) whole,angleAt (siteAt T i) (originalFace T whole s))=2*Real.pi := by
  rw [sum_original T whole hm hb shape few]
  exact all_angles M.diagram.normalizedCover (mem_interiorSites.mp (siteAt_interior T i)) (Finset.subset_univ _)

theorem price_balance (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (few : ears M.diagram≤1)
    (f : M.diagram.Face→ℝ) (p : Fin 12→ℝ) :
    (∑s : FaceSlot (P:=P) whole,(f (originalFace T whole s)+
      ∑i,p i*angleAt (siteAt T i) (originalFace T whole s)))=(∑t,f t)+(∑i,p i)*(2*Real.pi) := by
  rw [Finset.sum_add_distrib,sum_original T whole hm hb shape few,Finset.sum_comm]
  simp_rw [←Finset.mul_sum,complete_angle T whole hm hb shape few]
  rw [Finset.sum_mul]

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners
