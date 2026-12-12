module

public import DiskCovering.N30.Lower.B18.K10.Core
public import DiskCovering.N30.Lower.B18.OriginalEarsTwo
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalNetwork

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps
open Classification.ShortSeparator Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs
open B15.PositiveCells.ShellFan DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def ownerAt (s : ℕ) := path D (Planar.B18Actual.RunGeometry.origin M P) s

theorem rim_face (span : MixedSpan M.diagram) (k : ℕ) :
    (P.outsideFace (shellAt M P k)).val =
      {P.vertex (shellAt M P k), P.vertex (shellAt M P (k+1)),
       O M.diagram (ownerAt M P (Planar.B18Actual.RunGeometry.walked M P whole (k+1)))} := by
  have first := Planar.B18Actual.RunGeometry.base_at_of_span M P whole span (k+1)
  have same : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P (shellAt M P (k+1)) = shellAt M P k := by
    rw [shell_step]; exact (finRotate P.size).symm_apply_apply _
  change B15.PositiveCells.ShellFan.index M P (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P (shellAt M P (k+1))) = ownerAt M P (Planar.B18Actual.RunGeometry.walked M P whole (k+1)) at first
  rw [same] at first
  rw [P.outside_vertices,← first]
  change {P.vertex (shellAt M P k),P.vertex ((finRotate P.size) (shellAt M P k)),P.support (shellAt M P k)}=
    {P.vertex (shellAt M P k),P.vertex (shellAt M P (k+1)),M.diagram.boundary.owner (index M P (shellAt M P k))}
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq,shell_step]

/-- Every ordinary SOO entry and each paired SOO/OOO entry starts at its
actual owner prefix and has the same two end owners as the original face. -/
theorem face_at (span : MixedSpan M.diagram) (k : ℕ) (j : Fin (width M P whole (shellAt M P k))) :
    let s := shellAt M P k
    let q := ownerAt M P (Planar.B18Actual.RunGeometry.walked M P whole k + Planar.B18Actual.RunGeometry.offset M P whole s j.val)
    let f := atom M P whole s j
    (jump M P whole s j = 1 ∧ Classification.BoundaryFacePrices.face D q = f ∧ f.val = {P.vertex s,O D q,O D (N D q)}) ∨
      (jump M P whole s j = 2 ∧ Ear D f q ∧
       (Classification.BoundaryFacePrices.face D q).val = {O D q,O D (N D q),O D (N D (N D q))} ∧
       f.val = {P.vertex s,O D q,O D (N D (N D q))}) := by
  dsimp only
  let s := shellAt M P k
  have start := Planar.B18Actual.RunGeometry.serial_at_of_span M P whole span s j.val j.isLt.le
  change left M P whole s j = _ at start
  rw [show Planar.B18Actual.RunGeometry.first M P s = _ from Planar.B18Actual.RunGeometry.base_at_of_span M P whole span k] at start
  unfold ownerAt
  rw [B15.PositiveCells.ShellFan.path_add] at start
  have incidence := (atom_incidence M P whole s j).1
  rcases jump_shape_of_span M P whole span s j with ⟨one,last,original⟩|⟨two,last,ear⟩
  · rw [last,start] at incidence
    exact Or.inl ⟨one,start ▸ original,incidence⟩
  · rw [last,start] at incidence
    exact Or.inr ⟨two,start ▸ ear,start ▸ triple M.diagram ear.same.symm,incidence⟩

/-- The two-step ports count the same ears as the original zero-interior layer,
and their actual boundary faces form a bijection even when several ears occur. -/
theorem marked_ear (span : MixedSpan D) (z : ↥(Planar.B18Actual.RunGeometry.marked M P whole)) :
    Ear D (atom M P whole z.val.1 z.val.2) (left M P whole z.val.1 z.val.2) := by
  have second := (Finset.mem_filter.mp z.property).2
  rcases jump_shape_of_span M P whole span z.val.1 z.val.2 with ⟨one,_,_⟩|⟨_,_,tag⟩
  · omega
  · exact tag

def earEntry (span : MixedSpan D) (z : ↥(Planar.B18Actual.RunGeometry.marked M P whole)) : ↑(layer D (Q D) 0) :=
  ⟨face D (left M P whole z.val.1 z.val.2), (Classification.B17Profile.Outer.SeventeenProfile.pure_iff D _).mp
    (marked_ear M P whole span z).pure⟩

theorem ear_injective (span : MixedSpan D) : Function.Injective (earEntry M P whole span) := by
  intro u v eq
  have same := congrArg Subtype.val eq
  have h := marked_ear M P whole span u
  have k := marked_ear M P whole span v
  apply Subtype.ext
  apply (entries M P whole).injective
  apply Subtype.ext
  have same' : face D (left M P whole v.val.1 v.val.2) = face D (left M P whole u.val.1 u.val.2) := same.symm
  exact owner_face_one_neighbor D span
    (mixed D _ (atom_incidence M P whole u.val.1 u.val.2).2.1)
    h.pure h.linked (same' ▸ k.linked)

def earEquiv (span : MixedSpan D) : ↥(Planar.B18Actual.RunGeometry.marked M P whole) ≃ ↑(layer D (Q D) 0) :=
  Equiv.ofBijective (earEntry M P whole span) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ear_injective M P whole span,by
      simp only [Fintype.card_coe]
      exact Planar.B18Actual.RunGeometry.ear_count_of_span M P whole span⟩)

def rimEntry (i : Fin P.size) : ↑(layer D (Q D) 2) :=
  ⟨P.outsideFace i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change ((P.outsideFace i).val∩interiorSites M.diagram.center).card=2
    rw [←whole]
    exact (two_iff_rim M P whole _).mpr ⟨i,rfl⟩⟩⟩

def rimEquiv : Fin P.size ≃ ↑(layer D (Q D) 2) :=
  Equiv.ofBijective (rimEntry M P whole) ⟨
    fun _ _ eq=>rim_faces_injective M P (congrArg Subtype.val eq),by
    rintro ⟨f,cf⟩
    have ct := (Finset.mem_filter.mp cf).2
    change (f.val∩interiorSites M.diagram.center).card=2 at ct
    rw [←whole] at ct
    obtain ⟨i,eq⟩ := (two_iff_rim M P whole f).mp ct
    exact ⟨i,Subtype.ext eq.symm⟩⟩

variable (two : (deepSites M.diagram.center).card=2) (order : Equiv.Perm (Fin 2))

def coreEntry (s : ↥(DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.originalTriples M P two order)) : ↑(layer D (Q D) 3) :=
  let t := s.val.image (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.named M P two order)
  let inside := (Finset.mem_filter.mp (Finset.mem_filter.mp s.property).2)
  ⟨⟨t,inside.1⟩,(core_iff D _).mpr (whole ▸ inside.2)⟩

def coreEquiv (ten : P.size=10) (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    Fin 12 ≃ ↑(layer D (Q D) 3) :=
  (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.numbering M P two order ten hm hb whole).trans <|
    Equiv.ofBijective (coreEntry M P whole two order) ⟨by
      intro s t eq
      apply Subtype.ext
      have sh := (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.physical_row M P two order s).2.1
      have th := (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.physical_row M P two order t).2.1
      exact (Finset.image_eq_image_iff_of_injOn (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.named_injective M P two order ten) sh th).mp
        (congrArg (fun u : ↑(layer D (Q D) 3) => u.val.val) eq),by
      rintro ⟨f,cf⟩
      have on : f.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) :=
        Finset.mem_filter.mpr ⟨f.property,whole.symm ▸ (core_iff D f).mp cf⟩
      rw [←DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.original_image M P two order ten hm hb whole] at on
      obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp on
      exact ⟨⟨s,hs⟩,Subtype.ext (Subtype.ext eq)⟩⟩

/-- The words and their cuts come from a single actual collar. There are 40 real
faces and 156 real rods, with 12 central rows, 10 rim rows and exactly 18 outer rows. -/
theorem physical_counts (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    (∑ s,Planar.B18Actual.RunGeometry.steps M P whole s)=18 ∧
    (∀ s,Planar.B18Actual.RunGeometry.steps M P whole s≤4) ∧
    Fintype.card (Port M P whole)+(Planar.B18Actual.RunGeometry.marked M P whole).card=18 ∧
    Fintype.card M.diagram.Face=40 ∧ Fintype.card (Classification.UnifiedKernels.OriginalNetwork.Rod D)=156 := by
  have span := (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
  have total := (runs_of_span M P whole span).total
  have jump_bill (p : Port M P whole) : jump M P whole p.1 p.2 =
      1+(if p∈Planar.B18Actual.RunGeometry.marked M P whole then 1 else 0) := by
    rcases jump_shape_of_span M P whole span p.1 p.2 with ⟨one,_,_⟩|⟨two,_,_⟩ <;>
      simp [Planar.B18Actual.RunGeometry.marked, *]
  have flat : Fintype.card (Port M P whole)+(Planar.B18Actual.RunGeometry.marked M P whole).card=M.diagram.B := by
    have h0 : (∑ p : Port M P whole,jump M P whole p.1 p.2)=M.diagram.B :=
      (Fintype.sum_sigma _).trans total
    simp_rw [jump_bill,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,mul_one,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Nat.cast_id] at h0
    exact h0
  have raw := Classification.UnifiedKernels.OriginalNetwork.face_count D
  have rods := Classification.UnifiedKernels.OriginalNetwork.rod_count D
  exact ⟨by simpa only [Planar.B18Actual.RunGeometry.sum_steps,hb] using total,
    fun s=>(Planar.B18Actual.RunGeometry.prefix_cap_of_span M P whole ⟨by omega,hb.le⟩ hm.le span s _ le_rfl).1,
    by omega,by omega,by omega⟩

/-- The four strata together recover each of the forty original faces exactly once. -/
abbrev FaceSlots := Fin 12 ⊕ (Fin P.size ⊕ (Port M P whole ⊕ ↥(Planar.B18Actual.RunGeometry.marked M P whole)))

def mounted (ten : P.size=10) (hm : M.diagram.m=30) (hb : M.diagram.B=18) : FaceSlots M P whole → M.diagram.Face
  | .inl j => (coreEquiv M P whole two order ten hm hb j).val
  | .inr (.inl j) => (rimEquiv M P whole j).val
  | .inr (.inr (.inl p)) => (entries M P whole p).val
  | .inr (.inr (.inr p)) =>
      (earEquiv M P whole (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1 p).val

def faceNumbering (ten : P.size=10) (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    FaceSlots M P whole ≃ M.diagram.Face := by
  let put := mounted M P whole two order ten hm hb
  apply Equiv.ofBijective put
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro f
    let k := (f.val∩Q D).card
    have bound : k≤3 := (Finset.card_le_card (Finset.inter_subset_left (s₂:=Q D) (s₁:=f.val))).trans f.card.le
    have inLayer {v : ℕ} (eq : k=v) : f∈layer D (Q D) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases cases with zero|one|two'|three
    · let E := earEquiv M P whole (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
      let y : ↑(layer D (Q D) 0) := ⟨f,inLayer zero⟩
      exact ⟨.inr (.inr (.inr (E.symm y))),congrArg Subtype.val (E.apply_symm_apply y)⟩
    · let E := entries M P whole
      let y : ↑(layer D (Q D) 1) := ⟨f,inLayer one⟩
      exact ⟨.inr (.inr (.inl (E.symm y))),congrArg Subtype.val (E.apply_symm_apply y)⟩
    · let E := rimEquiv M P whole
      let y : ↑(layer D (Q D) 2) := ⟨f,inLayer two'⟩
      exact ⟨.inr (.inl (E.symm y)),congrArg Subtype.val (E.apply_symm_apply y)⟩
    · let E := coreEquiv M P whole two order ten hm hb
      let y : ↑(layer D (Q D) 3) := ⟨f,inLayer three⟩
      exact ⟨.inl (E.symm y),congrArg Subtype.val (E.apply_symm_apply y)⟩
  · have h := physical_counts M P whole hm hb
    have n := h.2.2.1
    have tot := h.2.2.2.1
    simp only [FaceSlots,Fintype.card_sum,Fintype.card_fin]
    rw [Fintype.card_coe (Planar.B18Actual.RunGeometry.marked M P whole)]
    omega

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar
