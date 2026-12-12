module

public import DiskCovering.N30.Lower.Classification.TwoFanResidual

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttachments
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.PhysicalRim
open DiskCovering.N30.Lower.Classification.TwoFanJunctions DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanWords
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem root_closed (v : InteriorVertex D.center) (hdeep : deepSites D.center⊆originalBlock v) :
    DeepClosed D (originalBlock v) :=
  ⟨hdeep,fun _ hi _ hj => block_deep_neighbors v (deep_bypass D.normalizedCover)
    (hdeep hi) (Finset.mem_sdiff.mp hi).2 hj⟩

theorem internal_deep_count (v : InteriorVertex D.center)
    (hdeep : deepSites D.center⊆originalBlock v) (P : Data D.center (originalBlock v)) :
    P.size+(deepSites D.center).card=(originalBlock v).card := by
  have eq : originalBlock v \ shellSites D.center=deepSites D.center := by
    ext j
    constructor
    · intro hj
      obtain ⟨hm,hs⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨originalBlock_subset v hm,hs⟩
    · intro hj
      exact Finset.mem_sdiff.mpr ⟨hdeep hj,(Finset.mem_sdiff.mp hj).2⟩
  simpa only [←P.size_eq_shell_card,eq] using
    Finset.card_inter_add_card_sdiff (originalBlock v) (shellSites D.center)

theorem spine_of_edge {Q : Finset (Fin D.m)} (inside : Q⊆interiorSites D.center)
    (H : DeepClosed D Q) {x y : Fin D.m} (he : deepSites D.center={x,y})
    (hadj : VoronoiAdjacent D.center x y) : Nonempty (Spine D Q) := by
  classical
  have hx : x∈deepSites D.center:=by rw [he]; simp
  have hin := mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1
  obtain ⟨f,hxf,hyf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover hin
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)
  obtain ⟨g,hgf,hxg,hyg⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face
    D.normalizedCover hin f hxf hyf hadj.1
  obtain ⟨z,hz,hzx,hzy⟩ := face_exists_third_label f x y
  obtain ⟨w,hw',hwx,hwy⟩ := face_exists_third_label g x y
  have hf := face_vertices_of_three D.normalizedCover f hadj.1 hzx.symm hzy.symm hxf hyf hz
  have hg := face_vertices_of_three D.normalizedCover g hadj.1 hwx.symm hwy.symm hxg hyg hw'
  have hzw : z≠w := fun e => hgf (Subtype.ext (by rw [hf,hg,e]))
  have shell (t : Fin D.m) (tx : t≠x) (ty : t≠y) (ha : VoronoiAdjacent D.center x t) :
      t∈Q∩shellSites D.center := by
    have hm := H.neighbors x hx t ha
    refine Finset.mem_inter.mpr ⟨hm,?_⟩
    by_contra hs
    have ht : t∈deepSites D.center := Finset.mem_sdiff.mpr ⟨inside hm,hs⟩
    rw [he,Finset.mem_insert,Finset.mem_singleton] at ht
    exact ht.elim tx ty
  exact ⟨⟨x,y,z,w,hadj.1,he,hadj,hzw,
    shell z hzx hzy (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hzx.symm hxf hz),
    shell w hwx hwy (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D g hwx.symm hxg hw'),
    f,g,hgf.symm,hf,hg⟩⟩

theorem spine (hU : D.rho<upperRadius) (A : CutData D.center) (H : DeepClosed D A.block)
    (P : Data D.center A.block) (hk : P.size=9) (hd : (deepSites D.center).card=2)
    (hF : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center A.block).card=11)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1) :
    Nonempty (Spine D A.block) := by
  classical
  obtain ⟨x,hx,y,hy,hadj⟩ := DiskCovering.N30.Lower.Classification.TwoDeepEdge.exists_edge D hU A A.interior P hk hF hw
  have he : deepSites D.center={x,y} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    (by rw [hd,Finset.card_pair hadj.1])).symm
  exact spine_of_edge D A.interior H he hadj

/-- All requirements for both full tours inside a block with exterior
attachments. The census uses the block carrying the deep edge. -/
theorem nine {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (H : DeepClosed M.diagram (originalBlock M.root)) (hk : P.size=9)
    (hd : (deepSites M.diagram.center).card=2)
    (hF : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card=11)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1) :
    DiskCovering.N30.Lower.Classification.TwoFanResidual.LongFans M := by
  let D := M.diagram
  let A := cutData M.root M.at_origin (deep_bypass D.normalizedCover)
  have hU := D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨S⟩ := spine D hU A H P hk hd hF hw
  have C := DiskCovering.N30.Lower.Classification.TwoFanEars.classify D hU A S (originalBlock_subset M.root) P hk hw
  rcases DiskCovering.N30.Lower.Classification.TwoFanTours.install C hk with h | h
  · obtain ⟨T⟩ := h
    obtain ⟨W⟩ := DiskCovering.N30.Lower.Classification.TwoFanWords.install T (Or.inr rfl) H hF
    have hm := DiskCovering.N30.Lower.Classification.TwoFanMarking.zero T W
    have noShort (j : Fin 2) (h : W.length=TwoFan.Prices.shortFanLength j) : False := by
      have h' : DiskCovering.N30.Lower.Classification.TwoFanProjection.Marking P T.size_eq T.base
          (TwoFan.Prices.zeroFace W.start (TwoFan.Prices.shortFanLength j)) := h ▸ hm
      obtain ⟨z,φ,g,hu,hs,ha,hl⟩ := DiskCovering.N30.Lower.Classification.TwoFanProjection.installed P T.size_eq T.base hU hw h'
      exact TwoFan.Prices.short_zero_excluded W.start j z φ g hu hs ha hl
    have h2 : W.length≠2 := noShort 0
    have h7 : W.length≠7 := noShort 1
    have hmin := W.two_le
    have hmax := W.room
    exact ⟨S,P,T,W,hw,by omega,by omega,hm⟩
  · obtain ⟨T⟩ := h
    obtain ⟨W⟩ := DiskCovering.N30.Lower.Classification.TwoFanWords.install T (Or.inl rfl) H hF
    obtain ⟨j,_,hm⟩ := DiskCovering.N30.Lower.Classification.TwoFanMarking.one T W
    exact False.elim (DiskCovering.N30.Lower.Classification.TwoFanProjection.one_ear P T.size_eq T.base hU hw (a:=W.start) (p:=j) hm)

def TenShell {ρ : ℝ} (M : StrictModel ρ) : Prop :=
  ∃ z : Fin M.diagram.m, deepSites M.diagram.center={z} ∧ z∈originalBlock M.root ∧
    ∃ P : Data M.diagram.center (originalBlock M.root), P.size=10 ∧
      (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1

theorem eleven {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B≤19)
    (h11 : (originalBlock M.root).card=11)
    (hthin : M.diagram.m<M.diagram.B+(originalBlock M.root).card+4) :
    DiskCovering.N30.Lower.Classification.TwoFanResidual.LongFans M ∨ TenShell M := by
  let D := M.diagram
  let A := cutData M.root M.at_origin (deep_bypass D.normalizedCover)
  have hU := D.rho_lt.trans radius_lt_upperRadius
  have hdeep := deep_in_block D M.root hthin
  let P := boundary D M.root M.deep hthin (by omega)
  have hcount := internal_deep_count D M.root hdeep P
  change P.size + (deepSites M.diagram.center).card = (originalBlock M.root).card at hcount
  let : NeZero M.diagram.m := ⟨(Nat.zero_lt_of_lt M.root.val.isLt).ne'⟩
  have h8 : 8≤P.size := by rw [P.size_eq_shell_card]; exact DiskCovering.N30.Lower.Classification.ShellSamples.eight_le A D.covering hU
  have hroot : M.root.val∈deepSites D.center := Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩
  have hpos : 0 < (deepSites M.diagram.center).card := Finset.card_pos.mpr ⟨M.root.val,hroot⟩
  obtain ⟨hf,he⟩ := original_counts D M.root M.deep hdeep (by omega) P
  change (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card +
    P.size + 2 = 2 * (originalBlock M.root).card at hf
  have hw := signed_carrier_winding D M.root hU hdeep P
  have hn : P.size≠8 := fun hh => DiskCovering.N30.Lower.Classification.EightRim.impossible D hU hB P hh hw
  by_cases h9 : P.size=9
  · exact Or.inl (nine M P (root_closed D M.root hdeep) h9 (by omega) (by omega) hw)
  · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp
      (show (deepSites M.diagram.center).card = 1 by omega)
    have hzdeep : z ∈ deepSites M.diagram.center := by rw [hz]; simp
    exact Or.inr ⟨z, hz, hdeep hzdeep, P, by omega, hw⟩

/-- The count covers zero, one, two or three actual attachments. -/
theorem b18_one_attachment {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30)
    (hb : M.diagram.B=18) (h11 : (originalBlock M.root).card=11) :
    DiskCovering.N30.Lower.Classification.TwoFanResidual.LongFans M ∨ TenShell M :=
  eleven M (by omega) h11 (by omega)

end
end DiskCovering.N30.Lower.Classification.TwoFanAttachments
