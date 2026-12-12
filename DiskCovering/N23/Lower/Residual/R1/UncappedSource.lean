module

public import DiskCovering.N23.Lower.Residual.R1.UncappedModel
public import DiskCovering.N23.Lower.Certificates.PhysicalSource
public import DiskCovering.N23.Lower.Classification.IsolatedNonneighborPatch
public import DiskCovering.N23.Lower.Classification.R1EarEnergy
public import DiskCovering.N23.Lower.Classification.B15Fans

@[expose] public section

/-! Every annulus and central source face is mapped to a face of the same
original strict cover. A source may retain only a subset of these faces.
The map keeps all original centers and all original face witnesses in one
boundary rotation/reflection. No area or exclusion premise occurs here. -/
namespace DiskCovering.N23.Lower.Residual.R1.UncappedSource
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N23.Lower.Residual.R1.UncappedModel Classification.StrictVoronoiCover.OriginEarStar
open scoped BigOperators Classical
noncomputable section

structure Data (D : StrictVoronoiCover) : Prop where
  boundary : D.B = 14
  rim : D.centralBoundary.size = 8
  deep : D.centralDeep.card = 1
  outside : D.outsideCentral.card = 0
  caps : D.capCount = 0

namespace Data
variable {D : StrictVoronoiCover} (P : Data D)

def rimIndex (i : Fin 8) : Fin D.centralBoundary.size := Fin.cast P.rim.symm i

def fan : Fan := fun i => D.fanLength (P.rimIndex i)

def rootMask : RootMask := fun i =>
  decide (VoronoiAdjacent D.center D.centralRoot.val (D.centralBoundary.vertex (P.rimIndex i)))

theorem rootMask_true (i : Fin 8) : P.rootMask i = true ↔
    VoronoiAdjacent D.center D.centralRoot.val (D.centralBoundary.vertex (P.rimIndex i)) := by
  simp only [rootMask, decide_eq_true_eq]

theorem rootMask_false (i : Fin 8) : P.rootMask i = false ↔
    ¬ VoronoiAdjacent D.center D.centralRoot.val (D.centralBoundary.vertex (P.rimIndex i)) := by
  simp only [rootMask, decide_eq_false_iff_not]

theorem rootMask_eq_true (hm : D.rootDegree = 8) : P.rootMask = fun _ => true := by
  funext i
  apply (P.rootMask_true i).mpr
  apply D.wheel_root_adjacent P.deep
  have hs : D.centralShell.card = 8 := D.centralBoundary_size.symm.trans P.rim
  exact hm.trans hs.symm

theorem rimIndex_next (i : Fin 8) :
    finRotate D.centralBoundary.size (P.rimIndex i) = P.rimIndex (finRotate 8 i) := by
  apply Fin.ext
  simp only [rimIndex, Fin.val_cast, finRotate_val, P.rim]

theorem rimIndex_previous (i : Fin 8) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary (P.rimIndex i) =
      P.rimIndex ((finRotate 8).symm i) := by
  apply (finRotate D.centralBoundary.size).injective
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous, P.rimIndex_next, Equiv.apply_symm_apply]

theorem rimIndex_symm (i : Fin 8) :
    (finRotate D.centralBoundary.size).symm (P.rimIndex i) =
      P.rimIndex ((finRotate 8).symm i) := P.rimIndex_previous i

theorem rimIndex_succ (i : Fin 7) :
    P.rimIndex i.succ = finRotate D.centralBoundary.size (P.rimIndex i.castSucc) := by
  rw [P.rimIndex_next]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_eq_of_lt (show i.val + 1 < 8 by omega)).symm

theorem fan_sum : (∑ i, P.fan i) = 14 := by
  have hs := D.fanLength_sum P.outside P.caps
  have he := Equiv.sum_comp (finCongr P.rim.symm) D.fanLength
  rw [P.boundary] at hs
  exact he.trans hs

def firstOwner : Fin D.B := D.fanOwner P.outside (P.rimIndex 0) 0

def outer (j : ℕ) : Fin D.B :=
  ⟨(P.firstOwner.val + j) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩

theorem outer_mod (j : ℕ) : P.outer (j % 14) = P.outer j := by
  apply Fin.ext
  simp only [outer, P.boundary]
  exact Nat.add_mod_mod _ _ _

theorem fan_start_next (i : Fin 7) :
    D.fanOwner P.outside (P.rimIndex i.succ) 0 =
      (finRotate D.B)^[P.fan i.castSucc]
        (D.fanOwner P.outside (P.rimIndex i.castSucc) 0) := by
  rw [D.fanOwner_first, P.rimIndex_succ, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
    Equiv.symm_apply_apply, ← D.fanOwner_last P.outside (P.rimIndex i.castSucc),
    D.fanOwner_iterate P.outside P.caps]
  simp only [Fin.val_last, fan]

theorem fan_start_prefix (i : Fin 8) :
    D.fanOwner P.outside (P.rimIndex i) 0 =
      (finRotate D.B)^[«prefix» P.fan i] P.firstOwner := by
  refine Fin.induction ?_ ?_ i
  · rw [prefix_zero]
    rfl
  · intro j ih
    rw [P.fan_start_next, ih, ← Function.iterate_add_apply, prefix_step]
    rw [Nat.add_comm (P.fan j.castSucc) («prefix» P.fan j.castSucc)]

theorem fan_owner_prefix (i : Fin 8) (k : Fin (D.fanLength (P.rimIndex i) + 1)) :
    D.fanOwner P.outside (P.rimIndex i) k = P.outer («prefix» P.fan i + k.val) := by
  rw [D.fanOwner_iterate P.outside P.caps, P.fan_start_prefix, ← Function.iterate_add_apply]
  apply Fin.ext
  rw [finRotate_iterate_val]
  simp only [outer]
  congr 1
  omega

theorem support_prefix (i : Fin 8) :
    D.supportOwner (P.rimIndex i) = P.outer («prefix» P.fan i + P.fan i) := by
  rw [← D.fanOwner_last P.outside (P.rimIndex i), P.fan_owner_prefix]
  rfl

def label (v : ℕ) : Fin D.m :=
  if h : v < 14 then D.boundary.owner (P.outer v)
  else if h : v < 22 then D.centralBoundary.vertex (P.rimIndex ⟨v - 14, by omega⟩)
  else D.centralRoot.val

theorem label_outer {v : ℕ} (h : v < 14) :
    P.label v = D.boundary.owner (P.outer v) := by simp only [label, dite_eq_left h]

theorem label_outer_mod (v : ℕ) :
    P.label (v % 14) = D.boundary.owner (P.outer v) := by
  rw [P.label_outer (Nat.mod_lt _ (by decide)), P.outer_mod]

theorem label_shallow (i : Fin 8) :
    P.label (14 + i.val) = D.centralBoundary.vertex (P.rimIndex i) := by
  have h0 : ¬14 + i.val < 14 := by omega
  have h1 : 14 + i.val < 22 := by omega
  simp only [label, dite_eq_right h0, dite_eq_left h1, Nat.add_sub_cancel_left]

theorem label_root : P.label 22 = D.centralRoot.val := by norm_num [label]

private theorem isolated_ear (i : Fin 8)
    (hi : P.rootMask i = false)
    (hp : P.rootMask ((finRotate 8).symm i) = true)
    (hn : P.rootMask (finRotate 8 i) = true) :
    ∃ g : D.Face,
      g.val = {D.centralBoundary.vertex (P.rimIndex ((finRotate 8).symm i)),
        D.centralBoundary.vertex (P.rimIndex i),
        D.centralBoundary.vertex (P.rimIndex (finRotate 8 i))} := by
  let S := D.chosenOriginStar
  have hS := r1_origin_eq_centralRoot D S P.deep
  obtain ⟨g, hg, _, _⟩ := isolated_nonneighbor_inside_faces D S P.deep (P.rimIndex i)
    (by rw [hS]; exact (P.rootMask_false i).mp hi)
    (by rw [hS, P.rimIndex_previous]; exact (P.rootMask_true _).mp hp)
    (by rw [hS, P.rimIndex_next]; exact (P.rootMask_true _).mp hn)
  refine ⟨g, ?_⟩
  simpa only [P.rimIndex_previous, P.rimIndex_next] using hg

/-- The three central roles name actual root faces, actual shallow-ear
faces, and the actual root face on the other side of an ear chord. -/
theorem roleFace_exists (r : Role) (hr : r.Valid P.fan P.rootMask) :
    ∃ g : D.Face, g.val = (vertices (r.face P.fan)).image P.label := by
  cases r with
  | fan i k =>
    refine ⟨D.fanFace (P.rimIndex i) ⟨k, hr⟩, ?_⟩
    rw [D.fanFace_vertices P.outside, P.fan_owner_prefix, P.fan_owner_prefix]
    simp only [UncappedModel.Role.face, vertices, Finset.image_insert, Finset.image_singleton,
      P.label_shallow, P.label_outer_mod, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc]
  | rim i =>
    refine ⟨D.centralBoundary.outsideFace (P.rimIndex i), ?_⟩
    rw [D.support_face_vertices, P.rimIndex_next, P.support_prefix]
    simp only [UncappedModel.Role.face, vertices, Finset.image_insert, Finset.image_singleton,
      P.label_shallow, P.label_outer_mod]
  | root i =>
    have hp := (P.rootMask_true i).mp hr.1
    have hn := (P.rootMask_true (finRotate 8 i)).mp hr.2
    have he := D.centralRim_adjacent (P.rimIndex i)
    rw [P.rimIndex_next] at he
    obtain ⟨g, hg⟩ := D.three_cycle_is_face hp he (voronoiDualGraph_symmetric D.center hn)
    refine ⟨g, ?_⟩
    rw [hg]
    simp only [UncappedModel.Role.face, vertices, Finset.image_insert, Finset.image_singleton,
      P.label_root, P.label_shallow]
  | ear i =>
    obtain ⟨g, hg⟩ := P.isolated_ear i hr.1 hr.2.1 hr.2.2
    refine ⟨g, ?_⟩
    rw [hg]
    simp only [UncappedModel.Role.face, vertices, Finset.image_insert, Finset.image_singleton,
      P.label_shallow]
  | bridge i =>
    obtain ⟨e, he⟩ := P.isolated_ear i hr.1 hr.2.1 hr.2.2
    have hp := (P.rootMask_true ((finRotate 8).symm i)).mp hr.2.1
    have hn := (P.rootMask_true (finRotate 8 i)).mp hr.2.2
    have hindices : ((finRotate 8).symm i) ≠ finRotate 8 i := by
      have ht : ∀ j : Fin 8, ((finRotate 8).symm j) ≠ finRotate 8 j := by decide +kernel
      exact ht i
    have hpn : D.centralBoundary.vertex (P.rimIndex ((finRotate 8).symm i)) ≠
        D.centralBoundary.vertex (P.rimIndex (finRotate 8 i)) := by
      intro h
      apply hindices
      apply Fin.ext
      have hrim := D.centralBoundary.vertex.injective h
      simpa only [rimIndex, Fin.val_cast] using
        congrArg (fun k : Fin D.centralBoundary.size => k.val) hrim
    have hadj : VoronoiAdjacent D.center
        (D.centralBoundary.vertex (P.rimIndex ((finRotate 8).symm i)))
        (D.centralBoundary.vertex (P.rimIndex (finRotate 8 i))) :=
      ⟨hpn, D.witness e, D.witness_nearest e (by rw [he]; simp),
        D.witness_nearest e (by rw [he]; simp)⟩
    obtain ⟨g, hg⟩ := D.three_cycle_is_face hp hadj (voronoiDualGraph_symmetric D.center hn)
    refine ⟨g, ?_⟩
    rw [hg]
    simp only [UncappedModel.Role.face, vertices, Finset.image_insert, Finset.image_singleton,
      P.label_root, P.label_shallow]

def roleFace (r : Role) (hr : r.Valid P.fan P.rootMask) : D.Face :=
  Classical.choose (P.roleFace_exists r hr)

theorem roleFace_vertices (r : Role) (hr : r.Valid P.fan P.rootMask) :
    (P.roleFace r hr).val = (vertices (r.face P.fan)).image P.label :=
  Classical.choose_spec (P.roleFace_exists r hr)

def frame (a : Symmetry) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B :=
  let b := a.boundaryShift P.fan
  ⟨P.outer (if a.reversed then (b.val + 13) % 14 else b.val), a.reversed⟩

private theorem frame_owner_index (first b j : Fin 14) (rev : Bool) :
    Classification.PhysicalFrame.owner
        (⟨DiskCovering.N23.Lower.Residual.R1.UncappedModel.advance first (if rev then (b.val + 13) % 14 else b.val), rev⟩ :
          DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 14) j =
      DiskCovering.N23.Lower.Residual.R1.UncappedModel.advance first (outerMap b rev j.val) := by
  have h : ∀ first b j : Fin 14, ∀ rev : Bool,
      Classification.PhysicalFrame.owner
          (⟨DiskCovering.N23.Lower.Residual.R1.UncappedModel.advance first (if rev then (b.val + 13) % 14 else b.val), rev⟩ :
            DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 14) j =
        DiskCovering.N23.Lower.Residual.R1.UncappedModel.advance first (outerMap b rev j.val) := by decide +kernel
  exact h first b j rev

theorem frame_owner (a : Symmetry) (j : Fin 14) :
    D.framedOwner (P.frame a) (Fin.cast P.boundary.symm j) =
      D.boundary.owner (P.outer (outerMap (a.boundaryShift P.fan) a.reversed j.val)) := by
  apply congrArg D.boundary.owner
  apply Fin.ext
  let first : Fin 14 := Fin.cast P.boundary P.firstOwner
  have h := congrArg Fin.val (frame_owner_index first (a.boundaryShift P.fan) j a.reversed)
  have hcount : D.boundary.count = 14 := P.boundary
  cases hrev : a.reversed <;>
    simpa only [Classification.StrictVoronoiCover.framedOwner, frame, outer, DiskCovering.N23.Lower.Residual.R1.UncappedModel.advance,
      Classification.PhysicalFrame.owner, Classification.PhysicalFrame.anchor, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,
      Fin.val_cast, Fin.val_mk, finRotate_val, first, P.boundary, hcount,
      hrev, Bool.false_eq_true, ite_false, ite_true] using h

theorem label_source_owner (a : Symmetry) (j : Fin 14) :
    P.label (a.label P.fan j.val) =
      D.framedOwner (P.frame a) (Fin.cast P.boundary.symm j) := by
  have hsmall : outerMap (a.boundaryShift P.fan) a.reversed j.val < 14 := by
    unfold outerMap
    split_ifs <;> exact Nat.mod_lt _ (by decide)
  rw [UncappedModel.Symmetry.label, dite_eq_left j.isLt, P.label_outer hsmall, P.frame_owner]

variable {s : Certificates.AreaCertificate.Source} {a : Symmetry}
  (M : Matching P.fan P.rootMask a s)

def sourceCenter (i : Fin s.centers) : Fin D.m := P.label (a.label P.fan i.val)

theorem source_owner_label (i : Fin s.boundary) :
    P.sourceCenter (s := s) (a := a)
      ⟨i.val, by have h := i.isLt; have hb := M.boundary; have hc := M.centers; omega⟩ =
      D.framedOwner (P.frame a) (Fin.cast (M.boundary.trans P.boundary.symm) i) := by
  let j : Fin 14 := Fin.cast M.boundary i
  have h := P.label_source_owner a j
  simpa only [sourceCenter, j, Fin.val_cast, Fin.cast_cast] using h

def sourceRole (k : Fin s.faces.length) : Role :=
  Classical.choose (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

theorem sourceRole_spec (k : Fin s.faces.length) :
    (P.sourceRole M k).Valid P.fan P.rootMask ∧
      vertices (a.face P.fan s.faces[k]) = vertices ((P.sourceRole M k).face P.fan) :=
  Classical.choose_spec (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

def sourceFace (k : Fin s.faces.length) : D.Face :=
  P.roleFace (P.sourceRole M k) (P.sourceRole_spec M k).1

theorem source_face_vertices (k : Fin s.faces.length) (v : ℕ)
    (hv : v ∈ [s.faces[k].1, s.faces[k].2.1, s.faces[k].2.2]) :
    ∃ hvlt : v < s.centers,
      P.sourceCenter (a := a) ⟨v, hvlt⟩ ∈ (P.sourceFace M k).val := by
  have hspec := M.face s.faces[k] (List.getElem_mem k.isLt)
  have hvertex : v = s.faces[k].1 ∨ v = s.faces[k].2.1 ∨ v = s.faces[k].2.2 := by
    rcases List.mem_cons.mp hv with he | hrest
    · exact Or.inl he
    · rcases List.mem_cons.mp hrest with he | hlast
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (List.mem_singleton.mp hlast))
  have hvlt : v < s.centers := by
    rcases hvertex with he | he | he
    · rw [he]
      exact hspec.1
    · rw [he]
      exact hspec.2.1
    · rw [he]
      exact hspec.2.2.1
  refine ⟨hvlt, ?_⟩
  rw [sourceFace, P.roleFace_vertices, ← (P.sourceRole_spec M k).2]
  apply Finset.mem_image.mpr
  refine ⟨a.label P.fan v, ?_, rfl⟩
  rcases hvertex with he | he | he <;> rw [he] <;> simp [vertices, UncappedModel.Symmetry.face]

def sourceBinding : Certificates.AreaCertificate.PhysicalSourceBinding D s where
  boundary_eq := M.boundary.trans P.boundary.symm
  boundary_le_centers := by have hb := M.boundary; have hc := M.centers; omega
  frame := P.frame a
  centerLabel := P.sourceCenter (a := a)
  owner_label := P.source_owner_label M
  faceLabel := P.sourceFace M
  face_vertices := P.source_face_vertices M

def sourceGeometry : Certificates.AreaCertificate.Geometry s D.rho := (P.sourceBinding M).geometry

end Data
end
end DiskCovering.N23.Lower.Residual.R1.UncappedSource
