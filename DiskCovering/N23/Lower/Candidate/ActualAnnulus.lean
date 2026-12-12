module

public import DiskCovering.N23.Lower.Candidate.CentralPairs
public import DiskCovering.N23.Lower.Candidate.ActualCentralDisk
public import DiskCovering.N23.Lower.Candidate.SourceRealization
public import DiskCovering.N23.Lower.Classification.B15Fans
public import DiskCovering.N23.Lower.Classification.FanZeros
meta import DiskCovering.N23.Lower.Candidate.CentralPairs
meta import DiskCovering.N23.Lower.Candidate.ActualCentralDisk
meta import DiskCovering.N23.Lower.Candidate.SourceRealization
meta import DiskCovering.N23.Lower.Classification.B15Fans
meta import DiskCovering.N23.Lower.Classification.FanZeros

@[expose] public section

/-! The complete B15 no-cap annulus and actual central disk on one common
physical frame. The central graph is extracted from the original faces,
not chosen from a certificate. Every accepted literal source face maps
to one of these original physical witnesses. -/
namespace DiskCovering.N23.Lower.Candidate.ActualAnnulus
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N23.Lower.Candidate.WheelCatalogue
open scoped BigOperators Classical
noncomputable section

structure Data (D : StrictVoronoiCover) : Prop where
  boundary : D.B = 15
  rim : D.centralBoundary.size = 7
  deep : D.centralDeep.card = 1
  outside : D.outsideCentral.card = 0
  caps : D.capCount = 0

namespace Data
variable {D : StrictVoronoiCover} (P : Data D)

def rimIndex (i : Fin 7) : Fin D.centralBoundary.size := Fin.cast P.rim.symm i
def fan : Fan := fun i => D.fanLength (P.rimIndex i)

theorem rimIndex_next (i : Fin 7) :
    finRotate D.centralBoundary.size (P.rimIndex i) = P.rimIndex (finRotate 7 i) := by
  apply Fin.ext
  simp only [rimIndex,Fin.val_cast,finRotate_val,P.rim]

theorem rimIndex_succ (i : Fin 6) :
    P.rimIndex i.succ = finRotate D.centralBoundary.size (P.rimIndex i.castSucc) := by
  rw [P.rimIndex_next]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_eq_of_lt (show i.val+1<7 by omega)).symm

theorem fan_sum : (∑ i,P.fan i)=15 := by
  have hs := D.fanLength_sum P.outside P.caps
  have he := Equiv.sum_comp (finCongr P.rim.symm) D.fanLength
  rw [P.boundary] at hs
  exact he.trans hs

private theorem card_filter_cast {a b : ℕ} (h : a=b) (f : Fin b → ℕ) (v : ℕ) :
    ((Finset.univ : Finset (Fin a)).filter (fun i => f (Fin.cast h i)=v)).card =
      ((Finset.univ : Finset (Fin b)).filter (fun i => f i=v)).card := by
  subst b
  rfl

theorem fan_admissible : DiskCovering.N23.Lower.Candidate.WheelCatalogue.Admissible P.fan := by
  refine ⟨P.fan_sum,?_,?_,?_,?_⟩
  · intro i
    have h := D.fanLength_bound P.outside (P.rimIndex i)
    simpa only [P.boundary,fan] using! h
  · have h := D.b15_at_most_one_four_fan P.boundary P.outside P.caps
    unfold fourCount fan rimIndex
    rw [card_filter_cast]
    exact h
  · have h := D.zero_fan_count_le_two P.outside
    unfold zeroCount fan rimIndex
    rw [card_filter_cast]
    exact h
  · intro i hi
    have h := D.no_adjacent_zero_fans P.outside (P.rimIndex i) hi
    rw [P.rimIndex_next] at h
    exact h

def firstOwner : Fin D.B := D.fanOwner P.outside (P.rimIndex 0) 0

def outer (j : ℕ) : Fin D.B :=
  ⟨(P.firstOwner.val+j)%D.B,Nat.mod_lt _ D.boundary.count_pos⟩

theorem outer_mod (j : ℕ) : P.outer (j%15) = P.outer j := by
  apply Fin.ext
  simp only [outer,P.boundary]
  exact Nat.add_mod_mod _ _ _

theorem fan_start_next (i : Fin 6) :
    D.fanOwner P.outside (P.rimIndex i.succ) 0 =
      (finRotate D.B)^[P.fan i.castSucc]
        (D.fanOwner P.outside (P.rimIndex i.castSucc) 0) := by
  rw [D.fanOwner_first,P.rimIndex_succ,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
    Equiv.symm_apply_apply,← D.fanOwner_last P.outside (P.rimIndex i.castSucc),
    D.fanOwner_iterate P.outside P.caps]
  simp only [Fin.val_last, fan]

theorem fan_start_prefix (i : Fin 7) :
    D.fanOwner P.outside (P.rimIndex i) 0 =
      (finRotate D.B)^[«prefix» P.fan i] P.firstOwner := by
  refine Fin.induction ?_ ?_ i
  · rw [prefix_zero]
    rfl
  · intro j ih
    rw [P.fan_start_next,ih,← Function.iterate_add_apply,prefix_step]
    rw [Nat.add_comm (P.fan j.castSucc) («prefix» P.fan j.castSucc)]

theorem fan_owner_prefix (i : Fin 7) (k : Fin (D.fanLength (P.rimIndex i)+1)) :
    D.fanOwner P.outside (P.rimIndex i) k = P.outer («prefix» P.fan i+k.val) := by
  rw [D.fanOwner_iterate P.outside P.caps,P.fan_start_prefix,← Function.iterate_add_apply]
  apply Fin.ext
  rw [finRotate_iterate_val]
  simp only [outer]
  congr 1
  omega

theorem support_prefix (i : Fin 7) :
    D.supportOwner (P.rimIndex i) = P.outer («prefix» P.fan i+P.fan i) := by
  rw [← D.fanOwner_last P.outside (P.rimIndex i),P.fan_owner_prefix]
  rfl

def label (v : ℕ) : Fin D.m :=
  if h : v<15 then D.boundary.owner (P.outer v)
  else if h : v<22 then D.centralBoundary.vertex (P.rimIndex ⟨v-15,by omega⟩)
  else D.centralRoot.val

theorem label_outer {v : ℕ} (h : v<15) :
    P.label v = D.boundary.owner (P.outer v) := by simp only [label,dite_eq_left h]

theorem label_outer_mod (v : ℕ) :
    P.label (v%15) = D.boundary.owner (P.outer v) := by
  rw [P.label_outer (Nat.mod_lt _ (by decide)),P.outer_mod]

theorem label_shallow (i : Fin 7) :
    P.label (15+i.val) = D.centralBoundary.vertex (P.rimIndex i) := by
  have h0 : ¬15+i.val<15 := by omega
  have h1 : 15+i.val<22 := by omega
  simp only [label,dite_eq_right h0,dite_eq_left h1,Nat.add_sub_cancel_left]

theorem label_deep : P.label 22 = D.centralRoot.val := by norm_num [label]

def frame (a : Symmetry) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B :=
  let b := a.boundaryShift P.fan
  ⟨P.outer (if a.reversed then (b.val+14)%15 else b.val),a.reversed⟩

private theorem frame_owner_index (first b j : Fin 15) (rev : Bool) :
    Classification.PhysicalFrame.owner
        (⟨Classification.B15Fans.advance first (if rev then (b.val+14)%15 else b.val),rev⟩ :
          DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) j =
      Classification.B15Fans.advance first (outerMap b rev j.val) := by
  have h : ∀ first b j : Fin 15, ∀ rev : Bool,
      Classification.PhysicalFrame.owner
          (⟨Classification.B15Fans.advance first (if rev then (b.val+14)%15 else b.val),rev⟩ :
            DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) j =
        Classification.B15Fans.advance first (outerMap b rev j.val) := by native_decide
  exact h first b j rev

theorem frame_owner (a : Symmetry) (j : Fin 15) :
    D.framedOwner (P.frame a) (Fin.cast P.boundary.symm j) =
      D.boundary.owner (P.outer (outerMap (a.boundaryShift P.fan) a.reversed j.val)) := by
  apply congrArg D.boundary.owner
  apply Fin.ext
  let first : Fin 15 := Fin.cast P.boundary P.firstOwner
  have h := congrArg Fin.val (frame_owner_index first (a.boundaryShift P.fan) j a.reversed)
  have hcount : D.boundary.count = 15 := P.boundary
  cases hrev : a.reversed <;>
    simpa only [Classification.StrictVoronoiCover.framedOwner,frame,outer,Classification.B15Fans.advance,
      Classification.PhysicalFrame.owner,Classification.PhysicalFrame.anchor,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,
      Fin.val_cast,Fin.val_mk,finRotate_val,first,P.boundary,hcount,
      hrev,Bool.false_eq_true,ite_false,ite_true] using h

theorem label_source_owner (a : Symmetry) (j : Fin 15) :
    P.label (a.label P.fan j.val) =
      D.framedOwner (P.frame a) (Fin.cast P.boundary.symm j) := by
  have hsmall : outerMap (a.boundaryShift P.fan) a.reversed j.val < 15 := by
    unfold outerMap
    split_ifs <;> exact Nat.mod_lt _ (by decide)
  rw [WheelCatalogue.Symmetry.label,dite_eq_left j.isLt,P.label_outer hsmall,P.frame_owner]

include P in
theorem central : DiskCovering.N23.Lower.Candidate.ActualCentralDisk.Data D := ⟨P.rim,P.deep⟩
def disk : DiskCovering.N23.Lower.Candidate.CentralCatalogue.Disk := P.central.disk

theorem disk_mem_catalogue : P.disk∈DiskCovering.N23.Lower.Candidate.CentralCatalogue.catalogue := P.central.disk_mem_catalogue

theorem label_central (i : Fin 8) : P.label (15+i.val)=P.central.vertex i := by
  by_cases hi : i.val<7
  · have h0 : ¬15+i.val<15 := by omega
    have h1 : 15+i.val<22 := by omega
    simp only [label,dite_eq_right h0,dite_eq_left h1,Nat.add_sub_cancel_left,
      ActualCentralDisk.Data.vertex,dite_eq_left hi]
    rfl
  · have h0 : ¬15+i.val<15 := by omega
    have h1 : ¬15+i.val<22 := by omega
    simp only [label,dite_eq_right h0,dite_eq_right h1,ActualCentralDisk.Data.vertex,dite_eq_right hi]

theorem fan_face_vertices (i : Fin 7) (k : ℕ) (hk : k<P.fan i) :
    (D.fanFace (P.rimIndex i) ⟨k,hk⟩).val=
      (vertices ((Role.fan i k).face P.fan)).image P.label := by
  rw [D.fanFace_vertices P.outside,P.fan_owner_prefix,P.fan_owner_prefix]
  simp only [WheelCatalogue.Role.face,vertices,Finset.image_insert,Finset.image_singleton,
    P.label_shallow,P.label_outer_mod,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc]

theorem rim_face_vertices (i : Fin 7) :
    (D.centralBoundary.outsideFace (P.rimIndex i)).val=
      (vertices ((Role.rim i).face P.fan)).image P.label := by
  rw [D.support_face_vertices,P.rimIndex_next,P.support_prefix]
  have hn : (finRotate 7 i).val=(i.val+1)%7 := finRotate_val i
  simp only [WheelCatalogue.Role.face,vertices,Finset.image_insert,Finset.image_singleton,
    P.label_shallow,P.label_outer_mod,← hn]

theorem annulus_face (t : Finset ℕ) (ht : t∈DiskCovering.N23.Lower.Candidate.CentralPairs.annulusFaces P.fan) :
    ∃ f : D.Face, f.val=t.image P.label := by
  have ht' := List.mem_toFinset.mp ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht'
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    have hk' := List.mem_range.mp hk
    exact ⟨D.fanFace (P.rimIndex i) ⟨k,hk'⟩,P.fan_face_vertices i k hk'⟩
  · rw [List.mem_singleton.mp hi]
    exact ⟨D.centralBoundary.outsideFace (P.rimIndex i),P.rim_face_vertices i⟩

theorem central_face (t : Finset ℕ) (ht : t∈DiskCovering.N23.Lower.Candidate.CentralPairs.centralFaces P.disk) :
    ∃ f : D.Face, f.val=t.image P.label := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨f,hf⟩ := P.central.disk_face u hu
  refine ⟨f.val,?_
    ⟩
  rw [hf,Finset.image_image]
  apply Finset.image_congr
  intro v _
  exact (P.label_central v).symm

theorem network_face (t : Finset ℕ) (ht : t∈DiskCovering.N23.Lower.Candidate.CentralPairs.networkFaces P.fan P.disk) :
    ∃ f : D.Face, f.val=t.image P.label := by
  rcases Finset.mem_union.mp ht with ht | ht
  · exact P.annulus_face t ht
  · exact P.central_face t ht

variable {s : DiskCovering.N23.Lower.Residual.Source} (M : DiskCovering.N23.Lower.Candidate.CentralPairs.PhysicalMatching P.fan P.disk s)

def sourceCenter (i : Fin s.centers) : Fin D.m :=
  P.label ((selectSymmetry P.fan).label P.fan i.val)

theorem source_owner_label (i : Fin s.boundary) :
    P.sourceCenter (s := s) ⟨i.val,by
      have hi := i.isLt
      have hb := M.boundary
      rcases M.centers with hc | hc <;> omega⟩ =
      D.framedOwner (P.frame (selectSymmetry P.fan))
        (Fin.cast (M.boundary.trans P.boundary.symm) i) := by
  let j : Fin 15 := Fin.cast M.boundary i
  have h := P.label_source_owner (selectSymmetry P.fan) j
  simpa only [sourceCenter,j,Fin.val_cast,Fin.cast_cast] using h

def sourceFace (k : Fin s.faces.length) : D.Face :=
  Classical.choose (P.network_face _ (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2)

theorem sourceFace_spec (k : Fin s.faces.length) :
    (P.sourceFace M k).val=
      (vertices ((selectSymmetry P.fan).face P.fan s.faces[k])).image P.label :=
  Classical.choose_spec (P.network_face _ (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2)

theorem source_face_vertices (k : Fin s.faces.length) (v : ℕ)
    (hv : v∈[s.faces[k].1,s.faces[k].2.1,s.faces[k].2.2]) :
    ∃ hvlt : v<s.centers, P.sourceCenter ⟨v,hvlt⟩∈(P.sourceFace M k).val := by
  have hs := M.face s.faces[k] (List.getElem_mem k.isLt)
  have hvertex : v = s.faces[k].1 ∨ v = s.faces[k].2.1 ∨ v = s.faces[k].2.2 := by
    rcases List.mem_cons.mp hv with he | hrest
    · exact Or.inl he
    · rcases List.mem_cons.mp hrest with he | hlast
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (List.mem_singleton.mp hlast))
  have hvlt : v<s.centers := by
    rcases hvertex with he | he | he
    · rw [he]
      exact hs.1
    · rw [he]
      exact hs.2.1
    · rw [he]
      exact hs.2.2.1
  refine ⟨hvlt,?_⟩
  rw [P.sourceFace_spec]
  apply Finset.mem_image.mpr
  refine ⟨(selectSymmetry P.fan).label P.fan v,?_,rfl⟩
  rcases hvertex with he | he | he <;> rw [he] <;> simp [vertices,WheelCatalogue.Symmetry.face]

def sourceBinding : PhysicalSourceBinding D s where
  boundary_eq := M.boundary.trans P.boundary.symm
  boundary_le_centers := by
    have hb := M.boundary
    rcases M.centers with hc | hc <;> omega
  frame := P.frame (selectSymmetry P.fan)
  centerLabel := P.sourceCenter
  owner_label := P.source_owner_label M
  faceLabel := P.sourceFace M
  face_vertices := P.source_face_vertices M

def sourceGeometry : Residual.DBM.Geometry s D.rho := (P.sourceBinding M).geometry

end Data
end
end DiskCovering.N23.Lower.Candidate.ActualAnnulus

