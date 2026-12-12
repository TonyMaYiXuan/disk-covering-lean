module

public import DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
public import DiskCovering.N23.Lower.Candidate.SourceRealization
public import DiskCovering.N23.Lower.Classification.BoundaryWindows
public import DiskCovering.N23.Lower.Classification.EarSevenBudget
public import DiskCovering.N23.Lower.Residual.Directory.Checked
public import DiskCovering.N23.Lower.Classification.FanZeros
public import DiskCovering.N23.Lower.Classification.B15Fans
public import DiskCovering.N23.Lower.Classification.CentralWheel
meta import DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
meta import DiskCovering.N23.Lower.Candidate.SourceRealization
meta import DiskCovering.N23.Lower.Classification.BoundaryWindows
meta import DiskCovering.N23.Lower.Classification.EarSevenBudget
meta import DiskCovering.N23.Lower.Residual.Directory.Checked
meta import DiskCovering.N23.Lower.Classification.FanZeros
meta import DiskCovering.N23.Lower.Classification.B15Fans

@[expose] public section

/-! The cap-free fourteen-owner, seven-rim annulus on actual original Voronoi labels.
No fan-word embedding or source-incidence premise occurs in `Data`.
The finite checked source match is transported face by face through this
diagram and one common physical boundary rotation or reflection. -/
namespace DiskCovering.N23.Lower.Residual.B14ActualAnnulus
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
open scoped BigOperators Classical
noncomputable section

structure Data (D : StrictVoronoiCover) : Prop where
  boundary : D.B = 14
  rim : D.centralBoundary.size = 7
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

theorem fan_sum : (∑ i,P.fan i)=14 := by
  have hs := D.fanLength_sum P.outside P.caps
  have he := Equiv.sum_comp (finCongr P.rim.symm) D.fanLength
  rw [P.boundary] at hs
  exact he.trans hs

private theorem card_filter_cast {a b : ℕ} (h : a=b) (f : Fin b → ℕ) (v : ℕ) :
    ((Finset.univ : Finset (Fin a)).filter (fun i => f (Fin.cast h i)=v)).card =
      ((Finset.univ : Finset (Fin b)).filter (fun i => f i=v)).card := by
  subst b
  rfl

theorem fan_admissible : DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue.Admissible P.fan := by
  refine ⟨P.fan_sum,?_⟩
  intro i
  have hs : D.centralShell.card=7 := D.centralBoundary_size.symm.trans P.rim
  have hinj := Classification.StrictVoronoiCover.OriginEarStar.b14_support_injective D P.boundary hs
  have hpos : D.fanLength (P.rimIndex i)≠0 := by
    intro hzero
    have he := (D.fan_zero_iff_support_repeat P.outside (P.rimIndex i)).mp hzero
    exact D.previous_ne_self (P.rimIndex i) (hinj he)
  have hbound := D.fanLength_bound P.outside (P.rimIndex i)
  rw [P.boundary] at hbound
  exact ⟨Nat.one_le_iff_ne_zero.mpr hpos,hbound⟩

def firstOwner : Fin D.B := D.fanOwner P.outside (P.rimIndex 0) 0

def outer (j : ℕ) : Fin D.B :=
  ⟨(P.firstOwner.val+j)%D.B,Nat.mod_lt _ D.boundary.count_pos⟩

theorem outer_mod (j : ℕ) : P.outer (j%14) = P.outer j := by
  apply Fin.ext
  simp only [outer,P.boundary]
  exact Nat.add_mod_mod _ _ _

theorem fan_start_next (i : Fin 6) :
    D.fanOwner P.outside (P.rimIndex i.succ) 0 =
      (finRotate D.B)^[P.fan i.castSucc]
        (D.fanOwner P.outside (P.rimIndex i.castSucc) 0) := by
  rw [D.fanOwner_first,P.rimIndex_succ,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
    Equiv.symm_apply_apply,← D.fanOwner_last P.outside (P.rimIndex i.castSucc),
    Classification.StrictVoronoiCover.fanOwner_iterate D P.outside P.caps]
  rfl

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
  rw [Classification.StrictVoronoiCover.fanOwner_iterate D P.outside P.caps,P.fan_start_prefix,← Function.iterate_add_apply]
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
  if h : v<14 then D.boundary.owner (P.outer v)
  else if h : v<21 then D.centralBoundary.vertex (P.rimIndex ⟨v-14,by omega⟩)
  else D.centralRoot.val

theorem label_outer {v : ℕ} (h : v<14) :
    P.label v = D.boundary.owner (P.outer v) := by simp only [label,dite_eq_left h]

theorem label_outer_mod (v : ℕ) :
    P.label (v%14) = D.boundary.owner (P.outer v) := by
  rw [P.label_outer (Nat.mod_lt _ (by decide)),P.outer_mod]

theorem label_shallow (i : Fin 7) :
    P.label (14+i.val) = D.centralBoundary.vertex (P.rimIndex i) := by
  have h0 : ¬14+i.val<14 := by omega
  have h1 : 14+i.val<21 := by omega
  simp only [label,dite_eq_right h0,dite_eq_left h1,Nat.add_sub_cancel_left]

def roleFace (r : Role) (hr : r.Valid P.fan) : D.Face :=
  match r with
  | .fan i k => D.fanFace (P.rimIndex i) ⟨k,hr⟩
  | .rim i => D.centralBoundary.outsideFace (P.rimIndex i)

theorem role_vertices (r : Role) (hr : r.Valid P.fan) :
    (P.roleFace r hr).val = (vertices (r.face P.fan)).image P.label := by
  cases r with
  | fan i k =>
    rw [roleFace,D.fanFace_vertices P.outside,P.fan_owner_prefix,P.fan_owner_prefix]
    simp only [B14AnnulusCatalogue.Role.face,vertices,Finset.image_insert,Finset.image_singleton,
      P.label_shallow,P.label_outer_mod,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc]
  | rim i =>
    rw [roleFace,D.support_face_vertices,P.rimIndex_next,P.support_prefix]
    have hn : (finRotate 7 i).val = (i.val+1)%7 := finRotate_val i
    simp only [B14AnnulusCatalogue.Role.face,vertices,Finset.image_insert,Finset.image_singleton,
      P.label_shallow,P.label_outer_mod,← hn]

def frame (a : Symmetry) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B :=
  let b := a.boundaryShift P.fan
  ⟨P.outer (if a.reversed then (b.val+13)%14 else b.val),a.reversed⟩

private theorem frame_owner_index (first b j : Fin 14) (rev : Bool) :
    Classification.PhysicalFrame.owner
        (⟨DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue.advance first (if rev then (b.val+13)%14 else b.val),rev⟩ :
          DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 14) j =
      DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue.advance first (outerMap b rev j.val) := by
  have h : ∀ first b j : Fin 14, ∀ rev : Bool,
      Classification.PhysicalFrame.owner
          (⟨DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue.advance first (if rev then (b.val+13)%14 else b.val),rev⟩ :
            DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 14) j =
        DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue.advance first (outerMap b rev j.val) := by native_decide
  exact h first b j rev

theorem frame_owner (a : Symmetry) (j : Fin 14) :
    D.framedOwner (P.frame a) (Fin.cast P.boundary.symm j) =
      D.boundary.owner (P.outer (outerMap (a.boundaryShift P.fan) a.reversed j.val)) := by
  apply congrArg D.boundary.owner
  apply Fin.ext
  let first : Fin 14 := Fin.cast P.boundary P.firstOwner
  have h := congrArg Fin.val (frame_owner_index first (a.boundaryShift P.fan) j a.reversed)
  have hb : D.boundary.count = 14 := P.boundary
  cases hr : a.reversed <;>
    norm_num [Classification.StrictVoronoiCover.framedOwner,frame,outer,DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue.advance,
      Classification.PhysicalFrame.owner,Classification.PhysicalFrame.anchor,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,
      finRotate_val,Fin.val_add,first,P.boundary,hb,hr] at h ⊢ <;> exact h

theorem label_source_owner (a : Symmetry) (j : Fin 14) :
    P.label (a.label P.fan j.val) =
      D.framedOwner (P.frame a) (Fin.cast P.boundary.symm j) := by
  have hsmall : outerMap (a.boundaryShift P.fan) a.reversed j.val < 14 := by
    unfold outerMap
    split_ifs <;> exact Nat.mod_lt _ (by decide)
  rw [B14AnnulusCatalogue.Symmetry.label,dite_eq_left j.isLt,P.label_outer hsmall,P.frame_owner]

variable {s : DiskCovering.N23.Lower.Residual.Source} {a : Symmetry} (M : Matching P.fan a s)

def sourceCenter (i : Fin s.centers) : Fin D.m := P.label (a.label P.fan i.val)

theorem source_owner_label (i : Fin s.boundary) :
    P.sourceCenter (s := s) (a := a)
      ⟨i.val, by
        have hi := i.isLt
        have hb := M.boundary
        have hc := M.centers
        omega⟩ =
      D.framedOwner (P.frame a) (Fin.cast (M.boundary.trans P.boundary.symm) i) := by
  let j : Fin 14 := Fin.cast M.boundary i
  have h := P.label_source_owner a j
  simpa only [sourceCenter,j,Fin.val_cast,Fin.cast_cast] using h

def sourceRole (k : Fin s.faces.length) : Role :=
  Classical.choose (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

theorem sourceRole_spec (k : Fin s.faces.length) :
    (P.sourceRole M k).Valid P.fan ∧
      vertices (a.face P.fan s.faces[k]) = vertices ((P.sourceRole M k).face P.fan) :=
  Classical.choose_spec (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

def sourceFace (k : Fin s.faces.length) : D.Face :=
  P.roleFace (P.sourceRole M k) (P.sourceRole_spec M k).1

theorem source_face_vertices (k : Fin s.faces.length) (v : ℕ)
    (hv : v ∈ [s.faces[k].1,s.faces[k].2.1,s.faces[k].2.2]) :
    ∃ hvlt : v<s.centers,
      P.sourceCenter (a := a) ⟨v,hvlt⟩ ∈ (P.sourceFace M k).val := by
  have hspec := M.face s.faces[k] (List.getElem_mem k.isLt)
  have hvlt : v<s.centers := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hspec.1
    · exact hspec.2.1
    · exact hspec.2.2.1
  refine ⟨hvlt,?_⟩
  rw [sourceFace,P.role_vertices,← (P.sourceRole_spec M k).2]
  apply Finset.mem_image.mpr
  refine ⟨a.label P.fan v,?_,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;> simp [vertices,B14AnnulusCatalogue.Symmetry.face]

/-- Every field is derived from the actual cover, the raw annulus formula,
and the finite checked source match. No physical binding is a premise. -/
def sourceBinding : DiskCovering.N23.Lower.Candidate.PhysicalSourceBinding D s where
  boundary_eq := M.boundary.trans P.boundary.symm
  boundary_le_centers := by rw [M.boundary,M.centers]; omega
  frame := P.frame a
  centerLabel := P.sourceCenter (a := a)
  owner_label := P.source_owner_label M
  faceLabel := P.sourceFace M
  face_vertices := P.source_face_vertices M

def sourceGeometry : DiskCovering.N23.Lower.Residual.DBM.Geometry s D.rho := (P.sourceBinding M).geometry

/-- The literal certified rows are now consumed on the same original
centers, face witnesses and shifted responsibility gaps. Only the uniform
word and the fourteen audited unsafe DBM words remain. -/
theorem remaining_word : (∀ i,P.fan i=2) ∨
    (selectSymmetry P.fan).word P.fan∈unclosedWords := by
  rcases DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue.classification P.fan P.fan_admissible with h | h | ⟨s,hs,M⟩
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨record,hcheck,hsource⟩ := DiskCovering.N23.Lower.Residual.Directory.all_sources_certified s hs
    have hfalse : False := by
      apply DiskCovering.N23.Lower.Residual.excludes record hcheck D.radius_nonneg D.rho_lt.le
      rw [hsource]
      exact P.sourceGeometry M
    exact hfalse.elim

end Data
end
end DiskCovering.N23.Lower.Residual.B14ActualAnnulus
