module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.Classification.B14Satellite
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.B14FaceBudget
open Root (radius_lt_quarter)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N25.Lower.Classification.B14Satellite DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

def faceArea {ρ : ℝ} (C : Prepared25 ρ) (f : VoronoiFace C.center) : ℝ :=
  (∑ e∈directedEdges (positiveTriangle f),cross (C.center e.1) (C.center e.2))/2

def triple (a b c : Point) : ℝ := (cross a b+cross b c+cross c a)/2

theorem named {ρ : ℝ} (C : Prepared25 ρ) (f : VoronoiFace C.center)
    {a b c : Fin C.m} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : a∈f.val) (hb : b∈f.val) (hc : c∈f.val)
    (hp : 0<orient (C.center a) (C.center b) (C.center c)) :
    faceArea C f=triple (C.center a) (C.center b) (C.center c) := by
  classical
  let t := positiveTriangle f
  have ht := positiveTriangle_valid C.normalizedCover f
  have h₁ : (t.a,t.b)≠(t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have h₂ : (t.a,t.b)≠(t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have h₃ : (t.b,t.c)≠(t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hformula : faceArea C f=triple (C.center t.a) (C.center t.b) (C.center t.c) := by
    change (∑ e∈directedEdges t,cross (C.center e.1) (C.center e.2))/2=_
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      h₁,h₂,h₃,or_self,not_false_eq_true,Finset.sum_singleton,triple,add_assoc]
  rw [hformula]
  have hs := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.directed_edge_of_third_left C.normalizedCover f hab hac hbc ha hb hc hp
  change (a,b)∈directedEdges t at hs
  have hcv : c∈t.vertices := by simpa only [t,positiveTriangle_vertices] using hc
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hcv
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hcv with rfl | rfl | rfl <;> first | contradiction | rfl | (unfold triple; ring)

theorem sum_all {ρ : ℝ} (C : Prepared25 ρ) :
    (∑ f:VoronoiFace C.center,faceArea C f)=DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next
      (fun i => C.center (C.boundary.owner i)) := by
  classical
  have hr : ρ<1/2 := C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))
  let val := fun e : Fin C.m×Fin C.m => cross (C.center e.1) (C.center e.2)
  have hs := sum_faces_eq_boundary (Finset.univ : Finset (VoronoiFace C.center))
    (fun f => directedEdges (positiveTriangle f)) val
    (fun f _ g _ e h₁ h₂ => directed_edge_unique C.normalizedCover f g e h₁ h₂)
    (by intro e _; dsimp [val,cross]; ring)
  rw [DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer C.boundary C.normalizedCover hr,
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image] at hs
  · simp only [faceArea,←Finset.sum_div,DiskCovering.Energy.Analytic.CircleAnchorArea.area]
    dsimp only [val] at hs
    linarith only [hs]
  · intro i _ j _ h
    exact C.boundary.owner_injective (congrArg Prod.fst h)

def edgeFace {ρ : ℝ} (C : Prepared25 ρ) (i : Fin C.boundary.count) : VoronoiFace C.center :=
  Classical.choose (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_edge_face C.boundary C.normalizedCover
    (C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))) i)

theorem edge_directed {ρ : ℝ} (C : Prepared25 ρ) (i : Fin C.boundary.count) :
    (C.boundary.owner i,C.boundary.owner (C.boundary.next i))∈directedEdges (positiveTriangle (edgeFace C i)) :=
  Classical.choose_spec (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_edge_face C.boundary C.normalizedCover
    (C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))) i)

theorem side_price {ρ : ℝ} (C : Prepared25 ρ) (i : Fin C.boundary.count) :
    faceArea C (edgeFace C i) ≤ (5731/5000)*ρ^2 +
      (533/10000)*sqDist (C.center (C.boundary.owner i)) (C.center (C.boundary.owner (C.boundary.next i))) := by
  let f := edgeFace C i
  obtain ⟨z,hz,ha,hb,hab,hbz,haz,hp⟩ := directed_edge_owners C.normalizedCover f (edge_directed C i)
  rw [named C f hab haz hbz ha hb hz hp]
  exact edge_area_price f.witness _ _ _ ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) C.cover C.general_position.no_three ha)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) C.cover C.general_position.no_three hb) ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) C.cover C.general_position.no_three hz)

abbrev NoChord {ρ : ℝ} (C : Prepared25 ρ) : Prop :=
  ∀ i j,VoronoiAdjacent C.center (C.boundary.owner i) (C.boundary.owner j) →
    j=C.boundary.next i ∨ i=C.boundary.next j

private theorem three_positions {ρ : ℝ} (C : Prepared25 ρ) (hb : C.boundary.count=14)
    (i j : Fin C.boundary.count) (hi : j=C.boundary.next i ∨ i=C.boundary.next j)
    (hj : j=C.boundary.next (C.boundary.next i) ∨ C.boundary.next i=C.boundary.next j) : False := by
  have hi' := hi.elim (fun h=>Or.inl (congrArg Fin.val h)) (fun h=>Or.inr (congrArg Fin.val h))
  have hj' := hj.elim (fun h=>Or.inl (congrArg Fin.val h)) (fun h=>Or.inr (congrArg Fin.val h))
  have h₀ := i.isLt
  have h₁ := j.isLt
  simp only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Fin.val_mk,hb] at hi' hj'
  omega

theorem edge_outer_only {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14) (hc : NoChord C)
    (i j : Fin C.boundary.count) (hj : C.boundary.owner j∈(edgeFace C i).val) :
    j=i ∨ j=C.boundary.next i := by
  by_contra! h
  let f := edgeFace C i
  obtain ⟨_,_,ha,hb,_⟩ := directed_edge_owners C.normalizedCover f (edge_directed C i)
  have ea := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.normalizedCover f (fun eq => h.1 (C.boundary.owner_injective eq).symm) ha hj
  have eb := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.normalizedCover f (fun eq => h.2 (C.boundary.owner_injective eq).symm) hb hj
  exact three_positions C hB i j (hc i j ea) (hc (C.boundary.next i) j eb)

theorem edge_injective {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14) (hc : NoChord C) :
    Function.Injective (edgeFace C) := by
  intro i j he
  obtain ⟨_,_,h₀,h₁,_⟩ := directed_edge_owners C.normalizedCover (edgeFace C j) (edge_directed C j)
  rw [←he] at h₀ h₁
  rcases edge_outer_only C hB hc i j h₀ with rfl | h
  · rfl
  · have ht := edge_outer_only C hB hc i (C.boundary.next j) h₁
    have a := congrArg Fin.val h
    have b := ht.elim (fun eq=>Or.inl (congrArg Fin.val eq)) (fun eq=>Or.inr (congrArg Fin.val eq))
    have hi := i.isLt
    have hj := j.isLt
    simp only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Fin.val_mk,hB] at a b
    omega

namespace Actual
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift

variable {ρ : ℝ} {C : Prepared25 ρ} {y : Fin C.m}

def idx (S : Run C y) (j : Nat) := owner S.start (S.first+j)
def leftFace (S : Run C y) : VoronoiFace C.center := ⟨_,S.first_face⟩
def rightFace (S : Run C y) : VoronoiFace C.center := ⟨_,S.last_face⟩

theorem next_idx (S : Run C y) (j : Nat) : C.boundary.next (idx S j)=idx S (j+1) := by
  rw [C.boundary_next_eq_rotate,idx,←owner_next]
  simp only [idx,Nat.add_assoc]

theorem outer_mem (S : Run C y) (j : Nat) : S.outer j∈unitBoundaryCells C.center :=
  (C.boundary.owner_range _).mpr ⟨idx S j,rfl⟩

theorem bridge_ne_outer (S : Run C y) (j : Nat) : S.bridge≠S.outer j := by
  intro h
  exact (Finset.mem_sdiff.mp S.bridge_mem).2 (by rw [h]; exact outer_mem S j)

theorem y_ne_outer (S : Run C y) (hy : y∈interiorSites C.center) (j : Nat) : y≠S.outer j := by
  intro h
  exact (mem_interiorSites.mp hy) (by rw [h]; exact outer_mem S j)

theorem distinct_outer (S : Run C y) (hb : C.boundary.count=14) {j k : Nat}
    (hj : j<14) (hk : k<14) (hjk : j≠k) : S.outer j≠S.outer k := by
  intro h
  change C.boundary.owner (idx S j)=C.boundary.owner (idx S k) at h
  have he := congrArg Fin.val (C.boundary.owner_injective h)
  change (S.start.val+(S.first+j))%C.boundary.count=(S.start.val+(S.first+k))%C.boundary.count at he
  have hst := S.start.isLt
  have hlim := S.window_bound
  have hf : S.first≤3 := by omega
  simp only [hb] at he
  omega

theorem short_edge_face (S : Run C y) (j : Nat) (hj : j<S.size) :
    (edgeFace C (idx S j)).val={S.outer j,S.outer (j+1),y} := by
  let f : VoronoiFace C.center := ⟨_,S.outer_face j hj⟩
  have hA : C.boundary.owner (idx S j) ∈ f.val := by change S.outer j∈_; simp [f]
  have hB : C.boundary.owner (C.boundary.next (idx S j))∈f.val := by rw [next_idx]; simp [f,idx,B14Satellite.Run.outer]
  have hr : ρ<1/2 := C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))
  have hE := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed C.boundary C.normalizedCover hr
    (idx S j) f hA hB
  have heq := directed_edge_unique C.normalizedCover (edgeFace C (idx S j)) f _
    (edge_directed C _) hE
  exact congrArg Subtype.val heq

theorem short_orientation (S : Run C y) (hy : y∈interiorSites C.center) (j : Nat) (hj : j<S.size) :
    0<orient (C.center (S.outer j)) (C.center (S.outer (j+1))) (C.center y) := by
  let f : VoronoiFace C.center := ⟨_,S.outer_face j hj⟩
  have h₀ : C.boundary.owner (idx S j)∈f.val := by change S.outer j ∈ _; simp [f]
  have h₁ : C.boundary.owner (C.boundary.next (idx S j))∈f.val := by rw [next_idx]; simp [f,idx,B14Satellite.Run.outer]
  have hr : ρ<1/2 := C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))
  have hp := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_third_left C.boundary C.normalizedCover hr
    (idx S j) f h₀ h₁ (show y∈f.val by simp [f]) (y_ne_outer S hy j)
    (by rw [next_idx]; exact y_ne_outer S hy _)
  rw [next_idx] at hp
  exact hp

theorem short_area (S : Run C y) (hy : y∈interiorSites C.center) (j : Nat) (hj : j<S.size) :
    faceArea C (edgeFace C (idx S j))=triple (C.center (S.outer j)) (C.center (S.outer (j+1))) (C.center y) := by
  have h := short_edge_face S j hj
  apply named C _ (S.outer_step j).1 (y_ne_outer S hy j).symm (y_ne_outer S hy (j+1)).symm
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · exact short_orientation S hy j hj

theorem left_orientation (S : Run C y) (hy : y∈interiorSites C.center) :
    0<orient (C.center S.bridge) (C.center (S.outer 0)) (C.center y) := by
  have hsize := S.size_cases
  have h0 := S.outer_step 0
  have h : 0<orient (C.center y) (C.center (S.outer 0)) (C.center (S.outer 1)) := by
    rw [orient_cyclic]; exact short_orientation S hy 0 (by omega)
  have b := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.orient_other_face C.normalizedCover
    (y_ne_outer S hy 0) (y_ne_outer S hy 1) h0.1
    (mem_neighbors.mp (Finset.mem_sdiff.mp S.bridge_mem).1).1 (bridge_ne_outer S 0).symm
    (bridge_ne_outer S 1).symm
    (by
      convert S.outer_face 0 (by omega) using 1
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto)
    (by
      convert S.first_face using 1
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto) h
  rw [orient_cyclic]; exact b

theorem right_orientation (S : Run C y) (hy : y∈interiorSites C.center) :
    0<orient (C.center (S.outer S.size)) (C.center S.bridge) (C.center y) := by
  let j := S.size-1
  have hsize := S.size_cases
  have hj : j+1=S.size := by dsimp [j]; omega
  have hj' : j<S.size := by omega
  have hstep : S.outer j ≠ S.outer S.size := by rw [←hj]; exact (S.outer_step j).1
  have h : 0<orient (C.center (S.outer S.size)) (C.center y) (C.center (S.outer j)) := by
    rw [←orient_cyclic,←hj]; exact short_orientation S hy j hj'
  have b := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.orient_other_face C.normalizedCover
    (y_ne_outer S hy S.size).symm hstep.symm (y_ne_outer S hy j)
    (bridge_ne_outer S S.size).symm (mem_neighbors.mp (Finset.mem_sdiff.mp S.bridge_mem).1).1
    (bridge_ne_outer S j).symm
    (by
      have hf : ({S.outer j,S.outer S.size,y} : Finset (Fin C.m)) ∈ voronoiFaces C.center := by
        simpa only [hj] using S.outer_face j hj'
      convert hf using 1
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto)
    (by
      convert S.last_face using 1
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto) h
  rw [←orient_cyclic]; exact b

theorem left_area (S : Run C y) (hy : y∈interiorSites C.center) :
    faceArea C (leftFace S)=triple (C.center S.bridge) (C.center (S.outer 0)) (C.center y) := by
  apply named C _ (bridge_ne_outer S 0) (mem_neighbors.mp (Finset.mem_sdiff.mp S.bridge_mem).1).1.symm
    (y_ne_outer S hy 0).symm (by simp [leftFace]) (by simp [leftFace]) (by simp [leftFace])
    (left_orientation S hy)

theorem right_area (S : Run C y) (hy : y∈interiorSites C.center) :
    faceArea C (rightFace S)=triple (C.center (S.outer S.size)) (C.center S.bridge) (C.center y) := by
  apply named C _ (bridge_ne_outer S S.size).symm (y_ne_outer S hy S.size).symm
    (mem_neighbors.mp (Finset.mem_sdiff.mp S.bridge_mem).1).1.symm
    (by simp [rightFace]) (by simp [rightFace]) (by simp [rightFace]) (right_orientation S hy)

theorem next_index (S : Run C y) (hb : C.boundary.count=14) (i : Fin 14) :
    idx S (i+1 : Fin 14).val=C.boundary.next (idx S i.val) := by
  rw [next_idx]
  apply Fin.ext
  change (S.start.val+(S.first+(i.val+1)%14))%C.boundary.count=
    (S.start.val+(S.first+(i.val+1)))%C.boundary.count
  simp only [hb]
  omega

def indexing (S : Run C y) (hb : C.boundary.count=14) : Fin 14≃Fin C.boundary.count :=
  let rot := fun v:Fin C.boundary.count => idx S v.val
  have inj : Function.Injective rot := by
    intro i j he
    apply Fin.ext
    have h := congrArg Fin.val he
    change (S.start.val+(S.first+i.val))%C.boundary.count=(S.start.val+(S.first+j.val))%C.boundary.count at h
    simp only [hb] at h
    have ha := S.start.isLt
    have hi := i.isLt
    have hj := j.isLt
    have hf := S.window_bound
    omega
  (finCongr hb.symm).trans (Equiv.ofBijective rot ⟨inj,Finite.surjective_of_injective inj⟩)

theorem outer_not_twice (S : Run C y) (hy : y∈interiorSites C.center) (i : Fin C.boundary.count) :
    leftFace S ≠ edgeFace C i ∧ rightFace S ≠ edgeFace C i := by
  have third {a c : Fin C.m} (ha : a∈unitBoundaryCells C.center)
      (mem : a∈({S.bridge,c,y}:Finset (Fin C.m))) : a=c := by
    rcases Finset.mem_insert.mp mem with rfl | h
    · exact ((Finset.mem_sdiff.mp S.bridge_mem).2 ha).elim
    · rcases Finset.mem_insert.mp h with e | h
      · exact e
      · rw [Finset.mem_singleton.mp h] at ha
        exact (mem_interiorSites.mp hy ha).elim
  obtain ⟨_,_,h1,h2,hne,_⟩ := directed_edge_owners C.normalizedCover (edgeFace C i) (edge_directed C i)
  have out (j : Fin C.boundary.count) : C.boundary.owner j∈unitBoundaryCells C.center :=
    (C.boundary.owner_range _).mpr ⟨j,rfl⟩
  constructor <;> intro he <;> rw [←he] at h1 h2
  · exact hne ((third (out i) h1).trans (third (out _) h2).symm)
  · have h1' : C.boundary.owner i∈({S.bridge,S.outer S.size,y}:Finset (Fin C.m)) := by
      simpa only [rightFace,Finset.insert_comm] using h1
    have h2' : C.boundary.owner (C.boundary.next i)∈({S.bridge,S.outer S.size,y}:Finset (Fin C.m)) := by
      simpa only [rightFace,Finset.insert_comm] using h2
    exact hne ((third (out i) h1').trans (third (out _) h2').symm)

theorem ends_distinct (S : Run C y) (hb : C.boundary.count=14) (hy : y∈interiorSites C.center) :
    leftFace S≠rightFace S := by
  intro eq
  have h0 : S.outer 0∈(rightFace S).val := eq ▸ (show S.outer 0∈(leftFace S).val by simp [leftFace])
  change S.outer 0∈({S.outer S.size,S.bridge,y}:Finset (Fin C.m)) at h0
  have hs := S.size_cases
  have hne := distinct_outer S hb (j:=0) (k:=S.size) (by omega) (by omega) (by omega)
  simp [hne,(bridge_ne_outer S 0).symm,(y_ne_outer S hy 0).symm] at h0

theorem after_ends (S : Run C y) (hb : C.boundary.count=14) (hy : y∈interiorSites C.center)
    (noChord : NoChord C) (hcount : (voronoiFaces C.center).card=34) (A : ℝ)
    (hface : ∀f,faceArea C f≤A) :
    (∑ f,faceArea C f)-faceArea C (leftFace S)-faceArea C (rightFace S)-
      (∑ i:Fin 14,faceArea C (edgeFace C (idx S i.val)))≤18*A := by
  classical
  let ring : Fin 14 → VoronoiFace C.center := fun i => edgeFace C (idx S i.val)
  have inj : Function.Injective ring := (edge_injective C hb noChord).comp (indexing S hb).injective
  let R := Finset.univ.image ring
  let all := insert (leftFace S) (insert (rightFace S) R)
  have missL : leftFace S∉R := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    exact (outer_not_twice S hy _).1 hi.symm
  have missR : rightFace S∉R := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    exact (outer_not_twice S hy _).2 hi.symm
  have hLR := ends_distinct S hb hy
  have notL : leftFace S∉insert (rightFace S) R := by simp [hLR,missL]
  have hcard : all.card=16 := by
    simp only [all,Finset.card_insert_of_notMem notL,Finset.card_insert_of_notMem missR,
      R,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have htotal : (Finset.univ : Finset (VoronoiFace C.center)).card=34 := by simpa [VoronoiFace] using hcount
  have hunused : (Finset.univ\all).card=18 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ all),htotal,hcard]
  have bound := Finset.sum_le_sum (s:=Finset.univ\all) (fun f _ => hface f)
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ all),Finset.sum_const,hunused] at bound
  have split : (∑ f∈all,faceArea C f) = faceArea C (leftFace S)+faceArea C (rightFace S)+
      ∑ i : Fin 14,faceArea C (ring i) := by
    change (∑ f ∈ insert (leftFace S) (insert (rightFace S) R), faceArea C f) = _
    rw [Finset.sum_insert notL, Finset.sum_insert missR]
    change faceArea C (leftFace S) + (faceArea C (rightFace S) +
      ∑ f ∈ Finset.univ.image ring, faceArea C f) = _
    rw [Finset.sum_image inj.injOn]
    ring
  rw [split] at bound
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at bound
  change (∑ f,faceArea C f)-faceArea C (leftFace S)-faceArea C (rightFace S)-
      (∑ i:Fin 14,faceArea C (ring i))≤18*A
  linarith only [bound]

end Actual

end
end DiskCovering.N25.Lower.Classification.B14FaceBudget
