module

public import DiskCovering.N26.Lower.B16.Ring.PentagonBudget

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.PentagonBudget
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (cross vsub)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Rod (orient)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Residual.Star
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteLinkEuler Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical BigOperators
noncomputable section

abbrev Mark := Fin 7 × Fin 7 × Fin 7

def tri : Fin 7 → Mark :=
  ![(5,0,1),(5,1,2),(5,2,6),(5,6,0),(6,2,3),(6,3,4),(6,4,0)]

def outerSite (i : Fin 5) : Fin 7 := ⟨i.val,by omega⟩

def vertices {n : Nat} (v : Fin 7 → Fin n) (t : Mark) : Finset (Fin n) := {v t.1,v t.2.1,v t.2.2}

private theorem triangle_upper {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : Geometry.Radial.RadialNormalization.NormalizedCover c r) (f : VoronoiFace c) (a b d : Fin n)
    (eq : f.val={a,b,d}) : area f≤|orient (c a) (c b) (c d)|/2 := by
  let T := positiveTriangle f
  have valid := positiveTriangle_valid h f
  have ab : (T.a,T.b)≠(T.b,T.c) := fun e => valid.1.1 (congrArg Prod.fst e)
  have ac : (T.a,T.b)≠(T.c,T.a) := fun e => valid.2.2.1 (congrArg Prod.fst e).symm
  have bc : (T.b,T.c)≠(T.c,T.a) := fun e => valid.2.1.1 (congrArg Prod.fst e)
  have on (i : Fin n) (hi : i∈T.vertices) : i=a ∨ i=b ∨ i=d := by
    rw [show T.vertices=f.val from positiveTriangle_vertices f,eq] at hi
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hi
  have cap (i j k : Fin n) (ii : i∈T.vertices) (jj : j∈T.vertices) (kk : k∈T.vertices) :
      cross (c i) (c j)+cross (c j) (c k)+cross (c k) (c i)≤|orient (c a) (c b) (c d)| := by
    have fwd := le_abs_self (orient (c a) (c b) (c d))
    have rev := neg_le_abs (orient (c a) (c b) (c d))
    have flat := abs_nonneg (orient (c a) (c b) (c d))
    rcases on i ii with rfl|rfl|rfl <;> rcases on j jj with rfl|rfl|rfl <;> rcases on k kk with rfl|rfl|rfl
    all_goals dsimp [orient,cross,vsub] at fwd rev flat ⊢; linarith only [fwd,rev,flat]
  unfold area
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change (∑ e∈directedEdges T,cross (c e.1) (c e.2))≤_
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,ab,ac,bc,
    not_false_eq_true,or_self,Finset.sum_singleton]
  simpa only [add_assoc] using cap T.a T.b T.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]) (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

structure Patch where
  v : Fin 7 → Fin D.m
  injective : Function.Injective v
  face : Fin 12 → D.Face
  distinct : Function.Injective face
  inPool : ∀i,face i∈pool A
  core : ∀i : Fin 7,(face (Fin.castAdd 5 i)).val=vertices v (tri i)
  apex : Fin 5 → Fin D.m
  opposite : ∀i : Fin 5,(face (Fin.natAdd 7 i)).val=
    {apex i,v (outerSite i),v (outerSite (finRotate 5 i))}

variable {D A} (P : Patch D A)

def Patch.point (v : Fin 7) := D.center (P.v v)
def Patch.det (i : Fin 7) := orient (P.point (tri i).1) (P.point (tri i).2.1) (P.point (tri i).2.2)
def Patch.rim (i : Fin 5) := P.point (outerSite i)

private theorem transfer (a b x y : Fin 7) (distinct : a≠b ∧ a≠x ∧ b≠x ∧ a≠y ∧ b≠y ∧ x≠y)
    (left : ({P.v a,P.v b,P.v x} : Finset _)∈voronoiFaces D.center)
    (right : ({P.v a,P.v b,P.v y} : Finset _)∈voronoiFaces D.center) :
    0<orient (P.point a) (P.point b) (P.point x) ↔ 0<orient (P.point b) (P.point a) (P.point y) := by
  obtain ⟨ab,ax,bx,ay,bev,xy⟩ := distinct
  constructor
  · exact Geometry.UnitDiskVoronoi.VoronoiFourStar.orient_other_face D.normalizedCover (P.injective.ne ab) (P.injective.ne ax)
      (P.injective.ne bx) (P.injective.ne ay) (P.injective.ne bev) (P.injective.ne xy) left right
  · apply Geometry.UnitDiskVoronoi.VoronoiFourStar.orient_other_face D.normalizedCover (P.injective.ne ab.symm) (P.injective.ne bev)
      (P.injective.ne ay) (P.injective.ne bx) (P.injective.ne ax) (P.injective.ne xy.symm)
      (by simpa only [Finset.insert_comm] using right) (by simpa only [Finset.insert_comm] using left)

private theorem sameSigns (i : Fin 7) : 0<P.det 0 ↔ 0<P.det i := by
  have f (j : Fin 7) : vertices P.v (tri j)∈voronoiFaces D.center :=
    (P.core j) ▸ (P.face (Fin.castAdd 5 j)).prop
  have e01 : 0<P.det 0 ↔ 0<P.det 1 := by
    have step := transfer P 1 5 0 2 (by decide)
      (show ({P.v 1,P.v 5,P.v 0} : Finset _)∈voronoiFaces D.center by
        convert f 0 using 1; ext u; simp [vertices,tri,or_comm,or_left_comm,or_assoc])
      (show ({P.v 1,P.v 5,P.v 2} : Finset _)∈voronoiFaces D.center by
        convert f 1 using 1; ext u; simp [vertices,tri,or_comm,or_assoc])
    change 0<orient (P.point 5) (P.point 0) (P.point 1) ↔ 0<orient (P.point 5) (P.point 1) (P.point 2)
    convert step using 1
    dsimp [orient,cross,vsub]
    ring_nf
  have e12 : 0<P.det 1 ↔ 0<P.det 2 := by
    have step := transfer P 2 5 1 6 (by decide)
      (show ({P.v 2,P.v 5,P.v 1} : Finset _)∈voronoiFaces D.center by
        convert f 1 using 1; ext u; simp [vertices,tri,or_comm,or_left_comm,or_assoc])
      (show ({P.v 2,P.v 5,P.v 6} : Finset _)∈voronoiFaces D.center by
        convert f 2 using 1; ext u; simp [vertices,tri,or_left_comm])
    change 0<orient (P.point 5) (P.point 1) (P.point 2) ↔ 0<orient (P.point 5) (P.point 2) (P.point 6)
    convert step using 1
    dsimp [orient,cross,vsub]
    ring_nf
  have e23 : 0<P.det 2 ↔ 0<P.det 3 := by
    have step := transfer P 6 5 2 0 (by decide)
      (show ({P.v 6,P.v 5,P.v 2} : Finset _)∈voronoiFaces D.center by
        convert f 2 using 1; ext u; simp [vertices,tri,or_comm,or_left_comm,or_assoc])
      (show ({P.v 6,P.v 5,P.v 0} : Finset _)∈voronoiFaces D.center by
        convert f 3 using 1; ext u; simp [vertices,tri,or_comm,or_left_comm,or_assoc])
    change 0<orient (P.point 5) (P.point 2) (P.point 6) ↔ 0<orient (P.point 5) (P.point 6) (P.point 0)
    convert step using 1
    dsimp [orient,cross,vsub]
    ring_nf
  have e24 : 0<P.det 2 ↔ 0<P.det 4 := by
    have step := transfer P 2 6 5 3 (by decide)
      (show ({P.v 2,P.v 6,P.v 5} : Finset _)∈voronoiFaces D.center by
        convert f 2 using 1; ext u; simp [vertices,tri,or_comm,or_left_comm])
      (show ({P.v 2,P.v 6,P.v 3} : Finset _)∈voronoiFaces D.center by
        convert f 4 using 1; ext u; simp [vertices,tri,or_comm,or_assoc])
    change 0<orient (P.point 5) (P.point 2) (P.point 6) ↔ 0<orient (P.point 6) (P.point 2) (P.point 3)
    convert step using 1
    dsimp [orient,cross,vsub]
    ring_nf
  have e45 : 0<P.det 4 ↔ 0<P.det 5 := by
    have step := transfer P 3 6 2 4 (by decide)
      (show ({P.v 3,P.v 6,P.v 2} : Finset _)∈voronoiFaces D.center by
        convert f 4 using 1; ext u; simp [vertices,tri,or_comm,or_left_comm,or_assoc])
      (show ({P.v 3,P.v 6,P.v 4} : Finset _)∈voronoiFaces D.center by
        convert f 5 using 1; ext u; simp [vertices,tri,or_comm,or_assoc])
    change 0<orient (P.point 6) (P.point 2) (P.point 3) ↔ 0<orient (P.point 6) (P.point 3) (P.point 4)
    convert step using 1
    dsimp [orient,cross,vsub]
    ring_nf
  have e56 : 0<P.det 5 ↔ 0<P.det 6 := by
    have step := transfer P 4 6 3 0 (by decide)
      (show ({P.v 4,P.v 6,P.v 3} : Finset _)∈voronoiFaces D.center by
        convert f 5 using 1; ext u; simp [vertices,tri,or_comm,or_left_comm,or_assoc])
      (show ({P.v 4,P.v 6,P.v 0} : Finset _)∈voronoiFaces D.center by
        convert f 6 using 1; ext u; simp [vertices,tri,or_comm,or_left_comm,or_assoc])
    change 0<orient (P.point 6) (P.point 3) (P.point 4) ↔ 0<orient (P.point 6) (P.point 4) (P.point 0)
    convert step using 1
    dsimp [orient,cross,vsub]
    ring_nf
  fin_cases i
  · exact Iff.rfl
  · exact e01
  · exact e01.trans e12
  · exact (e01.trans e12).trans e23
  · exact (e01.trans e12).trans e24
  · exact ((e01.trans e12).trans e24).trans e45
  · exact (((e01.trans e12).trans e24).trans e45).trans e56

private theorem central_bound :
    (∑ i : Fin 7,area (P.face (Fin.castAdd 5 i)))≤|signed P.rim| := by
  have sum_eq : (∑ i : Fin 7,P.det i)=2*signed P.rim := by
    norm_num [Patch.det,Patch.rim,outerSite,tri,Fin.sum_univ_succ,signed,Geometry.Basic.PentagonArea.signedArea,orient,cross,vsub]
    ring
  have each (i : Fin 7) : area (P.face (Fin.castAdd 5 i))≤|P.det i|/2 :=
    triangle_upper D.normalizedCover _ _ _ _ (P.core i)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  rw [←Finset.sum_div] at total
  have signs : (∑ i : Fin 7,|P.det i|)=|∑ i : Fin 7,P.det i| := by
    by_cases h : 0<P.det 0
    · have hs (i : Fin 7) : 0≤P.det i := ((sameSigns P i).mp h).le
      simp only [abs_of_nonneg (Finset.sum_nonneg (fun i _ => hs i))]
      exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hs i))
    · have hs (i : Fin 7) : P.det i≤0 := le_of_not_gt (fun pos => h ((sameSigns P i).mpr pos))
      rw [abs_of_nonpos (Finset.sum_nonpos (fun i _ => hs i)),←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => abs_of_nonpos (hs i))
  rw [signs,sum_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at total
  linarith only [total]

include P in
theorem Patch.excludes (cap : R≤workingUpper) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) : False := by
  let selected := Finset.univ.image P.face
  let outside (i : Fin 5) : IncidentFace D.center (P.apex i) :=
    ⟨P.face (Fin.natAdd 7 i), by rw [P.opposite]; simp⟩
  have sides (i : Fin 5) : edge P.rim i=(oppositeLength (outside i))^2 := by
    let x := P.v (outerSite i)
    let y := P.v (outerSite (finRotate 5 i))
    have card := (P.face (Fin.natAdd 7 i)).card
    rw [P.opposite] at card
    change ({P.apex i,x,y}:Finset _).card=3 at card
    have two (k l : Fin D.m) : ({k,l}:Finset _).card≤2 := Finset.card_le_two
    have ax : x≠P.apex i := by rintro eq; rw [eq,Finset.insert_idem] at card; have := two (P.apex i) y; omega
    have ay : y≠P.apex i := by
      rintro eq; rw [eq,Finset.insert_comm (P.apex i) x,Finset.pair_eq_singleton] at card
      have := two x (P.apex i); omega
    have xy : x≠y := by rintro eq; rw [eq,Finset.pair_eq_singleton] at card; have := two (P.apex i) y; omega
    exact (DiskCovering.N26.Lower.Minimality.opposite_sq_of_labels (outside i) ax ay xy (P.opposite i)).symm
  have subset : selected⊆pool A := by
    rintro _ hit
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hit
    exact P.inPool i
  have size : selected.card=12 := by
    simp only [selected,Finset.card_image_of_injective _ P.distinct,Finset.card_univ,Fintype.card_fin]
  apply patch_excludes D A cap hb ten full selected subset size P.rim P.apex outside sides
  have sumFaces : (∑ F∈selected,area F)=
      (∑ i : Fin 7,area (P.face (Fin.castAdd 5 i)))+(∑ i : Fin 5,area (outside i).val) := by
    rw [show (∑ F∈selected,area F)=∑ i,area (P.face i) from Finset.sum_image P.distinct.injOn]
    exact Fin.sum_univ_add (fun i : Fin (7+5) => area (P.face i))
  rw [sumFaces,add_div,←Finset.sum_div]
  exact add_le_add_left (div_le_div_of_nonneg_right (central_bound P) (sq_nonneg workingUpper)) _

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.PentagonBudget
