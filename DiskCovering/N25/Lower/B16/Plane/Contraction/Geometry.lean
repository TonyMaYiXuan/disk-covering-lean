module

public import DiskCovering.N25.Lower.B16.Plane.Entrance.Actual
public import DiskCovering.N25.Lower.Exact.PolarLinearCertificate
public import DiskCovering.N25.Lower.Geometry.PolarDiameter

@[expose] public section

/-! Ten vertex labels suffice in all three positively priced spatial
contractions. The extra vertex is the genuine common support owner of
edges 7 and 0. No arbitrary auxiliary point enters a paid face rod. -/

namespace DiskCovering.N25.Lower.B16.Plane.Contraction
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped Classical BigOperators

inductive FaceId where
  | central (i : Fin 8)
  | outer (i : Fin 8)
  deriving DecidableEq, Repr

inductive Knot where
  | site (i : Fin 10)
  | witness (f : FaceId)
  | origin
  deriving DecidableEq, Repr

def coreSites : Family → Fin 8 → Finset Nat
  | .seventeen => ![{0,1,2},{0,2,8},{0,6,7},{0,6,8},{2,3,8},{3,4,8},{4,5,8},{5,6,8}]
  | .distinct | .paired => ![{0,1,2},{0,2,8},{0,7,8},{2,3,8},{3,4,8},{4,5,8},{5,6,8},{6,7,8}]

theorem core_listed (f : Family) (i : Fin 8) : coreSites f i∈DiskCovering.N25.Lower.B16.Roles.faces f.core := by
  have checked : ∀ g : Family,∀ j : Fin 8,coreSites g j∈DiskCovering.N25.Lower.B16.Roles.faces g.core := by
    intro g; cases g <;> decide +kernel
  exact checked f i

def FaceId.sees (family : Family) (f : FaceId) (v : Fin 10) : Prop :=
  match f with
  | .central j => v.val∈coreSites family j
  | .outer j => v=DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j ∨ v=DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (nextShell j) ∨
      (v=9 ∧ family≠.distinct ∧ (j=0 ∨ j=7))

instance (g : Family) (f : FaceId) (v : Fin 10) : Decidable (f.sees g v) := by
  cases f <;> dsimp only [FaceId.sees] <;> infer_instance

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

noncomputable def original : FaceId → VoronoiFace C.center
  | .central i => face P ⟨coreSites g i,by rw [H.core]; exact core_listed g i⟩
  | .outer i => P.outside i

noncomputable def point : Knot → Point
  | .site v => place P H.frame.phase (DiskCovering.N25.Lower.B16.Plane.Faces.point P v)
  | .witness f => place P H.frame.phase (original H f).witness
  | .origin => (0,0)

theorem sees_mem {f : FaceId} {v : Fin 10} (h : f.sees g v) :
    DiskCovering.N25.Lower.B16.Plane.Faces.label P v∈(original H f).val := by
  cases f with
  | central i =>
    have sm : ∀ g : Family,∀ j : Fin 8,∀ k : Fin 10,k.val∈coreSites g j → k.val<9 := by
      intro family
      cases family <;> decide +kernel
    have hv := sm g i v h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.label,dite_eq_left hv]
    have hl : coreSites g i∈DiskCovering.N25.Lower.B16.Roles.faces P.row := by rw [H.core]; exact core_listed g i
    exact (Classical.choose_spec (P.originalFace _ hl)).2 (DiskCovering.N25.Lower.B16.Plane.Faces.core v hv) h
  | outer i =>
    change DiskCovering.N25.Lower.B16.Plane.Faces.label P v∈(P.outside i).val
    rw [P.outside_vertices]
    rcases h with rfl|rfl|⟨rfl,nonwheel,ia|ia⟩
    · rw [DiskCovering.N25.Lower.B16.Plane.Faces.shell_label]; simp
    · rw [DiskCovering.N25.Lower.B16.Plane.Faces.shell_label]; simp
    · subst i
      change C.boundary.owner (P.ownerIndex 0)∈({_,_,C.boundary.owner (P.ownerIndex 0)}:Finset _)
      simp
    · subst i
      have marked : (0:Fin 8)∈P.repeats := by
        rw [H.marked]
        cases g <;> first | decide | contradiction
      have same := (P.mem_repeats 0).mp marked
      change C.boundary.owner (P.ownerIndex 7)=C.boundary.owner (P.ownerIndex 0) at same
      change C.boundary.owner (P.ownerIndex 0)∈({_,_,C.boundary.owner (P.ownerIndex 7)}:Finset _)
      rw [same]
      simp

theorem rod (f : FaceId) (v : Fin 10) (h : f.sees g v) :
    sqDist (point H (.witness f)) (point H (.site v))≤1 := by
  have hw := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (original H f)) (Classification.CapacityGeometry.cover_upper C)
    C.general_position.no_three (sees_mem H h)
  rw [point,point,place_distance]
  exact (div_le_one (sq_pos_of_pos (show 0<U from Residual.Capacity.upper_pos))).mpr hw

theorem eq_rod (f : FaceId) (a b : Fin 10) (ha : f.sees g a) (hb : f.sees g b) :
    sqDist (point H (.witness f)) (point H (.site a))=
    sqDist (point H (.witness f)) (point H (.site b)) := by
  have u := (original H f).witness_mem C.general_position.no_three _ (sees_mem H ha)
  have v := (original H f).witness_mem C.general_position.no_three _ (sees_mem H hb)
  rw [point,point,point,place_distance,place_distance]
  exact congrArg (fun a : ℝ => a/U^2) (le_antisymm (u.2 _) (v.2 _))

theorem scaled_chord (a b : Fin 10) :
    halfLength (point H (.site a)) (point H (.site b))=DiskCovering.N25.Lower.B16.Plane.Faces.chord P a b := by
  let p:=point H (.site a)
  let q:=point H (.site b)
  have d : sqDist p q=sqDist (DiskCovering.N25.Lower.B16.Plane.Faces.point P a) (DiskCovering.N25.Lower.B16.Plane.Faces.point P b)/U^2 := place_distance P H.frame.phase _ _
  have lp : length (vsub p q)^2=sqDist p q := by simpa only [sqNorm,vsub,sqDist] using length_sq (vsub p q)
  have lq : length (vsub (DiskCovering.N25.Lower.B16.Plane.Faces.point P a) (DiskCovering.N25.Lower.B16.Plane.Faces.point P b))^2=sqDist (DiskCovering.N25.Lower.B16.Plane.Faces.point P a) (DiskCovering.N25.Lower.B16.Plane.Faces.point P b) := by
    simpa only [sqNorm,vsub,sqDist] using length_sq (vsub (DiskCovering.N25.Lower.B16.Plane.Faces.point P a) (DiskCovering.N25.Lower.B16.Plane.Faces.point P b))
  have hu : 0<U := Residual.Capacity.upper_pos
  have sqe : (U*length (vsub p q))^2=length (vsub (DiskCovering.N25.Lower.B16.Plane.Faces.point P a) (DiskCovering.N25.Lower.B16.Plane.Faces.point P b))^2 := by
    rw [mul_pow,lp,lq,d]
    field_simp [hu.ne']
  have e : U*length (vsub p q)=length (vsub (DiskCovering.N25.Lower.B16.Plane.Faces.point P a) (DiskCovering.N25.Lower.B16.Plane.Faces.point P b)) := by
    nlinarith only [sqe,mul_nonneg hu.le (length_nonneg (vsub p q)),
      length_nonneg (vsub (DiskCovering.N25.Lower.B16.Plane.Faces.point P a) (DiskCovering.N25.Lower.B16.Plane.Faces.point P b))]
  change length (vsub p q)/2=length _/(2*U)
  field_simp [hu.ne']
  linarith only [e]

include H in
theorem chord_box (f : FaceId) (a b : Fin 10) (ha : f.sees g a) (hb : f.sees g b) :
    DiskCovering.N25.Lower.B16.Plane.Faces.chord P a b∈Set.Icc (0:ℝ) 1 := by
  rw [←scaled_chord H]
  change 0≤length _/2 ∧ length _/2≤1
  have h := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk (r:=1) (by norm_num)
    (by simpa only [one_pow] using rod H f a ha) (by simpa only [one_pow] using rod H f b hb)
  change length (vsub _ _)≤2*1 at h
  exact ⟨div_nonneg (length_nonneg _) (by norm_num),by linarith only [h]⟩

theorem half_projection (n : Point) (hn : sqNorm n≤1) (a b : Fin 10) :
    dot n (vsub (point H (.site a)) (point H (.site b)))≤2*DiskCovering.N25.Lower.B16.Plane.Faces.chord P a b := by
  rw [←scaled_chord H]
  have h := DiskCovering.N25.Lower.Geometry.MidpointLensPlane.unit_projection_le hn (z:=vsub (point H (.site a)) (point H (.site b)))
  dsimp only [halfLength]
  linarith only [h]

theorem midpoint (f : FaceId) (a b : Fin 10) (ha : f.sees g a) (hb : f.sees g b)
    (n : Point) (s t : ℝ) (hn : sqNorm n≤1) (hs : s^2+t^2≤1) :
    s*dot n (midOffset (point H (.witness f)) (point H (.site a)) (point H (.site b)))+
      t*DiskCovering.N25.Lower.B16.Plane.Faces.chord P a b≤1 := by
  rw [←scaled_chord H]
  exact midpoint_row _ _ _ _ _ _ hn hs (rod H f a ha) (rod H f b hb)

theorem barycenter (f : FaceId) (a b c : Fin 10) (ha : f.sees g a) (hb : f.sees g b)
    (hc : f.sees g c) (n : Point) (s t : ℝ) (hn : sqNorm n≤1) :
    2*s*dot n (baryOffset (point H (.witness f)) (point H (.site a)) (point H (.site b)) (point H (.site c)))+
      8*t/9*(DiskCovering.N25.Lower.B16.Plane.Faces.chord P a b+DiskCovering.N25.Lower.B16.Plane.Faces.chord P a c+DiskCovering.N25.Lower.B16.Plane.Faces.chord P b c)≤1+s^2+4*t^2/3 := by
  rw [←scaled_chord H,←scaled_chord H,←scaled_chord H]
  exact barycenter_row _ _ _ _ _ _ _ hn (rod H f a ha) (rod H f b hb) (rod H f c hc)

theorem hub_placement : length (point H (.site 8))≤5-1/U := by
  have hub := DiskCovering.N25.Lower.B16.Plane.Faces.hub_eccentricity P hB
  have hu : 0<U := Residual.Capacity.upper_pos
  change length (place P H.frame.phase (C.center (P.site 8)))≤_
  rw [place_length]
  apply (div_le_iff₀ hu).mpr
  have id : (5-1/U)*U=5*U-1 := by field_simp [hu.ne']
  rwa [id]

end DiskCovering.N25.Lower.B16.Plane.Contraction
