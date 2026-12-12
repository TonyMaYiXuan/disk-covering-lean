module

public import DiskCovering.N25.Lower.B16.Plane.Short.Model
public import DiskCovering.N25.Lower.Geometry.ClosedVoronoiStar
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Physical
public import DiskCovering.N25.Lower.B16.Plane.Endpoint.Physical
public import DiskCovering.N25.Lower.B16.Plane.Chord.Block000

@[expose] public section

/-! Original chord lengths and the complete neighbour budgets of the three
nonwheel frames. The extra label is the actual supporter of the first shell
edge. It is used only when that owner also supports the last shell edge. -/

namespace DiskCovering.N25.Lower.B16.Plane.Faces
open Root (radius)
open DiskCovering.Geometry.Basic (Rotation length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale vsmul vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.Basic.TriangleChordAngles

def core (a : Fin 10) (h : a.val<9) : Fin 9 := ⟨a.val,h⟩

def shellIndex (i : Fin 8) : Fin 10 := ⟨i.val,by have := i.isLt; omega⟩

def Listed (r : DiskCovering.N25.Lower.B16.Roles.Row) (rep : Bool) (a b c : Fin 10) : Prop :=
  ({a.val,b.val,c.val} : Finset Nat)∈DiskCovering.N25.Lower.B16.Roles.faces r ∨
  (rep=true ∧ ({a.val,b.val,c.val} : Finset Nat)∈({{7,0,9},{0,1,9}} : Finset (Finset Nat)))

instance (r : DiskCovering.N25.Lower.B16.Roles.Row) (d : Bool) (a b c : Fin 10) : Decidable (Listed r d a b c) := by
  dsimp only [Listed]
  infer_instance

def Ring {k : Nat} (r : DiskCovering.N25.Lower.B16.Roles.Row) (d : Bool) (z : Fin 10) (v : Fin k → Fin 10) : Prop :=
  z.val<9 ∧ Function.Injective v ∧
  (∀ i,v i≠z ∧ (finRotate k).symm i≠finRotate k i ∧ v i≠v (finRotate k i) ∧
    Listed r d z (v i) (v (finRotate k i))) ∧
  Function.Injective (fun i => ({v i,v (finRotate k i)} : Finset (Fin 10)))

instance {k : Nat} (r : DiskCovering.N25.Lower.B16.Roles.Row) (d : Bool) (z : Fin 10) (v : Fin k → Fin 10) :
    Decidable (Ring r d z v) := by
  dsimp only [Ring,Function.Injective]
  infer_instance

open scoped Classical BigOperators

variable {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n}
    {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame)

noncomputable def label (a : Fin 10) : Fin C.m :=
  if h : a.val<9 then P.site (core a h) else C.boundary.owner (P.ownerIndex 0)

theorem site_inj : Function.Injective P.site := by
  intro a b e
  have v := congrArg Fin.val (frame.label.injective e)
  have x := a.isLt
  have y := b.isLt
  have k := P.shift.isLt
  apply Fin.ext
  by_cases A : a.val<8 <;> by_cases B : b.val<8 <;> cases rev : P.reversed <;>
    simp only [Classification.B16CandidateSource.CatalogPlacement.imageVertex,Classification.B16CoreModel.turnVertex,A,B,rev,ite_eq_left,
      ite_false,Bool.false_eq_true,Fin.val_mk] at v <;> omega

theorem label_inj : Function.Injective (label P) := by
  intro a b eqn
  by_cases A : a.val<9 <;> by_cases B : b.val<9
  · have h : P.site (core a A)=P.site (core b B) := by simpa only [label,dite_eq_left A,dite_eq_left B] using eqn
    exact Fin.ext (congrArg (Fin.val (n:=9)) (site_inj P h))
  · have h : P.site (core a A)=C.boundary.owner (P.ownerIndex 0) := by
      simpa only [label,dite_eq_left A,dite_eq_right B] using eqn
    exact ((frame.owner_ne (P.ownerIndex 0) (P.imageVertex (core a A))) h.symm).elim
  · have h : C.boundary.owner (P.ownerIndex 0)=P.site (core b B) := by
      simpa only [label,dite_eq_right A,dite_eq_left B] using eqn
    exact ((frame.owner_ne (P.ownerIndex 0) (P.imageVertex (core b B))) h).elim
  · apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega

private theorem small_of_member {r : DiskCovering.N25.Lower.B16.Roles.Row} {f : Finset Nat} {a : Nat}
    (hf : f∈DiskCovering.N25.Lower.B16.Roles.faces r) (ha : a∈f) : a<9 := by
  have all : ∀ k : DiskCovering.N25.Lower.B16.Roles.Row, ∀ t∈DiskCovering.N25.Lower.B16.Roles.faces k,∀ v∈t,v<9 := by decide +kernel
  exact all r f hf a ha

theorem physical_face {a b c : Fin 10} {d : Bool}
    (hd : d=true → (0:Fin 8)∈P.repeats) (listed : Listed P.row d a b c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ f : VoronoiFace C.center,f.val={label P a,label P b,label P c} := by
  have triangle (F : VoronoiFace C.center)
      (ha : label P a∈F.val) (hb : label P b∈F.val) (hc : label P c∈F.val) :
      ∃ f : VoronoiFace C.center,f.val={label P a,label P b,label P c} :=
    ⟨F,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three C.normalizedCover F
      ((label_inj P).ne hab) ((label_inj P).ne hac) ((label_inj P).ne hbc) ha hb hc⟩
  rcases listed with central | ⟨yes,outer⟩
  · obtain ⟨F,_,hm⟩ := P.originalFace _ central
    have mem (v : Fin 10) (hv : v.val∈({a.val,b.val,c.val}:Finset Nat)) : label P v∈F.val := by
      have lt := small_of_member central hv
      rw [label,dite_eq_left lt]
      exact hm (core v lt) hv
    exact triangle F (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp))
  · have same := (P.mem_repeats 0).mp (hd yes)
    change C.boundary.owner (P.ownerIndex 7)=C.boundary.owner (P.ownerIndex 0) at same
    have lm (v : Fin 8) : label P ⟨v.val,by have := v.isLt; omega⟩=P.shell v := by
      have hv : v.val<9 := by have := v.isLt; omega
      rw [label,dite_eq_left hv]
      exact P.site_shell v
    have e9 : label P 9=C.boundary.owner (P.ownerIndex 0) := by rfl
    simp only [Finset.mem_insert,Finset.mem_singleton] at outer
    rcases outer with e|e
    · have mem (v : Fin 10) (hv : v.val∈({a.val,b.val,c.val}:Finset Nat)) : label P v∈(P.outside 7).val := by
        rw [e] at hv
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rw [P.outside_vertices,same]
        rcases hv with h|h|h
        · have v7 : v=7 := Fin.ext h
          rw [v7,show label P 7=P.shell 7 from lm 7]; simp
        · have v0 : v=0 := Fin.ext h
          rw [v0,show label P 0=P.shell 0 from lm 0]
          change _∈({P.shell 7,P.shell 0,C.boundary.owner (P.ownerIndex 0)}:Finset _)
          simp
        · rw [show v=9 from Fin.ext h,e9]; simp
      exact triangle _ (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp))
    · have mem (v : Fin 10) (hv : v.val∈({a.val,b.val,c.val}:Finset Nat)) : label P v∈(P.outside 0).val := by
        rw [e] at hv
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rw [P.outside_vertices]
        rcases hv with h|h|h
        · rw [show v=0 from Fin.ext h,show label P 0=P.shell 0 from lm 0]; simp
        · rw [show v=1 from Fin.ext h,show label P 1=P.shell 1 from lm 1]
          change _∈({P.shell 0,P.shell 1,C.boundary.owner (P.ownerIndex 0)}:Finset _)
          simp
        · rw [show v=9 from Fin.ext h,e9]; simp
      exact triangle _ (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp))

noncomputable def point (a : Fin 10) : Point := C.center (label P a)

noncomputable def chord (a b : Fin 10) : ℝ := length (vsub (point P a) (point P b))/(2*U)

noncomputable def angle (a b : Fin 10) : ℝ := DiskCovering.Geometry.Basic.TriangleChordAngles.phase U (point P a) (point P b)

theorem shell_label (i : Fin 8) : label P (shellIndex i)=P.shell i := by
  have hi : (shellIndex i).val<9 := by change i.val<9; omega
  rw [label,dite_eq_left hi]
  exact P.site_shell i

theorem chord_swap (a b : Fin 10) : chord P a b=chord P b a := by
  dsimp only [chord]
  rw [length_vsub_swap]

theorem angle_swap (a b : Fin 10) : angle P a b=angle P b a :=
  DiskCovering.Geometry.Basic.TriangleChordAngles.phase_symm _ _ _

theorem angle_box (a b : Fin 10) : angle P a b∈Set.Icc (0:ℝ) (1/2) :=
  DiskCovering.Geometry.Basic.TriangleChordAngles.phase_mem Residual.Capacity.upper_pos _ _

theorem rim_eq (i : Fin 8) :
    DiskCovering.N25.Lower.B16.EdgeEnvelope.rimHalf P i=chord P (shellIndex i) (shellIndex (nextShell i)) := by
  dsimp only [DiskCovering.N25.Lower.B16.EdgeEnvelope.rimHalf,chord,point,DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.normalizedLength,
    DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength]
  rw [shell_label,shell_label]
  field_simp [ne_of_gt Residual.Capacity.upper_pos]

theorem ear_eq (i : Fin 8) :
    P.earHalf i=chord P (shellIndex i) (shellIndex (nextShell (nextShell i))) := by
  dsimp only [Classification.B16CandidateSource.CatalogPlacement.earHalf,chord,point,DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.normalizedLength,
    DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength]
  rw [shell_label,shell_label]
  field_simp [ne_of_gt Residual.Capacity.upper_pos]

theorem sine_price (k : Fin 26) {a b : Fin 10} (hx : chord P a b∈Set.Icc (0:ℝ) 1) :
    ((DiskCovering.N25.Lower.B16.Plane.Chord.entry k).lengthPrice:ℝ)*chord P a b-((DiskCovering.N25.Lower.B16.Plane.Chord.entry k).anglePrice:ℝ)*angle P a b≤
      ((DiskCovering.N25.Lower.B16.Plane.Chord.entry k).intercept:ℝ) := by
  have h : ∀ k : Fin 26,(DiskCovering.N25.Lower.B16.Plane.Chord.entry k).check=true := of_decide_eq_true Chord.Block000.actual_check
  exact (DiskCovering.N25.Lower.B16.Plane.Chord.entry k).sound (h k) hx

theorem triangle {a b c : Fin 10} {d : Bool}
    (hd : d=true → (0:Fin 8)∈P.repeats) (listed : Listed P.row d a b c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    Constraints U (point P a) (point P b) (point P c) ∧ chord P a b∈Set.Icc (0:ℝ) 1 := by
  have hu : 0<U := Residual.Capacity.upper_pos
  obtain ⟨f,hf⟩ := physical_face P hd listed hab hac hbc
  have mem (v : Fin 10) (hv : v=a ∨ v=b ∨ v=c) : label P v∈f.val := by
    rw [hf]
    rcases hv with rfl|rfl|rfl <;> simp
  let R:=length (vsub (point P a) f.witness)
  have cells (v : Fin 10) (hv : v=a ∨ v=b ∨ v=c) := f.witness_mem C.general_position.no_three _ (mem v hv)
  have eqdist (v : Fin 10) (hv : v=a ∨ v=b ∨ v=c) : sqDist (point P v) f.witness=R^2 := by
    have eq:=le_antisymm ((cells v hv).2 (label P a)) ((cells a (Or.inl rfl)).2 (label P v))
    have id : R^2=sqDist (point P a) f.witness := by rw [show R=length _ from rfl,length_sq]; rfl
    rw [id,sqDist_swap (point P v),sqDist_swap (point P a)]
    exact eq
  have rod (v : Fin 10) (hv : v=a ∨ v=b ∨ v=c) := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) (Classification.CapacityGeometry.cover_upper C)
    C.general_position.no_three (mem v hv)
  have hR : R≤U := by
    have h := rod a (Or.inl rfl)
    change sqDist f.witness (point P a)≤_ at h
    rw [sqDist_swap,eqdist a (Or.inl rfl)] at h
    nlinarith [show 0<U from Residual.Capacity.upper_pos]
  refine ⟨circle_constraints (length_nonneg _) Residual.Capacity.upper_pos hR
      (eqdist a (Or.inl rfl)) (eqdist b (Or.inr (Or.inl rfl))) (eqdist c (Or.inr (Or.inr rfl)))
      (C.normalizedCover.no_three_collinear _ _ _ ((label_inj P).ne hab) ((label_inj P).ne hbc)
        ((label_inj P).ne hac)),?_⟩
  have hlen := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk Residual.Capacity.upper_pos.le
    (rod a (Or.inl rfl)) (rod b (Or.inr (Or.inl rfl)))
  exact ⟨div_nonneg (length_nonneg _) (by positivity : 0≤2*U),
    (div_le_one (by positivity : 0<2*U)).mpr hlen⟩

/-- All tests concern only the finite catalogue, and preserve its vertex
indices. This one finite condition suffices for the original complete star. -/
structure Budgets {k : Nat} (z : Fin 10) (v : Fin k → Fin 10) : Prop where
  spokes : (∑ i,angle P z (v i))≤((k:ℝ)-2)/2
  rim : (∑ i,angle P (v i) (v (finRotate k i)))≤2
  perimeter : (∑ i,chord P (v i) (v (finRotate k i)))≤k*Real.sin (2*Real.pi/k)

theorem ring_budgets {k : Nat} [NeZero k] (hk : 4≤k) {d : Bool} {z : Fin 10} {v : Fin k → Fin 10}
    (hd : d=true → (0:Fin 8)∈P.repeats) (ring : Ring P.row d z v) : Budgets P z v := by
  classical
  obtain ⟨hz,inj,localFaces,uniq⟩ := ring
  let sites : Fin k ↪ Fin C.m := ⟨fun i => label P (v i),(label_inj P).comp inj⟩
  let O := label P z
  have off (i : Fin k) : sites i≠O := (label_inj P).ne (localFaces i).1
  have sep (i : Fin k) := (localFaces i).2.1
  have orig (i : Fin k) : ∃ f : VoronoiFace C.center,f.val={O,sites i,sites (finRotate k i)} :=
    physical_face P hd (localFaces i).2.2.2 (Ne.symm (localFaces i).1)
      (Ne.symm (localFaces (finRotate k i)).1) (localFaces i).2.2.1
  let face := fun i => Classical.choose (orig i)
  have order (i : Fin k) : (face i).val={O,sites i,sites (finRotate k i)} := Classical.choose_spec (orig i)
  let incident := fun i => (⟨face i,by rw [order]; simp⟩ : IncidentFace C.center O)
  have linked (i : Fin k) : oppositeLength (incident i)=length (vsub (point P (v i)) (point P (v (finRotate k i)))) := by
    have pair (u : Fin 2) : other (incident i) u=sites i ∨ other (incident i) u=sites (finRotate k i) := by
      have H := other_mem (incident i) u
      change _∈(face i).val at H
      rw [order] at H
      simp only [Finset.mem_insert,Finset.mem_singleton] at H
      exact H.resolve_left (other_ne (incident i) u)
    have distinct := other_distinct (incident i)
    change length (vsub (C.center _) (C.center _))=_
    obtain a|a := pair 0 <;> obtain b|b := pair 1
    · exact (distinct (a.trans b.symm)).elim
    · rw [a,b]; rfl
    · rw [a,b]; exact length_vsub_swap _ _
    · exact (distinct (a.trans b.symm)).elim
  have incInj : Function.Injective incident := by
    intro i j H
    have he : (face i).val=(face j).val := congrArg (fun f : IncidentFace C.center O => f.val.val) H
    rw [order,order] at he
    apply uniq
    ext a
    by_cases az : a=z
    · subst a
      simp only [Finset.mem_insert,Finset.mem_singleton,Ne.symm (localFaces i).1,
        Ne.symm (localFaces (finRotate k i)).1,Ne.symm (localFaces j).1,
        Ne.symm (localFaces (finRotate k j)).1]
    have nz : label P a≠O := (label_inj P).ne az
    have e := Finset.ext_iff.mp he (label P a)
    change (label P a∈({O,label P (v i),label P (v (finRotate k i))}:Finset _)) ↔
      (label P a∈({O,label P (v j),label P (v (finRotate k j))}:Finset _)) at e
    simpa only [Finset.mem_insert,Finset.mem_singleton,nz,false_or,(label_inj P).eq_iff] using e
  have interior : O∉unitBoundaryCells C.center := by
    have h := frame.label_mem (P.imageVertex (core z hz))
    change P.site (core z hz)∈C.centralBlock at h
    exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (C.centralCutData.interior (by
      change label P z∈C.centralBlock
      simpa only [label,dite_eq_left hz] using h))
  have card := DiskCovering.N25.Lower.Geometry.ClosedVoronoiStar.incident_face_card C.normalizedCover interior sites off
    (finRotate k) sep face order
  rw [Fintype.card_fin] at card
  have sp := DiskCovering.N25.Lower.Geometry.ClosedVoronoiStar.spoke_budget C.normalizedCover interior sites off (finRotate k) sep face order
    Residual.Capacity.upper_pos (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le
  have covered : Finset.univ.image incident=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ incInj,Finset.card_univ,Finset.card_univ,Fintype.card_fin,card]
  let e : Fin k ≃ IncidentFace C.center O := Equiv.ofBijective incident ⟨incInj,by
    intro target
    have htarget : target∈Finset.univ.image incident := by rw [covered]; exact Finset.mem_univ _
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp htarget
    exact ⟨i,hi⟩⟩
  have hr := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.phase_budget C.normalizedCover Residual.Capacity.upper_pos
    (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le O
  have hp := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.perimeter_budget C.normalizedCover Residual.Capacity.upper_pos
    (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le O (by rwa [card])
  have exactSum (f : IncidentFace C.center O → ℝ) : (∑ i,f (incident i))=∑ j,f j := Equiv.sum_comp e f
  refine ⟨by simpa only [angle,point,O,sites,Function.Embedding.coeFn_mk,Fintype.card_fin] using sp,?_,?_⟩
  · rw [←exactSum (fun i => Real.arcsin (oppositeLength i/(2*U))/Real.pi)] at hr
    simpa only [angle,DiskCovering.Geometry.Basic.TriangleChordAngles.phase,linked] using hr
  · rw [←exactSum oppositeLength,card] at hp
    simp only [linked] at hp
    have hu : 0<U := Residual.Capacity.upper_pos
    change (∑ i,length (vsub _ _)/(2*U))≤_
    rw [←Finset.sum_div]
    exact (div_le_iff₀ (by positivity : 0<2*U)).mpr (by linarith only [hp])

def hub17 : Fin 6 → Fin 10 := ![0,2,3,4,5,6]
def hub20 : Fin 7 → Fin 10 := ![0,2,3,4,5,6,7]
def corner17 : Fin 6 → Fin 10 := ![1,2,8,6,7,9]
def corner20 : Fin 5 → Fin 10 := ![1,2,8,7,9]

theorem row17 (key : P.row=17) (mark : P.repeats={0}) :
    Budgets P 8 hub17 ∧ Budgets P 0 corner17 := by
  have h : (true:Bool)=true → (0:Fin 8)∈P.repeats := fun _ => by rw [mark]; simp
  constructor
  · exact ring_budgets P (by decide) h (by rw [key]; decide +kernel)
  · exact ring_budgets P (by decide) h (by rw [key]; decide +kernel)

theorem row20 (key : P.row=20) : Budgets P 8 hub20 ∧ (P.repeats={0} → Budgets P 0 corner20) := by
  constructor
  · exact ring_budgets P (by decide) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel)
  · intro mark
    exact ring_budgets P (by decide) (d:=true) (fun _ => by rw [mark]; simp) (by rw [key]; decide +kernel)

section RadialTest

open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

private theorem opposite_disk {c : Point} {a r : ℝ} (_ha : 0≤a) (hr : 0≤r)
    (inside : ∀ p : Point,sqNorm p≤a^2 → sqDist p c≤r^2) : length c+a≤r := by
  by_cases hzero : length c=0
  · have norm0 : sqNorm c=0 := by rw [←length_sq,hzero]; norm_num
    have cz : c=(0,0) := by
      apply Prod.ext <;> dsimp [sqNorm] at norm0 ⊢
      · nlinarith [sq_nonneg c.2]
      · nlinarith [sq_nonneg c.1]
    have hp := inside (a,0) (by simp [sqNorm])
    rw [cz] at hp
    simp only [sqDist,sub_zero,sub_self,zero_pow (by decide : 2≠0),add_zero] at hp
    rw [hzero,zero_add]
    nlinarith
  · let p:=vsmul (-(a/length c)) c
    have normp : sqNorm p=a^2 := by
      dsimp only [p]
      rw [sqNorm_scale,←length_sq]
      field_simp [hzero]
    have dist : sqDist p c=(length c+a)^2 := by
      calc
        _ = (-(a/length c)-1)^2*sqNorm c := by dsimp [p,vsmul,sqDist,sqNorm]; ring
        _ = _ := by rw [←length_sq]; field_simp [hzero]; ring
    have hp:=inside p normp.le
    rw [dist] at hp
    nlinarith [length_nonneg c]

theorem shell_image : Finset.univ.image P.shell=C.centralShell := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
    exact C.centralBoundary.vertex_mem _
  · rw [frame.shell_card,Finset.card_image_of_injective _ P.shell_injective,Finset.card_univ,Fintype.card_fin]

theorem shell_or_hub (h16 : C.boundary.count=16) {p : Point} (inside : length p≤1-2*U) :
    sqDist p (C.center (P.site 8))≤ρ^2 ∨ ∃ i,sqDist p (C.center (P.shell i))≤ρ^2 := by
  have hu : 0<U := Residual.Capacity.upper_pos
  have radius : ρ<U := C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper
  have pd : inUnitDisk p := by
    have pq:=length_sq p
    have h1 : length p≤1 := by linarith
    have sq := mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+length p by linarith [length_nonneg p])
    change sqDist p (0,0)≤1
    simpa [sqNorm,sqDist] using (show sqNorm p≤1 by nlinarith only [pq,sq])
  obtain ⟨i,hi⟩:=C.cover.2 p pd
  have near:=length_le_radius_of_sqDist_le C.cover.1 hi
  have ti:=length_vsub_triangle (C.center i) p (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (C.center i) p] at ti
  by_cases ow : i∈unitBoundaryCells C.center
  · exact (by linarith only [boundary_center_far C.cover ow,ti,near,inside,radius] : False).elim
  by_cases hs : i∈shellSites C.center
  · right
    rw [←Classification.B16CoreActual.central_shell_eq C h16,←shell_image P] at hs
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hs
    exact ⟨j,hi⟩
  · have deep : i∈deepSites C.center := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr ow,hs⟩
    rw [Classification.B16CoreActual.deep_singleton C h16,Finset.mem_singleton] at deep
    left
    rwa [DiskCovering.N25.Lower.B16.Plane.Short.hub_site P,←deep]

theorem hub_eccentricity (h16 : C.boundary.count=16) : length (C.center (P.site 8))≤5*U-1 := by
  have hu : 0<U := Residual.Capacity.upper_pos
  have inner : 0≤1-4*U := by norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper]
  have radius : ρ<U := C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper
  have h := opposite_disk (c:=C.center (P.site 8)) inner C.cover.1 (by
    intro p hp
    have hp' := length_le_of_sq_le inner hp
    rcases shell_or_hub P h16 (show length p≤1-2*U by linarith only [hp',hu]) with sole|⟨j,other⟩
    · exact sole
    · have far:=shell_far C.cover (Finset.mem_inter.mp (C.centralBoundary.vertex_mem
          (frame.index (P.shellIndex j)))).2
      change 1-3*ρ≤length (C.center (P.shell j)) at far
      have close:=length_le_radius_of_sqDist_le C.cover.1 other
      have tri:=length_vsub_triangle (C.center (P.shell j)) p (0,0)
      rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (C.center (P.shell j)) p] at tri
      linarith only [hp',far,close,tri,radius])
  linarith only [h,radius]

theorem place_surj (t : ℝ) : Function.Surjective (place P t) := by
  intro q
  let r:=DiskCovering.Geometry.Basic.PrincipalAngleLift.turnRotation t
  let p:=DiskCovering.Geometry.Basic.OrthogonalPhase.reflected P.reversed (r.inverse.apply (vsmul U q))
  refine ⟨p,?_⟩
  have inv (v : Point) : DiskCovering.Geometry.Basic.OrthogonalPhase.reflected P.reversed (DiskCovering.Geometry.Basic.OrthogonalPhase.reflected P.reversed v)=v := by
    cases e : P.reversed <;> simp [DiskCovering.Geometry.Basic.OrthogonalPhase.reflected,DiskCovering.Geometry.Basic.OrthogonalPhase.reflect]
  have hu : U≠0 := ne_of_gt Residual.Capacity.upper_pos
  change vsmul (1/U) (r.apply (DiskCovering.Geometry.Basic.OrthogonalPhase.reflected P.reversed
    (DiskCovering.Geometry.Basic.OrthogonalPhase.reflected P.reversed (r.inverse.apply (vsmul U q)))))=q
  rw [inv,DiskCovering.Geometry.Basic.Rotation.apply_inverse]
  apply Prod.ext <;> dsimp only [vsmul] <;> field_simp [hu]

/-- Every probe through radius 1/U−2 is served by one of these very nine
centers in the same Cartesian frame as all shared face rods. -/
theorem normalized_test (h16 : C.boundary.count=16) (t : ℝ) (q : Point) (inside : length q≤1/U-2) :
    sqDist q (place P t (C.center (P.site 8)))≤1 ∨
    ∃ i,sqDist q (place P t (C.center (P.shell i)))≤1 := by
  have hu : 0<U := Residual.Capacity.upper_pos
  have radius : ρ<U := C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper
  obtain ⟨p,rfl⟩:=place_surj P t q
  rw [place_length] at inside
  have h := (div_le_iff₀ hu).mp inside
  have hi : 1/U*U=1 := by field_simp
  have original:=shell_or_hub P h16 (show length p≤1-2*U by linarith only [h,hi])
  have rod (v : Fin C.m) (d : sqDist p (C.center v)≤ρ^2) :
      sqDist (place P t p) (place P t (C.center v))≤1 := by
    rw [place_distance]
    apply (div_le_one (sq_pos_of_pos hu)).mpr
    nlinarith only [d,mul_nonneg (sub_nonneg.mpr radius.le) (add_nonneg hu.le C.cover.1)]
  rcases original with first|⟨i,hit⟩
  · exact Or.inl (rod _ first)
  · exact Or.inr ⟨i,rod _ hit⟩

end RadialTest

end DiskCovering.N25.Lower.B16.Plane.Faces
