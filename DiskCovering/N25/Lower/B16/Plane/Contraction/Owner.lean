module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Geometry

@[expose] public section

/-! The two marked exterior faces have one and the same original owner.
Its polar lift uses the gauge of the sixteen face endpoints. The integers
relating the five local principal angles follow from the entrance windows. -/
namespace DiskCovering.N25.Lower.B16.Plane.Contraction.Owner
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open DiskCovering.N25.Lower.B16.Plane.Entrance

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
  {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

def active (h : Fin 16) : Prop := h=0 ∨ h=1 ∨ h=2 ∨ h=14 ∨ h=15
instance (h : Fin 16) : Decidable (active h) := by
  dsimp only [active]; infer_instance
def wrap (h : Fin 16) : ℤ := if 8≤h.val then -1 else 0

noncomputable def located := place P H.frame.phase (C.center (C.boundary.owner (P.ownerIndex 0)))
noncomputable def endpt (h : Fin 16) := place P H.frame.phase (node P h.val)
noncomputable def radial := length (C.center (C.boundary.owner (P.ownerIndex 0)))/U
noncomputable def size (h : Fin 16) : ℝ := if h.val%2=0 then 2 else 1
noncomputable def cap (h : Fin 16) : ℝ :=
  if h.val%2=0 then DiskCovering.Energy.SupportCapacity.G U (P.arc 0)/2 else DiskCovering.Energy.SupportCapacity.D U (P.arc 0)/2

include H in
theorem arc_eq (paired : g≠.distinct) : P.arc 7=P.arc 0 := by
  have marked : (0:Fin 8)∈P.repeats := by
    rw [H.marked]
    cases g <;> first | decide | contradiction
  exact congrArg (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (C.boundary.owner_injective ((P.mem_repeats 0).mp marked))

theorem radial_window :
    1/U-1≤radial (P:=P) ∧ radialT U (P.arc 0)≤radial (P:=P) ∧ radial (P:=P)≤1/U := by
  have u : 0<U := Residual.Capacity.upper_pos
  have ends := boundary_arc_endpoint_bounds C.boundary (Classification.CapacityGeometry.cover_upper C) (P.ownerIndex 0)
  have rr := arc_center_norm (boundaryPoint_sqNorm _) ends.1 ends.2
  have lower : radialT U (P.arc 0)≤radial (P:=P) :=
    div_le_div_of_nonneg_right rr u.le
  have a := P.arc_physical 0
  have mono := radialT_monotoneOn u Residual.Capacity.upper_sq
    (show (0:ℝ)∈physicalDomain U from ⟨le_rfl,a.1.trans a.2⟩) a a.1
  have init : radialT U 0=1/U-1 := by
    simp only [radialT,outerRadius,radialRoot,mul_zero,Real.sin_zero,Real.cos_zero,
      zero_pow (by decide : 2≠0),sub_zero,Real.sqrt_sq u.le]
    field_simp [u.ne']
  rw [init] at mono
  have wall := C.normalizedCover.radial_wall (C.boundary.owner (P.ownerIndex 0))
  have upper : length (C.center (C.boundary.owner (P.ownerIndex 0)))≤1 := by
    nlinarith only [wall,sq_nonneg ρ,length_sq (C.center (C.boundary.owner (P.ownerIndex 0)))]
  exact ⟨mono.trans lower,lower,div_le_div_of_nonneg_right upper u.le⟩

theorem located_length : length (located H)=radial (P:=P) := place_length P _ _

theorem actual_distance (paired : g≠.distinct) (h : Fin 16) (selected : active h) :
    sqDist (located H) (endpt H h)≤(size h)^2 := by
  let o := C.boundary.owner (P.ownerIndex 0)
  have m : (0:Fin 8)∈P.repeats := by
    rw [H.marked]
    cases g <;> first | decide | contradiction
  have join : C.boundary.owner (P.ownerIndex 7)=o := (P.mem_repeats 0).mp m
  have near (j : Fin 8) (eqn : C.boundary.owner (P.ownerIndex j)=o) :
      sqDist (place P H.frame.phase (P.outside j).witness) (located H)≤1 :=
    H.frame.outer j o (by rw [P.outside_vertices,←eqn]; simp)
  have shell (j v : Fin 8) (same : C.boundary.owner (P.ownerIndex j)=o)
      (mem : P.shell v∈(P.outside j).val) :
      sqDist (located H) (place P H.frame.phase (C.center (P.shell v)))≤(2:ℝ)^2 := by
    let p := located H
    let q := place P H.frame.phase (C.center (P.shell v))
    have bound := edgeLength_le_of_common_disk (show (0:ℝ)≤1 by norm_num)
      (by simpa only [one_pow] using near j same)
      (by simpa only [one_pow] using H.frame.outer j (P.shell v) mem)
    have sq : (edgeLength p q)^2=sqDist p q := length_sq _
    have nn : 0≤edgeLength p q := length_nonneg _
    change sqDist p q≤_
    change edgeLength p q≤2*1 at bound
    exact sq ▸ (sq_le_sq₀ nn (by norm_num : (0:ℝ)≤2)).mpr (by linarith only [bound])
  rcases selected with rfl|rfl|rfl|rfl|rfl
  · exact shell 0 0 rfl (by rw [P.outside_vertices]; simp)
  · change sqDist (located H) (place P H.frame.phase (P.outside 0).witness)≤(1:ℝ)^2
    rw [sqDist_swap,one_pow]; exact near 0 rfl
  · exact shell 0 (nextShell 0) rfl (by rw [P.outside_vertices]; simp)
  · exact shell 7 7 join (by rw [P.outside_vertices]; simp)
  · change sqDist (located H) (place P H.frame.phase (P.outside 7).witness)≤(1:ℝ)^2
    rw [sqDist_swap,one_pow]; exact near 7 join

private theorem cap_eq (h : Fin 16) : cap (P:=P) h =
    Real.arcsin (size h/radialT U (P.arc 0))/(2*Real.pi) := by
  by_cases even : h.val%2=0
  all_goals
    simp [cap,size,even,DiskCovering.Energy.SupportCapacity.G,DiskCovering.Energy.SupportCapacity.D,basicCapacity,profile,
      DiskCovering.Energy.SupportCapacity.BasicKind.shift,DiskCovering.Energy.SupportCapacity.BasicKind.span]
    field_simp [Real.pi_ne_zero]

theorem actual_cap (paired : g≠.distinct) (h : Fin 16) (act : active h) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn (endpt H h) (located H)|≤cap (P:=P) h := by
  have large : 3 < radialT U (P.arc 0) :=
    (radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.arc_physical 0)).2.2.2.2
  have r : 0≤size h ∧ size h≤2 := by dsimp only [size]; split <;> norm_num
  have far : radialT U (P.arc 0)≤length (located H) := by
    rw [located_length]; exact (radial_window (P:=P)).2.1
  have bound := disk_center_view_bound r.1 (by linarith : size h<radialT U (P.arc 0)) far
    (actual_distance H paired h act)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.VectorAngle.angle_symm,cap_eq]
  exact bound

noncomputable def liftAt (h : Fin 16) : ℝ :=
  theta P g.gauge h.val+DiskCovering.Geometry.Basic.SignedAngle.turn (endpt H h) (located H)

theorem polarAt (h : Fin 16) :
    located H=polarPoint (length (located H)) (2*Real.pi*liftAt H h) := by
  have rep : endpt H h=polarPoint (length (endpt H h)) (2*Real.pi*theta P g.gauge h.val) := by
    simpa only [endpt,place_length] using H.frame.polar h
  have pos : 0<length (endpt H h) := by
    rw [endpt,place_length]
    exact div_pos (node_positive P h.val) Residual.Capacity.upper_pos
  have formula := DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q:=located H) pos rep
  have eqn : 2*Real.pi*liftAt H h=2*Real.pi*theta P g.gauge h.val+
      DiskCovering.Geometry.Basic.SignedAngle.value (endpt H h) (located H) := by
    dsimp only [liftAt,DiskCovering.Geometry.Basic.SignedAngle.turn]
    field_simp [Real.pi_ne_zero]
  simpa only [eqn] using formula

include H in
private theorem guard (h : Fin 16) (a : active h) :
    -(1:ℝ)/4≤theta P g.gauge h.val+(wrap h:ℝ) ∧
    theta P g.gauge h.val+(wrap h:ℝ)≤1/4 := by
  have finite (f : Family) : ∀ j : Fin 16,active j →
      -(1:ℚ)/4≤(f.window j).1+(wrap j:ℚ) ∧ (f.window j).2+(wrap j:ℚ)≤1/4 := by
    cases f <;> decide +kernel
  have x := H.inside h
  have lo : -(1:ℝ)/4≤((g.window h).1:ℝ)+(wrap h:ℝ) := by exact_mod_cast (finite g h a).1
  have hi : ((g.window h).2:ℝ)+(wrap h:ℝ)≤1/4 := by
    have h' := Rat.cast_le (K := ℝ).mpr (finite g h a).2
    push_cast at h'
    exact h'
  exact ⟨by linarith only [lo,x.1],by linarith only [hi,x.2]⟩

noncomputable def zeta := liftAt H 1

theorem polar : located H=polarPoint (radial (P:=P)) (2*Real.pi*zeta H) := by
  simpa only [located_length,zeta] using polarAt H 1

theorem calibrated_turn (paired : g≠.distinct) (h : Fin 16) (a : active h) :
    zeta H-(theta P g.gauge h.val+(wrap h:ℝ))=DiskCovering.Geometry.Basic.SignedAngle.turn (endpt H h) (located H) := by
  have small (j : Fin 16) (b : active j) : |DiskCovering.Geometry.Basic.SignedAngle.turn (endpt H j) (located H)|≤1/4 := by
    have bound := actual_cap H paired j b
    rw [cap_eq] at bound
    apply bound.trans
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
    linarith only [Real.arcsin_le_pi_div_two (size j/radialT U (P.arc 0))]
  have one : active 1 := Or.inr (Or.inl rfl)
  have first (f : Family) : -(1:ℚ)/8≤(f.window 1).1 ∧ (f.window 1).2≤1/8 := by
    cases f <;> decide +kernel
  have lo : -(1:ℝ)/8≤((g.window 1).1:ℝ) := by exact_mod_cast (first g).1
  have hi : ((g.window 1).2:ℝ)≤1/8 := by
    have h' := Rat.cast_le (K := ℝ).mpr (first g).2
    push_cast at h'
    exact h'
  have box := H.inside 1
  have base := abs_le.mp (small 1 one)
  have ray := abs_le.mp (small h a)
  have ends := guard H h a
  have large : 3 < radialT U (P.arc 0) :=
    (radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.arc_physical 0)).2.2.2.2
  have pos : 0<length (located H) := by
    rw [located_length]; linarith only [large,(radial_window (P:=P)).2.1]
  obtain ⟨k,hk⟩ := DiskCovering.Geometry.Basic.PrincipalAngleLift.polar_phase_difference_integer pos (polarAt H 1) (polarAt H h)
  dsimp only [liftAt] at hk
  have kb : (-1:ℝ)<((k-wrap h:ℤ):ℝ) ∧ ((k-wrap h:ℤ):ℝ)<1 := by
    push_cast
    constructor <;> linarith only [hk,lo,hi,box.1,box.2,base.1,base.2,ray.1,ray.2,ends.1,ends.2]
  have kl : (-1:ℤ)<k-wrap h := by exact_mod_cast kb.1
  have ku : k-wrap h<1 := by exact_mod_cast kb.2
  have eqn : k=wrap h := by omega
  have delta : zeta H-(theta P g.gauge h.val+(wrap h:ℝ))=DiskCovering.Geometry.Basic.SignedAngle.turn (endpt H h) (located H) := by
    rw [eqn] at hk
    dsimp only [zeta,liftAt]; linarith only [hk]
  exact delta

theorem calibrated (paired : g≠.distinct) (h : Fin 16) (a : active h) :
    |zeta H-(theta P g.gauge h.val+(wrap h:ℝ))|≤cap (P:=P) h := by
  rw [calibrated_turn H paired h a]
  exact actual_cap H paired h a

end DiskCovering.N25.Lower.B16.Plane.Contraction.Owner
