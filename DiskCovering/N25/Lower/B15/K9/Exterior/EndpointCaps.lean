module

public import DiskCovering.N25.Lower.B15.K9.Exterior.AngularRoles
public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Catalog

@[expose] public section

/-! Both incident OSS witnesses at each end of a pocket use the same
normalized endpoint radius and the same two original responsibility shares. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Pocket DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
local notation "U" => Residual.Capacity.upper

def radius (i : Fin 9) := length (C.center (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P i))/U

theorem raw_facts (i : Fin 9) (b : Bool) :
    let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.arc C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident i b)
    let g := |DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incoming C D P i b|
    DiskCovering.N25.Lower.Energy.RadialLens.Physical U a g ∧ DiskCovering.N25.Lower.Energy.RadialLens.obstruction U a g≤radius C D P i ∧
      1<radius C D P i ∧ g≤DiskCovering.Energy.SupportCapacity.F U a/2 ∧ g≤1/12 := by
  let edge := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident i b
  have h := DiskCovering.N25.Lower.Geometry.RadialLensGeometry.outside_face_absolute C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.owner C D P edge) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.face C D P edge)
    (by rw [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.outside]; simp) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P i) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.in_face C D P i b)
  have he : |DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incoming C D P i b|=viewShare (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.face C D P edge).witness
      (C.center (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P i)) := by rw [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incoming_eq,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]; rfl
  rw [←he] at h
  have pos : 1<radius C D P i := (lt_div_iff₀ Residual.Capacity.upper_pos).mpr
    (by simpa using DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell_far C D P i)
  have view := boundary_face_half_F C.boundary C.normalizedCover (Classification.CapacityGeometry.radius_lt_half C)
    (Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.owner C D P edge) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.face C D P edge) (by rw [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.outside]; simp)
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P i) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.in_face C D P i b)
  rw [←he] at view
  have hc : DiskCovering.Energy.SupportCapacity.F U (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.arc C D P edge)≤
      ((75789/500000 : ℚ):ℝ)-((0:ℚ):ℝ)*DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.arc C D P edge :=
    Classification.B16CandidateSource.CatalogPlacement.envelope_line 0 (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.arc_physical C D P edge)
  norm_num at hc
  exact ⟨h.1,h.2,pos,view,by linarith only [view,hc]⟩

theorem chord_turn {i j : Fin 9}
    (edge : VoronoiAdjacent C.center (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P i) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P j)) :
    |DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.side C D P i j|≤(Real.arcsin (1/radius C D P i)/Real.pi+
      Real.arcsin (1/radius C D P j)/Real.pi)/2 := by
  let p := C.center (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P i)
  let q := C.center (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P j)
  have a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell_far C D P i
  have b := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell_far C D P j
  have hu : 0<U := Residual.Capacity.upper_pos
  obtain ⟨_,w,hp,hq⟩ := edge
  have len : edgeLength p q≤2*U := edgeLength_le_of_common_disk hu.le
    (cell_distance_le (Classification.CapacityGeometry.cover_upper C) hp) (cell_distance_le (Classification.CapacityGeometry.cover_upper C) hq)
  have turn := angle_le_of_asymmetric_lower (hu.trans a) (hu.trans b) le_rfl le_rfl
    (show edgeLength p q/2≤length p by linarith) (show edgeLength p q/2≤length q by linarith)
  have bound (s : ℝ) (hs : 0<s) : Real.arcsin ((edgeLength p q/2)/s) ≤ Real.arcsin (1/(s/U)) := by
    apply Real.arcsin_le_arcsin
    rw [show (1:ℝ)/(s/U)=U/s by field_simp [hu.ne',hs.ne']]
    exact div_le_div_of_nonneg_right (by linarith only [len]) hs.le
  have h := div_le_div_of_nonneg_right (turn.trans (add_le_add (bound _ (hu.trans a)) (bound _ (hu.trans b))))
    (show 0≤2*Real.pi by positivity)
  rw [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.side,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  dsimp only [radius]
  have h1 : (Real.arcsin (1/(length p/U))+Real.arcsin (1/(length q/U)))/(2*Real.pi) =
      (Real.arcsin (1/(length p/U))/Real.pi+Real.arcsin (1/(length q/U))/Real.pi)/2 := by
    ring
  dsimp only [p,q] at h1
  linarith only [h,h1]

def tip (m : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.Map) (i : Fin 9) (b : Bool) :=
  if b then DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m (2*(prevShell i).val+1) else DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m (2*i.val)

theorem abs_tip (m : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.Map) (i : Fin 9) (b : Bool) :
    |tip C D P m i b|=|DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incoming C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.near m b)| := by
  have eqn : |tip C D P m i b|=|DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.inStep C D P m i b| := by
    cases b <;> simp [tip,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.inStep]
  rw [eqn,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.inStep_eq]
  cases m.reversed <;> simp

theorem framed_turn (m : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.Map) (s : Fin 9) (n : Nat) (lo : 2≤n) (hi : n≤7)
    (f : folds (Core.NineCore.Actual.actualFaces C D P) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.beginning m s n) 0 n 6=true) :
    |DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m s 0 (2*n)|≤(Real.arcsin (1/radius C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m s))/Real.pi+
      Real.arcsin (1/radius C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m (atStep s n)))/Real.pi)/2 := by
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.beginning m s n
  have ran := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step_interval C D P m s n 0 (by omega) (by omega)
  simp only [Nat.mul_zero,Nat.sub_zero,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.prefix_run] at ran
  have head : «prefix» C D P a 0=0 := by simp [«prefix»]
  have fold := triangulated C D P a 6 0 n f
  rw [head,sub_zero] at fold
  rw [ran,fold]
  have paid := chord_turn C D P (closing_edge C D P lo hi f)
  rw [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.first_point,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.last_point m s n (by omega)] at paid ⊢
  cases hr : m.reversed
  · simpa only [hr,Bool.false_eq_true,ite_false] using paid
  · simpa only [hr,ite_true,add_comm] using paid

def profile (k : Fin 16) : B16.LensEnvelope.Source :=
  if h : k.val<7 then B16.LensEnvelope.entry ⟨k.val,h⟩
  else LensPrices.NineExterior.entry ⟨k.val-7,by have := k.isLt; omega⟩

theorem profile_check (k : Fin 16) : (profile k).check=true := by
  rw [profile]
  split
  · exact B16.LensEnvelope.checked _
  · exact LensPrices.NineExterior.checked _

theorem profile_limit (k : Fin 16) {a g : ℝ} (phys : a∈DiskCovering.Energy.SupportCapacity.physicalDomain U)
    (hg : g≤DiskCovering.Energy.SupportCapacity.F U a/2) :
    ((profile k).arcPrice:ℝ)*a+((profile k).turnPrice:ℝ)*g≤((profile k).limit:ℝ) := by
  simp only [profile]
  split
  · exact B16.LensEnvelope.projected_limit_of _ phys hg
  · exact LensPrices.NineExterior.limit_of _ phys hg

theorem endpoint_price (m : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.Map) (k : Fin 16) (i : Fin 9) (b : Bool) :
    Real.arcsin (1/radius C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i))/Real.pi ≤ ((profile k).upper:ℝ)-
      (((profile k).arcPrice:ℝ)*DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident i b)+
       ((profile k).turnPrice:ℝ)*|tip C D P m i b|) := by
  let i' := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i
  let b' := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.near m b
  obtain ⟨phys,low,far,lim,gBox⟩ := raw_facts C D P i' b'
  rw [abs_tip,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.incident_edge]
  apply (profile k).sound (profile_check k) phys
    (by rw [show (B16.LensEnvelope.B : ℝ) = 1 / 12 by norm_num [B16.LensEnvelope.B],abs_abs]; exact gBox)
    low far (abs_nonneg _)
  exact profile_limit k
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.arc_physical C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident i' b')) lim

theorem paid {spec : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles.Spec} (m : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.Map) (domain : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles.Domain C D P m spec)
    (s : Fin 9) (n : Nat) (lo : 2≤n) (hi : n≤7) (f : (s,n)∈spec.chords)
    (l r : Bool) (k : Fin 16) :
    let j := atStep s n
    let e := profile k
    DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m s 0 (2*n)+((e.arcPrice:ℝ)/2)*
      (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident s l)+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident j r))+
      ((e.turnPrice:ℝ)/2)*(tip C D P m s l+tip C D P m j r) ≤ (e.upper:ℝ) := by
  let j := atStep s n
  have turn := (le_abs_self _).trans (framed_turn C D P m s n lo hi (domain.chord (s,n) f))
  have first := endpoint_price C D P m k s l
  have last := endpoint_price C D P m k j r
  have pos : (0:ℝ)≤((profile k).turnPrice:ℝ) := by
    have chk := profile_check k
    simp only [B16.LensEnvelope.Source.check,Bool.and_eq_true] at chk
    exact_mod_cast (of_decide_eq_true chk.1).2.1
  have a := mul_le_mul_of_nonneg_left (le_abs_self (tip C D P m s l)) pos
  have b := mul_le_mul_of_nonneg_left (le_abs_self (tip C D P m j r)) pos
  dsimp only
  nlinarith only [turn,first,last,a,b]

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps
