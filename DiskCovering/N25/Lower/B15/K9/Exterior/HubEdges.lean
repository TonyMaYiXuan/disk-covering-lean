module

public import DiskCovering.N25.Lower.B15.K9.Exterior.HubLengths

@[expose] public section

/-! The normalized length in each E price and in the projected endpoint
price is precisely the same summand used in the seven-face perimeter. -/
namespace DiskCovering.N25.B15.NineExterior.HubEdges
open Classification AngularFrame HubLengths SupportCapacityGeometry CentralPatchBoundary UnitDiskVoronoi Pocket
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (m : Map)
local notation "U" => Residual.Capacity.upper

private theorem raw_price (v : Fin 9) (k : Fin 27) :
    let a := C.center (RimTurns.shell C D P v)
    let b := C.center (RimTurns.shell C D P (nextShell v))
    RimTurns.x C D P v+RimTurns.y C D P v+((B16.EdgeEnvelope.entry k).p:ℝ)*RimTurns.arc C D P v-
      ((B16.EdgeEnvelope.entry k).m:ℝ)*(edgeLength a b/(2*U))≤((B16.EdgeEnvelope.entry k).b:ℝ) := by
  dsimp only
  let f := RimTurns.face C D P v
  have hm : RimTurns.shell C D P v∈f.val := by rw [show f=RimTurns.face C D P v from rfl,RimTurns.outside]; simp
  have hn : RimTurns.shell C D P (nextShell v)∈f.val := by rw [show f=RimTurns.face C D P v from rfl,RimTurns.outside]; simp
  let a := C.center (RimTurns.shell C D P v)
  let b := C.center (RimTurns.shell C D P (nextShell v))
  have box := normalizedLength_mem Residual.Capacity.upper_pos
    (f.witness_rod (CapacityGeometry.cover_upper C) C.general_position.no_three hm)
    (f.witness_rod (CapacityGeometry.cover_upper C) C.general_position.no_three hn)
  have cap := boundary_face_capacity C.boundary C.normalizedCover (CapacityGeometry.radius_lt_half C)
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (RimTurns.owner C D P v) f (by rw [show f=RimTurns.face C D P v from rfl,RimTurns.outside]; simp) _ _ hm hn .E
  let X := normalizedLength U a b/2
  have line := (B16.EdgeEnvelope.entry k).sound (B16.EdgeEnvelope.checked k) (RimTurns.arc_physical C D P v)
    (x:=X) (show X∈Set.Icc (0:ℝ) 1 from ⟨by dsimp [X]; linarith [box.1],by dsimp [X]; linarith [box.2]⟩)
  rw [show 2*X=normalizedLength U a b by dsimp [X]; ring] at line
  have turn := (le_abs_self (RimTurns.side C D P v (nextShell v))).trans_eq (SignedAngle.abs_turn _ _)
  rw [←RimTurns.edge_sum] at turn
  have combined := (turn.trans cap).trans line
  have ident : X=edgeLength a b/(2*U) := by dsimp [X,normalizedLength]; ring
  rw [ident] at combined
  linarith only [combined]

theorem supported (s : Fin 9) (j : Fin 7) (k : Fin 27) (head : ring j=s)
    (endp : ring (next j)=nextShell s) :
    AngularFrame.step C D P m (2*s.val)+AngularFrame.step C D P m (2*s.val+1)+
      ((B16.EdgeEnvelope.entry k).p:ℝ)*AngularFrame.arc C D P m s-((B16.EdgeEnvelope.entry k).m:ℝ)*x C D P m j≤
      ((B16.EdgeEnvelope.entry k).b:ℝ) := by
  have line := raw_price C D P (atEdge m s) k
  have a := AngularFrame.side C D P m s true
  have b := AngularFrame.side C D P m s false
  have ends : nextShell (atEdge m s)=if m.reversed then Relabel.rim m s else Relabel.rim m (nextShell s) := by
    apply Fin.ext
    have := s.isLt
    have := m.shift.isLt
    cases rev : m.reversed <;> simp [atEdge,Relabel.edgeLabel,nextShell,Relabel.rim,BoundaryPhase.CyclicMap.index,rev] <;> omega
  rw [HubLengths.x,head,endp]
  cases rev : m.reversed
  · simp only [rev,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at a b ends
    rw [a,b]
    rw [ends] at line
    simpa only [AngularFrame.arc,atEdge,Relabel.edgeLabel,rev,Bool.false_eq_true,ite_false,site] using line
  · simp only [rev,ite_true,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,Nat.add_zero] at a b ends
    rw [a,b]
    rw [ends] at line
    have swap : edgeLength (C.center (site C D P m s)) (C.center (site C D P m (nextShell s)))=
      edgeLength (C.center (RimTurns.shell C D P (atEdge m s))) (C.center (site C D P m s)) := by
      simp only [atEdge,Relabel.edgeLabel,rev,ite_true,site,edgeLength]
      exact length_vsub_swap _ _
    rw [swap,AngularFrame.arc]
    linarith only [line]

private theorem asin_shrink {t x : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hx : x∈Set.Icc (0:ℝ) 1) :
    Real.arcsin (x*t)≤x*Real.arcsin t := by
  let v := Real.arcsin t
  have dom : v∈Set.Icc (0:ℝ) Real.pi := ⟨Real.arcsin_nonneg.mpr ht.1,by dsimp [v]; linarith [Real.arcsin_le_pi_div_two t,Real.pi_pos]⟩
  have lo : x*v≥0 := mul_nonneg hx.1 dom.1
  have hi : x*v≤Real.pi/2 := (mul_le_of_le_one_left dom.1 hx.2).trans (Real.arcsin_le_pi_div_two t)
  have q := FiniteWheelArea.sin_concaveOn.2
    (show (0:ℝ)∈Set.Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) dom
    (sub_nonneg.mpr hx.2) hx.1 (show 1-x+x=1 by ring)
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add] at q
  rw [show Real.sin v=t from Real.sin_arcsin (by linarith [ht.1]) ht.2] at q
  exact (Real.arcsin_le_arcsin q).trans_eq (Real.arcsin_sin (by linarith [Real.pi_pos]) hi)

theorem scaled_chord (z : Present C D P m) (f : folds (NineCore.Actual.actualFaces C D P) (beginning m 0 3) 0 3 6=true) :
    AngularFrame.run C D P m 0 0 6≤x C D P m 0 *
      ((Real.arcsin (1/EndpointCaps.radius C D P (Relabel.rim m 0))/Real.pi+
        Real.arcsin (1/EndpointCaps.radius C D P (Relabel.rim m 3))/Real.pi)/2) := by
  let p := C.center (site C D P m 0)
  let q := C.center (site C D P m 3)
  let X := x C D P m 0
  have Xid : X=edgeLength p q/(2*U) := rfl
  have Xb := x_box C D P m z 0
  have hu := Residual.Capacity.upper_pos
  have hp := RimTurns.shell_far C D P (Relabel.rim m 0)
  have hq := RimTurns.shell_far C D P (Relabel.rim m 3)
  have dl : edgeLength p q/2≤U := by
    have h : edgeLength p q/(2*U)≤1 := Xb.2
    have hh := (div_le_one (by positivity : 0<2*U)).mp h
    linarith only [hh]
  have tr := angle_le_of_asymmetric_lower (hu.trans hp) (hu.trans hq) le_rfl le_rfl
    (show edgeLength p q/2≤length p by linarith only [dl,hp])
    (show edgeLength p q/2≤length q by linarith only [dl,hq])
  have cap (R : ℝ) (hr : U<R) : Real.arcsin ((edgeLength p q/2)/R)≤X*Real.arcsin (1/(R/U)) := by
    have hR := hu.trans hr
    have same : X*(1/(R/U))=(edgeLength p q/2)/R := by rw [Xid]; field_simp [hu.ne',hR.ne']
    rw [←same]
    apply asin_shrink _ Xb
    rw [show (1:ℝ)/(R/U)=U/R by field_simp [hu.ne',hR.ne']]
    exact ⟨div_nonneg hu.le hR.le,(div_le_one hR).mpr hr.le⟩
  have ge := tr.trans (add_le_add (cap _ hp) (cap _ hq))
  have path := AngularFrame.step_interval C D P m 0 3 0 (by decide) (by decide)
  simp only [Nat.mul_zero,Nat.sub_zero,AngularFrame.prefix_run] at path
  have fold := triangulated C D P (beginning m 0 3) 6 0 3 f
  rw [show Pocket.prefix C D P (beginning m 0 3) 0=0 by simp [Pocket.prefix],sub_zero] at fold
  have absPath : |AngularFrame.run C D P m 0 0 6|=VectorAngle.angle p q/(2*Real.pi) := by
    rw [path,fold,AngularFrame.first_point,AngularFrame.last_point m 0 3 (by decide),RimTurns.side,SignedAngle.abs_turn]
    cases hr : m.reversed
    · rfl
    · change VectorAngle.angle q p/(2*Real.pi)=_; rw [VectorAngle.angle_symm]
  have norm := div_le_div_of_nonneg_right ge (by positivity : 0≤2*Real.pi)
  have ub := (le_abs_self _).trans (absPath.le.trans norm)
  exact ub.trans_eq (by dsimp only [X,EndpointCaps.radius]; ring)

theorem projected (z : Present C D P m) {spec : AngularRoles.Spec} (S : AngularRoles.Domain C D P m spec)
    (fold : ((0:Fin 9),(3:Nat))∈spec.chords) (l r : Bool) (k : Fin 16) :
    let e := EndpointCaps.profile k
    let a := AngularFrame.arc C D P m (AngularPatch.incident 0 l)+AngularFrame.arc C D P m (AngularPatch.incident 3 r)
    let g := EndpointCaps.tip C D P m 0 l+EndpointCaps.tip C D P m 3 r
    AngularFrame.run C D P m 0 0 6+((e.arcPrice:ℝ)/2)*a+((e.turnPrice:ℝ)/2)*g+
      ((e.limit:ℝ)-(e.upper:ℝ))*x C D P m 0≤(e.limit:ℝ) := by
  let e := EndpointCaps.profile k
  let weight (j : Fin 9) (b : Bool) := (e.arcPrice:ℝ)*AngularFrame.arc C D P m (AngularPatch.incident j b)+
    (e.turnPrice:ℝ)*|EndpointCaps.tip C D P m j b|
  have p0 := EndpointCaps.endpoint_price C D P m k 0 l
  have p1 := EndpointCaps.endpoint_price C D P m k 3 r
  have lim (j : Fin 9) (b : Bool) : weight j b≤(e.limit:ℝ) := by
    have h := (EndpointCaps.raw_facts C D P (Relabel.rim m j) (AngularFrame.near m b)).2.2.2.1
    dsimp only [weight]
    rw [EndpointCaps.abs_tip,AngularFrame.arc,AngularFrame.incident_edge]
    exact EndpointCaps.profile_limit k (RimTurns.arc_physical C D P _) h
  have xa := x_box C D P m z 0
  have pay := scaled_chord C D P m z (S.chord (0,3) fold)
  have u := mul_le_mul_of_nonneg_left (add_le_add p0 p1) xa.1
  have v := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xa.2)
    (sub_nonpos.mpr (add_le_add (lim 0 l) (lim 3 r)))
  have sign : (0:ℝ)≤(e.turnPrice:ℝ) := by
    have chk := EndpointCaps.profile_check k
    simp only [B16.LensEnvelope.Source.check,Bool.and_eq_true] at chk
    exact_mod_cast (of_decide_eq_true chk.1).2.1
  have uu := mul_le_mul_of_nonneg_left (le_abs_self (EndpointCaps.tip C D P m 0 l)) sign
  have vv := mul_le_mul_of_nonneg_left (le_abs_self (EndpointCaps.tip C D P m 3 r)) sign
  dsimp only [weight] at v
  dsimp only
  nlinarith only [pay,u,v,uu,vv]

end
end DiskCovering.N25.B15.NineExterior.HubEdges
