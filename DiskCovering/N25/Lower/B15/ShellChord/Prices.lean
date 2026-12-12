module

public import DiskCovering.N25.Lower.B15.ShellChord.Frame

@[expose] public section

/-! Halfstep caps and endpoint prices evaluated on the actual eight-shell
frame. Only its genuine three-shell ear is used in short-chord inequalities. -/
namespace DiskCovering.N25.Lower.B15.ShellChord.Frame
open DiskCovering.Geometry.Basic (dot length)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi Classification.B16CandidateSource DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)

private theorem next_previous (i : Fin 8) : nextShell (previousShell i)=i := by
  apply Fin.ext
  change ((i.val+7)%8+1)%8=i.val
  have := i.isLt
  omega

private theorem F_coarse (a : ℝ) (ha : a∈physicalDomain Residual.Capacity.upper) :
    F Residual.Capacity.upper a ≤ 19/125 := by
  calc
    _ ≤ ((75789/500000 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 0 ha
    _ ≤ _ := by norm_num

theorem C_coarse (a : ℝ) (ha : a∈physicalDomain Residual.Capacity.upper) :
    DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper a ≤ 37/100 := by
  calc
    _ ≤ ((369227/1000000 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)*a := Classification.B16CandidateSource.CatalogPlacement.envelope_line 16 ha
    _ ≤ _ := by norm_num

theorem arc_physical (i : Fin 8) :
    (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i)∈physicalDomain Residual.Capacity.upper :=
  (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (Classification.CapacityGeometry.radius_lt_half C)
    (Classification.CapacityGeometry.cover_upper C) (P.ownerIndex i)

noncomputable def A (i : Fin 8) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (P.outside i).witness

noncomputable def B (i : Fin 8) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell (nextShell i)))

theorem caps (i : Fin 8) : |P.A i|≤19/250 ∧ |P.B i|≤19/250 := by
  have hF := F_coarse _ (P.arc_physical i)
  have ha := P.halfstep_cap i (v:=P.shell i) (by rw [P.outside_vertices]; simp)
  have hb := P.halfstep_cap i (v:=P.shell (nextShell i)) (by rw [P.outside_vertices]; simp)
  have he : |P.A i|=|DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell i))| := by
    rw [A,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
  rw [he]
  change _ ∧ |DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell (nextShell i)))|≤_
  constructor <;> linarith

noncomputable def arc (i : Fin 8) : ℝ := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i)
noncomputable def orientation : ℝ := if P.reversed then -1 else 1
noncomputable def X (i : Fin 8) : ℝ := P.orientation*P.A i
noncomputable def Y (i : Fin 8) : ℝ := P.orientation*P.B i

theorem abs_oriented (x : ℝ) : |P.orientation*x|=|x| := by
  cases h : P.reversed <;> simp [orientation,h]

theorem half_caps (i : Fin 8) :
    |P.X i|≤F Residual.Capacity.upper (P.arc i)/2 ∧
      |P.Y i|≤F Residual.Capacity.upper (P.arc i)/2 := by
  have ha := P.halfstep_cap i (v:=P.shell i) (by rw [P.outside_vertices]; simp)
  have hb := P.halfstep_cap i (v:=P.shell (nextShell i)) (by rw [P.outside_vertices]; simp)
  have he : |P.A i|=|DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell i))| := by
    rw [A,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
  rw [X,Y,P.abs_oriented,P.abs_oriented,he]
  exact ⟨ha,hb⟩

theorem xy_winding : (∑ i : Fin 8, (P.X i + P.Y i))=1 := by
  simpa only [X,Y,orientation,A,B,←mul_add] using P.winding_one

theorem arc_box (i : Fin 8) : 0≤P.arc i ∧ P.arc i≤768676/10000000 := by
  have hmax := Residual.CentralSevenCapacity.maxArc_le
  norm_num [Residual.CapacityWheel.arcCap, Classification.AngularCaps.cap] at hmax ⊢
  exact ⟨(P.arc_physical i).1,(P.arc_physical i).2.trans hmax⟩

def Ear (i : Fin 8) : Prop :=
  {P.shell i,P.shell (nextShell i),P.shell (nextShell (nextShell i))}∈voronoiFaces C.center

theorem ear_face (i : Fin 8) (h : P.Ear i) : ∃ f : VoronoiFace C.center,
    f.val={P.shell i,P.shell (nextShell i),P.shell (nextShell (nextShell i))} :=
  ⟨⟨_,h⟩,rfl⟩

private theorem ear_turn_add (i : Fin 8) (h : P.Ear i) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i)))+
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell (nextShell i))) (C.center (P.shell (nextShell (nextShell i))))=
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell (nextShell i)))) := by
  obtain ⟨f,hf⟩ := P.ear_face i h
  have pos (t : Fin 8) (ht : P.shell t∈f.val) : 0<dot f.witness (C.center (P.shell t)) :=
    DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk Residual.Capacity.upper_pos.le
      (P.shell_far t (v:=P.shell t) (by rw [P.outside_vertices]; simp))
      ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three ht)
  apply DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane (pos _ (by rw [hf]; simp))
    (pos _ (by rw [hf]; simp)) (pos _ (by rw [hf]; simp))

def incident (i : Fin 8) (before : Bool) : Fin 8 :=
  if before then previousShell i else i

noncomputable def incoming (i : Fin 8) (before : Bool) : ℝ :=
  if before then P.Y (previousShell i) else -P.X i

noncomputable def earPath (i : Fin 8) : ℝ :=
  P.X i+P.Y i+(P.X (nextShell i)+P.Y (nextShell i))

private theorem incident_side (i : Fin 8) (b : Bool) :
    i=incident i b ∨ i=nextShell (incident i b) := by
  cases b <;> simp [incident,next_previous]

private theorem incident_mem (i : Fin 8) (b : Bool) :
    P.shell i∈(P.outside (incident i b)).val := by
  rw [P.outside_vertices]
  rcases incident_side i b with hi | hi <;> simp [←hi]

private theorem witness_far (i : Fin 8) : Residual.Capacity.upper < length (P.outside i).witness := by
  have ht := (radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (P.arc_physical i)).2.2.2.2
  have hw := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_witness_radial C.boundary
    (Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
    (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp)
  nlinarith only [hw,mul_pos Residual.Capacity.upper_pos (show 0<
    radialT Residual.Capacity.upper ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i))-2 by linarith)]

private theorem rod_reverse (i : Fin 8) (v : Fin C.m) (hv : v∈(P.outside i).val) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center v) (P.outside i).witness =
      -DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center v) :=
  DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_common_witness Residual.Capacity.upper_pos.le
    (P.shell_far i hv) (P.witness_far i)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three hv)
    (by simp [sqDist]; positivity)

private theorem incoming_eq (i : Fin 8) (b : Bool) :
    P.incoming i b = P.orientation*
      DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside (incident i b)).witness (C.center (P.shell i)) := by
  cases b with
  | false =>
    simp only [incoming,incident,Bool.false_eq_true,ite_false,X,A]
    rw [P.rod_reverse i (P.shell i) (by rw [P.outside_vertices]; simp)]
    ring
  | true => simp only [incoming,incident,ite_true,Y,B,next_previous]

private theorem outgoing_eq (i : Fin 8) (b : Bool) :
    -P.incoming i b = P.orientation*
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (P.outside (incident i b)).witness := by
  rw [P.incoming_eq,P.rod_reverse _ _ (P.incident_mem i b)]
  ring

private theorem ear_path_eq (i : Fin 8) (he : P.Ear i) :
    P.earPath i=P.orientation*DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i))
      (C.center (P.shell (nextShell (nextShell i)))) := by
  have ht := P.ear_turn_add i he
  change P.orientation*P.A i+P.orientation*P.B i+
    (P.orientation*P.A (nextShell i)+P.orientation*P.B (nextShell i))=_
  dsimp only [A, B]
  rw [←mul_add,←mul_add,←mul_add,P.halfsteps_eq,P.halfsteps_eq,ht]

private theorem ear_edge (i : Fin 8) (he : P.Ear i) :
    VoronoiAdjacent C.center (P.shell i) (P.shell (nextShell (nextShell i))) := by
  obtain ⟨f,hf⟩ := P.ear_face i he
  have hn : i≠nextShell (nextShell i) := by
    have := i.isLt
    intro h
    have hv := congrArg Fin.val h
    dsimp only [nextShell, Fin.val_mk] at hv
    omega
  exact ⟨P.shell_injective.ne hn,f.witness,
    f.witness_mem C.general_position.no_three _ (by rw [hf]; simp),
    f.witness_mem C.general_position.no_three _ (by rw [hf]; simp)⟩

theorem ear_caps (i : Fin 8) (he : P.Ear i) (l r : Bool) :
    let j := nextShell (nextShell i)
    let a := P.arc (incident i l)
    let b := P.arc (incident j r)
    |P.earPath i|≤(H Residual.Capacity.upper a+H Residual.Capacity.upper b)/2 ∧
    |P.incoming i l+P.earPath i-P.incoming j r|≤
      (DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper a+DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper b)/2 := by
  let j := nextShell (nextShell i)
  let f := P.outside (incident i l)
  let g := P.outside (incident j r)
  let u := P.ownerIndex (incident i l)
  let v := P.ownerIndex (incident j r)
  have hu : C.boundary.owner u∈f.val := by dsimp only [f,u]; rw [P.outside_vertices]; simp
  have hv : C.boundary.owner v∈g.val := by dsimp only [g,v]; rw [P.outside_vertices]; simp
  have hi : P.shell i∈f.val := P.incident_mem i l
  have hj : P.shell j∈g.val := P.incident_mem j r
  have edge := P.ear_edge i he
  have hH := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_chord_basic_H C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v _ _
    (P.owner_adj _ (incident_side i l)) (P.owner_adj _ (incident_side j r)) edge
  have hC := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_witness_chord_C C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v f g hu hv _ _ hi hj edge
  have path := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_witness_chord_turn C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq u v f g hu hv _ _ hi hj edge
  constructor
  · rw [P.ear_path_eq i he,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact hH
  · change |P.incoming i l+P.earPath i-P.incoming j r|≤_
    rw [sub_eq_add_neg,P.incoming_eq,P.ear_path_eq i he,P.outgoing_eq,
      ←mul_add,←mul_add,path,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact hC

theorem repeated_caps (i : Fin 8) (hr : i∈P.repeats) :
    |P.X (previousShell i)+P.Y (previousShell i)+(P.X i+P.Y i)| ≤
        G Residual.Capacity.upper (P.arc i) ∧
    |P.Y (previousShell i)+P.X i| ≤ D Residual.Capacity.upper (P.arc i) := by
  let j := previousShell i
  have howner : P.ownerIndex j=P.ownerIndex i := (P.repeat_index i).mp hr
  have hnext : nextShell j=i := next_previous i
  have adj₀ := P.owner_adj j (Or.inl rfl)
  rw [howner] at adj₀
  have adj₁ := P.owner_adj i (Or.inl rfl)
  have adj₂ := P.owner_adj i (Or.inr rfl)
  have gsum := DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry.boundary_neighbors_turn_add C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ _ _ _ adj₀ adj₁ adj₂
  have gcap := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_neighbors_G C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ _ _ adj₀ adj₂
  have mem₁ : C.boundary.owner (P.ownerIndex i)∈(P.outside j).val := by
    rw [P.outside_vertices,howner]; simp
  have mem₂ : C.boundary.owner (P.ownerIndex i)∈(P.outside i).val := by rw [P.outside_vertices]; simp
  have w₁ := (P.outside j).witness_mem C.general_position.no_three _ mem₁
  have w₂ := (P.outside i).witness_mem C.general_position.no_three _ mem₂
  have dcap := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_cell_D C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ w₁ w₂
  have pos₁ := DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk Residual.Capacity.upper_pos.le (P.witness_far j)
    (show sqDist (C.center (C.boundary.owner (P.ownerIndex i))) (P.outside j).witness ≤
        Residual.Capacity.upper^2 by
      simpa only [sqDist_swap] using cell_distance_le (Classification.CapacityGeometry.cover_upper C) w₁)
  have pos₂ := DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk Residual.Capacity.upper_pos.le (P.witness_far i)
    (show sqDist (C.center (C.boundary.owner (P.ownerIndex i))) (P.outside i).witness ≤
        Residual.Capacity.upper^2 by
      simpa only [sqDist_swap] using cell_distance_le (Classification.CapacityGeometry.cover_upper C) w₂)
  have mid := DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry.boundary_neighbor_dot_pos C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq _ adj₁
  constructor
  · change |P.orientation*P.A j+P.orientation*P.B j+(P.orientation*P.A i+P.orientation*P.B i)|≤_
    dsimp only [A, B]
    rw [←mul_add,←mul_add,←mul_add,P.halfsteps_eq,P.halfsteps_eq,hnext,
      gsum,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact gcap
  · change |P.orientation*P.B j+P.orientation*P.A i|≤_
    rw [←mul_add,P.abs_oriented,B,A,hnext,DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane pos₁ mid pos₂,
      DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    exact dcap

abbrev priceRow := B16.SupportEnvelope.Block000.atIndex

theorem cap_price (k : Fin 40) (j : Fin 8) (kind : BasicKind)
    (hk : (priceRow k).kind=kind) :
    basicCapacity kind Residual.Capacity.upper (P.arc j) ≤
      ((priceRow k).intercept : ℝ)-((priceRow k).price : ℝ)*P.arc j := by
  rw [←hk]
  exact Classification.B16CandidateSource.CatalogPlacement.envelope_line k (P.arc_physical j)

theorem half_price (k : Fin 40) (hk : (priceRow k).kind=.F)
    (i : Fin 8) (first : Bool) :
    (if first then P.X i else P.Y i)+((priceRow k).price : ℝ)/2*P.arc i ≤
      ((priceRow k).intercept : ℝ)/2 := by
  have hc := P.cap_price k i .F hk
  change F Residual.Capacity.upper (P.arc i) ≤ _ at hc
  obtain ⟨hx,hy⟩ := P.half_caps i
  have ax := le_abs_self (P.X i)
  have ay := le_abs_self (P.Y i)
  cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith

theorem dual_price (k : Fin 40) (i : Fin 8) (hi : i∈P.repeats) (full : Bool)
    (hk : (priceRow k).kind=(if full then .G else .D)) :
    (if full then P.X (previousShell i)+P.Y (previousShell i)+(P.X i+P.Y i)
      else P.Y (previousShell i)+P.X i)+((priceRow k).price : ℝ)*P.arc i ≤
      ((priceRow k).intercept : ℝ) := by
  obtain ⟨hg,hd⟩ := P.repeated_caps i hi
  cases full with
  | true =>
    simp only [ite_true] at hk ⊢
    have hc := P.cap_price k i .G hk
    change G Residual.Capacity.upper (P.arc i)≤_ at hc
    linarith [(le_abs_self _).trans hg]
  | false =>
    simp only [Bool.false_eq_true,ite_false] at hk ⊢
    have hc := P.cap_price k i .D hk
    change D Residual.Capacity.upper (P.arc i)≤_ at hc
    linarith [(le_abs_self _).trans hd]

theorem short_price (k : Fin 40) (i : Fin 8) (he : P.Ear i) (l r witness : Bool)
    (hk : (priceRow k).kind=(if witness then .C else .H)) :
    let j := nextShell (nextShell i)
    (if witness then P.incoming i l+P.earPath i-P.incoming j r else P.earPath i)+
      ((priceRow k).price : ℝ)/2*(P.arc (incident i l)+P.arc (incident j r)) ≤
      ((priceRow k).intercept : ℝ) := by
  let j := nextShell (nextShell i)
  obtain ⟨hH,hC⟩ := P.ear_caps i he l r
  cases witness with
  | true =>
    simp only [ite_true] at hk ⊢
    have cl := P.cap_price k (incident i l) .C hk
    have cr := P.cap_price k (incident j r) .C hk
    change DiskCovering.Energy.SupportCapacity.C Residual.Capacity.upper _≤_ at cl cr
    linarith [(le_abs_self _).trans hC]
  | false =>
    simp only [Bool.false_eq_true,ite_false] at hk ⊢
    have cl := P.cap_price k (incident i l) .H hk
    have cr := P.cap_price k (incident j r) .H hk
    change H Residual.Capacity.upper _≤_ at cl cr
    linarith [(le_abs_self _).trans hH]

theorem half_box (i : Fin 8) :
    -(1/12)≤P.X i ∧ P.X i≤1/12 ∧ -(1/12)≤P.Y i ∧ P.Y i≤1/12 := by
  obtain ⟨a,b⟩ := P.half_caps i
  have ha := abs_le.mp a
  have hb := abs_le.mp b
  have hc := F_coarse _ (P.arc_physical i)
  change F Residual.Capacity.upper (P.arc i)≤_ at hc
  exact ⟨by linarith only [ha.1,hc],by linarith only [ha.2,hc],
    by linarith only [hb.1,hc],by linarith only [hb.2,hc]⟩

theorem original_all_budget (hm : P.repeats=∅) :
    1-((C.boundary.count : ℝ)-8)*(768676/10000000)≤∑ i,P.arc i := by
  simpa [representatives,hm,arc] using P.original_arc_budget

theorem original_double_budget (d : Fin 8) (hm : P.repeats={d}) :
    1-((C.boundary.count : ℝ)-7)*(768676/10000000)≤(∑ i,P.arc i)-P.arc d := by
  classical
  have he : P.representatives=Finset.univ.erase d := by
    ext i
    simp [representatives,hm,ne_comm]
  have h := P.original_arc_budget
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h
  change _≤∑ i∈Finset.univ.erase d,P.arc i at h
  have hs := Finset.sum_erase_add Finset.univ P.arc (Finset.mem_univ d)
  norm_num at h
  linarith

theorem all_arc_budget (hm : P.repeats=∅) :
    1-8*(768676/10000000)≤∑ i,P.arc i := by
  have h := P.representative_arc_budget
  simp only [representatives, hm, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat] at h
  dsimp only [arc]
  norm_num at h ⊢
  exact h

theorem double_arc_budget (d : Fin 8) (hm : P.repeats={d}) :
    1-9*(768676/10000000)≤(∑ i,P.arc i)-P.arc d := by
  classical
  have he : P.representatives=Finset.univ.erase d := by
    ext i
    simp [representatives,hm,ne_comm]
  have h := P.representative_arc_budget
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h
  change _≤∑ i∈Finset.univ.erase d,P.arc i at h
  have hs := Finset.sum_erase_add Finset.univ P.arc (Finset.mem_univ d)
  norm_num at h
  linarith

theorem double_arc_eq (d : Fin 8) (hm : P.repeats={d}) :
    P.arc d=P.arc (previousShell d) := by
  have h := (P.repeat_index d).mp (show d∈P.repeats by rw [hm]; simp)
  exact congrArg (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) h.symm

/-- Only the listed actual triangular ears are required by a basic
angular certificate. Other faces and the outer annulus are unrestricted. -/
def Profile (ears : List (Fin 8)) (double : Option (Fin 8)) : Prop :=
  (∀ i∈ears,P.Ear i) ∧ P.repeats=match double with
    | none => ∅
    | some d => {d}

noncomputable def endpointRadius (i : Fin 8) : ℝ := length (C.center (P.shell i))/Residual.Capacity.upper

noncomputable def endpointHalf (i : Fin 8) (before : Bool) : ℝ :=
  if before then P.Y (previousShell i) else P.X i

theorem endpoint_facts (i : Fin 8) (b : Bool) :
    let a := P.arc (incident i b)
    let g := |P.endpointHalf i b|
    DiskCovering.N25.Lower.Energy.RadialLens.Physical Residual.Capacity.upper a g ∧
      DiskCovering.N25.Lower.Energy.RadialLens.obstruction Residual.Capacity.upper a g≤P.endpointRadius i ∧
      1<P.endpointRadius i ∧ g≤F Residual.Capacity.upper a/2 ∧ g≤1/12 := by
  let edge := incident i b
  have h := DiskCovering.N25.Lower.Geometry.RadialLensGeometry.outside_face_absolute C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.ownerIndex edge) (P.outside edge)
    (by rw [P.outside_vertices]; simp) (P.shell i) (P.incident_mem i b)
  have he : |P.endpointHalf i b|=DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare
      (P.outside edge).witness (C.center (P.shell i)) := by
    have eq : |P.endpointHalf i b|=|P.incoming i b| := by
      cases b <;> simp [incoming,endpointHalf]
    rw [eq,P.incoming_eq,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    rfl
  rw [←he] at h
  have pos := P.shell_far edge (P.incident_mem i b)
  have hs : 1<P.endpointRadius i := (lt_div_iff₀ Residual.Capacity.upper_pos).mpr (by simpa using pos)
  have hx := P.halfstep_cap edge (P.incident_mem i b)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hx
  change DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare (P.outside edge).witness (C.center (P.shell i))≤_ at hx
  rw [←he] at hx
  have cap := F_coarse _ (P.arc_physical edge)
  exact ⟨h.1,h.2,hs,hx,by linarith⟩

theorem ear_endpoint_turn (i : Fin 8) (h : P.Ear i) :
    let j := nextShell (nextShell i)
    |P.earPath i|≤(Real.arcsin (1/P.endpointRadius i)/Real.pi+
      Real.arcsin (1/P.endpointRadius j)/Real.pi)/2 := by
  let j := nextShell (nextShell i)
  let u := Residual.Capacity.upper
  let p := C.center (P.shell i)
  let q := C.center (P.shell j)
  have ha : u<length p := P.shell_far i (v:=P.shell i) (by rw [P.outside_vertices]; simp)
  have hb : u<length q := P.shell_far j (v:=P.shell j) (by rw [P.outside_vertices]; simp)
  have hu : 0<u := Residual.Capacity.upper_pos
  obtain ⟨_,w,hp,hq⟩ := P.ear_edge i h
  have len : DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q≤2*u :=
    DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk hu.le
      (cell_distance_le (Classification.CapacityGeometry.cover_upper C) hp)
      (cell_distance_le (Classification.CapacityGeometry.cover_upper C) hq)
  have turn := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.angle_le_of_asymmetric_lower (hu.trans ha) (hu.trans hb)
    le_rfl le_rfl (show DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q/2≤length p by linarith)
    (show DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q/2≤length q by linarith)
  have bound (s : ℝ) (hs : 0<s) : Real.arcsin ((DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.edgeLength p q/2)/s) ≤
      Real.arcsin (1/(s/u)) := by
    apply Real.arcsin_le_arcsin
    have he : (1:ℝ)/(s/u)=u/s := by field_simp [hu.ne',hs.ne']
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have t := turn.trans (add_le_add (bound _ (hu.trans ha)) (bound _ (hu.trans hb)))
  rw [P.ear_path_eq i h,P.abs_oriented,DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  change DiskCovering.Geometry.Basic.VectorAngle.angle p q/(2*Real.pi) ≤
    (Real.arcsin (1/(length p/u))/Real.pi+Real.arcsin (1/(length q/u))/Real.pi)/2
  have ht := div_le_div_of_nonneg_right t (show 0≤2*Real.pi by positivity)
  refine ht.trans_eq ?_
  field_simp [Real.pi_ne_zero]

end
end DiskCovering.N25.Lower.B15.ShellChord.Frame
