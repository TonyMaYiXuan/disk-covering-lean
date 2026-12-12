module

public import DiskCovering.N20.Lower.Classification.NormalForms.WindowsSound
public import DiskCovering.N20.Lower.Classification.NormalForms.CapGeometry
public import DiskCovering.Geometry.Radial.BoundaryArcCapacity

@[expose] public section

/-! A complete fan has one common three-radius footprint.  Compatible polar
phases are proved along every active-edge step before bounding the whole fan.
Thus the finite maximum fan weight is a consequence of real geometry, not
an assumption used to select the short branch that is supposed to prove it. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)

open Geometry.UnitDiskVoronoi Residual.Forest DiskCovering.N20.Lower.Classification.AngularGeometry Geometry.Wheel.RelativeBoundaryAngle Geometry.Radial.BoundaryDirectionCap
open DiskCovering.N20.Lower.Classification.CoreEnumeration

theorem unitPoint_turn (t : ℝ) :
    Geometry.Wheel.RelativeBoundaryAngle.unitPoint (2*Real.pi*t) = boundaryPoint t := by
  simp [Geometry.Wheel.RelativeBoundaryAngle.unitPoint,Geometry.Wheel.PolarChordDistance.polarPoint,boundaryPoint]

theorem asin_three_bound {r : ℝ} (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) :
    Real.arcsin (3*r) ≤ Real.pi*cap 2 := by
  have hsmall : 3*r < 1 := by nlinarith [radiusUpper_lt_third]
  have hc := cap_bounds 2
  apply (Real.arcsin_le_iff_le_sin
    (show 3*r ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> linarith)
    (show Real.pi*cap 2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> nlinarith [Real.pi_pos])).2
  have h := cap_sine_margin (k := 2) (by decide)
  norm_num at h
  linarith

theorem close_three_sq {c : Point} {a r : ℝ} (hr : 0 ≤ r)
    (hd : length (vsub (boundaryPoint a) c) ≤ 3*r) :
    sqDist c (Geometry.Wheel.RelativeBoundaryAngle.unitPoint (2*Real.pi*a)) ≤ 4*(3*r/2)^2 := by
  have hl := length_sq (vsub (boundaryPoint a) c)
  have hn := length_nonneg (vsub (boundaryPoint a) c)
  have hp := mul_nonneg (show 0 ≤ 3*r-length (vsub (boundaryPoint a) c) by linarith)
    (show 0 ≤ 3*r+length (vsub (boundaryPoint a) c) by linarith)
  rw [unitPoint_turn]
  have hsym : sqDist c (boundaryPoint a) = sqNorm (vsub (boundaryPoint a) c) := by
    simp [sqDist,sqNorm,vsub]
    ring
  rw [hsym]
  nlinarith

theorem three_phase_bound {c : Point} {a r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hd : length (vsub (boundaryPoint a) c) ≤ 3*r) :
    |angleLift c (2*Real.pi*a)-2*Real.pi*a| ≤ Real.pi*cap 2 := by
  have hclose := close_three_sq hr hd
  have hs : 3*r/2 < 1/2 := by nlinarith [radiusUpper_lt_third]
  have h := angleLift_cap (r := 3*r/2) (by positivity) hs hclose
  have he : 2*(3*r/2) = 3*r := by ring
  rw [he] at h
  exact h.trans (asin_three_bound hr hrU)

/-- Short neighboring active steps select the same lift of the same inner
center.  Pairwise endpoint diameter is not substituted for this common-point
argument. -/
theorem three_phase_same {c : Point} {a b r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (ha : length (vsub (boundaryPoint a) c) ≤ 3*r)
    (hb : length (vsub (boundaryPoint b) c) ≤ 3*r)
    (hgap : 0 ≤ b-a ∧ b-a ≤ 3*arcUpper) :
    angleLift c (2*Real.pi*a) = angleLift c (2*Real.pi*b) := by
  let phi := angleLift c (2*Real.pi*a)
  have hca := close_three_sq hr ha
  have hcb := close_three_sq hr hb
  have hs : 3*r/2 < 1/2 := by nlinarith [radiusUpper_lt_third]
  have hproj := projection_pos_of_close (r := 3*r/2) (by positivity) hs hca
  have hp : c = Geometry.Wheel.PolarChordDistance.polarPoint (length c) phi := angleLift_represents hproj
  have hlen : 0 < length c := length_pos_of_projection hproj
  have hphase := abs_le.mp (three_phase_bound hr hrU ha)
  have hconstant : cap 2+6*arcUpper < 1 := by
    norm_num [cap,capQ,capNumerator,denominator,arcUpper,arcUpperQ]
  have hc := cap_bounds 2
  have hgapR := mul_le_mul_of_nonneg_left hgap.2 (show 0 ≤ 2*Real.pi by positivity)
  have hgapL := mul_nonneg (show 0 ≤ 2*Real.pi by positivity) hgap.1
  have hbudget := mul_lt_mul_of_pos_left hconstant Real.pi_pos
  have heta : 2*Real.pi*b-phi ∈ Set.Icc (-Real.pi) Real.pi := by
    dsimp [phi] at *
    constructor <;> nlinarith [Real.pi_pos]
  have hcap := angle_abs_le_arcsin_two_mul (r := 3*r/2) hp rfl (by rfl)
    (length_nonneg c) (by positivity) hs heta hcb
  have hm : Real.arcsin (2*(3*r/2)) ≤ Real.pi/2 :=
    (Real.arcsin_mem_Icc _).2
  have hrel : phi-2*Real.pi*b ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    have h := abs_le.mp (hcap.trans hm)
    constructor <;> linarith
  exact angleLift_unique hlen hp hrel

inductive FootprintChain (c : Point) (r : ℝ) : ℝ → ℝ → Prop where
  | single (a : ℝ) (close : length (vsub (boundaryPoint a) c) ≤ 3*r) :
      FootprintChain c r a a
  | append {a b : ℝ} (chain : FootprintChain c r a b) (next : ℝ)
      (close : length (vsub (boundaryPoint next) c) ≤ 3*r)
      (gap : 0 ≤ next-b ∧ next-b ≤ 3*arcUpper) : FootprintChain c r a next

theorem FootprintChain.endpoints {c : Point} {r a b : ℝ}
    (h : FootprintChain c r a b) :
    length (vsub (boundaryPoint a) c) ≤ 3*r ∧
      length (vsub (boundaryPoint b) c) ≤ 3*r ∧ a ≤ b := by
  induction h with
  | single ha => exact ⟨ha,ha,le_rfl⟩
  | append chain next hnext hgap ih => exact ⟨ih.1,hnext,by linarith [ih.2.2,hgap.1]⟩

theorem FootprintChain.phase {c : Point} {r a b : ℝ}
    (h : FootprintChain c r a b) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) :
    angleLift c (2*Real.pi*a) = angleLift c (2*Real.pi*b) := by
  induction h with
  | single ha => rfl
  | append chain next hnext hgap ih =>
    exact ih.trans (three_phase_same hr hrU chain.endpoints.2.1 hnext hgap)

theorem FootprintChain.span {c : Point} {r a b : ℝ}
    (h : FootprintChain c r a b) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) :
    b-a ≤ cap 2 := by
  have ha := abs_le.mp (three_phase_bound hr hrU h.endpoints.1)
  have hb := abs_le.mp (three_phase_bound hr hrU h.endpoints.2.1)
  rw [←h.phase hr hrU] at hb
  have hscaled : (2*Real.pi)*(b-a) ≤ (2*Real.pi)*cap 2 := by linarith
  by_contra hnot
  have hbad : cap 2 < b-a := lt_of_not_ge hnot
  have hp := mul_pos (show 0 < 2*Real.pi by positivity) (sub_pos.mpr hbad)
  nlinarith

theorem connection_close_left {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hr : 0 ≤ r)
    (a owner : ℕ) (hconn : Connection (n+1) (model (n+1) k p) a owner) :
    length (vsub (boundaryPoint (lift u a)) (x.center owner)) ≤ 3*r := by
  obtain ⟨f,hf,ha,ho⟩ := hconn
  have hleft := x.left a
  rw [nat_residue hn] at hleft
  have hhop := face_distance hr (x.faces f hf) ha ho
  have ht := point_distance_triangle (boundaryPoint (lift u a))
    (x.center (a%(n+1))) (x.center owner)
  linarith

theorem connection_close_right {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hr : 0 ≤ r)
    (a owner : ℕ) (hconn : Connection (n+1) (model (n+1) k p) a owner) :
    length (vsub (boundaryPoint (lift u ((a : ℤ)-1))) (x.center owner)) ≤ 3*r := by
  obtain ⟨f,hf,ha,ho⟩ := hconn
  have hright := x.right ((a : ℤ)-1)
  have he : (a : ℤ)-1+1 = a := by omega
  rw [he,nat_residue hn] at hright
  have hhop := face_distance hr (x.faces f hf) ha ho
  have ht := point_distance_triangle (boundaryPoint (lift u ((a : ℤ)-1)))
    (x.center (a%(n+1))) (x.center owner)
  linarith

theorem extend_cap_chain {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r start : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (position owner : ℕ) (fan : Fan)
    (hc : FanPresented ((n+1)-12) fan)
    (hfaces : (capRun (n+1) owner position fan).1 ⊆ model (n+1) k p)
    (hchain : FootprintChain (x.center owner) r start (lift u position)) :
    FootprintChain (x.center owner) r start (lift u (position+weight fan)) := by
  induction hc generalizing position with
  | nil => simpa [weight] using hchain
  | @cons c rest hcap hrest ih =>
    have hroot := hfaces (capRun_root (n+1) owner position c rest)
    have hconn : Connection (n+1) (model (n+1) k p) (position+c.removed+1) owner := by
      refine ⟨_,hroot,?_,?_⟩ <;> simp [triangle]
    have hclose := connection_close_left x hn hr (position+c.removed+1) owner hconn
    have hsmall : c.removed+1 ≤ 3 := by have hh := hcap.1; omega
    have hstep := lift_span u hn hu position (c.removed+1)
    have hnonneg : 0 ≤ arcUpper := by norm_num [arcUpper,arcUpperQ]
    have hstepR : ((c.removed+1 : ℕ) : ℝ)*arcUpper ≤ 3*arcUpper :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) hnonneg
    have hchain' : FootprintChain (x.center owner) r start
        (lift u (position+c.removed+1)) := by
      apply FootprintChain.append hchain _ hclose
      constructor
      · simpa [Nat.cast_add,Nat.add_assoc] using hstep.1
      · have hh : lift u (position+c.removed+1)-lift u position ≤
            ((c.removed+1 : ℕ) : ℝ)*arcUpper := by
          have hindex : (position : ℤ)+c.removed+1 = (position : ℤ)+(c.removed+1 : ℕ) := by omega
          rw [hindex]
          exact hstep.2
        exact hh.trans hstepR
    have htail := (capRun_subset_tail (n+1) owner position c rest).trans hfaces
    have h := ih (position+c.removed+1) htail hchain'
    simpa [weight,Nat.cast_add,add_assoc] using h

theorem fan_footprint {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (position owner : ℕ) (fan : Fan)
    (hc : FanPresented ((n+1)-12) fan)
    (hfaces : (capRun (n+1) owner position fan).1 ⊆ model (n+1) k p)
    (hconn : Connection (n+1) (model (n+1) k p) position owner) :
    FootprintChain (x.center owner) r (lift u ((position : ℤ)-1))
      (lift u (position+weight fan)) := by
  have hleft := connection_close_right x hn hr position owner hconn
  have hright := connection_close_left x hn hr position owner hconn
  have hstep := lift_step u hn hu ((position : ℤ)-1)
  have he : (position : ℤ)-1+1 = position := by omega
  rw [he] at hstep
  have hstart : FootprintChain (x.center owner) r (lift u ((position : ℤ)-1))
      (lift u position) :=
    .append (.single _ hleft) _ hright
      ⟨hstep.1,by
        have hA : 0 ≤ arcUpper := by norm_num [arcUpper,arcUpperQ]
        linarith [hstep.2]⟩
  exact extend_cap_chain x hn hu hr position owner fan hc hfaces hstart

theorem fan_weight_bound {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (position owner : ℕ) (fan : Fan)
    (hc : FanPresented ((n+1)-12) fan)
    (hfaces : (capRun (n+1) owner position fan).1 ⊆ model (n+1) k p)
    (hconn : Connection (n+1) (model (n+1) k p) position owner) :
    weight fan ≤ (n+1)-9 := by
  have hchain := fan_footprint x hn hu hr position owner fan hc hfaces hconn
  have hshort := hchain.span hr hrU
  have hlt : weight fan < n+1 := by
    by_contra hnot
    have hle : (position : ℤ)-1+(n+1 : ℕ) ≤ (position+weight fan : ℕ) := by omega
    have hm := lift_mono u hn hu hle
    rw [lift_period u hn] at hm
    push_cast at hm
    have hcap := (cap_bounds 2).2
    linarith
  have hcomp := complement_budget u hn hu position (weight fan) hlt
  have hshort' : lift u ((position : ℤ)+(weight fan : ℤ))-
      lift u ((position : ℤ)-1) ≤ cap 2 := by simpa using hshort
  by_contra hbad
  have hcount : n+1-weight fan-1 ≤ 7 := by omega
  have hcountR : ((n+1-weight fan-1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast hcount
  have hA : 0 ≤ arcUpper := by norm_num [arcUpper,arcUpperQ]
  have hcomp' := hcomp.trans (mul_le_mul_of_nonneg_right hcountR hA)
  have hbudget : cap 2+7*arcUpper < 1 := by
    norm_num [cap,capQ,capNumerator,denominator,arcUpper,arcUpperQ]
  linarith

theorem annulus_fan_weight_bounds {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (index position : ℕ) (fans : FanRow)
    (hfaces : (annulusRun (n+1) k index position fans).1 ⊆ model (n+1) k p)
    (hcaps : ∀ fan ∈ fans, FanPresented ((n+1)-12) fan) :
    ∀ fan ∈ fans, weight fan ≤ (n+1)-9 := by
  induction fans generalizing index position with
  | nil => simp
  | cons fan rest ih =>
    have hguard : triangle (position%(n+1))
        ((n+1)+(index+k-1)%k) ((n+1)+index) ∈ model (n+1) k p := by
      exact hfaces (by simp [annulusRun])
    have hconn : Connection (n+1) (model (n+1) k p) position ((n+1)+index) := by
      refine ⟨_,hguard,?_,?_⟩ <;> simp [triangle]
    have hcap : (capRun (n+1) ((n+1)+index) position fan).1 ⊆ model (n+1) k p := by
      intro f hf
      exact hfaces (Finset.mem_insert_of_mem (Finset.mem_union_left _ hf))
    have hweight := fan_weight_bound x hn hu hr hrU position ((n+1)+index) fan
      (hcaps fan (by simp)) hcap hconn
    have hrest : (annulusRun (n+1) k (index+1) (position+weight fan) rest).1 ⊆
        model (n+1) k p := by
      intro f hf
      apply hfaces
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      simpa [capRun_position] using hf
    have htail := ih (index+1) (position+weight fan) hrest
      (fun f hf => hcaps f (by simp [hf]))
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hweight
    · exact htail f hf

theorem model_fan_weight_bounds {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hcaps : ∀ fan ∈ p.fans, FanPresented ((n+1)-12) fan) :
    ∀ fan ∈ p.fans, weight fan ≤ (n+1)-9 := by
  apply annulus_fan_weight_bounds x hn hu hr hrU 0 0 p.fans
  · intro f hf
    exact Finset.mem_union_right _ hf
  · exact hcaps

/-- The fan weight field of a finite presentation is discharged by the
physical common footprint.  The remaining inputs are literal topological
data: complete cap triangulations, cyclic order, guards, and actual degrees. -/
theorem presentation_of_geometric_model {branch : Fin 5} {p : Parameter} {n : ℕ}
    (hB : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary = n+1)
    {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p u r)
    (hu : OrderedAngles u) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hcore : p.core ∈ (DiskCovering.N20.Lower.Classification.CoreData.actual branch).representatives)
    (hcount : p.fans.length = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle)
    (hfull : rowWeight p.fans = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary)
    (hcaps : ∀ fan ∈ p.fans,
      FanPresented ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-12) fan ∧
      ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true → fan ≠ []))
    (hguards : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).minimumGuards ≤ guards p.fans)
    (hdegree : degreeOK p.core p.fans) : Presentation branch p := by
  have hb := branch_boundaries branch
  have hn : 11 ≤ n ∧ n ≤ 13 := by omega
  have hweights := model_fan_weight_bounds x hn hu hr hrU
    (fun fan hf => by simpa [hB] using (hcaps fan hf).1)
  refine ⟨hcore,hcount,hfull,?_,hguards,hdegree⟩
  intro fan hf
  exact ⟨(hcaps fan hf).1,by simpa [hB] using hweights fan hf,(hcaps fan hf).2⟩

theorem windows_of_cap_model {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (hfull : rowWeight p.fans = n+1)
    (hcaps : ∀ fan ∈ p.fans, FanPresented ((n+1)-12) fan) :
    ∃ M, DiskCovering.N20.Lower.Classification.NormalForms.Windows.run (n+1) p.fans = some M ∧
      DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.Realizes (n+1) M (phase u) ∧ M.size = n+1 := by
  have hweight := model_fan_weight_bounds x hn hu hr hrU hcaps
  exact run_sound x hn hu hr hrU hfull (fun fan hf => ⟨hcaps fan hf,hweight fan hf⟩)

end DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
