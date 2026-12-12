module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Geometry

@[expose] public section

/-! Secant inequalities for the actual oriented paths between two shell
sites. Both Cartesian corners use the same physical pair and half-step sum. -/
namespace DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N25.Lower.Exact.PolarLinearCertificate DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB)

abbrev F0 : ℝ := 75789/500000

def finish (i : Fin 8) (span : Nat) : Fin 8 := ⟨(i.val+span)%8,Nat.mod_lt _ (by decide)⟩

def lift (i : Fin 8) (span : Nat) : ℝ := if i.val+span<8 then 0 else 1

def path (i : Fin 8) (span : Nat) : ℝ :=
  ∑ k∈Finset.range (2*span),half P ((2*i.val+k)%16)

private theorem half_mod (k : Nat) : half P (k%16)=half P k := by
  have s : shellSlot (k%16)=shellSlot k := Fin.ext (by dsimp only [shellSlot];omega)
  have a : k%16%2=k%2 := by omega
  simp only [half,s,a]

private theorem half_period (k : Nat) : half P (16+k)=half P k := by
  rw [←half_mod P (16+k),←half_mod P k]
  have same : (16+k)%16=k%16 := by omega
  rw [same]

private theorem half_cap (k : Nat) : half P k≤F0/2 := by
  by_cases h : k%2=0
  · rw [half,ite_eq_left h]
    have val : P.X (shellSlot k)+((0:ℚ):ℝ)/2*P.arc (shellSlot k)≤((75789/500000:ℚ):ℝ)/2 :=
      P.half_price 0 rfl (shellSlot k) true
    norm_num [F0] at val ⊢; exact val
  · rw [half,ite_eq_right h]
    have val : P.Y (shellSlot k)+((0:ℚ):ℝ)/2*P.arc (shellSlot k)≤((75789/500000:ℚ):ℝ)/2 :=
      P.half_price 0 rfl (shellSlot k) false
    norm_num [F0] at val ⊢; exact val

private theorem total : turnSum P 16=1 := by
  have h := P.xy_winding
  norm_num [Fin.sum_univ_succ,Fin.succ] at h
  norm_num [turnSum,Finset.sum_range_succ,half,shellSlot]
  linarith only [h]

theorem period (marks : Finset (Fin 16)) (k : Nat) :
    theta P marks (16+k)=theta P marks k+1 := by
  have h := Finset.sum_range_add (half P) 16 k
  simp only [half_period] at h
  change turnSum P (16+k)=turnSum P 16+turnSum P k at h
  rw [theta,theta,h,total]
  ring

private theorem displacement (i : Fin 8) (span : Nat) (marks : Finset (Fin 16)) :
    path P i span=theta P marks (2*i.val+2*span)-theta P marks (2*i.val) := by
  have h := Finset.sum_range_add (half P) (2*i.val) (2*span)
  change turnSum P (2*i.val+2*span)=turnSum P (2*i.val)+_ at h
  simp only [path,half_mod,theta]
  linarith only [h]

theorem lifted (i : Fin 8) (span : Nat) (small : span≤8) (marks : Finset (Fin 16)) :
    path P i span=theta P marks (2*(finish i span).val)+lift i span-theta P marks (2*i.val) := by
  rw [displacement P i span marks]
  by_cases h : i.val+span<8
  · have eqn : 2*i.val+2*span=2*(finish i span).val := by
      change 2*i.val+2*span=2*((i.val+span)%8);omega
    rw [eqn,lift,ite_eq_left h,add_zero]
  · have eqn : 2*i.val+2*span=16+2*(finish i span).val := by
      change 2*i.val+2*span=16+2*((i.val+span)%8)
      have := i.isLt;omega
    rw [eqn,period,lift,ite_eq_right h]

private theorem interval_cap (start n : Nat) : (∑ k∈Finset.range n,half P (start+k))≤(n:ℝ)*(F0/2) := by
  calc
    _≤∑ _k∈Finset.range n,F0/2 := Finset.sum_le_sum (fun k _=>half_cap P (start+k))
    _=_ := by simp

theorem bounds (i : Fin 8) (span : Nat) (hs : span≤8) :
    1-(8-(span:ℝ))*F0≤path P i span ∧ path P i span≤(span:ℝ)*F0 := by
  have hi := interval_cap P (2*i.val) (2*span)
  have lo := interval_cap P (2*i.val+2*span) (16-2*span)
  have d : 2*span+(16-2*span)=16 := by omega
  have compose := Finset.sum_range_add (fun j=>half P (2*i.val+j)) (2*span) (16-2*span)
  rw [d] at compose
  simp only [←Nat.add_assoc] at compose
  have cycle : (∑ k∈Finset.range 16,half P (2*i.val+k))=1 := by
    have a := Finset.sum_range_add (half P) (2*i.val) 16
    change turnSum P (2*i.val+16)=turnSum P (2*i.val)+_ at a
    have p := period P ∅ (2*i.val)
    dsimp only [theta] at p
    rw [Nat.add_comm (2*i.val) 16] at a
    linarith only [a,p]
  rw [cycle] at compose
  have valid : 2*span≤16 := by omega
  rw [Nat.cast_sub valid] at lo
  push_cast at hi lo
  have upper_scale : (2*(span:ℝ))*(F0/2)=(span:ℝ)*F0 := by ring
  have lower_scale : (16-2*(span:ℝ))*(F0/2)=(8-(span:ℝ))*F0 := by ring
  rw [upper_scale] at hi
  rw [lower_scale] at lo
  simp only [path,half_mod]
  refine ⟨?_,hi⟩
  calc
    _ ≤ 1 - ∑ k∈Finset.range (16-2*span),half P (2*i.val+2*span+k) :=
      sub_le_sub_left lo 1
    _ = _ := by rw [compose]; ring

variable {P} {g : Family} (H : Chart P g)

include H in
theorem window (i : Fin 8) (span : Nat) (small : span≤8) :
    let j := finish i span
    let a : Fin 16 := ⟨2*i.val,by have := i.isLt;omega⟩
    let b : Fin 16 := ⟨2*j.val,by have := j.isLt;omega⟩
    path P i span∈Set.Icc
      (max (1-(8-(span:ℝ))*F0) (((g.window b).1:ℝ)+lift i span-((g.window a).2:ℝ)))
      (min ((span:ℝ)*F0) (((g.window b).2:ℝ)+lift i span-((g.window a).1:ℝ))) := by
  dsimp only
  let j := finish i span
  let a : Fin 16 := ⟨2*i.val,by have := i.isLt;omega⟩
  let b : Fin 16 := ⟨2*j.val,by have := j.isLt;omega⟩
  have left := H.inside a
  have right := H.inside b
  have d := lifted P i span small g.gauge
  have global := bounds P i span small
  change ((g.window a).1:ℝ)≤theta P g.gauge (2*i.val) ∧ theta P g.gauge (2*i.val)≤((g.window a).2:ℝ) at left
  change ((g.window b).1:ℝ)≤theta P g.gauge (2*j.val) ∧ theta P g.gauge (2*j.val)≤((g.window b).2:ℝ) at right
  exact ⟨max_le global.1 (by linarith only [d,right.1,left.2]),
    le_min global.2 (by linarith only [d,right.2,left.1])⟩

theorem refine_window {δ l h a b : ℝ} (now : δ∈Set.Icc l h) (old : δ∈Set.Icc a b) :
    δ∈Set.Icc (max l a) (min h b) := ⟨max_le now.1 old.1,le_min now.2 old.2⟩

def radii (i j : Fin 8) : ℝ := DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P (2*i.val)+DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P (2*j.val)

theorem initial_radii (i j : Fin 8) : 2*(1/U-3)≤radii (P:=P) i j ∧ radii (P:=P) i j≤10 := by
  have a:=DiskCovering.N25.Lower.B16.Plane.Short.radius_min P (2*i.val)
  have b:=DiskCovering.N25.Lower.B16.Plane.Short.radius_min P (2*j.val)
  have c:=(DiskCovering.N25.Lower.B16.Plane.Short.radiusAt_bounds P (2*i.val)).2
  have d:=(DiskCovering.N25.Lower.B16.Plane.Short.radiusAt_bounds P (2*j.val)).2
  have ea : (2*i.val)%2=0 := by omega
  have eb : (2*j.val)%2=0 := by omega
  simp only [ea,eb,ite_true] at a b
  dsimp only [radii]
  constructor <;> linarith

private theorem shell_polar (i : Fin 8) :
    point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i))=polarPoint (DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P (2*i.val))
      (2*Real.pi*theta P g.gauge (2*i.val)) := by
  have h:=H.frame.polar (⟨2*i.val,by have := i.isLt;omega⟩:Fin 16)
  have active : (2*i.val)%2=0 := by omega
  have slot : shellSlot (2*i.val)=i := Fin.ext (by change (2*i.val/2)%8=i.val;have := i.isLt;omega)
  simpa only [point,DiskCovering.N25.Lower.B16.Plane.Faces.point,DiskCovering.N25.Lower.B16.Plane.Faces.shell_label,DiskCovering.N25.Lower.B16.Plane.Short.radiusAt,node,active,ite_true,slot] using h

def cost (i j : Fin 8) (spokes : Bool) : ℝ :=
  if spokes then 2*(DiskCovering.N25.Lower.B16.Plane.Faces.chord P (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i) 8+DiskCovering.N25.Lower.B16.Plane.Faces.chord P (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j) 8)
  else 2*DiskCovering.N25.Lower.B16.Plane.Faces.chord P (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i) (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j)

private theorem metric (i j : Fin 8) (spokes : Bool) :
    length (vsub (point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i))) (point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j))))≤cost (P:=P) i j spokes := by
  have raw (a b : Fin 10) : length (vsub (point H (.site a)) (point H (.site b)))=2*DiskCovering.N25.Lower.B16.Plane.Faces.chord P a b := by
    have h := scaled_chord H a b
    dsimp only [halfLength] at h
    linarith only [h]
  cases spokes with
  | false => exact (raw _ _).le
  | true =>
    have h:=length_vsub_triangle (point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i))) (point H (.site 8))
      (point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j)))
    rw [length_vsub_swap (point H (.site 8)) (point H (.site (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j))),
      raw (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex i) 8,raw (DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex j) 8] at h
    change _≤2*(_+_)
    linarith only [h]

include H in
theorem sector (i : Fin 8) (span : Nat) (small : span≤8) (spokes upper : Bool)
    (c : SineChord) (checked : c.check=true)
    (angles : path P i span∈Set.Icc (c.lower:ℝ) c.upper) (lo hi : ℝ)
    (radial : radii (P:=P) i (finish i span)∈Set.Icc lo hi) :
    let j := finish i span
    let corner := if upper then hi else lo
    let sy : ℝ := if upper then c.maximum else c.minimum
    corner*(c.slope:ℝ)*path P i span+sy*radii (P:=P) i j-cost (P:=P) i j spokes≤corner*(sy-(c.intercept:ℝ)) := by
  dsimp only
  let j := finish i span
  let δ := path P i span
  have circle : Real.cos (2*Real.pi*δ)=Real.cos (2*Real.pi*(theta P g.gauge (2*j.val)-theta P g.gauge (2*i.val))) := by
    have d := lifted P i span small g.gauge
    change δ=theta P g.gauge (2*j.val)+lift i span-theta P g.gauge (2*i.val) at d
    rw [d]
    by_cases h : i.val+span<8
    · simp only [lift,ite_eq_left h,add_zero]
    · simp only [lift,ite_eq_right h]
      rw [show 2*Real.pi*(theta P g.gauge (2*j.val)+1-theta P g.gauge (2*i.val))=
        2*Real.pi*(theta P g.gauge (2*j.val)-theta P g.gauge (2*i.val))+2*Real.pi by ring,
        Real.cos_add_two_pi]
  have secant := DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.sound checked angles
  have ck:=Bool.and_eq_true_iff.mp checked
  have ck0:=Bool.and_eq_true_iff.mp ck.1
  obtain ⟨l,lh,h,_,_,cl,cr⟩ := of_decide_eq_true ck0.1
  have zl : (c.left:ℝ)≤Real.sin (Real.pi*(c.lower:ℝ)) :=
    (show (c.left:ℝ)≤(c.sinLower.lo:ℝ) by exact_mod_cast cl).trans (DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound ck0.2).1
  have zr : (c.right:ℝ)≤Real.sin (Real.pi*(c.upper:ℝ)) :=
    (show (c.right:ℝ)≤(c.sinUpper.lo:ℝ) by exact_mod_cast cr).trans (DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound ck.2).1
  have line := DiskCovering.N25.Lower.Geometry.PolarDiameter.chord_mul_le_distance (shell_polar H i) (shell_polar H j)
    (DiskCovering.N25.Lower.B16.Plane.Short.radiusAt_bounds P _).1 (DiskCovering.N25.Lower.B16.Plane.Short.radiusAt_bounds P _).1 circle
    (by exact_mod_cast l) (by exact_mod_cast lh) (by exact_mod_cast h) angles zl zr
  have expr : (c.intercept:ℝ)+(c.slope:ℝ)*δ=(c.left:ℝ)+((c.right:ℝ)-(c.left:ℝ))/((c.upper:ℝ)-(c.lower:ℝ))*(δ-(c.lower:ℝ)) := by
    simp only [DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept,DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
    ring
  rw [←expr] at line
  have paid := line.trans (metric H i j spokes)
  change radii (P:=P) i j*((c.intercept:ℝ)+(c.slope:ℝ)*δ)≤cost (P:=P) i j spokes at paid
  change (c.intercept:ℝ)+(c.slope:ℝ)*δ≤_ ∧ _≤(c.intercept:ℝ)+(c.slope:ℝ)*δ ∧
      (c.intercept:ℝ)+(c.slope:ℝ)*δ≤_ at secant
  change lo≤radii (P:=P) i j ∧ radii (P:=P) i j≤hi at radial
  cases upper with
  | false =>
    have pos := mul_nonneg (sub_nonneg.mpr radial.1) (sub_nonneg.mpr secant.2.1)
    change lo*(c.slope:ℝ)*δ+(c.minimum:ℝ)*radii (P:=P) i j-cost (P:=P) i j spokes ≤
      lo*((c.minimum:ℝ)-(c.intercept:ℝ))
    nlinarith only [paid,pos]
  | true =>
    have pos := mul_nonneg (sub_nonneg.mpr radial.2) (sub_nonneg.mpr secant.2.2)
    change hi*(c.slope:ℝ)*δ+(c.maximum:ℝ)*radii (P:=P) i j-cost (P:=P) i j spokes ≤
      hi*((c.maximum:ℝ)-(c.intercept:ℝ))
    nlinarith only [paid,pos]

end
end DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter
