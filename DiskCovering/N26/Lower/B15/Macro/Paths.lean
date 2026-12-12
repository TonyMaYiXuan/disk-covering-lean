module

public import DiskCovering.N26.Lower.B15.Macro.Angles
public import DiskCovering.N26.Lower.B15.Macro.Sound
meta import DiskCovering.N26.Lower.B15.Macro.Angles
meta import DiskCovering.N26.Lower.B15.Macro.Sound

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro.Paths
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi Exact.Certificate.CompactStream DiskCovering.N26.Lower.Exact.Kernels.AreaPrice
open DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro.Angles
open scoped BigOperators

structure Road where
  start : Pin
  stop : Pin
  links : List (Bool × Paid)

def endpoints : Paid → Option (Vertex × Vertex)
  | .edgePin i b => some (pinIx i,siteIx (rightSite i b))
  | .corner j v => some (faceIx j,siteIx v)
  | .norm _ _ => none

def follow (s : Pattern) (a b : Vertex) : List (Bool × Paid) → Bool
  | [] => decide (a=b)
  | (rev,r)::xs => match endpoints r with
    | none => false
    | some e =>
      let f := if rev then (e.2,e.1) else e
      decide (a=f.1) && (possible s r && follow s f.2 b xs)

def limit (n : Nat) : ℚ := (match n with | 2 => 7541080462 | 4 => 15552982277 | 6 => 24864945686 | _ => 38806144099)/10^11

def Road.cost (r : Road) : ℚ :=
  limit r.links.length-(if r.stop<r.start then 1 else 0)

def validRoad (s : Pattern) (r : Road) : Bool :=
  decide ((r.links.length=2 ∨ r.links.length=4 ∨ r.links.length=6 ∨ r.links.length=8) ∧ (relative r.start r.stop).val≤7) &&
    follow s (pinIx r.start) (pinIx r.stop) r.links

def cycleChain (first a : Pin) : List Road → Bool
  | [] => decide (a=first)
  | r::rs => decide (r.start=a) && cycleChain first r.stop rs

def readLink : Reader (Bool × Paid) := fun c => do
  let (d,c) ← readNat c
  let (k,c) ← readNat c
  if d>1 then none else
  match k with
  | 0 | 1 => do
    let (i,c) ← index 15 c
    return ((d==1,.edgePin i (k==1)),c)
  | 2 => do
    let (i,c) ← index 16 c
    let (v,c) ← index 26 c
    return ((d==1,.corner i v),c)
  | _ => none

def readRoad : Reader Road := fun c => do
  let (i,c) ← index 15 c
  let (j,c) ← index 15 c
  let (rs,c) ← readList readLink c
  return (⟨i,j,rs⟩,c)

structure Route where
  word : List Nat
  first : Pin
  roads : List Road

def Route.pattern (r : Route) : Pattern := ⟨r.word,0,[]⟩

def Route.checked (r : Route) : Bool :=
  r.roads.all (validRoad r.pattern) && (cycleChain r.first r.first r.roads &&
    decide ((r.roads.map Road.cost).sum<0))

def readRoute : Reader Route := fun c => do
  let (w,c) ← readList readNat c
  let (first,c) ← index 15 c
  let (rs,c) ← readList readRoad c
  return (⟨w,first,rs⟩,c)

def unpackRoutes (data : Payload) := parse data (readList readRoute)

def passed (data : Payload) : Bool :=
  match unpackRoutes data with | some rs => rs.all Route.checked | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem trig :
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (limit 2) ⟨DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (limit 4) ⟨2*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (limit 6) ⟨3*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (limit 8) ⟨4*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,1⟩=true := by native_decide

noncomputable section
open scoped Classical
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {s : Pattern} (T : Realization D s)
private theorem road_length (cap : R≤workingUpper)
    (a b : Vertex) (walk : List (Bool × Paid)) (ok : follow s a b walk=true) :
    length (vsub (placement T a) (placement T b))≤walk.length*workingUpper := by
  induction walk generalizing a with
  | nil =>
    have eq : a=b := of_decide_eq_true ok
    simp [eq,vsub,length,sqNorm]
  | cons h tail ih =>
    obtain ⟨rev,r⟩ := h
    cases hd : endpoints r with
    | none => simp [follow,hd] at ok
    | some e =>
      let f := if rev then (e.2,e.1) else e
      have h : a=f.1 ∧ possible s r=true ∧ follow s f.2 b tail=true := by
        simpa [follow,hd,f,Bool.and_eq_true] using ok
      have original : r.charge=.rod e.1 e.2 := by
        cases r <;> simp [endpoints] at hd <;> cases hd <;> rfl
      have vc := charge_valid T r h.2.1 cap
      rw [original] at vc
      have upper : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
      have bound : sqDist (placement T e.1) (placement T e.2)≤workingUpper^2 := by
        simpa [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,upper] using vc
      have first : length (vsub (placement T a) (placement T f.2))≤workingUpper := by
        rw [h.1]
        have le := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le workingUpper_pos.le bound
        cases rev <;> first | exact le | simpa [f,length_vsub_swap (placement T e.2) (placement T e.1)] using le
      have rest := ih f.2 h.2.2
      have tri := length_vsub_triangle (placement T a) (placement T f.2) (placement T b)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

private theorem cap_data (k : Nat) (hk : k=2 ∨ k=4 ∨ k=6 ∨ k=8) :
    0≤(limit k:ℝ) ∧ (limit k:ℝ)<1/2 ∧ 7*(Candidate.Response.cap:ℝ)<1-(limit k:ℝ) ∧
    (k:ℝ)*workingUpper ≤ 2*Real.sin (Real.pi*(limit k:ℝ)) := by
  have h₂ := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound trig.1).1
  have h₄ := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound trig.2.1).1
  have h₆ := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound trig.2.2.1).1
  have h₈ := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound trig.2.2.2).1
  rcases hk with rfl|rfl|rfl|rfl <;> norm_num [Candidate.Response.cap,limit,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper] at * <;> linarith

private theorem chord_arc (a b : ℝ) {d : ℝ}
    (eqc : Real.cos (b-a)=Real.cos (2*Real.pi*d)) :
    sqDist (unitAt a) (unitAt b)=4*(Real.sin (Real.pi*d))^2 := by
  rw [Real.cos_sub,show 2*Real.pi*d=2*(Real.pi*d) by ring,Real.cos_two_mul_eq_one_sub] at eqc
  dsimp [sqDist,unitAt]
  nlinarith only [eqc,Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq b]

private theorem arc_le {d a : ℝ} (ha : 0≤a) (_hd : d≤1-a) (hs : Real.sin (Real.pi*d)≤Real.sin (Real.pi*a))
    (_ha' : a < 1/2) (hd' : d < 1-a) : d≤a := by
  by_contra! hx
  have h0 : 0≤Real.pi*a := mul_nonneg Real.pi_pos.le ha
  by_cases h : d≤1/2
  · have u := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi*a)
        (by nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
        (mul_lt_mul_of_pos_left hx Real.pi_pos)
    linarith only [u,hs]
  · have h₁ : a<1-d := by linarith
    have h₂ : 1-d≤1/2 := by linarith
    have u := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi*a)
        (by nlinarith only [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le])
        (mul_lt_mul_of_pos_left h₁ Real.pi_pos)
    rw [show Real.pi*(1-d)=Real.pi-Real.pi*d by ring,Real.sin_pi_sub] at u
    linarith only [u,hs]

theorem physical_step {θ : Pin → ℝ} (hθ : PhysicalGaps θ) (a b : Pin) (n : Nat)
    (kind : n=2 ∨ n=4 ∨ n=6 ∨ n=8) (span : (relative a b).val≤7)
    (hlen : length (vsub (unitAt (θ a)) (unitAt (θ b)))≤n*workingUpper) :
    θ b/(2*Real.pi)-θ a/(2*Real.pi)≤(limit n:ℝ)-(if b<a then 1 else 0) := by
  let t := turnBetween θ a b
  obtain ⟨ht,hc,_⟩ := physical_cut hθ a b
  have ht0 : 0≤t := by
    have low := ht.1
    simp only [arc,Rat.cast_max,Rat.cast_zero] at low
    exact (le_max_left _ _).trans low
  have bound : t≤7*(Candidate.Response.cap:ℝ) := by
    have h := ht.2
    dsimp only [arc] at h
    push_cast at h
    exact h.trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast span) (by norm_num [Candidate.Response.cap])))
  obtain ⟨ha,hb,hsmall,hsine⟩ := cap_data n kind
  have shape := chord_arc (θ a) (θ b) hc
  have sq := length_sq (vsub (unitAt (θ a)) (unitAt (θ b)))
  change _=sqDist _ _ at sq
  have t1 : t≤1 := by linarith only [bound,hsmall,ha]
  have hπ : Real.pi*t≤Real.pi := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t1 Real.pi_pos.le
  have sinpos := Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le ht0,hπ⟩
  change _=4*Real.sin (Real.pi*t)^2 at shape
  have reg : 2*Real.sin (Real.pi*t)=length (vsub (unitAt (θ a)) (unitAt (θ b))) := by
    nlinarith only [sq,shape,sinpos,length_nonneg (vsub (unitAt (θ a)) (unitAt (θ b)))]
  have sineBound : Real.sin (Real.pi*t)≤Real.sin (Real.pi*(limit n:ℝ)) := by
    linarith only [reg,hlen,hsine]
  have h := arc_le ha (bound.trans hsmall.le) sineBound hb (bound.trans_lt hsmall)
  dsimp [t,turnBetween] at h
  split_ifs at h ⊢ <;> linarith

theorem step_bound (cap : R≤workingUpper)
    (θ : Pin → ℝ) (hθ : PhysicalGaps θ) (points : ∀ i, pinPoint T i=unitAt (θ i))
    (r : Road) (checked : validRoad s r=true) :
    θ r.stop/(2*Real.pi)-θ r.start/(2*Real.pi) ≤ (r.cost:ℝ) := by
  obtain ⟨hk,hraw⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨kind,span⟩ := of_decide_eq_true hk
  have hlen := road_length T cap (pinIx r.start) (pinIx r.stop) r.links hraw
  rw [at_pin,at_pin,points,points] at hlen
  have bound := physical_step hθ r.start r.stop r.links.length kind span hlen
  simpa only [Road.cost,Rat.cast_sub,apply_ite,Rat.cast_zero,Rat.cast_one] using bound

private theorem chain_cost (x : Pin → ℝ) (first a : Pin) (rs : List Road)
    (joins : cycleChain first a rs=true)
    (steps : ∀ r∈rs, x r.stop-x r.start ≤ (r.cost:ℝ)) :
    x first-x a ≤ ((rs.map Road.cost).sum:ℝ) := by
  induction rs generalizing a with
  | nil =>
    have eq : a=first := of_decide_eq_true joins
    simp [eq]
  | cons r rs ih =>
    have hj : r.start=a ∧ cycleChain first r.stop rs=true := by
      simpa [cycleChain,Bool.and_eq_true] using joins
    have st := steps r (.head _)
    have rest := ih r.stop hj.2 (fun r hr => steps r (.tail _ hr))
    rw [hj.1] at st
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    linarith only [rest,st]

theorem route_sound (r : Route) (hr : r.checked=true) (T : Realization D r.pattern)
    (cap : R≤workingUpper) : False := by
  have ok : r.roads.all (validRoad r.pattern)=true ∧ cycleChain r.first r.first r.roads=true ∧
      (r.roads.map Road.cost).sum<0 := by simpa [Route.checked,Bool.and_eq_true] using hr
  obtain ⟨θ,hθ,hp⟩ := DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro.Angles.ordered T cap
  have le := chain_cost (fun i => θ i/(2*Real.pi)) r.first r.first r.roads ok.2.1
    (fun row hh => step_bound T cap θ hθ hp row (List.all_eq_true.mp ok.1 row hh))
  have neg : (((r.roads.map Road.cost).sum:ℚ):ℝ)<0 := by exact_mod_cast ok.2.2
  linarith

def pathNames (data : Payload) : List Pattern := ((unpackRoutes data).getD []).map Route.pattern

include T in
theorem block_excludes (data : Payload) (h : passed data=true) (hs : s∈pathNames data)
    (cap : R≤workingUpper) : False := by
  cases he : unpackRoutes data with
  | none => simp [passed,he] at h
  | some rs =>
    have allChecked : rs.all Route.checked=true := by simpa [passed,he] using h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (by simpa [pathNames,he] using hs : s∈rs.map Route.pattern)
    exact route_sound r (List.all_eq_true.mp allChecked r hr) T cap

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro.Paths
