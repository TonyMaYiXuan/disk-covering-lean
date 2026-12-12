module

public import DiskCovering.N26.Lower.B16.Uniform.Energy
public import DiskCovering.N26.Lower.Classification.CompetitorAngles
meta import DiskCovering.N26.Lower.B16.Uniform.Energy
meta import DiskCovering.N26.Lower.Classification.CompetitorAngles

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate Candidate.Response DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

structure Road where
  start : Anchor
  stop : Anchor
  links : List (Bool × Paid)

def endpoints : Paid → Option (Vertex × Vertex)
  | .edgePin i b => some (pinIx i,siteIx (rightSite i b))
  | .corner j v => some (faceIx j,siteIx v)
  | .norm _ _ => none

def follow (p : Packet) (a b : Vertex) : List (Bool × Paid) → Bool
  | [] => decide (a=b)
  | (s,r)::xs => match endpoints r with
    | none => false
    | some e =>
      let f := if s then (e.2,e.1) else e
      decide (a=f.1) && (cornerOK p r && follow p f.2 b xs)

def limit (n : Nat) : ℚ := if n=2 then 76/1000 else 389/1000

def Road.cost (r : Road) : ℚ := limit r.links.length-(if r.stop<r.start then 1 else 0)

def validRoad (p : Packet) (r : Road) : Bool :=
  decide ((r.links.length=2 ∨ r.links.length=8) ∧ (relative r.start r.stop).val≤8) &&
    follow p (pinIx r.start) (pinIx r.stop) r.links

def cycleChain (first a : Anchor) : List Road → Bool
  | [] => decide (a=first)
  | r::rs => decide (r.start=a) && cycleChain first r.stop rs

def readLink : Reader (Bool × Paid) := fun c => do
  let (d,c) ← readNat c
  let (k,c) ← readNat c
  if d>1 then none else
  match k with
  | 0 | 1 => do
    let (i,c) ← index 16 c
    return ((d==1,.edgePin i (k==1)),c)
  | 2 => do
    let (i,c) ← index 34 c
    let (v,c) ← index 26 c
    return ((d==1,.corner i v),c)
  | _ => none

def readRoad : Reader Road := fun c => do
  let (i,c) ← index 16 c
  let (j,c) ← index 16 c
  let (rs,c) ← readList readLink c
  return (⟨i,j,rs⟩,c)

structure PathPacket where
  support : Packet
  first : Anchor
  roads : List Road

def readPaths : Reader PathPacket := fun c => do
  let (faces,c) ← readList three c
  let (first,c) ← index 16 c
  let (roads,c) ← readList readRoad c
  return (⟨⟨faces,[]⟩,first,roads⟩,c)

def pathCheck (data : Payload) (core : Nat) (caps : List Nat) : Bool :=
  match parse data readPaths with
  | none => false
  | some p =>
    caps.all (hasFaces p.support core) && (p.roads.all (validRoad p.support) &&
     (cycleChain p.first p.first p.roads && decide ((p.roads.map Road.cost).sum<0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sine_physical :
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (76/2000) DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u 1=true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (389/2000) (4*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u) 1=true := by native_decide

noncomputable section
open scoped Classical
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {core mask : Nat}
variable {fs : List (Finset Center)} (T : RealizationOf D fs)

theorem ordered (cap : R≤workingUpper) :
    ∃ θ, PhysicalGaps θ ∧ ∀ i, q T i=unitAt (θ i) := by
  let d : Anchor → ℝ := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.arc (finRotate 16 i))
  have hs : ∑ i,d i=1 := (Equiv.sum_comp (finRotate 16) (fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.arc i))).trans
    ((T.arc.sum_comp (Energy.Analytic.RadialStrictVoronoiCover.arc D)).trans (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D))
  apply Classification.CandidateMap.lift_gaps (q T) d (D.boundary.turns (T.arc 0).succ) rfl _ _ hs
  · intro i
    change D.boundary.switch (T.arc (finRotate 16 i)) =
      rotatePoint ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (T.arc (finRotate 16 i))) (D.boundary.switch (T.arc i))
    rw [D.boundary.switch_eq_next_start (T.arc i),←T.forward i,rotatePoint_boundaryPoint]
    unfold DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch Energy.Analytic.RadialStrictVoronoiCover.arc
    congr 1
    ring
  · exact fun i => ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,Classification.CandidateMap.physical_step_bound D cap _⟩

theorem road_length (p : Packet) (hf : present p fs=true) (cap : R≤workingUpper)
    (a b : Vertex) (walk : List (Bool × Paid)) (ok : follow p a b walk=true) :
    length (vsub (placement T p a) (placement T p b))≤walk.length*workingUpper := by
  induction walk generalizing a with
  | nil =>
    have eq : a=b := of_decide_eq_true ok
    simp [eq,vsub,length,sqNorm]
  | cons h tail ih =>
    obtain ⟨s,r⟩ := h
    cases hd : endpoints r with
    | none => simp [follow,hd] at ok
    | some e =>
      let f := if s then (e.2,e.1) else e
      have h : a=f.1 ∧ cornerOK p r=true ∧ follow p f.2 b tail=true := by
        simpa [follow,hd,f,Bool.and_eq_true] using ok
      have original : r.charge=.rod e.1 e.2 := by
        cases r <;> simp [endpoints] at hd <;> cases hd <;> rfl
      have vc := charge_valid T p r h.2.1 hf cap
      rw [original] at vc
      have upper : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
      have bound : sqDist (placement T p e.1) (placement T p e.2)≤workingUpper^2 := by
        simpa [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,upper] using vc
      have first : length (vsub (placement T p a) (placement T p f.2))≤workingUpper := by
        rw [h.1]
        have le := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le workingUpper_pos.le bound
        cases s <;> first | exact le | simpa [f,length_vsub_swap (placement T p e.2) (placement T p e.1)] using le
      have rest := ih f.2 h.2.2
      have tri := length_vsub_triangle (placement T p a) (placement T p f.2) (placement T p b)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

private theorem cap_data (k : Nat) (hk : k=2 ∨ k=8) :
    0≤(limit k:ℝ) ∧ (limit k:ℝ)≤1/2 ∧ 8*(Candidate.Response.cap:ℝ)<1-(limit k:ℝ) ∧
    (k:ℝ)*workingUpper ≤ 2*Real.sin (Real.pi*(limit k:ℝ)) := by
  have h₂ := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sine_physical.1).1
  have h₈ := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sine_physical.2).1
  norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u] at h₂ h₈
  rcases hk with rfl|rfl
  · norm_num [limit,Candidate.Response.cap,workingUpper]
    rw [show 2*Real.pi*(19/500:ℝ)=Real.pi*(19/250:ℝ) from by ring] at h₂
    linarith only [h₂]
  · norm_num [limit,Candidate.Response.cap,workingUpper]
    rw [show 2*Real.pi*(389/2000:ℝ)=Real.pi*(389/1000:ℝ) from by ring] at h₈
    linarith only [h₈]

theorem chord_arc (a b : ℝ) {d : ℝ}
    (eqc : Real.cos (b-a)=Real.cos (2*Real.pi*d)) :
    sqDist (unitAt a) (unitAt b)=4*(Real.sin (Real.pi*d))^2 := by
  rw [Real.cos_sub,show 2*Real.pi*d=2*(Real.pi*d) by ring,Real.cos_two_mul_eq_one_sub] at eqc
  dsimp [sqDist,unitAt]
  nlinarith only [eqc,Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq b]

theorem arc_le {d a : ℝ} (ha : 0≤a) (_hd : d≤1-a) (hs : Real.sin (Real.pi*d)≤Real.sin (Real.pi*a))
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

private theorem step_bound (p : Packet) (hf : present p fs=true) (cap : R≤workingUpper)
    (θ : Anchor → ℝ) (hθ : PhysicalGaps θ) (points : ∀ i, q T i=unitAt (θ i))
    (r : Road) (checked : validRoad p r=true) :
    θ r.stop/(2*Real.pi)-θ r.start/(2*Real.pi) ≤ (r.cost:ℝ) := by
  obtain ⟨hk,hraw⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨kind,span⟩ := of_decide_eq_true hk
  have hlen := road_length T p hf cap (pinIx r.start) (pinIx r.stop) r.links hraw
  rw [at_pin,at_pin,points,points] at hlen
  let t := turnBetween θ r.start r.stop
  obtain ⟨ht,hc,_⟩ := physical_cut hθ r.start r.stop
  have ht0 : 0≤t := by
    have low := ht.1
    simp only [arc,Rat.cast_max,Rat.cast_zero] at low
    exact (le_max_left _ _).trans low
  have bound : t≤8*(Candidate.Response.cap:ℝ) := by
    have h := ht.2
    dsimp only [arc] at h
    push_cast at h
    exact h.trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast span) (by norm_num [Candidate.Response.cap])))
  obtain ⟨ha,hb,hsmall,hsine⟩ := cap_data r.links.length kind
  have shape := chord_arc (θ r.start) (θ r.stop) hc
  have sq := length_sq (vsub (unitAt (θ r.start)) (unitAt (θ r.stop)))
  change _=sqDist _ _ at sq
  have t1 : t≤1 := by linarith only [bound,hsmall,ha]
  have hπ : Real.pi*t≤Real.pi := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t1 Real.pi_pos.le
  have sinpos := Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le ht0,hπ⟩
  change _=4*Real.sin (Real.pi*t)^2 at shape
  have reg : 2*Real.sin (Real.pi*t)=length (vsub (unitAt (θ r.start)) (unitAt (θ r.stop))) := by
    nlinarith only [sq,shape,sinpos,length_nonneg (vsub (unitAt (θ r.start)) (unitAt (θ r.stop)))]
  have sineBound : Real.sin (Real.pi*t)≤Real.sin (Real.pi*(limit r.links.length:ℝ)) := by
    linarith only [reg,hlen,hsine]
  have sla : (limit r.links.length:ℝ)<1/2 := by
    rcases kind with hh|hh <;> rw [hh] <;> norm_num [limit]
  have h := arc_le ha (bound.trans hsmall.le) sineBound sla (bound.trans_lt hsmall)
  dsimp [t,turnBetween] at h
  dsimp only [Road.cost]
  push_cast
  split_ifs at h ⊢ <;> linarith

private theorem chain_cost (x : Anchor → ℝ) (first a : Anchor) (rs : List Road)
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

include T in
theorem short_excludes (p : PathPacket) (hf : present p.support fs=true) (cap : R≤workingUpper)
    (roads : p.roads.all (validRoad p.support)=true) (chain : cycleChain p.first p.first p.roads=true)
    (cost : (p.roads.map Road.cost).sum<0) : False := by
  obtain ⟨θ,hθ,points⟩ := ordered T cap
  have nonneg := chain_cost (fun i => θ i/(2*Real.pi)) p.first p.first p.roads chain
    (fun r hr => step_bound T p.support hf cap θ hθ points r
      (List.all_eq_true.mp roads _ hr))
  have neg : (((p.roads.map Road.cost).sum:ℚ):ℝ)<0 := by exact_mod_cast cost
  linarith

theorem path_excludes (T : Realization D core mask) (data : Payload) (caps : List Nat) (hc : mask∈caps)
    (verified : pathCheck data core caps=true) (cap : R≤workingUpper) : False := by
  cases he : parse data readPaths with
  | none => simp [pathCheck,he] at verified
  | some p =>
    have h : caps.all (hasFaces p.support core)=true ∧ p.roads.all (validRoad p.support)=true ∧
        cycleChain p.first p.first p.roads=true ∧ (p.roads.map Road.cost).sum<0 := by
      simpa [pathCheck,he,Bool.and_eq_true] using verified
    exact short_excludes T p (List.all_eq_true.mp h.1 _ hc) cap h.2.1 h.2.2.1 h.2.2.2

end

def masksOf (s : Nat) : List Nat := (List.range 256).filter fun i => s.testBit i

inductive CaseProof (core bitset : Nat) where
  | path (data : Payload) (checked : pathCheck data core (masksOf bitset)=true)
  | energy (data : Payload) (checked : energyCheck data core (masksOf bitset)=true)

structure Group where
  core : Nat
  bitset : Nat
  proof : CaseProof core bitset

def Group.pairs (g : Group) : List (Nat × Nat) := (masksOf g.bitset).map fun cap => (g.core,cap)

theorem Group.excludes (g : Group) {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {c m : Nat}
    (T : Realization D c m) (cap : R≤workingUpper) (h : (c,m)∈g.pairs) : False := by
  obtain ⟨k,hk,he⟩ := List.mem_map.mp h
  obtain ⟨hc,hm⟩ := Prod.mk.inj he
  subst c
  subst k
  cases g.proof with
  | path data ok => exact path_excludes T data _ hk ok cap
  | energy data ok => exact energy_excludes T data _ hk ok cap

/-- Reuse the same certified prices or exact roads when the physical source
has only a subset of the outer faces. The complete supporting face list of
the decoded row is inspected independently. -/
def Group.usesOnly (g : Group) (sourceFaces : List (Finset Center)) : Bool :=
  match g.proof with
  | .energy data _ => (parse data readPacket).any (fun p => present p sourceFaces)
  | .path data _ => (parse data readPaths).any (fun p => present p.support sourceFaces)

theorem Group.excludesOnly (g : Group) {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    {fs : List (Finset Center)} (T : RealizationOf D fs) (cap : R≤workingUpper)
    (used : g.usesOnly fs=true) : False := by
  rcases g with ⟨c,mask,pr⟩
  cases pr with
  | energy data ok =>
    cases h : parse data readPacket with
    | none => simp [Group.usesOnly,h] at used
    | some p =>
      have hf : present p fs=true := by simpa [Group.usesOnly,h] using used
      have hc : priced p=true ∧ (masksOf mask).all (hasFaces p c)=true := by
        simpa only [energyCheck,h,Bool.and_eq_true] using ok
      exact priced_excludes T p hf cap hc.1
  | path data ok =>
    cases h : parse data readPaths with
    | none => simp [Group.usesOnly,h] at used
    | some p =>
      have hf : present p.support fs=true := by simpa [Group.usesOnly,h] using used
      have verified : (masksOf mask).all (hasFaces p.support c)=true ∧
          p.roads.all (validRoad p.support)=true ∧ cycleChain p.first p.first p.roads=true ∧
          (p.roads.map Road.cost).sum<0 := by simpa [pathCheck,h,Bool.and_eq_true] using ok
      exact short_excludes T p hf cap verified.2.1 verified.2.2.1 verified.2.2.2

end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform
