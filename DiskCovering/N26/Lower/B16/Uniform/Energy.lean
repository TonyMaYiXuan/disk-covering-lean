module

public import DiskCovering.N26.Lower.Classification.UniformTransport
public import DiskCovering.N26.Lower.Classification.AnchorFunctional
public import DiskCovering.N26.Lower.Candidate.ActualRootAngles
public import DiskCovering.N26.Lower.Exact.Kernels.AreaPrice
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N26.Lower.Classification.UniformTransport
meta import DiskCovering.N26.Lower.Classification.AnchorFunctional
meta import DiskCovering.N26.Lower.Candidate.ActualRootAngles
meta import DiskCovering.N26.Lower.Exact.Kernels.AreaPrice

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Slot := Fin 34
abbrev Vertex := Fin 76

def pinIx (i : Anchor) : Vertex := ⟨60+i.val,by omega⟩
def siteIx (j : Center) : Vertex := ⟨34+j.val,by omega⟩
def faceIx (j : Slot) : Vertex := ⟨j.val,by omega⟩

def rightSite (i : Anchor) (right : Bool) := modCenter (if right then (finRotate 16 i).val else i.val)

inductive Paid where
  | edgePin (i : Anchor) (right : Bool)
  | corner (j : Slot) (v : Center)
  | norm (i : Anchor) (neg : Bool)
  deriving DecidableEq

def Paid.charge : Paid → Charge 76
  | .edgePin i right => .rod (pinIx i) (siteIx (rightSite i right))
  | .corner j v => .rod (faceIx j) (siteIx v)
  | .norm i neg => .pinUnit (pinIx i) neg

structure Packet where
  faces : List (Finset Center)
  paid : List (Nat × Paid)

def cycleEdges : List (Vertex × Vertex) :=
  List.ofFn fun i : Anchor => (pinIx i,pinIx (finRotate 16 i))

def source : Source 76 := ⟨cycleEdges,[],[],0,0⟩

def Packet.charges (p : Packet) : Prices 76 := p.paid.map fun x => (x.1,x.2.charge)

def cornerOK (p : Packet) : Paid → Bool
  | .corner j v => decide (v∈p.faces.getD j.val ∅)
  | _ => true

def present (p : Packet) (real : List (Finset Center)) : Bool :=
  p.faces.all (fun f => decide (f∈real))

def hasFaces (p : Packet) (code cap : Nat) := present p (parent code cap)

def priced (p : Packet) : Bool := p.paid.all (fun v => cornerOK p v.2) &&
  DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check source 100000 (11/20) (849/250) p.charges

def index (n : Nat) : Reader (Fin n) := fun c => do
  let (k,t) ← readNat c
  if h : k<n then return (⟨k,h⟩,t) else none

def three : Reader (Finset Center) := fun c => do
  let (a,c) ← index 26 c
  let (b,c) ← index 26 c
  let (d,c) ← index 26 c
  return ({a,b,d},c)

def readPaid : Reader (Nat × Paid) := fun c => do
  let (k,c) ← readNat c
  let (w,c) ← readNat c
  match k with
  | 0 | 1 => do
    let (i,c) ← index 16 c
    return ((w,.edgePin i (k==1)),c)
  | 2 => do
    let (j,c) ← index 34 c
    let (v,c) ← index 26 c
    return ((w,.corner j v),c)
  | 3 | 4 => do
    let (i,c) ← index 16 c
    return ((w,.norm i (k==4)),c)
  | _ => none

def readPacket : Reader Packet := fun c => do
  let (faces,c) ← readList three c
  let (rows,c) ← readList readPaid c
  return (⟨faces,rows⟩,c)

def energyCheck (data : Payload) (core : Nat) (caps : List Nat) : Bool :=
  match parse data readPacket with
  | some p => priced p && caps.all (hasFaces p core)
  | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ceil_trig :
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn Candidate.Response.cap 0 (47/100) = true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn Candidate.Response.cap (88/100) 1 = true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (1/16) (382683432365089/1000000000000000) 1 = true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn (1/16) 0 (923879532511287/1000000000000000) = true := by native_decide

noncomputable section
open scoped Classical

private def jensenF (x : ℝ) := Real.sin x+(11/20)*(1-Real.cos x)

private theorem convex_cost : ConvexOn ℝ (Set.Icc 0 (2*Real.pi*(Candidate.Response.cap:ℝ))) jensenF := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun x => Real.cos x+(11/20)*Real.sin x)
    (f'' := fun x => -Real.sin x+(11/20)*Real.cos x)
  · unfold jensenF
    fun_prop
  · intro x _
    convert ((Real.hasDerivAt_sin x).add
      (((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_cos x)).const_mul (11/20))).hasDerivWithinAt using 1
    funext y
    simp [jensenF]
    ring
  · intro x _
    exact ((Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul (11/20))).hasDerivWithinAt
  · intro x hx
    obtain ⟨hl,hu⟩ := interior_subset hx
    have hcap : 2*Real.pi*(Candidate.Response.cap:ℝ) ≤ Real.pi/2 := by
      norm_num [Candidate.Response.cap]; linarith [Real.pi_pos]
    have sn := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hcap hu
    have cs := Real.cos_le_cos_of_nonneg_of_le_pi hl (by linarith [Real.pi_pos,hcap]) hu
    have top := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ ceil_trig.1).2
    have bot := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ ceil_trig.2.1).1
    norm_num at top bot
    linarith only [sn,cs,top,bot]

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {core mask : Nat}
variable {fs : List (Finset Center)} (T : RealizationOf D fs)

def q (i : Anchor) := D.boundary.switch (T.arc i)

theorem anchor_sum (c : Point → Point → ℝ) :
    (∑ i : Anchor, c (q T i) (q T (finRotate 16 i))) =
    ∑ i, c (startPin D i) (startPin D (D.boundary.next i)) := by
  have hq (i : Anchor) : q T i=startPin D (D.boundary.next (T.arc i)) :=
    D.boundary.switch_eq_next_start _
  simp_rw [hq,T.forward,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)]
  exact (T.arc.sum_comp (fun i => c (startPin D (finRotate D.B i))
    (startPin D (finRotate D.B (finRotate D.B i))))).trans
    (Equiv.sum_comp (finRotate D.B) (fun i => c (startPin D i) (startPin D (finRotate D.B i))))

theorem lower_tight (cap : R≤workingUpper) :
    (33963975:ℝ)/10000000 ≤ (∑ i, cross (q T i) (q T (finRotate 16 i)) / 2) +
      (11/20)*(∑ i, sqDist (q T i) (q T (finRotate 16 i)) / 4) := by
  rw [anchor_sum T (fun a b => cross a b / 2),anchor_sum T (fun a b => sqDist a b / 4)]
  have hb : D.B=16 := by simpa using (Fintype.card_congr T.arc).symm
  have hg (i : Fin D.B) : 2*D.halfArc i∈Set.Icc 0 (2*Real.pi*(Candidate.Response.cap:ℝ)) := by
    refine ⟨by linarith [D.halfArc_pos i],?_⟩
    rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    have h := (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [Candidate.Response.cap])
      ((D.rho_lt.trans_le cap).trans_le workingUpper_le_sin_physicalCap) i
    nlinarith only [mul_lt_mul_of_pos_left h Real.pi_pos]
  have hw : (∑ _ : Fin D.B, (1/16:ℝ))=1 := by norm_num [hb]
  have j := convex_cost.map_sum_le (t:=Finset.univ) (w:=fun _ : Fin D.B => (1/16:ℝ))
    (p:=fun i => 2*D.halfArc i) (fun _ _ => by norm_num) hw (fun i _ => hg i)
  simp only [smul_eq_mul,←Finset.mul_sum,D.halfArc_sum] at j
  have sc := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ ceil_trig.2.2.1).1
  have cc := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ ceil_trig.2.2.2).2
  norm_num at sc cc
  rw [show (1/16:ℝ)*(2*Real.pi)=2*Real.pi*(1/16:ℝ) by ring] at j
  have chord (i : Fin D.B) : sqDist (startPin D i) (startPin D (D.boundary.next i)) =
      2*(1-Real.cos (2*D.halfArc i)) := by
    rw [startPin_next,startPin,boundaryPoint_chord_sq,Real.cos_two_mul_eq_one_sub,(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    unfold Energy.Analytic.RadialStrictVoronoiCover.arc
    rw [show Real.pi*(D.boundary.turns i.castSucc-D.boundary.turns i.succ)=
      -(Real.pi*(D.boundary.turns i.succ-D.boundary.turns i.castSucc)) by ring,Real.sin_neg]
    ring
  have ar := pin_area D
  unfold Energy.Analytic.CircleAnchorArea.area at ar
  simp_rw [chord]
  simp only [jensenF,Finset.sum_add_distrib,←Finset.mul_sum] at j
  simp only [←Finset.sum_div,←Finset.mul_sum]
  linarith only [ar,j,sc,cc]

theorem lower (cap : R≤workingUpper) :
    (849:ℝ)/250 ≤ (∑ i, cross (q T i) (q T (finRotate 16 i)) / 2) +
      (11/20)*(∑ i, sqDist (q T i) (q T (finRotate 16 i)) / 4) :=
  le_trans (by norm_num) (lower_tight T cap)

def Packet.hasRealization (p : Packet) (fs : List (Finset Center)) (f : Slot) : Prop :=
  p.faces.getD f.val ∅∈fs

def placeFace (p : Packet) (j : Slot) : Point :=
  if h : p.hasRealization fs j then D.witness ((T.faces _ h).choose) else (0,0)

def placement (p : Packet) (v : Vertex) : Point :=
  if h : v.val<34 then placeFace T p ⟨v.val,h⟩
  else if h' : v.val<60 then D.center (T.label ⟨v.val-34,by omega⟩)
  else q T ⟨v.val-60,by omega⟩

private theorem at_face (p : Packet) (i : Slot) : placement T p (faceIx i)=placeFace T p i := by
  simp [placement,faceIx,i.isLt]

theorem at_site (p : Packet) (i : Center) : placement T p (siteIx i)=D.center (T.label i) := by
  have h : 34+i.val<60 := by omega
  simp [placement,siteIx,h]

theorem placement_in_disk (p : Packet) (v : Vertex) : sqNorm (placement T p v)≤1 := by
  unfold placement
  split
  · unfold placeFace
    split
    · exact (D.witness_interior _).le
    · norm_num [sqNorm]
  · split
    · rename_i hv
      have hi : v.val<60 := hv
      let i : Center := ⟨v.val-34,by omega⟩
      exact (D.normalizedCover.radial_wall (T.label i)).le.trans (by linarith only [sq_nonneg D.rho])
    · exact le_of_eq (D.boundary.switch_unit _)

theorem at_pin (p : Packet) (i : Anchor) : placement T p (pinIx i)=q T i := by
  have h : ¬ 60+i.val<34 := by omega
  simp [placement,pinIx,h]

private theorem getD_mem_of_vertex (p : Packet) (i : Slot) (v : Center)
    (h : v∈p.faces.getD i.val ∅) : p.faces.getD i.val ∅∈p.faces := by
  by_cases hi : i.val<p.faces.length
  · simp [List.getD,hi]
  · simp [List.getD,hi] at h

theorem charge_valid (p : Packet) (c : Paid) (hc : cornerOK p c=true)
    (includes : present p fs=true) (cap : R≤workingUpper) :
    Energy.Schur.Exact.HermitianSchur.eval (placement T p) (source.row c.charge).terms ≤
      ((source.row c.charge).upper:ℝ) := by
  have hu : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
  have hr := mul_self_le_mul_self D.radius_nonneg (D.rho_lt.trans_le cap).le
  cases c with
  | norm i neg =>
    have h := D.boundary.switch_unit (T.arc i)
    cases neg <;> simp [Paid.charge,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,
      at_pin,q,h]
  | edgePin i b =>
    have hleft := cell_distance_le D.covering (D.boundary.switch_cells (T.arc i)).1
    have hright := cell_distance_le D.covering (D.boundary.switch_cells (T.arc i)).2
    have forward := T.forward i
    rw [finRotate_apply] at forward
    have hr2 : D.rho^2 ≤ workingUpper * workingUpper := by simpa only [pow_two] using hr
    cases b
    · simpa [Paid.charge,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,
        at_pin,at_site,q,rightSite,hu,T.outer,sq] using hleft.trans hr2
    · simpa [Paid.charge,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,
        at_pin,at_site,q,rightSite,hu,T.outer,forward,sq] using hright.trans hr2
  | corner j v =>
    have mem : v∈p.faces.getD j.val ∅ := of_decide_eq_true hc
    have hf : p.hasRealization fs j := by
      unfold Packet.hasRealization
      exact of_decide_eq_true (List.all_eq_true.mp includes _ (getD_mem_of_vertex p j v mem))
    have h := D.witness_rods _ ((T.faces _ hf).choose_spec v mem)
    simpa [Paid.charge,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.row,Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,
      at_face,at_site,placeFace,hf,hu,sq] using h.trans (by simpa only [sq] using hr)

include T in
theorem priced_excludes (p : Packet) (hf : present p fs=true) (cap : R≤workingUpper)
    (hp : priced p=true) : False := by
  have hp : p.paid.all (fun v => cornerOK p v.2)=true ∧
      DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check source 100000 (11/20) (849/250) p.charges=true :=
    Bool.and_eq_true_iff.mp hp
  apply DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.sound source 100000 (11/20) (849/250) p.charges hp.2 (placement T p)
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact charge_valid T p a.2 (List.all_eq_true.mp hp.1 a ha) hf cap
  · simpa only [source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,at_pin,Rat.cast_div,Rat.cast_ofNat] using lower T cap

theorem energy_excludes (T : Realization D core mask) (data : Payload) (caps : List Nat) (hc : mask∈caps)
    (verified : energyCheck data core caps=true) (cap : R≤workingUpper) : False := by
  cases he : parse data readPacket with
  | none => simp [energyCheck,he] at verified
  | some p =>
    have h : (p.paid.all (fun v => cornerOK p v.2)=true ∧
        DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check source 100000 (11/20) (849/250) p.charges=true) ∧
        caps.all (hasFaces p core)=true := by
      simpa [energyCheck,he,priced,Bool.and_eq_true] using verified
    exact priced_excludes T p (List.all_eq_true.mp h.2 _ hc) cap (by simpa [priced,Bool.and_eq_true] using h.1)

end
end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform
