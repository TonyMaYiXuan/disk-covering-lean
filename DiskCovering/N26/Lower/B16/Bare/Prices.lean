module

public import DiskCovering.N26.Lower.B16.Bare.Domain
public import DiskCovering.N26.Lower.Minimality.OriginalAreaLedger

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_sq sqNorm)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Uniform.Residual.B16Uniform
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N26.Lower.Candidate Candidate.Response Ring.Residual.B16Ring.Metric Energy.Schur.Exact.HermitianSchur DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Exact.Certificate.CompactStream HardPairs.Residual.B16HardPairs Minimality.OriginalAreaLedger
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim
open scoped BigOperators

def shellSite (i : Fin 8) := siteIx (modCenter (16+i.val))
def shellEdges : List (Vertex×Vertex) := List.ofFn fun i : Fin 8 => (shellSite i,shellSite (finRotate 8 i))
def shellUpper : ℚ := 10*(1299038106/10^9)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2

def embedded (i : Vertex) : Fin 77 := if i.val=33 then 76 else i.castSucc
def reference : Fin 77 := 33

def extended (z : Vertex → Point) (ref : Point) (j : Fin 77) :=
  if j=reference then ref else if j.val<76 then z ⟨j.val%76,by omega⟩ else z 33

theorem extended_embed (z : Vertex → Point) (p : Point) :
    extended z p ∘ embedded=z := by
  funext i
  by_cases h : i.val=33
  · have e : i=33 := Fin.ext h
    subst i
    simp [embedded,extended,reference]
  · have ne : i.castSucc≠(33 : Fin 77) := by intro e; exact h (congrArg Fin.val e)
    simp [embedded,extended,h,reference,ne,i.isLt,Nat.mod_eq_of_lt i.isLt]

def gaugeOK (fs : Faces) (t : Turn) (offset : ℚ := 0) : Bool :=
  t.rot.valid && decide (t.rot.left≤lowerAngle (closed fs) t.b-offset ∧ upperAngle (closed fs) t.b-offset≤t.rot.right)

def gaugeForm : List Turn → Terms 77
  | [] => []
  | t::ts => DiskCovering.N26.Lower.Exact.Kernels.Schur.scale t.weight (t.rot.terms reference (embedded (pinIx t.b))) ++ gaugeForm ts

def radialLimit (v : Fin 24) : ℚ := (1-(if v.val<16 then 1 else 3)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u)^2
def radialAtom (r : Fin 24 × Nat) : Terms 76 := [(-(r.2:ℚ),.norm (siteIx (modCenter r.1.val)))]
def radialCost (rs : List (Fin 24 × Nat)) : ℚ := (rs.map fun r => -(r.2:ℚ)*radialLimit r.1).sum

theorem radialActual {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8) (cap : R≤workingUpper)
    {fs : Faces} (T : RealizationOf D fs) (lab : T.label=label D A hb cut) (p : Uniform.Residual.B16Uniform.Packet) (v : Fin 24) :
    (radialLimit v:ℝ)≤sqNorm (placement T p (siteIx (modCenter v.val))) := by
  rw [at_site,lab,←length_sq]
  by_cases h : v.val<16
  · let i : Anchor := ⟨v.val,h⟩
    have eq := lab_outer D A hb cut i
    change label D A hb cut (modCenter v.val)=_ at eq
    rw [eq]
    have lower := (DiskCovering.N26.Lower.Minimality.owner_bounds_at_cap D.boundary D.normalizedCover (D.rho_lt.trans_le cap).le
      (Uniform.Residual.B16Uniform.Census.arcOf D hb (firstOwner (D:=D) A cut) i)).1
    simpa [radialLimit,h,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper,sq] using
      mul_self_le_mul_self (by norm_num [workingUpper] : (0:ℝ)≤1-workingUpper) lower
  · let j := v.val-16
    have hj : j<A.rim.size := by dsimp [j]; have := v.isLt; omega
    have address : 16+j=v.val := by dsimp [j]; omega
    rw [←address,lab_shell D A hb cut (by omega) j hj]
    have lower := shell_far D.covering (Finset.mem_inter.mp (A.rim.vertex_mem (sector A cut j))).2
    have far : 1-3*workingUpper≤length (D.center (A.rim.vertex (sector A cut j))) := by linarith [D.rho_lt.trans_le cap]
    simpa [radialLimit,h,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper,sq] using
      mul_self_le_mul_self (by norm_num [workingUpper] : (0:ℝ)≤1-3*workingUpper) far

theorem radialSum {z : Vertex → Point} (rs : List (Fin 24×Nat))
    (valid : ∀ v : Fin 24,(radialLimit v:ℝ)≤sqNorm (z (siteIx (modCenter v.val)))) :
    eval z (rs.flatMap radialAtom)≤(radialCost rs:ℝ) := by
  induction rs with
  | nil => simp [radialCost,eval]
  | cons r t ih =>
    simp only [List.flatMap_cons,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,radialAtom,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,add_zero,
      radialCost,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast] at ih ⊢
    exact add_le_add (mul_le_mul_of_nonpos_left (valid r.1) (neg_nonpos.mpr (Nat.cast_nonneg r.2 : (0:ℝ)≤r.2))) ih

theorem gaugeSum {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces} (T : RealizationOf D fs)
    (p : Uniform.Residual.B16Uniform.Packet) (cap : R≤workingUpper) {θ : Anchor → ℝ} (ord : Candidate.Response.PhysicalGaps θ)
    (truePins : ∀i,q T i=unitAt (θ i)) (offset : ℚ) (ts : List Turn) (valid : ∀t∈ts,gaugeOK fs t offset=true) :
    let z := extended (placement T p) (unitAt (2*Real.pi*((offset:ℝ)-gauge θ)))
    eval z (gaugeForm ts)≤(turnCost ts:ℝ) := by
  let z := extended (placement T p) (unitAt (2*Real.pi*((offset:ℝ)-gauge θ)))
  have zref : z reference=unitAt (2*Real.pi*((offset:ℝ)-gauge θ)) := by simp [z,extended]
  have zp (i : Anchor) : z (embedded (pinIx i))=unitAt (θ i) :=
    (congrFun (extended_embed (placement T p) _) _).trans ((at_pin T p i).trans (truePins i))
  have uses (t : Turn) (ok : gaugeOK fs t offset=true) :
      eval z (t.rot.terms reference (embedded (pinIx t.b)))≤(t.rot.upper:ℝ) := by
    obtain ⟨trig,span⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lo,hi⟩ := of_decide_eq_true span
    obtain ⟨low,high⟩ := pin_band T cap ord truePins t.b
    apply t.rot.sound z reference (embedded (pinIx t.b)) _ _ zref (zp _) trig
    have val : (θ t.b-2*Real.pi*((offset:ℝ)-gauge θ))/(2*Real.pi)=phase θ t.b-offset := by
      unfold phase
      field_simp [Real.pi_ne_zero]
      ring
    rw [val]
    have left : (t.rot.left:ℝ)≤(lowerAngle (closed fs) t.b:ℝ)-(offset:ℝ) := by exact_mod_cast lo
    have right : (upperAngle (closed fs) t.b:ℝ)-(offset:ℝ)≤(t.rot.right:ℝ) := by exact_mod_cast hi
    constructor <;> linarith only [left,right,low,high]
  change eval z (gaugeForm ts)≤_
  induction ts with
  | nil => simp [gaugeForm,turnCost,eval]
  | cons t ts ih =>
    rw [gaugeForm,turnCost,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (uses t (valid _ (.head _))) (Nat.cast_nonneg _))
      (ih fun v hv => valid v (.tail _ hv))

structure Price where
  job : Job
  shell : Nat
  unitWeight : Int
  gauges : List Turn
  radial : List (Fin 24 × Nat)

def Price.base (p : Price) := (p.job.form ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale p.shell (cycle shellEdges)) ++ p.radial.flatMap radialAtom
def Price.form (p : Price) := (Energy.Schur.SharedSchurKernel.relabel embedded p.base ++ [((p.unitWeight:ℚ),Atom.norm reference)]) ++ gaugeForm p.gauges
def Price.check (p : Price) : Bool :=
  (p.job.packet.paid.all (fun e => cornerOK p.job.packet e.2) &&
    p.job.turns.all (HardPairs.Residual.B16HardPairs.Turn.ok p.job.packet.faces) && p.gauges.all (gaugeOK p.job.packet.faces)) &&
    (decide (source.cost p.job.packet.charges+turnCost p.job.turns+p.job.ownerWeight*wholeUpper+
      p.shell*shellUpper+p.unitWeight+turnCost p.gauges+radialCost p.radial<den*floor) && Energy.Schur.Exact.HermitianSchur.check p.form)

def Price.checkFast (p : Price) : Bool :=
  (p.job.packet.paid.all (fun e => cornerOK p.job.packet e.2) &&
    p.job.turns.all (HardPairs.Residual.B16HardPairs.Turn.ok p.job.packet.faces) && p.gauges.all (gaugeOK p.job.packet.faces)) &&
    (decide (source.cost p.job.packet.charges+turnCost p.job.turns+p.job.ownerWeight*wholeUpper+
      p.shell*shellUpper+p.unitWeight+turnCost p.gauges+radialCost p.radial<den*floor) && DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck p.form)

@[csimp] theorem Price.check_eq_fast : Price.check = Price.checkFast := by
  funext p
  simp only [Price.check, Price.checkFast, DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck_eq]

def readPrice : Reader Price := fun c => do
  let (j,c) ← readJob c
  let (w,c) ← readNat c
  let (u,c) ← readInt c
  let (ts,c) ← readList readTurn c
  let (rs,c) ← readList (fun c => do
    let (i,c) ← Uniform.Residual.B16Uniform.index 24 c
    let (weight,c) ← readNat c
    return ((i,weight),c)) c
  return (⟨j,w,u,ts,rs⟩,c)

def readPrices (src : Payload) := (parse src (readList readPrice)).getD []

def priceCheck (src : Payload) : Bool :=
  match parse src (readList readPrice) with | none => false | some ps => ps.all Price.check

noncomputable section

theorem actual_shell {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
    (cap : R≤workingUpper) {fs : Faces} (T : RealizationOf D fs) (lab : T.label=label D A hb cut) (p : Uniform.Residual.B16Uniform.Packet) :
    area (placement T p) shellEdges≤(shellUpper:ℝ) := by
  let e := cutIndex (D:=D) A cut s8
  have v (i : Fin 8) : placement T p (shellSite i)=D.center (A.rim.vertex (e i)) := by
    rw [shellSite,at_site,lab,lab_shell D A hb cut (by omega) i.val (by omega)]
    rfl
  have next (i : Fin 8) : e (finRotate 8 i)=finRotate A.rim.size (e i) := by
    change rotateAt cut (finCongr s8.symm (finRotate 8 i))=
      finRotate A.rim.size (rotateAt cut (finCongr s8.symm i))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
  have eq : area (placement T p) shellEdges=rimArea D A := by
    simp only [area,shellEdges,List.map_ofFn,List.sum_ofFn,Function.comp_apply,v,next]
    exact e.sum_comp (fun i => cross (D.center (A.rim.vertex i)) (D.center (A.rim.vertex (finRotate A.rim.size i)))/2)
  rw [eq]
  have euler := core_euler D A
  have k : (core D A).card=10 := by omega
  have cost := shell_area_cost D A
  rw [k] at cost
  have rt : Real.sqrt 3≤(1732050808:ℝ)/10^9 := by apply Real.sqrt_le_iff.mpr; norm_num
  have hA : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A≤(1299038106:ℝ)/10^9 := by unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; linarith only [rt]
  have rad := mul_self_le_mul_self D.radius_nonneg (D.rho_lt.le.trans cap)
  have use := mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤10))
    (show D.rho^2≤workingUpper^2 by simpa only [sq] using rad) (sq_nonneg _) (by norm_num)
  exact cost.trans (by simpa [shellUpper,workingUpper,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u] using use)

theorem Price.excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (P : Price)
    (hm : D.m=26) (cap : R≤workingUpper) (T : RealizationOf D P.job.packet.faces)
    (shell : area (placement T P.job.packet) shellEdges≤(shellUpper:ℝ))
    (rad : ∀ v : Fin 24,(radialLimit v:ℝ)≤sqNorm (placement T P.job.packet (siteIx (modCenter v.val))))
    (ok : P.check=true) : False := by
  obtain ⟨physical,numeric⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨paidAndTurn,gauges⟩ := Bool.and_eq_true_iff.mp physical
  obtain ⟨origin,turns⟩ := Bool.and_eq_true_iff.mp paidAndTurn
  obtain ⟨fee,positive⟩ := Bool.and_eq_true_iff.mp numeric
  let j := P.job
  let p := j.packet
  let z := placement T p
  have self : present p p.faces=true := List.all_eq_true.mpr fun _ h => decide_eq_true h
  have basic := price_sum source z p.charges (by
    intro e he
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp he
    exact charge_valid T p a.2 (List.all_eq_true.mp origin a mem) self cap)
  have arcs := turn_sum p T cap j.turns (fun t ht => List.all_eq_true.mp turns t ht)
  have hb : D.B=16 := by simpa using (Fintype.card_congr T.arc).symm
  have whole : area z owners≤(wholeUpper:ℝ) := by
    rw [actual_owners T p]
    simpa [hb,wholeUpper,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper] using complement_budget D hm cap ∅
  have target : (floor:ℝ)≤area z source.pins+(11/20:ℝ)*chordSum z source.pins := by
    simpa only [z,source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,at_pin,floor,Rat.cast_div,Rat.cast_ofNat] using lower_tight T cap
  have paid : source.cost p.charges+turnCost j.turns+j.ownerWeight*wholeUpper+P.shell*shellUpper+P.unitWeight+turnCost P.gauges+radialCost P.radial<den*floor :=
    of_decide_eq_true fee
  have paidR := (Rat.cast_lt (K:=ℝ)).2 paid
  push_cast at paidR
  obtain ⟨θ,ord,pts⟩ := ordered T cap
  let ref := unitAt (-2*Real.pi*gauge θ)
  let Z := extended z ref
  have baseZ : Z ∘ embedded=z := extended_embed z ref
  have unit : sqNorm (Z reference)=1 := by
    simp only [Z,extended,ite_true,ref,unitAt,sqNorm]
    nlinarith only [Real.sin_sq_add_cos_sq (-2*Real.pi*gauge θ)]
  have radialFee := radialSum P.radial rad
  change eval z (P.radial.flatMap radialAtom)≤_ at radialFee
  have gaugeFee := gaugeSum T p cap ord pts 0 P.gauges (List.all_eq_true.mp gauges)
  have gaugeFee' : eval Z (gaugeForm P.gauges)≤(turnCost P.gauges:ℝ) := by simpa [Z,ref,neg_mul,mul_neg] using gaugeFee
  have psd := Energy.Schur.Exact.HermitianSchur.check_sound _ positive Z
  simp only [Price.form,Energy.Schur.SharedSchurKernel.eval_relabel,baseZ,Price.base,HardPairs.Residual.B16HardPairs.Job.form,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,cycle_sound,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.target,chord_sound,
    eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,unit,mul_one,add_zero,Rat.cast_neg,Rat.cast_natCast,Rat.cast_intCast,
    Rat.cast_div,Rat.cast_ofNat] at psd
  have charged := mul_le_mul_of_nonneg_left whole (Nat.cast_nonneg j.ownerWeight : (0:ℝ)≤j.ownerWeight)
  have useShell := mul_le_mul_of_nonneg_left shell (Nat.cast_nonneg P.shell : (0:ℝ)≤P.shell)
  have lower := mul_le_mul_of_nonneg_left target (show (0:ℝ)≤(den:ℝ) by norm_num [den])
  change eval z (turnForm j.turns)≤_ at arcs
  change (P.shell:ℝ)*area z shellEdges≤_ at useShell
  nlinarith only [basic,arcs,psd,charged,useShell,gaugeFee',radialFee,lower,paidR]

end
end DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
