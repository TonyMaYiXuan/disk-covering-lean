module

public import DiskCovering.N26.Lower.B16.K9.Signed.Regions
public import DiskCovering.N26.Lower.B16.UncappedWords.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Signed.Residual.B16NineSigned
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length_nonneg length_sq sqNorm)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Uniform.Residual.B16Uniform
open DiskCovering.N26.Lower.Candidate Candidate.Response HardPairs.Residual.B16HardPairs DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Energy.Schur.Exact.HermitianSchur Exact.Certificate.CompactStream
open Ring.Residual.B16Ring.Metric DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

structure Price where
  word : List Nat
  core : Nat
  packet : Uniform.Residual.B16Uniform.Packet
  referenceWeight : Int
  turns : List Turn
  radial : List (Fin 25 × Nat)
  hub : Nat
  outer : Nat
  shell : Nat
  remaining : Nat
  pool : Nat
  reverse : Bool

def Price.offset (p : Price) : ℚ := if p.reverse then 15/16 else 0
def targetFloor : ℚ := 3378128603/10^9
def hubCap : ℚ := (5*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u-1)^2
def center := siteIx (modCenter 25)

def Price.primary (p : Price) : Terms 76 :=
  ((((source.form p.packet.charges ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-den) (source.target (13/25))) ++
    p.radial.flatMap radialAtom) ++ [((p.hub:ℚ),Atom.norm center)]) ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale p.outer (regionForm p.word 0)) ++
    (DiskCovering.N26.Lower.Exact.Kernels.Schur.scale p.shell (regionForm p.word 4) ++
      (DiskCovering.N26.Lower.Exact.Kernels.Schur.scale p.remaining (regionForm p.word 3) ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale p.pool (regionForm p.word 5)))

def Price.form (p : Price) : Terms 77 :=
  (Energy.Schur.SharedSchurKernel.relabel Bare.Residual.B16Bare.embedded p.primary ++ [((p.referenceWeight:ℚ),Atom.norm Bare.Residual.B16Bare.reference)]) ++
    Bare.Residual.B16Bare.gaugeForm p.turns

def Price.fee (p : Price) : ℚ := source.cost p.packet.charges+radialCost p.radial+p.hub*hubCap+
  p.outer*regionUpper 0+p.shell*regionUpper 4+p.remaining*regionUpper 3+p.pool*regionUpper 5+
  p.referenceWeight+turnCost p.turns

def Price.check (p : Price) : Bool := p.packet.paid.all (fun a => cornerOK p.packet a.2) &&
    (decide (p.fee<den*targetFloor) && Energy.Schur.Exact.HermitianSchur.check p.form)

def Price.checkFast (p : Price) : Bool := p.packet.paid.all (fun a => cornerOK p.packet a.2) &&
    (decide (p.fee<den*targetFloor) && DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck p.form)

@[csimp] theorem Price.check_eq_fast : Price.check = Price.checkFast := by
  funext p
  simp only [Price.check, Price.checkFast, DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck_eq]

def Price.fits (p : Price) (w : List Nat) (fs : Faces) : Bool :=
  (p.word==w && present p.packet fs) &&
    (let M := closed fs
     p.turns.all (fun t => t.rot.valid && decide
       (t.rot.left≤lowerAngle M t.b-p.offset ∧ upperAngle M t.b-p.offset≤t.rot.right)))

def Price.fanCheck (p : Price) (f : List (List Nat)) : Bool :=
  let fs := Caps.Residual.B16Caps.Fans.network f p.core
  !Ring.Residual.B16Ring.Metric.consistent fs || p.fits p.word fs

def Price.verified (p : Price) : Bool :=
  p.check && (Caps.Residual.B16Caps.Fans.refinements p.word).all p.fanCheck

def readPrice : Reader Price := fun c => do
  let (w,c) ← readList readNat c
  let (m,c) ← readNat c
  let (p,c) ← Uniform.Residual.B16Uniform.readPacket c
  let (unit,c) ← readInt c
  let (ts,c) ← readList readTurn c
  let (rs,c) ← readList (fun c => do
    let (i,c) ← Uniform.Residual.B16Uniform.index 25 c
    let (n,c) ← readNat c
    return ((i,n),c)) c
  let (hub,c) ← readNat c
  let (owners,c) ← readNat c
  let (shell,c) ← readNat c
  let (remaining,c) ← readNat c
  let (pool,c) ← readNat c
  let (reverse,c) ← Uniform.Residual.B16Uniform.index 2 c
  return (⟨w,m,p,unit,ts,rs,hub,owners,shell,remaining,pool,reverse.val==1⟩,c)

def rows (p : Payload) := (parse p (readList readPrice)).getD []
def checked (p : Payload) : Bool :=
  match parse p (readList readPrice) with | none => false | some ps => ps.all Price.verified

theorem row_ok {p : Payload} (ok : checked p=true) {q : Price} (mem : q∈rows p) : q.verified=true := by
  cases eq : parse p (readList readPrice) with
  | none => simp [checked,eq] at ok
  | some ps =>
    simp only [checked,eq] at ok
    exact List.all_eq_true.mp ok _ (by simpa only [rows,eq,Option.getD_some] using mem)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (single : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={A.root.val}) (cap : R≤workingUpper)
    {fs : Faces} (T : RealizationOf D fs) (lab : T.label=label D A hb cut)

include hm hb s9 ten full single cap lab in
theorem excludes (p : Price) (ok : p.check=true) (fitted : p.fits (word D A hb cut) fs=true) : False := by
  obtain ⟨physical,numerical⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨strict,hpd⟩ := Bool.and_eq_true_iff.mp numerical
  obtain ⟨mapped,angles⟩ := Bool.and_eq_true_iff.mp fitted
  obtain ⟨name,contains⟩ := Bool.and_eq_true_iff.mp mapped
  have same : p.word=word D A hb cut := beq_iff_eq.mp name
  let z := placement T p.packet
  obtain ⟨θ,ord,pts⟩ := ordered T cap
  let ref := unitAt (2*Real.pi*((p.offset:ℝ)-gauge θ))
  let Z := Bare.Residual.B16Bare.extended z ref
  have baseZ : Z ∘ Bare.Residual.B16Bare.embedded=z := Bare.Residual.B16Bare.extended_embed z ref
  have unit : sqNorm (Z Bare.Residual.B16Bare.reference)=1 := by
    simp only [Z,Bare.Residual.B16Bare.extended,ite_true,ref,unitAt,sqNorm]
    nlinarith only [Real.sin_sq_add_cos_sq (2*Real.pi*((p.offset:ℝ)-gauge θ))]
  have rods := price_sum source z p.packet.charges (by
    intro e he
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp he
    exact charge_valid T p.packet a.2 (List.all_eq_true.mp physical a mem) contains cap)
  have gaugeFee := Bare.Residual.B16Bare.gaugeSum T p.packet cap ord pts p.offset p.turns (List.all_eq_true.mp angles)
  have radii := radialSum p.radial (radialActual D A hb cut s9 cap T lab p.packet)
  have ecc := (singleton_eccentricity D cap single).2
  have hubLabel : T.label (modCenter 25)=A.root.val := by
    rw [lab]
    have neg : ¬(A.rim.size=8 ∧ (originalBlock A.root).card=10) := by omega
    have out : ¬(25<16+A.rim.size) := by omega
    simp [label,modCenter,out,neg]
  have hub : sqNorm (z center)≤(hubCap:ℝ) := by
    rw [show z center=D.center A.root.val from (at_site T p.packet _).trans (congrArg D.center hubLabel),←length_sq]
    have radius := (div_lt_iff₀ workingUpper_pos).mp ecc
    have prod : (5-1/workingUpper)*workingUpper=5*workingUpper-1 := by field_simp
    rw [prod] at radius
    simpa [hubCap,workingUpper,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,sq] using mul_self_le_mul_self (length_nonneg _) radius.le
  have budgets (i : Fin 6) : eval z (regionForm p.word i)≤(regionUpper i:ℝ) := by
    rw [same]
    exact region_valid D A hm hb cut s9 ten full cap T lab p.packet i
  have hhub := mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg p.hub : (0:ℝ)≤p.hub)
  have ho := mul_le_mul_of_nonneg_left (budgets 0) (Nat.cast_nonneg p.outer : (0:ℝ)≤p.outer)
  have hs := mul_le_mul_of_nonneg_left (budgets 4) (Nat.cast_nonneg p.shell : (0:ℝ)≤p.shell)
  have hr := mul_le_mul_of_nonneg_left (budgets 3) (Nat.cast_nonneg p.remaining : (0:ℝ)≤p.remaining)
  have hp := mul_le_mul_of_nonneg_left (budgets 5) (Nat.cast_nonneg p.pool : (0:ℝ)≤p.pool)
  have target : (targetFloor:ℝ)≤DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area z source.pins+(13/25:ℝ)*chordSum z source.pins := by
    simpa only [z,source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      at_pin,targetFloor,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using B16NineSigned.lower_tight T cap
  have lower := mul_le_mul_of_nonneg_left target (show (0:ℝ)≤(den:ℝ) by norm_num [den])
  have bound : (p.fee:ℝ)<(den:ℝ)*(targetFloor:ℝ) := by exact_mod_cast (of_decide_eq_true strict : p.fee<den*targetFloor)
  simp only [Price.fee,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at bound
  have refValue : eval Z [((p.referenceWeight:ℚ),Atom.norm Bare.Residual.B16Bare.reference)]=(p.referenceWeight:ℝ) := by
    simp [eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,unit]
  have hubValue : eval z [((p.hub:ℚ),Atom.norm center)]=(p.hub:ℝ)*sqNorm (z center) := by
    simp [eval,Energy.Schur.Exact.HermitianSchur.Atom.eval]
  have h := Energy.Schur.Exact.HermitianSchur.check_sound _ hpd Z
  simp only [Price.form,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,Energy.Schur.SharedSchurKernel.eval_relabel,baseZ,Price.primary,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.target,cycle_sound,chord_sound,refValue,hubValue,Rat.cast_neg,Rat.cast_natCast,
    Rat.cast_div,Rat.cast_ofNat] at h
  change eval Z (Bare.Residual.B16Bare.gaugeForm p.turns)≤_ at gaugeFee
  change eval z (p.radial.flatMap radialAtom)≤_ at radii
  nlinarith only [rods,gaugeFee,radii,hhub,ho,hs,hr,hp,lower,h,bound]

include hm hb s9 ten full single cap in
theorem original (p : Price) (passed : p.verified=true) (name : p.word=word D A hb cut)
    (core : UncappedWords.Residual.B16UncappedWords.includes p.core (centralCode D A hb cut)=true) : False := by
  let fan := Caps.Residual.B16Caps.Fans.fan D hb A full cut
  obtain ⟨T,lab⟩ := Caps.Residual.B16Caps.Fans.realization D A hb full cut cap hm (by omega)
  have inside (f : Finset Center) (mem : f∈Caps.Residual.B16Caps.Fans.network fan p.core) :
      f∈Caps.Residual.B16Caps.Fans.network fan (centralCode D A hb cut) := by
    rcases List.mem_append.mp mem with inner|outside
    · apply List.mem_append_left
      rcases List.mem_append.mp inner with rim|inside
      · exact List.mem_append_left _ rim
      · exact List.mem_append_right _ (UncappedWords.Residual.B16UncappedWords.subcore core _ inside)
    · exact List.mem_append_right _ outside
  let S : RealizationOf D (Caps.Residual.B16Caps.Fans.network fan p.core) :=
    ⟨T.arc,T.forward,T.label,T.outer,fun f hf => T.faces f (inside f hf)⟩
  unfold Price.verified at passed
  obtain ⟨good,fans⟩ := Bool.and_eq_true_iff.mp passed
  have here : fan∈Caps.Residual.B16Caps.Fans.refinements p.word := by
    rw [name]
    exact Caps.Residual.B16Caps.Fans.in_domain D hb cap hm A full cut
  have row : p.fanCheck fan=true := List.all_eq_true.mp fans fan here
  unfold Price.fanCheck at row
  dsimp only at row
  rcases Bool.or_eq_true_iff.mp row with inconsistent|paid
  · have contra : Ring.Residual.B16Ring.Metric.consistent (Caps.Residual.B16Caps.Fans.network fan p.core)=false := by
      simpa only [Bool.not_eq_true'] using inconsistent
    exact Bool.noConfusion (contra.symm.trans (Ring.Residual.B16Ring.Metric.actual_consistent S cap))
  · have matchWord : p.fits (word D A hb cut) (Caps.Residual.B16Caps.Fans.network fan p.core)=true := by
      rw [←name]
      exact paid
    exact excludes D A hm hb cut s9 ten full single cap S lab p good matchWord

end
end DiskCovering.N26.Lower.B16.K9.Signed.Residual.B16NineSigned
