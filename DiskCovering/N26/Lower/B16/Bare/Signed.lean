module

public import DiskCovering.N26.Lower.B16.Bare.Regions
meta import DiskCovering.N26.Lower.B16.Bare.Regions

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Uniform.Residual.B16Uniform
open Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Candidate Candidate.Response HardPairs.Residual.B16HardPairs DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Energy.Schur.Exact.HermitianSchur
open DiskCovering.Geometry.UnitDiskVoronoi Exact.Certificate.CompactStream Ring.Residual.B16Ring.Metric DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def oneFloor : ℚ := 8*(382683432365089/10^15+1-923879532511287/10^15)

set_option maxRecDepth 100000 in
private theorem unitValues :
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (1/16) (382683432365089/10^15) 1=true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn (1/16) 0 (923879532511287/10^15)=true := by native_decide

noncomputable section

theorem one_lower {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces} (T : RealizationOf D fs)
    (p : Uniform.Residual.B16Uniform.Packet) (cap : R≤workingUpper) : (oneFloor:ℝ)≤
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area (placement T p) source.pins+chordSum (placement T p) source.pins := by
  have hb : D.B=16 := by simpa using (Fintype.card_congr T.arc).symm
  have hg (i : Fin D.B) : 2*D.halfArc i∈Set.Icc 0 (Real.pi/4) := by
    refine ⟨by linarith [D.halfArc_pos i],?_⟩
    rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    have step := (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [Candidate.Response.cap])
      ((D.rho_lt.trans_le cap).trans_le workingUpper_le_sin_physicalCap) i
    have h := mul_lt_mul_of_pos_left step Real.pi_pos
    norm_num [Candidate.Response.cap] at h
    nlinarith only [h,Real.pi_pos]
  have hw : (∑ _ : Fin D.B, (1/16:ℝ))=1 := by norm_num [hb]
  have j := convex_integrand.map_sum_le (t:=Finset.univ) (w:=fun _ : Fin D.B => (1/16:ℝ))
    (p:=fun i => 2*D.halfArc i) (fun _ _ => by norm_num) hw (fun i _ => hg i)
  simp only [smul_eq_mul,←Finset.mul_sum,D.halfArc_sum] at j
  have sn := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ unitValues.1).1
  have cs := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ unitValues.2).2
  have target : (oneFloor:ℝ)≤pinObjective D := by
    rw [pinObjective_eq]
    rw [show (1/16:ℝ)*(2*Real.pi)=2*Real.pi*(1/16:ℝ) by ring] at j
    unfold integrand at j
    change _≤(1/2)*(∑ i,(Real.sin (2*D.halfArc i)+1-Real.cos (2*D.halfArc i))) 
    simp only [Finset.sum_sub_distrib] at j
    norm_num [oneFloor] at sn cs ⊢
    linarith only [j,sn,cs]
  have ar := anchor_sum T (fun u v => cross u v/2)
  have ds := anchor_sum T (fun u v => sqDist u v/4)
  simp only [source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,Function.comp_apply,at_pin,ar,ds]
  simp only [pinObjective,Energy.Analytic.CircleAnchorArea.area] at target
  simp only [←Finset.sum_div]
  linarith only [target]

end

structure Signed where
  price : Price
  regions : List (Fin 6 × Nat)
  word : List Nat
  reverse : Bool

def Signed.offset (s : Signed) : ℚ := if s.reverse then 15/16 else 0

def regionFormSum (w : List Nat) (rs : List (Fin 6×Nat)) :=
  rs.flatMap fun r => DiskCovering.N26.Lower.Exact.Kernels.Schur.scale r.2 (regionForm w r.1)

def regionFee (rs : List (Fin 6×Nat)) : ℚ := (rs.map fun r => r.2*regionUpper r.1).sum
def Signed.primary (s : Signed) : Terms 76 :=
  let p := s.price
  let j := p.job
  ((((source.form j.packet.charges ++ turnForm j.turns) ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale j.ownerWeight (cycle owners)) ++
      DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-den) (source.target 1)) ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale p.shell (cycle shellEdges)) ++
      (p.radial.flatMap radialAtom ++ regionFormSum s.word s.regions)

def Signed.form (s : Signed) : Terms 77 := (Energy.Schur.SharedSchurKernel.relabel embedded s.primary ++
  [((s.price.unitWeight:ℚ),Atom.norm reference)]) ++ gaugeForm s.price.gauges

def Signed.fee (s : Signed) : ℚ :=
  let p := s.price
  let j := p.job
  source.cost j.packet.charges+turnCost j.turns+j.ownerWeight*wholeUpper+p.shell*shellUpper+
    p.unitWeight+turnCost p.gauges+radialCost p.radial+regionFee s.regions

def Signed.check (s : Signed) : Bool :=
  let p := s.price
  let j := p.job
  ((j.packet.paid.all (fun e => cornerOK j.packet e.2) && j.turns.all (HardPairs.Residual.B16HardPairs.Turn.ok j.packet.faces)) &&
    p.gauges.all (fun t => gaugeOK j.packet.faces t s.offset)) &&
    (decide (s.fee<den*oneFloor) && Energy.Schur.Exact.HermitianSchur.check s.form)

def Signed.checkFast (s : Signed) : Bool :=
  let p := s.price
  let j := p.job
  ((j.packet.paid.all (fun e => cornerOK j.packet e.2) && j.turns.all (HardPairs.Residual.B16HardPairs.Turn.ok j.packet.faces)) &&
    p.gauges.all (fun t => gaugeOK j.packet.faces t s.offset)) &&
    (decide (s.fee<den*oneFloor) && DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck s.form)

@[csimp] theorem Signed.check_eq_fast : Signed.check = Signed.checkFast := by
  funext s
  simp only [Signed.check, Signed.checkFast, DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck_eq]

def readSigned : Reader Signed := fun c => do
  let (p,c) ← readPrice c
  let (rs,c) ← readList (fun c => do
    let (i,c) ← Uniform.Residual.B16Uniform.index 6 c
    let (w,c) ← readNat c
    return ((i,w),c)) c
  let (word,c) ← readList readNat c
  let (rev,c) ← Uniform.Residual.B16Uniform.index 2 c
  return (⟨p,rs,word,rev.val==1⟩,c)

def signedRows (p : Payload) := (parse p (readList readSigned)).getD []
def signedCheck (p : Payload) : Bool :=
  match parse p (readList readSigned) with | none => false | some rs => rs.all Signed.check

noncomputable section

private theorem sumRegions {z : Vertex→Point} (w : List Nat) (rs : List (Fin 6×Nat))
    (good : ∀i,eval z (regionForm w i)≤(regionUpper i:ℝ)) :
    eval z (regionFormSum w rs)≤(regionFee rs:ℝ) := by
  induction rs with
  | nil => simp [regionFormSum,regionFee,eval]
  | cons r rs ih =>
    simp only [regionFormSum,regionFee,List.flatMap_cons,List.map_cons,List.sum_cons,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,
      DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at ih ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left (good _) (Nat.cast_nonneg r.2)) ih

theorem Signed.excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (cap : R≤workingUpper) (s : Signed) (name : s.word=Ring.Residual.B16Ring.word D A hb cut)
    (T : RealizationOf D s.price.job.packet.faces) (lab : T.label=label D A hb cut) (ok : s.check=true) : False := by
  obtain ⟨physical,num⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨basis,gauges⟩ := Bool.and_eq_true_iff.mp physical
  obtain ⟨origin,turns⟩ := Bool.and_eq_true_iff.mp basis
  obtain ⟨bill,positive⟩ := Bool.and_eq_true_iff.mp num
  let P := s.price
  let j := P.job
  let p := j.packet
  let z := placement T p
  obtain ⟨θ,ord,pts⟩ := ordered T cap
  let ref := unitAt (2*Real.pi*((s.offset:ℝ)-gauge θ))
  let Z := extended z ref
  have baseZ : Z ∘ embedded=z := extended_embed z ref
  have unit : sqNorm (Z reference)=1 := by
    simp only [Z,extended,ite_true,ref,unitAt,sqNorm]
    nlinarith only [Real.sin_sq_add_cos_sq (2*Real.pi*((s.offset:ℝ)-gauge θ))]
  have self : present p p.faces=true := List.all_eq_true.mpr fun _ h => decide_eq_true h
  have basic := price_sum source z p.charges (by
    intro e he
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp he
    exact charge_valid T p a.2 (List.all_eq_true.mp origin a mem) self cap)
  have arcCost := turn_sum p T cap j.turns (List.all_eq_true.mp turns)
  have gaugeCost := gaugeSum T p cap ord pts s.offset P.gauges (List.all_eq_true.mp gauges)
  have radialPrice := radialSum P.radial (radialActual D A hb cut s8 cap T lab p)
  have regions := sumRegions (z:=z) s.word s.regions (by
    rw [name]
    exact region_valid D A hm hb cut s8 ten full cap T lab p)
  have whole : DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area z owners≤(wholeUpper:ℝ) := by
    rw [actual_owners T p]
    simpa [hb,wholeUpper,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper] using complement_budget D hm cap ∅
  have charged := mul_le_mul_of_nonneg_left whole (Nat.cast_nonneg j.ownerWeight : (0:ℝ)≤j.ownerWeight)
  have useShell := mul_le_mul_of_nonneg_left (actual_shell D A hb cut s8 ten cap T lab p)
    (Nat.cast_nonneg P.shell : (0:ℝ)≤P.shell)
  have lower := mul_le_mul_of_nonneg_left (one_lower T p cap) (show (0:ℝ)≤(den:ℝ) by norm_num [den])
  have paid : s.fee<den*oneFloor := of_decide_eq_true bill
  have paidR := (Rat.cast_lt (K:=ℝ)).2 paid
  simp only [Signed.fee,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at paidR
  have h := Energy.Schur.Exact.HermitianSchur.check_sound _ positive Z
  simp only [Signed.form,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,Energy.Schur.SharedSchurKernel.eval_relabel,baseZ,Signed.primary,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,
    cycle_sound,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.target,chord_sound,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,unit,Rat.cast_neg,Rat.cast_natCast,Rat.cast_one,Rat.cast_intCast,
    mul_one,one_mul,add_zero] at h
  change eval z (turnForm j.turns)≤_ at arcCost
  change eval Z (gaugeForm P.gauges)≤_ at gaugeCost
  change eval z (P.radial.flatMap radialAtom)≤_ at radialPrice
  change (P.shell:ℝ)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area z shellEdges≤_ at useShell
  nlinarith only [basic,arcCost,gaugeCost,radialPrice,regions,charged,useShell,lower,paidR,h]

end
end DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
