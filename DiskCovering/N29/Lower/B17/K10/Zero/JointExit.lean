module

public import DiskCovering.N29.Lower.B17.K10.Zero.JointPhase
meta import DiskCovering.N29.Lower.B17.K10.Zero.JointPhase

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (capped)
open Geometry.Basic (cross dot length sqNorm)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Residual.Receiver00 K11.Classification.SeventeenEleven.Ear Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows DiskCovering.N29.Lower.Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open scoped Classical BigOperators
noncomputable section
variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}

theorem charged_table : DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (2/17) ⟨sinLower,1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (2/17) ⟨-1,cosUpper⟩=true ∧
    chargedFloor≤17*(sinLower+(1-cosUpper)/2)/2:=by native_decide

theorem charged (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) : (chargedFloor:ℝ)≤charge (fun j=>P.points j.val):=by
  let q:=fun j : Slot=>P.points j.val;let v:=P.gaps
  have H:OrderedAnchors q v:=⟨fun i=>by simpa only [Residual.Receiver00.normSq,sqNorm,pow_two] using P.winding.unit_length i,
    fun i=>(P.winding.bounded i).1,fun i=>(P.winding.bounded i).2,P.winding.winding,P.winding.transport⟩
  have range (i : Slot) : v i∈Set.Icc (0:ℝ) (449/1000):=by
    have hi:=H.capped i;norm_num [Residual.Receiver00.cap] at hi;exact ⟨H.nonnegative i,by linarith only [hi,Real.pi_lt_d4]⟩
  have J:=B15.Classification.FifteenSmall.convex.map_sum_le (w:=fun _ : Slot=>(1/17:ℝ)) (t:=Finset.univ) (fun _ _=>by norm_num) (by norm_num) (fun i _=>range i)
  simp only [smul_eq_mul,←Finset.mul_sum,H.degree_one] at J
  have S:=(DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound charged_table.1).1
  have C:=(DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound charged_table.2.1).2
  have term (i : Slot) : cross (q i) (q (i+1))+sqDist (q i) (q (i+1))/4=B15.Classification.FifteenSmall.h (v i):=by
    have t:=H.transport i;change q (i+1)=rotate (v i) (q i) at t;rw [t]
    have unit:=H.unit_length i;dsimp only [rotate,cross,sqDist,B15.Classification.FifteenSmall.h,normSq] at unit ⊢
    have trig:=Real.sin_sq_add_cos_sq (v i)
    linear_combination (norm := ring_nf) (Real.sin (v i)+(1-Real.cos (v i))/2)*unit+
      (((q i).1)^2+((q i).2)^2)/4*trig
  change (chargedFloor:ℝ)≤charge q
  simp only [charge,term]
  rw [show (1/17:ℝ)*(2*Real.pi)=Real.pi*(2/17) by ring,B15.Classification.FifteenSmall.h] at J
  have floor:(chargedFloor:ℝ)≤17*((sinLower:ℝ)+(1-(cosUpper:ℝ))/2)/2:=by exact_mod_cast charged_table.2.2
  norm_num at S C
  linarith only [floor,J,S,C]

def findPhase (a b : ℚ) : Nat→Nat→Nat→Nat
  | 0,l,_=>l
  | k+1,l,h=>if l≥h then l else
    let m:=(l+h)/2;let p:=phaseAt m
    if p.lo<a ∨ (p.lo=a ∧ p.hi<b) then findPhase a b k (m+1) h else findPhase a b k l m
def index (m : T) (i j : Slot) :=findPhase (lower m i j) (upper m i j) 16 0 windows.size
def pairs : List (Slot×Slot):=(List.finRange 17).flatMap (fun i=>((List.finRange 17).filter (fun j=>decide (i<j))).map (fun j=>(i,j)))
def phasePassed : Array Bool:=Array.ofFn (fun j : Fin windows.size=>supported (phaseAt j.val))
def rowCheck (m : T) (i j : Slot) :=let k:=index m i j;let p:=phaseAt k
  decide (k<windows.size ∧ fits m i j p) && phasePassed.getD k false
def audit (m : T) :=pairs.all (fun z=>rowCheck m z.1 z.2)
def sampleMatrix:=pass (short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g sampleId)) rounds
theorem first_source : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate sampleId=3 ∧ pairs.length=136 ∧
    (pairs.map (fun z=>index sampleMatrix z.1 z.2)).toArray=sampleEntries ∧ audit sampleMatrix=true:=by native_decide

attribute [local irreducible] windows phaseAt JointPaths.short in
theorem joint_pair (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (i j : Slot) (fwd : i<j)
    (done : audit (pass (short g) rounds)=true) :
    (let p:=phaseAt (index (pass (short g) rounds) i j);
     -(p.cosine:ℝ)*dot (P.points i.val) (P.points j.val)-(p.sine:ℝ)*cross (P.points i.val) (P.points j.val)≤(p.intercept:ℝ)) := by
  have mem:(i,j)∈pairs:=by simp [pairs,fwd]
  let m := pass (short g) rounds
  let k := index m i j
  let p := phaseAt k
  have all : pairs.all (fun z=>rowCheck m z.1 z.2)=true := done
  have row : rowCheck m i j=true := List.all_eq_true.mp all (i,j) mem
  change (decide (k<windows.size ∧ fits m i j p) && phasePassed.getD k false)=true at row
  obtain ⟨pos,test⟩:=Bool.and_eq_true_iff.mp row
  have facts : k<windows.size ∧ fits m i j p := of_decide_eq_true pos
  have pay : supported p=true := by
    simpa only [phasePassed,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dite_eq_left facts.1,Option.getD_some] using test
  exact actual P cap rounds i j p pay facts.2
theorem sample_pair (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g sampleId) r) (cap : r≤(Root.cap:ℝ)) (i j : Slot) (fwd : i<j) :
    (let p:=phaseAt (index sampleMatrix i j);
     -(p.cosine:ℝ)*dot (P.points i.val) (P.points j.val)-(p.sine:ℝ)*cross (P.points i.val) (P.points j.val)≤(p.intercept:ℝ)) :=
  joint_pair P cap i j fwd first_source.2.2.2
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (raw)
open Geometry.Basic (cross dot)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section
variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}
def realIntercept (a b c s : ℝ) := |Real.cos (Real.pi*(a+b))-c| + |Real.sin (Real.pi*(a+b))-s| - Real.cos (Real.pi*(b-a))

theorem continuous (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (i j : Slot) (fwd : i<j) (c s : ℝ) :
    (let m:=pass (short g) rounds
     let a:=max 0 (lower m i j:ℝ)
     let b:=min 1 (upper m i j:ℝ);
     -c*dot (P.points i.val) (P.points j.val)-s*cross (P.points i.val) (P.points j.val)≤realIntercept a b c s) := by
  let m:=pass (short g) rounds;let a:=max 0 (lower m i j:ℝ);let b:=min 1 (upper m i j:ℝ)
  let v:=P.turn j.val-P.turn i.val;let mid:=Real.pi*(a+b);let d:=Real.pi*(b-a);let t:=2*Real.pi*v
  have w:=window P cap rounds i j;have base:=span_range P i j fwd.le
  have l:a≤v:=max_le base.1 w.1
  have u:v≤b:=le_min base.2 w.2
  have da:|t-mid|≤d:=by apply abs_le.mpr;dsimp only [t,mid,d];constructor <;>
                           nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr l),mul_nonneg Real.pi_pos.le (sub_nonneg.mpr u)]
  have width:d≤Real.pi:=by
    dsimp only [d]
    have aa : 0≤a := le_max_left _ _
    have bb : b≤1 := min_le_left _ _
    nlinarith only [mul_nonneg Real.pi_pos.le aa,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bb)]
  have cost:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t-mid)) width da;rw [Real.cos_abs,Real.cos_sub] at cost
  have error (x y : ℝ) (bounded : |y|≤1) : x*y≤|x|:=(le_abs_self _).trans (by rw [abs_mul];simpa only [mul_one] using mul_le_mul_of_nonneg_left bounded (abs_nonneg x))
  have cs:=error (Real.cos mid-c) (Real.cos t) (Real.abs_cos_le_one _)
  have sn:=error (Real.sin mid-s) (Real.sin t) (Real.abs_sin_le_one _)
  have raw:=frame P i j;have A:=congrArg Prod.fst raw;have B:=congrArg Prod.snd raw
  change dot _ _=Real.cos t at A;change cross _ _=Real.sin t at B
  change -c*dot _ _-s*cross _ _≤realIntercept a b c s;rw [A,B]
  change _≤|Real.cos mid-c| + |Real.sin mid-s| - Real.cos d;linarith only [cost,cs,sn]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (Measured check checked raw)
open Geometry.Basic (cross dot)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}
structure Prices (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) : Prop where
  base : (chargedFloor:ℝ)≤Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.charge (fun j=>U.points j.val)
  winding : ∀ i j : Slot,let m:=pass (short g) rounds
    (lower m i j:ℝ)≤U.turn j.val-U.turn i.val ∧ U.turn j.val-U.turn i.val≤(upper m i j:ℝ)
  continuous : ∀ i j : Slot,i<j→∀ c s : ℝ,(let m:=pass (short g) rounds;
    -c*dot (U.points i.val) (U.points j.val)-s*cross (U.points i.val) (U.points j.val)≤
      realIntercept (max 0 (lower m i j:ℝ)) (min 1 (upper m i j:ℝ)) c s)
  source : (g=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g sampleId ∨ audit (pass (short g) rounds)=true)→
    ∀ i j : Slot,i<j→(let m:=pass (short g) rounds;let p:=phaseAt (index m i j);
      -(p.cosine:ℝ)*dot (U.points i.val) (U.points j.val)-(p.sine:ℝ)*cross (U.points i.val) (U.points j.val)≤(p.intercept:ℝ))
theorem prices (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) : Prices U:=by
  refine ⟨charged U,window U cap rounds,continuous U cap,?_⟩
  intro test i j fwd
  rcases test with real|check
  · subst g;exact sample_pair U cap i j fwd
  · exact joint_pair U cap i j fwd check
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
structure Supplied (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends toMoments : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Measured D Q hb cover where
  original_windows : (origins D hb).card=0 →
    let C:=toMoments.toCoordinates
    ∃ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,∃ s b,
      width C.cumulative p=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i ∧ (∀ j,width C.cumulative C.pose j=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i (perm s b j)) ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C i ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≤1→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed i=false) ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.ticket C.key i=false) ∧
      ∃ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Charges U ∧ Prices U ∧
        ∀ k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked C.key k=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2

theorem original_windows (D : PhysicalDiagram d mark r) (cap : r≤(Root.cap:ℝ))
    (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Measured D Q hb cover)) : Nonempty (Supplied D Q hb cover):=by
  obtain ⟨R⟩:=stock;refine ⟨⟨R,?_⟩⟩;intro none
  obtain ⟨i,p,s,b,e,w,src,prior,common,U,paid,loc,area,mom,ports⟩:=R.original_moments none
  exact ⟨i,p,s,b,e,w,src,prior,common,U,paid,loc,area,mom,prices U cap,ports⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
