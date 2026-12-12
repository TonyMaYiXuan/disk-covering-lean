module

public import DiskCovering.N26.Lower.B16.Ring.Phase
public import DiskCovering.N26.Lower.B15.Priced.Rotation
public import DiskCovering.N26.Lower.Classification.FaceBudgets

@[expose] public section

namespace DiskCovering.N26.Lower.B16.HardPairs.Residual.B16HardPairs
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (Rotation cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate Uniform.Residual.B16Uniform Ring.Residual.B16Ring.Metric
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Energy.Schur.Exact.HermitianSchur Exact.Certificate.CompactStream
open scoped BigOperators

def owners : List (Vertex×Vertex) := List.ofFn fun i : Anchor =>
  (siteIx (modCenter i.val),siteIx (modCenter (finRotate 16 i).val))

def wholeUpper : ℚ := 34*(1299038106/1000000000)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2
def den : ℚ := 10^8
def floor : ℚ := 33963975/10000000

structure Turn where
  a : Anchor
  b : Anchor
  rot : B15.Priced.Residual.B15Priced.Rotation
  weight : Nat

def Turn.ok (fs : Faces) (t : Turn) : Bool :=
  t.rot.valid && decide (t.rot.left≤ -(cost fs t.b t.a:ℚ)/D0 ∧
    (cost fs t.a t.b:ℚ)/D0≤t.rot.right)

def turnForm : List Turn → Terms 76
  | [] => []
  | t::ts => DiskCovering.N26.Lower.Exact.Kernels.Schur.scale t.weight (t.rot.terms (pinIx t.a) (pinIx t.b)) ++ turnForm ts

def turnCost : List Turn → ℚ
  | [] => 0
  | t::ts => t.weight*t.rot.upper + turnCost ts

structure Job where
  packet : Packet
  ownerWeight : Nat
  turns : List Turn

def Job.form (j : Job) : Terms 76 := ((source.form j.packet.charges ++ turnForm j.turns) ++
  DiskCovering.N26.Lower.Exact.Kernels.Schur.scale j.ownerWeight (cycle owners)) ++ DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-den) (source.target (11/20))

def Job.check (j : Job) : Bool :=
  (j.packet.paid.all (fun p => cornerOK j.packet p.2) && j.turns.all (Turn.ok j.packet.faces)) &&
    (decide (source.cost j.packet.charges+turnCost j.turns+j.ownerWeight*wholeUpper<den*floor) &&
     Energy.Schur.Exact.HermitianSchur.check j.form)

def Job.checkFast (j : Job) : Bool :=
  (j.packet.paid.all (fun p => cornerOK j.packet p.2) && j.turns.all (Turn.ok j.packet.faces)) &&
    (decide (source.cost j.packet.charges+turnCost j.turns+j.ownerWeight*wholeUpper<den*floor) &&
     DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck j.form)

@[csimp] theorem Job.check_eq_fast : Job.check = Job.checkFast := by
  funext j
  simp only [Job.check, Job.checkFast, DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck_eq]

noncomputable section
theorem actual_owners {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces}
    (T : RealizationOf D fs) (p : Packet) :
    area (placement T p) owners=ownerArea D := by
  simp only [owners,area,List.map_ofFn,List.sum_ofFn,Function.comp_apply,at_site,T.outer,T.forward]
  rw [ownerArea,DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image
    (fun i _ j _ eq => D.boundary.owner_injective (congrArg Prod.fst eq))]
  exact T.arc.sum_comp (fun i => cross (D.center (D.boundary.owner i)) (D.center (D.boundary.owner (D.boundary.next i)))/2)

theorem price_sum {n : Nat} (s : Source n) (z : Fin n → Point) (ps : Prices n)
    (ok : ∀ e∈ps,eval z (s.row e.2).terms≤((s.row e.2).upper:ℝ)) :
    eval z (s.form ps)≤(s.cost ps:ℝ) := by
  induction ps with
  | nil => simp [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.form,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.cost,eval]
  | cons h tl ih =>
    obtain ⟨w,a⟩ := h
    rw [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.form,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.cost,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (ok _ (.head _)) (Nat.cast_nonneg _))
      (ih fun e he => ok _ (.tail _ he))

theorem turn_sum {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (p : Packet) (T : RealizationOf D p.faces)
    (cap : R≤workingUpper) (ts : List Turn) (checked : ∀ t∈ts,t.ok p.faces=true) :
    eval (placement T p) (turnForm ts)≤(turnCost ts:ℝ) := by
  obtain ⟨θ,ord,pt⟩ := ordered T cap
  have each (t : Turn) (ok : t.ok p.faces=true) :
      eval (placement T p) (t.rot.terms (pinIx t.a) (pinIx t.b))≤(t.rot.upper:ℝ) := by
    obtain ⟨trig,window⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lo,hi⟩ := of_decide_eq_true window
    have v₀ := valid T cap ord pt t.b t.a
    have v₁ := valid T cap ord pt t.a t.b
    have left : (t.rot.left:ℝ)≤ -(cost p.faces t.b t.a:ℝ)/D0 := by exact_mod_cast lo
    have right : (cost p.faces t.a t.b:ℝ)/D0≤(t.rot.right:ℝ) := by exact_mod_cast hi
    apply t.rot.sound (placement T p) (pinIx t.a) (pinIx t.b) (θ t.a) (θ t.b)
      ((at_pin T p _).trans (pt _)) ((at_pin T p _).trans (pt _)) trig
    rw [sub_div]
    norm_num [D0] at v₀ v₁ left right
    constructor <;> linarith only [v₀,v₁,left,right]
  induction ts with
  | nil => simp [turnForm,turnCost,eval]
  | cons t ts ih =>
    rw [turnForm,turnCost,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (each t (checked t (.head _))) (Nat.cast_nonneg _))
      (ih fun z hz => checked z (.tail _ hz))

theorem job_excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (j : Job)
    (hm : D.m=26) (cap : R≤workingUpper) (T : RealizationOf D j.packet.faces) (ok : j.check=true) : False := by
  obtain ⟨physical,numeric⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨origin,turns⟩ := Bool.and_eq_true_iff.mp physical
  obtain ⟨fee,positive⟩ := Bool.and_eq_true_iff.mp numeric
  let p := j.packet
  let z := placement T p
  have self : present p p.faces=true := List.all_eq_true.mpr fun _ h => decide_eq_true h
  have basic := price_sum source z p.charges (by
    intro e he
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp he
    exact charge_valid T p a.2 (List.all_eq_true.mp origin a mem) self cap)
  have arcs := turn_sum p T cap j.turns (List.all_eq_true.mp turns)
  have hb : D.B=16 := by simpa using (Fintype.card_congr T.arc).symm
  have whole : area z owners≤(wholeUpper:ℝ) := by
    rw [actual_owners T p]
    simpa [hb,wholeUpper,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper] using complement_budget D hm cap ∅
  have target : (floor:ℝ)≤area z source.pins+(11/20:ℝ)*chordSum z source.pins := by
    simpa only [z,source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,at_pin,floor,Rat.cast_div,Rat.cast_ofNat] using lower_tight T cap
  have paid : source.cost p.charges+turnCost j.turns+j.ownerWeight*wholeUpper<den*floor :=
    of_decide_eq_true fee
  have paidR := (Rat.cast_lt (K:=ℝ)).2 paid
  push_cast at paidR
  have psd := Energy.Schur.Exact.HermitianSchur.check_sound _ positive z
  simp only [Job.form,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,cycle_sound,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.target,chord_sound,
    Rat.cast_neg,Rat.cast_natCast] at psd
  have charged := mul_le_mul_of_nonneg_left whole (Nat.cast_nonneg j.ownerWeight : (0:ℝ)≤j.ownerWeight)
  have lower := mul_le_mul_of_nonneg_left target (show (0:ℝ)≤(den:ℝ) by norm_num [den])
  change eval z (turnForm j.turns)≤_ at arcs
  nlinarith only [basic,arcs,psd,charged,lower,paidR]

end
end DiskCovering.N26.Lower.B16.HardPairs.Residual.B16HardPairs

namespace DiskCovering.N26.Lower.B16.HardPairs.Residual.B16HardPairs
open Classification.Uniform Uniform.Residual.B16Uniform Ring.Residual.B16Ring.Metric Exact.Certificate.CompactStream

def readTurn : Reader Turn := fun c => do
  let (a,c) ← DiskCovering.N26.Lower.Residual.index 16 c
  let (b,c) ← DiskCovering.N26.Lower.Residual.index 16 c
  let (l,c) ← readInt c
  let (h,c) ← readInt c
  let (x,c) ← readInt c
  let (y,c) ← readInt c
  let (f,c) ← readInt c
  let (shift,c) ← DiskCovering.N26.Lower.Residual.index 5 c
  let (w,c) ← readNat c
  return (⟨a,b,⟨(l:ℚ)/D0,(h:ℚ)/D0,(x:ℚ)/10^6,(y:ℚ)/10^6,(f:ℚ)/10^9,shift⟩,w⟩,c)

def readJob : Reader Job := fun c => do
  let (p,c) ← readPacket c
  let (w,c) ← readNat c
  let (ts,c) ← readList readTurn c
  return (⟨p,w,ts⟩,c)

def readJobs (p : Payload) := (parse p (readList readJob)).getD []
def checked (p : Payload) : Bool :=
  match parse p (readList readJob) with | none => false | some rows => rows.all Job.check

theorem row_sound {p : Payload} (ok : checked p=true) {j : Job} (hj : j∈readJobs p) : j.check=true := by
  cases eq : parse p (readList readJob) with
  | none => simp [checked,eq] at ok
  | some js =>
    simp only [checked,eq] at ok
    simp only [readJobs,eq,Option.getD_some] at hj
    exact List.all_eq_true.mp ok j hj

end DiskCovering.N26.Lower.B16.HardPairs.Residual.B16HardPairs
