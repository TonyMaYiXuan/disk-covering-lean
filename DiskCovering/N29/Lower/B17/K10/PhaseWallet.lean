module

public import DiskCovering.N29.Lower.B17.K10.WholeWalletCertified
public import DiskCovering.N29.Lower.B17.K10.ShellWindow
public import DiskCovering.N29.Lower.Exact.CirclePhaseSupport
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (width)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm unitDisk_iff)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows DiskCovering.N29.Lower.Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open SparseSource.Box.Schur BoxBlocks.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur
open DiskCovering.Energy.Schur.Exact.HermitianSchur Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators

variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}

abbrev Destination := Sum Slot Central.Classification.SeventeenCentral.Annular.ShellSlot
structure Link where
  start : Slot
  dest : Destination
  halfTurns : Int
  phase : DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase
  deriving Inhabited

def sgn (v : Link) : ℚ := if v.halfTurns%2=0 then 1 else -1
def target : Destination → Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Node
  | .inl i=>Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa i
  | .inr j=>Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sh j
def point (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) : Destination → Point
  | .inl i=>U.points i.val
  | .inr j=>Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j
def radial : Destination → ℚ
  | .inl _=>1
  | .inr _=>1-3*800/3609
def account (v : Link) :=
  Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-(sgn v)*v.phase.cosine) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.xy (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa v.start) (target v.dest)) ++
  Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-(sgn v)*v.phase.sine) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.det (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa v.start) (target v.dest))
def cost (v : Link) := v.phase.cosError+v.phase.sinError-radial v.dest*v.phase.cosWidth

noncomputable def within (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (l : Link) : Prop :=
  let b:=point U l.dest
  let a:=U.points l.start.val
  ∃ t : ℝ,(l.phase.lo:ℝ)≤t ∧ t≤(l.phase.hi:ℝ) ∧
    dot a b=(sgn l:ℝ)*length b*Real.cos (2*Real.pi*t) ∧
    cross a b=(sgn l:ℝ)*length b*Real.sin (2*Real.pi*t)

theorem length_bounds (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (sites : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.SiteCosts U) (j : Destination) :
    (radial j:ℝ)≤length (point U j) ∧ length (point U j)≤1 := by
  cases j with
  | inl i => simp [radial,point,length,U.winding.unit_length i]
  | inr j =>
    have low:=sites.shell_radius j
    have top:=(unitDisk_iff _).mp (U.centers_in_disk (Central.Classification.SeventeenCentral.Annular.sh j))
    change (1-3*(Root.cap:ℝ))^2≤sqNorm (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j) at low
    change sqNorm (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j)≤1 at top
    have len:=length_sq (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j)
    have pos:=length_nonneg (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j)
    change ((1-3*800/3609:ℚ):ℝ)≤length (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j) ∧ length (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j)≤1
    norm_num [Root.cap] at low ⊢
    constructor <;> nlinarith [low,top,len,pos]

theorem target_eq {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U)
    (v : Destination) : Z.z (target v)=point U v := by
  cases v with
  | inl t=>exact Z.hands t
  | inr t=>exact (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.names Z).2 t

theorem price {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U)
    (sites : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.SiteCosts U) (v : Link) (ok : DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported v.phase=true)
    (pos : 0≤v.phase.cosError+v.phase.sinError ∧ 0≤v.phase.cosWidth) (hit : within U v) :
    Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (account v)≤(cost v:ℝ) := by
  obtain ⟨t,l,h,co,si⟩:=hit
  have shape:=DiskCovering.N29.Lower.Exact.CirclePhaseSupport.support v.phase ok l h
  have mul:=mul_le_mul_of_nonneg_left shape (length_nonneg (point U v.dest))
  have range:=length_bounds U sites v.dest
  have ec:(0:ℝ)≤(v.phase.cosError:ℝ)+(v.phase.sinError:ℝ):=by exact_mod_cast pos.1
  have cw:(0:ℝ)≤(v.phase.cosWidth:ℝ):=by exact_mod_cast pos.2
  have errors:=mul_le_mul_of_nonneg_right range.2 ec
  have width:=mul_le_mul_of_nonneg_right range.1 cw
  have anchor (j : Slot) : Z.z (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa j)=U.points j.val:=Z.hands j
  simp only [account,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_append,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_weight,Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.xy,Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.det,
    Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,target_eq U Z,anchor,cost]
  rw [co,si]
  unfold DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase.intercept at mul
  push_cast at mul ⊢
  by_cases even:v.halfTurns%2=0 <;> simp [sgn,even] <;> nlinarith only [mul,errors,width]

/-- Return an original geometric phase to the stored half-turn window. -/
theorem from_frame (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (v : Link) (t : ℝ)
    (lo : (v.phase.lo:ℝ)+(v.halfTurns:ℝ)/2≤t) (hi : t≤(v.phase.hi:ℝ)+(v.halfTurns:ℝ)/2)
    (a : dot (U.points v.start.val) (point U v.dest)=length (point U v.dest)*Real.cos (2*Real.pi*t))
    (b : cross (U.points v.start.val) (point U v.dest)=length (point U v.dest)*Real.sin (2*Real.pi*t)) :
    within U v := by
  let u:=t-(v.halfTurns:ℝ)/2
  have phase : 2*Real.pi*t=2*Real.pi*u+(v.halfTurns:ℝ)*Real.pi := by dsimp [u];ring
  have sign : (-1:ℝ)^v.halfTurns=(sgn v:ℝ) := by
    rw [neg_one_zpow_eq_ite]
    have parity : Even v.halfTurns ↔ v.halfTurns%2=0 := by
      constructor
      · rintro ⟨k,eq⟩;omega
      · intro h;exact ⟨v.halfTurns/2,by omega⟩
    by_cases h:Even v.halfTurns
    · simp [sgn,h,parity.mp h]
    · have hm : v.halfTurns%2 ≠ 0 := fun eq => h (parity.mpr eq)
      simp [sgn,h,hm]
  refine ⟨u,by dsimp [u];linarith,by dsimp [u];linarith,?_,?_⟩
  · rw [a,phase,Real.cos_add_int_mul_pi,sign];ring
  · rw [b,phase,Real.sin_add_int_mul_pi,sign];ring

def covered (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (v : Link) := match v.dest with
  | .inr s =>
    let m:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    decide (∃ a b : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow.Foot,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow.fits m g v.start s
      (v.phase.lo+(v.halfTurns:ℚ)/2) (v.phase.hi+(v.halfTurns:ℚ)/2) a b)
  | .inl j =>
    let m:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    decide (v.phase.lo+(v.halfTurns:ℚ)/2≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower m v.start j ∧
      Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper m v.start j≤v.phase.hi+(v.halfTurns:ℚ)/2)

theorem covered_physical (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (v : Link)
    (accepted : covered g v=true) : within U v := by
  cases h:v.dest with
  | inr j =>
    simp only [covered,h] at accepted
    obtain ⟨a,b,hit⟩:=of_decide_eq_true accepted
    obtain ⟨t,lo,hi,co,si⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow.phase U cap v.start j _ _ a b hit
    exact from_frame U v t (by exact_mod_cast lo) (by exact_mod_cast hi)
      (by simpa only [h,point] using co) (by simpa only [h,point] using si)
  | inl j =>
    simp only [covered,h] at accepted
    obtain ⟨lo,hi⟩:=of_decide_eq_true accepted
    have w:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.window U cap Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds v.start j
    have frame:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.frame U v.start j
    have one : length (U.points j.val)=1 := by simp [length,U.winding.unit_length j]
    apply from_frame U v (U.turn j.val-U.turn v.start.val)
    · exact (by exact_mod_cast lo : (v.phase.lo:ℝ)+(v.halfTurns:ℝ)/2≤_).trans w.1
    · exact w.2.trans (by exact_mod_cast hi)
    · simpa only [h,point,one,one_mul,boundaryPoint] using congrArg Prod.fst frame
    · simpa only [h,point,one,one_mul,boundaryPoint] using congrArg Prod.snd frame

structure Row where
  wallet : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.Row
  phases : List (Nat × Link)
  deriving Inhabited

def program (ls : List (Nat×Link)) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Terms 72 := ls.flatMap (fun v=>Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (v.1:ℚ) (account v.2))
def charge (ls : List (Nat×Link)) : ℚ := (ls.map (fun v=>(v.1:ℚ)*cost v.2)).sum
def fit (pool : List DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase) (l : Link) :=
  decide (l.phase∈pool ∧ 0≤l.phase.cosError+l.phase.sinError ∧ 0≤l.phase.cosWidth)
def valid (pool : List DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase) (c : Row) :=
  let w:=c.wallet
  decide (SparseSource.Dual.Shape ⟨[],0,0,w.diagonal,true⟩ ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.named (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g w.id) ∧
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.bill w.id w.fees+w.diagonal.sum+charge c.phases-w.moment*SparseSource.OuterMoment.floor<0) &&
    (c.phases.all (fun v=>fit pool v.2) &&
     DiskCovering.Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.certificate w ++ (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight 2 (program c.phases)).flatMap DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.translate))

theorem paid {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Placement _ U)
    (sites : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.SiteCosts U) (ls : List (Nat×Link)) {pool : List DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase}
    (supports : pool.all DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported=true) (ok : ls.all (fun v=>fit pool v.2)=true)
    (all : ∀ v∈ls, within U v.2) : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (program ls)≤(charge ls:ℝ) := by
  induction ls with
  | nil=>simp [program,charge,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value]
  | cons v vs ih=>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨inPool,pb⟩:=of_decide_eq_true head
    have first:=mul_le_mul_of_nonneg_left (price U Z sites v.2 (List.all_eq_true.mp supports _ inPool) pb
      (all v List.mem_cons_self)) (Nat.cast_nonneg v.1 : (0:ℝ)≤v.1)
    have rest:=ih tail (fun a h=>all a (List.mem_cons_of_mem _ h))
    simp only [program,List.flatMap_cons,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_append,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_weight,charge,List.map_cons,List.sum_cons,
      Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at rest ⊢
    exact add_le_add first rest

theorem excludes {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r)
    (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.Charges U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (moment : (SparseSource.OuterMoment.floor:ℝ)≤∑ j : Slot,sqNorm (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j))
    (c : Row) (same : c.wallet.id=i) {pool : List DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase} (ok : valid pool c=true)
    (supports : pool.all DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported=true) (all : ∀ v∈c.phases,within U v.2) : False := by
  obtain ⟨first,second⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨shape,named,cash⟩:=of_decide_eq_true first
  obtain ⟨fitAll,mat⟩:=Bool.and_eq_true_iff.mp second
  obtain ⟨Z,tooLarge⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.demands U P hr cap moment c.wallet same (program c.phases) (charge c.phases)
    shape (same ▸ named) cash mat
  exact (not_lt_of_ge (paid U Z P.sites c.phases supports fitAll all)) tooLarge
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet
