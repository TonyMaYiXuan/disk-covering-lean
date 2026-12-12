module

public import DiskCovering.N29.Lower.B17.K10.SectorRecipes
public import DiskCovering.N29.Lower.B17.K10.PhaseWalletCertified
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.TightWallet
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (place)
open Geometry.Basic (length sqNorm)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators

variable {r : ℝ}

abbrev Pins := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow.Foot × DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow.Foot
structure Record where
  row : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.Row
  moves : List DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Move
  pins : List Pins
  deriving Inhabited

def fit (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) (v : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.Link) (f : Pins) :=
  let lo:=v.phase.lo+(v.halfTurns:ℚ)/2
  let hi:=v.phase.hi+(v.halfTurns:ℚ)/2
  match v.dest with
  | .inl j=>decide (lo≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower m v.start j ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper m v.start j≤hi)
  | .inr s=>decide (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow.fits m g v.start s lo hi f.1 f.2)

def allFit (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) (m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T) : List (Nat×DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.Link)→List Pins→Bool
  | [],[]=>true
  | p::ps,k::ks=>fit g m p.2 k && allFit g m ps ks
  | _,_=>false

def valid (pool : List DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase) (c : Record) :=
  let g:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g c.row.wallet.id
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.valid pool c.row &&
    (c.moves.all (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.valid DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.recipes g) && allFit g (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.matrix g c.moves) c.row.phases c.pins)

theorem located {g} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T)
    (bounds : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Bounds U m) (v : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.Link) (f : Pins) (ok : fit g m v f=true) :
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.within U v := by
  cases eq:v.dest with
  | inl j=>
    simp only [fit,eq] at ok
    obtain ⟨a,b⟩:=of_decide_eq_true ok
    have win:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.windows U bounds v.start j
    have frame:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.frame U v.start j
    have one : length (U.points j.val)=1 := by simp [length,U.winding.unit_length j]
    apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.from_frame U v (U.turn j.val-U.turn v.start.val)
    · exact (by exact_mod_cast a : (v.phase.lo:ℝ)+(v.halfTurns:ℝ)/2≤_).trans win.1
    · exact win.2.trans (by exact_mod_cast b)
    · simpa only [eq,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.point,one,one_mul,boundaryPoint] using congrArg Prod.fst frame
    · simpa only [eq,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.point,one,one_mul,boundaryPoint] using congrArg Prod.snd frame
  | inr s=>
    simp only [fit,eq] at ok
    obtain ⟨t,l,h,d,b⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.ShellWindow.phase_with U cap m (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.windows U bounds)
      v.start s _ _ f.1 f.2 (of_decide_eq_true ok)
    exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.from_frame U v t (by exact_mod_cast l) (by exact_mod_cast h)
      (by simpa only [eq,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.point] using d) (by simpa only [eq,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.point] using b)

theorem located_all {g} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T)
    (bounds : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Bounds U m) (ps : List (Nat×DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.Link)) (ks : List Pins) (ok : allFit g m ps ks=true) :
    ∀ q∈ps,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.within U q.2 := by
  induction ps generalizing ks with
  | nil=>simp
  | cons p ps ih=>
    cases ks with
    | nil=>simp [allFit] at ok
    | cons k ks=>
      obtain ⟨one,all⟩:=Bool.and_eq_true_iff.mp ok
      intro q mem
      rcases List.mem_cons.mp mem with rfl|ret
      · exact located U cap m bounds q.2 k one
      · exact ih ks all q ret

theorem exclude {i : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id} (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r)
    (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.Charges U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (moment : (SparseSource.OuterMoment.floor:ℝ)≤∑ j : Slot,sqNorm (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j))
    (c : Record) (same : c.row.wallet.id=i) {pool : List DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase}
    (proof : valid pool c=true) (trig : pool.all DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported=true) : False := by
  subst i
  obtain ⟨wallet,other⟩:=Bool.and_eq_true_iff.mp proof
  obtain ⟨moves,angles⟩:=Bool.and_eq_true_iff.mp other
  have first:=(Bool.and_eq_true_iff.mp wallet).1
  obtain ⟨_,named,_⟩:=of_decide_eq_true first
  obtain ⟨Z⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.place U named
  have bound:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.bounds U Z hr cap _ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.recipes_ok c.moves moves
  exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.excludes U P hr cap moment c.row rfl wallet trig (located_all U cap _ bound _ _ angles)

def readPhase : CompactStream.Reader DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase := fun p => do
  let (l,p) ← CompactStream.readInt p
  let (h,p) ← CompactStream.readInt p
  let (a,p) ← CompactStream.readInt p
  let (b,p) ← CompactStream.readInt p
  let (c,p) ← CompactStream.readInt p
  let (d,p) ← CompactStream.readInt p
  let (e,p) ← CompactStream.readInt p
  return (⟨(l:ℚ)/10^9,(h:ℚ)/10^9,(a:ℚ)/10^60,(b:ℚ)/10^60,(c:ℚ)/10^60,(d:ℚ)/10^60,(e:ℚ)/10^60⟩,p)

structure Update where
  half : Int
  phase : DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase
  pins : Pins
def readUpdate (pool : Array DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase) : CompactStream.Reader Update := fun p => do
  let (h,p) ← CompactStream.readInt p
  let (idx,p) ← CompactStream.readNat p
  let (a,p) ← CompactStream.readNat p
  let (s,p) ← CompactStream.readNat p
  let (b,p) ← CompactStream.readNat p
  let (t,p) ← CompactStream.readNat p
  let v ← pool[idx]?
  if ok : a<17 ∧ s<3 ∧ b<17 ∧ t<3 then
    return (⟨h,v,((⟨a,ok.1⟩,⟨s,ok.2.1⟩),(⟨b,ok.2.2.1⟩,⟨t,ok.2.2.2⟩))⟩,p)
  else none

def readRecord (pool : Array DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase) : CompactStream.Reader Record := fun p=>do
  let (n,p) ← CompactStream.readNat p
  let v ← DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.bank.toArray[n]?
  let (moves,p) ← CompactStream.readList DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.readMove p
  let (updates,p) ← CompactStream.readList (readUpdate pool) p
  if updates.length=v.phases.length then
    let ls:=v.phases.zipWith (fun it k=>(it.1,{it.2 with halfTurns:=k.half,phase:=k.phase})) updates
    return (⟨⟨v.wallet,ls⟩,moves,updates.map Update.pins⟩,p)
  else none
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.TightWallet
