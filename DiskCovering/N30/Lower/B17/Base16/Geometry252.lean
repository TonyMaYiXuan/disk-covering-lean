module

public import DiskCovering.N30.Lower.B17.Base16.Geometry057
meta import DiskCovering.N30.Lower.B17.Base16.Geometry057
public import DiskCovering.N30.Lower.B17.Base16.Geometry245
meta import DiskCovering.N30.Lower.B17.Base16.Geometry245
public import DiskCovering.N30.Lower.B17.Base16.Geometry249
meta import DiskCovering.N30.Lower.B17.Base16.Geometry249
public import DiskCovering.N30.Lower.B17.Base16.Geometry250
meta import DiskCovering.N30.Lower.B17.Base16.Geometry250
public import DiskCovering.N30.Lower.B17.Base16.Geometry251
meta import DiskCovering.N30.Lower.B17.Base16.Geometry251
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas (edgesOf)

def turn {k:ℕ} [NeZero k] (g:Fin k) (b:Bool) (i:Fin k):=g+(if b then -i else i)
def inverse {k:ℕ} [NeZero k] (g:Fin k) (b:Bool) (i:Fin k):=if b then g-i else i-g

theorem turn_inverse {k:ℕ} [NeZero k] (g:Fin k) (b:Bool) (i:Fin k):turn g b (inverse g b i)=i:=by
  cases b <;> simp [turn,inverse]

def Viable {k:ℕ} [NeZero k] (fs:Finset (Finset (Fin 14))) (sh:Fin k→Fin 14) (word:Fin k→ℕ):Prop:=
  ∃(g:Fin k)(b:Bool)(p:Fin 16),
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.consistent p (List.ofFn (fun i:Fin k=>word (inverse g b i))) (edgesOf fs sh (turn g b))=true

theorem cast_test {n k:ℕ} [NeZero n] [NeZero k] (h:n=k) (p:Fin 16) (w:List ℕ)
    (fs:Finset (Finset (Fin 14))) (sh:Fin k→Fin 14) (f:Fin k→Fin k):
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.consistent p w (edgesOf fs sh (fun j=>(f j).cast h.symm))=
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.consistent p w (edgesOf fs sh f) := by
  subst n
  rfl

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

theorem eleven (hb:M.diagram.B=16) (hk:P.size=11) (m:Fin 2297) (s:Fin 11) (n:ℕ)
    (measured:DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas.Eleven M P T hb hk m s n):
    Viable (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode m) DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk s n) := by
  let : NeZero P.size:=⟨by omega⟩
  let g : Fin 11:=s+⟨(n/12)%11, Nat.mod_lt _ (by decide)⟩
  let b:=decide ((n/6)%2=1)
  let pin:Fin 16:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  have order:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot s n=turn g b:=by
    funext j
    by_cases rev:(n/6)%2=1 <;> simp [DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot,turn,g,b,rev]
  have back (i:Fin 11):DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot s n (inverse g b i)=i:=by rw [order,turn_inverse]
  have trace:DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full=
      List.ofFn (fun i:Fin 11=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk s n (inverse g b i)):=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.original_digits M P T hk]
    apply congrArg List.ofFn
    funext i
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word,back]
  refine ⟨g,b,pin,?_⟩
  change DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.consistent pin _ (edgesOf (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode m) DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell
    (fun i=>(DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot s n i).cast hk.symm))=true at measured
  rw [order,trace,cast_test hk] at measured
  exact measured

theorem twelve (hb:M.diagram.B=16) (hk:P.size=12) (m:Fin 814) (s:Fin 12) (n:ℕ)
    (measured:DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas.Twelve M P T hb hk m s n):
    Viable (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  let : NeZero P.size:=⟨by omega⟩
  let g : Fin 12:=s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩
  let b:=decide ((n/2)%2=1)
  let pin:Fin 16:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  have order:DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n=turn g b:=rfl
  have back (i:Fin 12):DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n (inverse g b i)=i:=by rw [order,turn_inverse]
  have trace:DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full=
      List.ofFn (fun i:Fin 12=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n (inverse g b i)):=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.original_digits M P T hk]
    apply congrArg List.ofFn
    funext i
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word,back]
  refine ⟨g,b,pin,?_⟩
  change DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.consistent pin _ (edgesOf (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell
    (fun i=>(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n i).cast hk.symm))=true at measured
  rw [order,trace,cast_test hk] at measured
  exact measured

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenDispatch
open DiskCovering.N30.Lower.B17.Base16.B16.TenAngularLanguage (U live)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I Z)
open DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit (ordered)
open DiskCovering.N30.Lower.B16.Individual
abbrev K:=Fin 3205

def pairs:=DiskCovering.N30.Lower.B17.Base16.B16.TenDispatchData.pairs.decode.getD #[]
def prices:=DiskCovering.N30.Lower.B17.Base16.B16.TenDispatchData.values.decode.getD #[]
def residue:=DiskCovering.N30.Lower.B17.Base16.B16.TenDispatchData.remainder.decode.getD #[]
def lookup (m:K) (u:U):=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search pairs prices (220*m.val+u.val) 16 0 pairs.size
def Open (m:K) (u:U):Prop:=((220*m.val+u.val:ℕ):ℤ)∈residue
instance (m:K) (u:U):Decidable (Open m u):=by unfold Open;infer_instance

def raw (v:ℕ):=v/6/24/20
def turn (v:ℕ):I:=Fin.ofNat 10 (v/6/24/2%10)
def back (v:ℕ):=decide (v/6/24%2=1)
def ren (v:ℕ):Fin 24:=Fin.ofNat 24 (v/6%24)
def deep (v:ℕ) (i:Fin 4):Z:=DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep (DiskCovering.N30.Lower.B17.Base16.B16.TenIndex.permutation (ren v).val i)
def triangle (m:K) (i:Fin 16):=(DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.face (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift m) i).image DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.num

theorem listed (m:K) (i:Fin 16):triangle m i∈DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode m:=
  Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

def Has {α:Type*} (row:Option α) (P:α→Prop):Prop:=match row with | none=>False | some p=>P p
instance {α:Type*} (row:Option α) (P:α→Prop) [DecidablePred P]:Decidable (Has row P):=by
  cases row <;> unfold Has <;> infer_instance

theorem holds {α:Type*} {r:Option α} {P:α→Prop} (h:Has r P):∃p,r=some p ∧ P p:=by
  cases r with
  | none=>exact h.elim
  | some p=>exact ⟨p,rfl,h⟩

def paid (m:K) (d:ℕ):Prop:=d≤DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger.debit m ∨ DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.permitted m d
instance (m:K) (d:ℕ):Decidable (paid m d):=by unfold paid DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.permitted;infer_instance

def ringIndex (u:U):=DiskCovering.N30.Lower.B17.Base16.B16.TenAngularLanguage.bill (DiskCovering.N30.Lower.B17.Base16.B16.TenAngularLanguage.seek (digits 10 (DiskCovering.N30.Lower.B17.Base16.B16.TenAngularLanguage.liveKey u)))
def ring (u:U):=DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement.rows[ringIndex u/20]?
def cost (u:U):=(ring u).elim 0 (fun p=>p.debit)
def RingAligned (u:U):Prop:=Has (ring u) fun p=>
  p.debit=cost u ∧ digits 10 p.code=ordered (live u) (Fin.ofNat 10 (ringIndex u/2%10)) (decide (ringIndex u%2=1))
instance (u:U):Decidable (RingAligned u):=by unfold RingAligned;infer_instance

theorem ringAligned : ∀u:U,RingAligned u:=by native_decide

def Chord (m:K) (u:U) (v:ℕ):Prop:=
  let i:=turn v;let quad:=back v;let f:=triangle m (Fin.ofNat 16 (raw v))
  DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.shell i∈f ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.shell (i+DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.widthOf quad)∈f ∧
    5<((DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.shellArc i quad).map (live u)).sum

def Cap (m:K) (u:U) (v:ℕ):Prop:=Has (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows[raw v]?) fun p=>
  p.ring.k=10 ∧ p.ring.debit=0 ∧ digits 10 p.ring.code=ordered (live u) (turn v) (back v) ∧
    let label:=DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.name (turn v) (back v) (fun _=>10)
    ({label p.a,label p.b,label p.c}:Finset Z)∈DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode m

def Patch (m:K) (u:U) (v:ℕ) (rows:List DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price):Prop:=
  Has (rows[raw v]?) fun p=>p.ring.k=10 ∧
    digits 10 p.ring.code=ordered (live u) (turn v) (back v) ∧
    p.matches (DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.name (turn v) (back v) (deep v)) (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode m)=true ∧ paid m p.ring.debit

def Candidate (m:K) (u:U) (v:ℕ):Prop:=
  (ordered (live u) (turn v) (back v),DiskCovering.N30.Lower.B17.Base16.B16.TenCandidate.bankFaces m (turn v) (back v) (ren v).val)∈DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows.sourceKeys

def Marked (m:K) (u:U) (v:ℕ):Prop:=
  match v%6 with
  | 0=>Chord m u v
  | 1=>Cap m u v
  | 2=>Patch m u v DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows
  | 3=>Candidate m u v
  | 4=>Patch m u v DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatchData.rows
  | _=>Open m u

instance (m:K) (u:U) (v:ℕ):Decidable (Marked m u v):=by
  unfold Marked
  split
  · unfold Chord; infer_instance
  · unfold Cap; infer_instance
  · unfold Patch; infer_instance
  · unfold Candidate; infer_instance
  · unfold Patch; infer_instance
  · infer_instance

def Report (m:K) (u:U):Prop:=DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.loc m≠0 ∨ paid m (cost u) ∨ Marked m u (lookup m u-1)
instance (m:K) (u:U):Decidable (Report m u):=by unfold Report;infer_instance

def paidCap (m:K):ℕ:=
  let fs:=DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode m
  let deg (i:Fin 4):=(fs.filter fun f=>DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep i∈f).card
  let d0:=DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger.debit m
  let d1:=(List.finRange 4).foldl (fun acc i=>max acc (Individual.MinimumPlacement.siteCredit (deg i))) d0
  (List.finRange 4).foldl (fun acc i=>
    (List.finRange 4).foldl (fun acc j=>
      if i=j then acc else
        let acc':=if deg i=5 ∧ deg j=5 then max acc 540 else acc
        if fs.checkAll (fun f=>decide (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep i∈f → DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep j∉f)) then
          max acc' (Individual.MinimumPlacement.siteCredit (deg i)+Individual.MinimumPlacement.siteCredit (deg j))
        else acc') acc) d1

def paidCapTable:Array ℕ:=Array.ofFn paidCap
def costTable:Array ℕ:=Array.ofFn cost
def locTable:Array ℕ:=Array.ofFn DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.loc
def decodeTable:Array (Finset (Finset Z)):=Array.ofFn DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode

private theorem ofFn_getD {n : ℕ} {α : Type*} [Inhabited α] (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f).getD i.val default = f i := by
  simp [Array.getD, i.isLt]

private theorem paidCap_ok : ∀m:K,paid m (paidCapTable.getD m.val 0):=by native_decide

private theorem paid_of_le (m:K) (d:ℕ) (h:d≤paidCapTable.getD m.val 0):paid m d:=by
  rcases paidCap_ok m with h1|h2
  · exact Or.inl (h.trans h1)
  · rcases h2 with ⟨i,hi⟩|⟨i,j,hne,hcase⟩
    · exact Or.inr (Or.inl ⟨i,h.trans hi⟩)
    · rcases hcase with ⟨h5i,h5j,h540⟩|⟨hdisj,hsum⟩
      · exact Or.inr (Or.inr ⟨i,j,hne,Or.inl ⟨h5i,h5j,h.trans h540⟩⟩)
      · exact Or.inr (Or.inr ⟨i,j,hne,Or.inr ⟨hdisj,h.trans hsum⟩⟩)

def CapFast (m:K) (u:U) (v:ℕ):Prop:=Has (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows[raw v]?) fun p=>
  p.ring.k=10 ∧ p.ring.debit=0 ∧ digits 10 p.ring.code=ordered (live u) (turn v) (back v) ∧
    let label:=DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.name (turn v) (back v) (fun _=>10)
    ({label p.a,label p.b,label p.c}:Finset Z)∈decodeTable.getD m.val default

def PatchFast (m:K) (u:U) (v:ℕ) (rows:List DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price):Prop:=
  Has (rows[raw v]?) fun p=>p.ring.k=10 ∧
    digits 10 p.ring.code=ordered (live u) (turn v) (back v) ∧
    p.matches (DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.name (turn v) (back v) (deep v)) (decodeTable.getD m.val default)=true ∧
    p.ring.debit≤paidCapTable.getD m.val 0

def MarkedFast (m:K) (u:U) (v:ℕ):Prop:=
  match v%6 with
  | 0=>Chord m u v
  | 1=>CapFast m u v
  | 2=>PatchFast m u v DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows
  | 3=>Candidate m u v
  | 4=>PatchFast m u v DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatchData.rows
  | _=>Open m u

instance (m:K) (u:U) (v:ℕ):Decidable (MarkedFast m u v):=by
  unfold MarkedFast
  split
  · unfold Chord; infer_instance
  · unfold CapFast; infer_instance
  · unfold PatchFast; infer_instance
  · unfold Candidate; infer_instance
  · unfold PatchFast; infer_instance
  · infer_instance

def ReportFast (m:K) (u:U):Prop:=
  locTable.getD m.val 0≠0 ∨
  costTable.getD u.val 0≤paidCapTable.getD m.val 0 ∨
  MarkedFast m u (lookup m u-1)
instance (m:K) (u:U):Decidable (ReportFast m u):=by unfold ReportFast;infer_instance

private theorem atlasFast : ∀m:K,∀u:U,ReportFast m u:=by native_decide

private theorem locTable_get (m:K) :
    locTable.getD m.val 0 = DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.loc m :=
  ofFn_getD DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.loc m

private theorem costTable_get (u:U) :
    costTable.getD u.val 0 = cost u :=
  ofFn_getD cost u

private theorem decodeTable_get (m:K) :
    decodeTable.getD m.val default = DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode m :=
  ofFn_getD DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode m

private theorem Has.mono {α : Type*} {row : Option α} {P Q : α → Prop}
    (h : Has row P) (imp : ∀ p, P p → Q p) : Has row Q := by
  cases row with
  | none => exact h
  | some p => exact imp p h

private theorem cap_congr (u:U) (v:ℕ) {S T : Finset (Finset Z)} (heq : S = T)
    (h : Has (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows[raw v]?) fun p=>
      p.ring.k=10 ∧ p.ring.debit=0 ∧ digits 10 p.ring.code=ordered (live u) (turn v) (back v) ∧
        let label:=DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.name (turn v) (back v) (fun _=>10)
        ({label p.a,label p.b,label p.c}:Finset Z)∈S) :
    Has (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows[raw v]?) fun p=>
      p.ring.k=10 ∧ p.ring.debit=0 ∧ digits 10 p.ring.code=ordered (live u) (turn v) (back v) ∧
        let label:=DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.name (turn v) (back v) (fun _=>10)
        ({label p.a,label p.b,label p.c}:Finset Z)∈T :=
  heq ▸ h

private theorem cap_of_fast (m:K) (u:U) (v:ℕ) (h : CapFast m u v) : Cap m u v :=
  cap_congr u v (decodeTable_get m) h

private theorem patch_of_fast (m:K) (u:U) (v:ℕ)
    (rows : List DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price)
    (h : PatchFast m u v rows) : Patch m u v rows :=
  Has.mono h fun p ⟨hk, hcode, hmat, hdeb⟩ =>
    ⟨hk, hcode, by rw [decodeTable_get] at hmat; exact hmat, paid_of_le m p.ring.debit hdeb⟩

private theorem marked_of_fast (m:K) (u:U) (v:ℕ) (h : MarkedFast m u v) : Marked m u v := by
  unfold MarkedFast at h
  unfold Marked
  split at h <;> simp_all only [cap_of_fast, patch_of_fast]

theorem atlas : ∀m:K,∀u:U,Report m u:=by
  intro m u
  rcases atlasFast m u with hloc|hpaid|hmark
  · rw [locTable_get] at hloc
    exact Or.inl hloc
  · rw [costTable_get] at hpaid
    exact Or.inr (Or.inl (paid_of_le m (cost u) hpaid))
  · exact Or.inr (Or.inr (marked_of_fast m u _ hmark))

theorem remaining (m:K) (u:U) (ad:DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.Admitted m (live u))
    (frozen:DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.loc m=0) (roles:DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement.Clear m (live u))
    (cap:DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.Caps m (live u)) (ear:DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.Clear m (live u))
    (cand:DiskCovering.N30.Lower.B17.Base16.B16.TenCandidate.Clear m (live u)) (extra:DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatches.Clear m (live u)) : Open m u := by
  rcases atlas m u with bad|paidRing|chart
  · exact (bad frozen).elim
  · obtain ⟨p,hp,rate,matchWord⟩:=holds (ringAligned u)
    have yes:paid m p.debit:=rate ▸ paidRing
    exact (roles p (List.mem_of_getElem? hp) (Or.elim yes Or.inr Or.inl) _ _ matchWord).elim
  · let v:=lookup m u-1
    change Marked m u v at chart
    unfold Marked at chart
    split at chart
    · obtain ⟨a,b,c⟩:=chart
      exact (Nat.not_lt_of_ge (ad.chord _ (listed m _) _ _ a b) c).elim
    · obtain ⟨p,look,sz,zero,eq,faces⟩:=holds chart
      have free:DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.permitted m p.ring.debit:=Or.inl ⟨0,zero ▸ Nat.zero_le _⟩
      exact (cap p (List.mem_of_getElem? look) sz free _ _ eq faces).elim
    · obtain ⟨p,look,sz,eq,hit,_⟩:=holds chart
      exact Bool.noConfusion (hit.symm.trans (ear p (List.mem_of_getElem? look) sz _ _ _ eq))
    · exact (cand _ _ _ chart).elim
    · obtain ⟨p,look,sz,eq,hit,bill⟩:=holds chart
      exact Bool.noConfusion (hit.symm.trans (extra p (List.mem_of_getElem? look) sz (Or.elim bill Or.inr Or.inl) _ _ _ eq))
    · exact chart

theorem empty : residue=#[] := by native_decide

theorem excluded (m:K) (u:U) (h:Open m u):False:=by
  simp [Open,empty] at h

end DiskCovering.N30.Lower.B17.Base16.B16.TenDispatch
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
noncomputable section

def degree (k : Fin 814) (j : Z) := ((original k).filter fun f=>j∈f).card
def payment (k : Fin 814) :=
  if degree k 12=5 ∧ degree k 13=5 then 540 else max (siteCredit (degree k 12)) (siteCredit (degree k 13))

def Clear (k : Fin 814) (w : I→ℕ) : Prop :=
  ∀ (g:I) (b:Bool) d,d≤payment k → (12,Nat.ofDigits 4 (ordered w g b).reverse,d)∉originalHeaders

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
variable (S : Spine M.diagram (originalBlock M.root)) (k : Fin 814) (s : I) (n : ℕ)
local notation "v" => fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)
variable (actual : (original k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s n j)))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root))

include T actual in
theorem deep_credit : DeepCredit M (payment k) := by
  let vertex:=v
  have inj : Function.Injective vertex:=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex_inj M P hk S).comp (DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.move_bij s n)
  have deep (j:Z) (tag : j=12 ∨ j=13) : vertex j∈deepSites M.diagram.center := by
    rw [S.deep]
    rcases tag with rfl|rfl <;> by_cases swap:n%2=1 <;>
      simp [vertex,move,DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex,swap]
  have count (j:Z) (inside : vertex j∈deepSites M.diagram.center) : degree k j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (vertex j) := by
    let A:=(original k).filter fun f=>j∈f
    let B:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (vertex j)
    have equality : A.image (Finset.image vertex)=B.image Subtype.val := by
      ext f
      constructor
      · intro h
        obtain ⟨g,ig,rfl⟩:=Finset.mem_image.mp h
        obtain ⟨known,inc⟩:=Finset.mem_filter.mp ig
        have real : g.image vertex∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ known
        let u:M.diagram.Face:=⟨g.image vertex,(Finset.mem_filter.mp real).1⟩
        exact Finset.mem_image.mpr ⟨u,(mem_star u _).mpr (Finset.mem_image_of_mem _ inc),rfl⟩
      · intro h
        obtain ⟨g,ig,rfl⟩:=Finset.mem_image.mp h
        have inc:=(mem_star g _).mp ig
        have internal : g.val⊆Q:=T.full.symm ▸ (core_iff D g).mp (at_deep D inside inc)
        have real : g.val∈(original k).image (Finset.image vertex):=actual.symm ▸ Finset.mem_filter.mpr ⟨g.property,internal⟩
        obtain ⟨f,valid,eq⟩:=Finset.mem_image.mp real
        rw [←eq] at inc
        obtain ⟨u,mem,atj⟩:=Finset.mem_image.mp inc
        exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨valid,inj atj ▸ mem⟩,eq⟩
    have c:=congrArg Finset.card equality
    rw [Finset.card_image_of_injective _ (Finset.image_injective inj),Finset.card_image_of_injective _ Subtype.val_injective] at c
    exact c.trans (star_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp inside).1))
  let E:=fun (G:RadialStrictVoronoiCover M.count radius)=>∃x∈deepSites G.center,∃y∈deepSites G.center,
    x≠y ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G x=degree k 12 ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G y=degree k 13
  have h:E D := ⟨vertex 12,deep _ (Or.inl rfl),vertex 13,deep _ (Or.inr rfl),inj.ne (by decide),
    (count _ (deep _ (Or.inl rfl))).symm,(count _ (deep _ (Or.inr rfl))).symm⟩
  have h₀:E (original M).val := M.trace_initial.symm ▸ h
  obtain ⟨x,dx,y,dy,ne,xx,yy⟩:=h₀
  unfold payment
  split
  · rename_i both
    refine ⟨_,_,Payment.pair x y dx dy ne (xx.trans both.1) (yy.trans both.2),le_rfl,?_⟩
    intro f hf
    rcases Finset.mem_union.mp hf with hx|hy
    · exact ⟨x,dx,(mem_star f x).mp hx⟩
    · exact ⟨y,dy,(mem_star f y).mp hy⟩
  · rcases le_total (siteCredit (degree k 12)) (siteCredit (degree k 13)) with lo|hi
    · rw [max_eq_right lo,←yy]
      exact ⟨_,_,Payment.one y dy,le_rfl,fun f h=>⟨y,dy,(mem_star f y).mp h⟩⟩
    · rw [max_eq_left hi,←xx]
      exact ⟨_,_,Payment.one x dx,le_rfl,fun f h=>⟨x,dx,(mem_star f x).mp h⟩⟩

include T actual in
theorem credit : PhysicalCredit M (payment k) := by
  obtain ⟨F,a,paid,available,_⟩:=deep_credit M P T hk S k s n actual
  exact ⟨F,a,paid,available⟩

include T actual in
theorem clear (hm : M.diagram.m=30) (hb : M.diagram.B=16) : Clear k (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  intro g b d low
  obtain ⟨F,c,paid,limit⟩:=credit M P T hk S k s n actual
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.align (s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩) g (decide ((n/2)%2=1)) b
  have talk:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.read M P T hk hm hb s g a n b back aligned
  rw [Individual.CyclicPlacement.source_rotates M P T.full hm.le hb zero] at talk
  have no:=(DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.physical M hm hb P T zero (Or.inl (by omega))).2 (a.cast hk.symm) back d ⟨F,c,paid,low.trans limit⟩
  rw [talk]
  cases back <;> simpa [hk] using no

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveTerminal
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches DiskCovering.N30.Lower.B16.Individual
noncomputable section

/-- The original receiver word is stored in shell order, before any change of
dihedral labels for its four-to-eight-face terminal subgraph. -/
structure Entry where
  model : Fin 814
  values : List ℕ
  patch : Fin 16
  origin : I
  reflected : Bool
  swapped : Bool

def record : Fin 9→Entry := ![
  ⟨33,[0,1,2,0,2,2,2,0,2,1,2,2],6,0,false,false⟩,
  ⟨33,[0,1,2,0,2,2,2,0,2,2,1,2],7,0,false,false⟩,
  ⟨33,[0,2,2,0,2,2,1,1,2,2,1,1],2,0,true,true⟩,
  ⟨33,[0,2,2,0,2,2,2,0,2,2,0,2],14,0,true,true⟩,
  ⟨33,[0,2,2,0,2,2,2,1,1,1,2,1],10,0,true,true⟩,
  ⟨33,[0,2,2,0,2,2,2,1,1,2,1,1],1,0,true,true⟩,
  ⟨33,[0,3,1,0,2,1,2,1,1,2,1,2],12,3,true,false⟩,
  ⟨502,[0,2,2,0,2,1,2,1,2,2,2,0],0,11,false,true⟩,
  ⟨806,[0,2,1,2,1,2,0,2,1,2,1,2],15,0,true,true⟩]

def Entry.word (e : Entry) (j : I) := (e.values[j.val]?).getD 0
def Entry.chosen (e : Entry) := DeepPatch.Shell12Terminal.rows[e.patch.val]'(by
  rw [DeepPatch.Shell12Terminal.checked.1];exact e.patch.isLt)

set_option maxRecDepth 100000 in
theorem billed : ∀j:Fin 9,
    let e:=record j
    let p:=e.chosen
    p.ring.k=12 ∧ digits 12 p.ring.code=ordered e.word e.origin e.reflected ∧
      p.matches (name e.origin e.reflected e.swapped) (original e.model)=true := by
  native_decide

theorem excludes (j : Fin 9) : ¬Clear (record j).model (record j).word := by
  intro h
  let e:=record j
  have hit : e.chosen∈DeepPatch.Shell12Terminal.rows := List.getElem_mem _
  have all : e.chosen∈DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows := List.mem_append_right _ hit
  obtain ⟨size,word,faces⟩:=billed j
  have no:=h e.chosen all size e.origin e.reflected e.swapped word
  exact Bool.false_ne_true (no.symm.trans faces)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveTerminal
end
