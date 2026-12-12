module

public import DiskCovering.N30.Lower.B17.Base16.Geometry036
meta import DiskCovering.N30.Lower.B17.Base16.Geometry036
public import DiskCovering.N30.Lower.B17.Base16.Geometry258
meta import DiskCovering.N30.Lower.B17.Base16.Geometry258
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryExit
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch (K Q Open word Patch target)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch (holds)

def keys:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryData.keys.decode.getD #[]
def claims:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryData.claims.decode.getD #[]
def receipt (m:K) (q:Q):=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search keys claims (1024*target q+m.val) 20 0 keys.size-1
instance (m:K) (q:Q):Decidable (Patch m q (receipt m q) DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.rows):=by
  unfold DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Patch
  infer_instance

def Bits (w:I→ℕ):Prop:=∀i:I,w i=1 ∨ w i=2
instance (w:I→ℕ):Decidable (Bits w):=by unfold Bits;infer_instance

theorem subscribed : ∀q:Q,Bits (word q) → ∀m:K,Open m q →
    Patch m q (receipt m q) DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.rows :=
  fun q _ m h => (DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.excluded m q h).elim

theorem excluded (m:K) (q:Q) (b:Bits (word q)) (inside:Open m q) (physical:DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches.Clear m (word q)):False:=by
  obtain ⟨p,row,sz,eq,found,paid⟩:=holds (subscribed q b m inside)
  exact Bool.noConfusion (found.symm.trans (physical p (List.mem_of_getElem? row) sz (Or.elim paid Or.inr Or.inl) _ _ _ eq))

theorem unmarked (m:K) (u:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.U) (physical:DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches.Clear m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u))
    (survives:∀q:Q,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target q → Open m q) : ¬DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Binary u:=by
  intro bit
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.select u
  have eq:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target q:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.binary_target u bit
  have order:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u=word q:=by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.word
    rw [eq]
  change Bits (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u) at bit
  rw [order] at bit physical
  exact excluded m q bit (survives q eq) physical

theorem exceptional_digit : ∀u:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.U,¬DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Binary u →
    ∃i:I,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u i=0 ∨ DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u i=3:=by native_decide

def count (w:I→ℕ) (d:ℕ):=(Finset.univ.filter (fun i:I=>w i=d)).card
def Shape (w:I→ℕ):Prop:=1≤count w 0 ∧ count w 0≤3 ∧ count w 3=0 ∧ count w 2=4+count w 0 ∧ count w 1+2*count w 0=8
instance (w:I→ℕ):Decidable (Shape w):=by unfold Shape;infer_instance

theorem sectors : ∀q:Q,¬Bits (word q) → ¬Shape (word q) → ∀m:K,¬Open m q :=
  fun q _ _ m => DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.excluded m q

theorem shape (m:K) (u:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.U) (mixed:¬DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Binary u)
    (survives:∀q:Q,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target q → Open m q) : Shape (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u):=by
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.select u
  have eq:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target q:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.all_targets u
  have order:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u=word q:=by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.word
    rw [eq]
  change ¬Bits (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u) at mixed
  rw [order] at mixed ⊢
  by_contra bad
  exact sectors q mixed bad m (survives q eq)

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryExit
end
