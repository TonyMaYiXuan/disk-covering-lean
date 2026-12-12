module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenFront
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeRates.Zero11ThreeRates
meta import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenFront
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.ThreeRates.Zero11ThreeRates

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenRoles
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeRoles Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def orientation (w : Code 11) : Motion 11:=(((alignments w).head?).map Prod.fst).getD ⟨0,false⟩
def first (w : Code 11) := movingWord w (orientation w)
def words := (allDigits 11 17).filter fun v=>v.contains 3 && first (digitCode v)==v
def table := words.zip Certificates.Eleven.ThreeRates.Zero11ThreeRates.rows
def valid (e : List Nat×Option Quote) := e.2.elim true (checked e.1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem verified : (words.length=20066 ∧ Certificates.Eleven.ThreeRates.Zero11ThreeRates.rows.length=20066) ∧ table.all valid=true:=by native_decide

def tableArr : Array (List Nat×Option Quote) := table.toArray
def index : Std.HashMap Nat Nat:=table.zipIdx.foldl (fun h (x,j)=>h.insert (signature x.1) j) {}
def addr (v : List Nat) := tableArr[index.getD (signature v) tableArr.size]?
def available (v : List Nat) (b j : ℚ):=
  (addr v).any fun (w,r)=>w==v && r.any (fun p=>decide (threshold p≤saving p b j))

theorem sound {v : List Nat} {b j : ℚ} (h : available v b j=true) :
    ∃r,checked v r=true ∧ threshold r≤saving r b j:=by
  cases ix:addr v with
  | none=>simp [available,ix] at h
  | some row=>
    obtain ⟨w,r⟩:=row
    have use:(w==v && r.any (fun p=>decide (threshold p≤saving p b j)))=true:=by simpa [available,ix] using h
    obtain ⟨eq,rc⟩:=Bool.and_eq_true_iff.mp use
    have eqw:w=v:=beq_iff_eq.mp eq
    subst w
    have source:table[index.getD (signature v) table.length]?=some (v,r):=by simpa [addr, tableArr] using ix
    have payment:=List.all_eq_true.mp verified.2 _ (List.mem_of_getElem? source)
    cases r with
    | none=>simp at rc
    | some p=>
      exact ⟨p,by simpa [valid] using payment,of_decide_eq_true (by simpa using rc)⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem physical (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0) (p : Whole.Eleven.ElevenCatalog.Placement)
    (lim : p.model.val<664) (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w) (l : ∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) :
    available (first (word w)) (fee ⟨p.model.val,lim⟩).1 (fee ⟨p.model.val,lim⟩).2=false:=by
  cases e:available (first (word w)) (fee ⟨p.model.val,lim⟩).1 (fee ⟨p.model.val,lim⟩).2 with
  | false=>rfl
  | true=>
    obtain ⟨r,ok,pay⟩:=sound e
    have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim place
    exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeRoles.physical M P hk hb hm whole S no
      (source_low M P hk two hm hb whole p w place H l) (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p)
      (Eleven.ZeroElevenBase.sync M P hk whole p w H) N (eleven_atlas ⟨p.model.val,lim⟩)
      (orientation (word w)) _ (readWord _ _) r ok pay)

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenRoles
