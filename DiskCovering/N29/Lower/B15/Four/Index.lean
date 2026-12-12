module

public import DiskCovering.N29.Lower.B15.Four.IndexData
public import DiskCovering.N29.Lower.B15.Four.FirstExit
meta import DiskCovering.N29.Lower.B15.Four.IndexData
meta import DiskCovering.N29.Lower.B15.Four.FirstExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index
open DiskCovering.N29.Lower.Classification (FaceSet)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (price)
open scoped BigOperators
abbrev Id:=Fin 6188
abbrev Pose:=Bool × Fin 10 × Fin 24
abbrev Hit:=Id × Pose

def values : Array ℤ:=(DiskCovering.Exact.Certificate.CompactStream.Payload.decode payload).getD #[]
def field (i : Id) (k : ℕ):=values.getD (20*i.val+k) 0
def weight (i : Id) (j : Fin 4) : ℤ:=field i (16+j.val)
def token (i : Id) (k : Fin 16):=(field i k.val).toNat
def triple (i : Id) (k : Fin 16) : Fin 14 × Fin 14 × Fin 14:=
  let t:=token i k
  (Fin.ofNat 14 (t/196),Fin.ofNat 14 (t/14),Fin.ofNat 14 t)
def cells (i : Id) : FaceSet 14:=
  Finset.univ.image (fun k : Fin 16=>let t:=triple i k; ({t.1,t.2.1,t.2.2}:Finset (Fin 14)))
def key (i : Id) := (List.finRange 16).foldl (fun a k=>2744*a+token i k) 0
def triangleToken (f : Finset (Fin 14)) :=
  ((List.finRange 14).filter fun j=>j∈f).foldl (fun a j=>14*a+j.val) 0
def graphKey (G : FaceSet 14) := ((G.val.map triangleToken).sort (·≤·)).foldl (fun a t=>2744*a+t) 0

def seek (v : ℕ) : ℕ→ℕ→ℕ→Option Id
  | 0,_,_=>none
  | fuel+1,lo,hi=>
    let mid:=(lo+hi)/2
    if H : mid<6188 then
      let i : Id:=⟨mid,H⟩
      if lo≥hi then none else
      if v=key i then some i else
      if v<key i then seek v fuel lo mid else seek v fuel (mid+1) hi
    else none

def address (G : FaceSet 14):=seek (graphKey G) 14 0 6188

def inverse (t : Pose) (j : Fin 14) : Fin 14:=
  if h : j.val<10 then
    let s : Fin 10:=⟨j.val,h⟩
    shellId (if t.1 then t.2.1-s else s-t.2.1)
  else
    let q : Fin 4:=⟨j.val-10,by omega⟩
    deepId (((List.finRange 4).find? fun i=>rename t.2.2 i=q).getD 0)

def probes : List Pose:=[false,true].flatMap (fun f=>(List.finRange 10).flatMap
  (fun a=>(List.finRange 24).map (fun p=>(f,a,p))))

def forward (H : Hit) := DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit (cells H.1) H.2.1 H.2.2.1 H.2.2.2
def pull (G : FaceSet 14) (p : Pose):=G.image (fun f=>f.image (inverse p))

def scan (G : FaceSet 14) : List Pose→Option Hit
  | []=>none
  | p::ps=>match address (pull G p) with
    | some i=>if forward (i,p)=G then some (i,p) else scan G ps
    | none=>scan G ps

def lookup (G : FaceSet 14):=scan G probes

theorem inverse_left (p : Pose) (i : Fin 14) :
    inverse p (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel p.1 p.2.1 p.2.2 i)=i := by
  exact (by native_decide : ∀ f : Bool,∀ a : Fin 10,∀ t : Fin 24,∀ j : Fin 14,
    inverse (f,a,t) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel f a t j)=j) p.1 p.2.1 p.2.2 i

theorem scan_sound {G : FaceSet 14} {H : Hit} {ps : List Pose} (found : scan G ps=some H) :
    forward H=G := by
  induction ps with
  | nil=>simp [scan] at found
  | cons p rest ih=>
    cases idx : address (pull G p) with
    | none=>exact ih (by simpa only [scan,idx] using found)
    | some i=>
      by_cases m : forward (i,p)=G
      · have h : (i,p)=H:=Option.some.inj (by simpa only [scan,idx,ite_eq_left m] using found)
        exact h ▸ m
      · exact ih (by simpa only [scan,idx,ite_eq_right m] using found)

theorem lookup_sound {G : FaceSet 14} {H : Hit} (found : lookup G=some H) : forward H=G:=scan_sound found

theorem dimensions : values.size=123760:=by native_decide
theorem first : cells 0=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.disk ∧ (∀ j,weight 0 j=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.price.get j) := by native_decide

/-- Check the full original graph-address directory. No angle bill or matrix
is evaluated by this check. Each source record decodes and finds its own
four signed original vertex prices under the identity labelling. -/
def directoryOK : Bool:=(List.finRange 6188).all fun i=>decide (address (cells i)=some i ∧ (cells i).card=16)

theorem direct {i : Id} (checked : directoryOK=true) : address (cells i)=some i ∧ (cells i).card=16 := by
  have h:=List.all_eq_true.mp checked i (List.mem_finRange i)
  exact of_decide_eq_true h

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index
