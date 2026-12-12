module

public import DiskCovering.N30.Lower.B17.Ears.EarOrigin
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedSharedQuotes
meta import DiskCovering.N30.Lower.B17.Ears.EarOrigin
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedSharedQuotes

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout Whole.Eleven.ElevenGraph Rings.RingMesh Rings.RingRows
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Fin.NatCast

def inverseSite (p : Motion 11) (i : Rim) : Rim := if p.back then p.start-i else i-p.start
def deepName (swap : Bool) (i : Deep) : Deep := if swap then 1-i else i

def encode (p : Motion 11) (swap : Bool) : Vertex→Fin 13
  | .inl j=>⟨(inverseSite p j).val,by have :=(inverseSite p j).isLt;omega⟩
  | .inr d=>⟨11+(deepName swap d).val,by have :=(deepName swap d).isLt;omega⟩

def decode (p : Motion 11) (swap : Bool) (i : Fin 13) : Vertex :=
  if h:i.val<11 then .inl (p.site ⟨i.val,h⟩) else .inr (deepName swap ⟨i.val-11,by omega⟩)

private theorem naming : ∀(s : Rim) (back swap : Bool) (i : Vertex),
    decode ⟨s,back⟩ swap (encode ⟨s,back⟩ swap i)=i := by native_decide

theorem recover (p : Motion 11) (swap : Bool) (i : Vertex) :
    decode p swap (encode p swap i)=i := by
  cases p with | mk s b=>exact naming s b swap i

theorem shell_read (p : Motion 11) (swap : Bool) (i : Rim) :
    decode p swap (shellLabel i)=.inl (p.site i) := by
  have h : (i.val:Fin 13).val=i.val:=by
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt (by have :=i.isLt;omega : i.val<13)]
  simp [shellLabel,decode,h,i.isLt]

def central (g : Graph) (p : Motion 11) (swap : Bool) :=
  (triangles g).image (Finset.image (encode p swap))

def triples (ts : Finset (Finset (Fin 13))) : List Triangle :=
  (List.finRange 13).flatMap fun a=>(List.finRange 13).flatMap fun b=>
    (List.finRange 13).filterMap fun c=>if a<b ∧ b<c ∧ {a,b,c}∈ts then some (a,b,c) else none

theorem reads {ts : Finset (Finset (Fin 13))} {f : Triangle} (h:f∈triples ts) : triangleSet f∈ts:= by
  obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp h
  obtain ⟨b,_,hb⟩:=List.mem_flatMap.mp ha
  obtain ⟨c,_,hc⟩:=List.mem_filterMap.mp hb
  split at hc
  next test=>obtain rfl:=Option.some.inj hc;exact test.2.2
  next =>contradiction

def smaller (g : Graph) (p : Motion 11) :=
  let key (t : Triangle) : Nat := t.1.val * 169 + t.2.1.val * 13 + t.2.2.val
  List.lex (triples (central g p true)) (triples (central g p false)) (fun a b => decide (key a < key b))

def paid (w : Code 11) (fs : List Triangle) :=
  (DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes.search w fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSharedQuotes.candidates w)).isSome

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=11)
variable (two : (deepSites M.diagram.center).card=2) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def inside (p : Motion 11) (swap : Bool) := label M P hk two ∘ decode p swap

theorem shellNames (p : Motion 11) (swap : Bool) (j : Rim) :
    inside M P hk two p swap (shellLabel j)=P.vertex (Rings.RingMesh.receiver hk p j) := by
  rw [inside,Function.comp_apply,shell_read]
  rfl

include hm hb whole in
theorem original (p : Motion 11) (swap : Bool) :
    (central (raw M P hk two) p swap).image (Finset.image (inside M P hk two p swap))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D) := by
  rw [←physical_triangles M P hk two hm hb whole,central,Finset.image_image]
  apply Finset.image_congr
  intro f _
  change (f.image _).image _=_
  rw [Finset.image_image]
  exact Finset.image_congr (fun a _=>by simp [inside,recover])

include hm whole in
theorem excluded (p : Motion 11) (swap : Bool) (w : Code 11) (mesh : Mesh M P hk hb p w)
    (one : ears D=1) (hit : paid w (triples (central (raw M P hk two) p swap))=true) : False := by
  let ts:=central (raw M P hk two) p swap
  let fs:=triples ts
  change (DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes.search w fs _).isSome=true at hit
  have witness : ∃q,DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes.search w fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSharedQuotes.candidates w)=some q := by
    cases found:DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes.search w fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSharedQuotes.candidates w) with
    | none => simp [found] at hit
    | some q => exact ⟨q,rfl⟩
  obtain ⟨q,found⟩:=witness
  have valid:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedQuotes.search_sound found
  exact DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod.physical M P hk hb p (inside M P hk two p swap) hm one ts
    (original M P hk two hm hb whole p swap) (shellNames M P hk two p swap)
    w mesh (state w fs 1024 q.1 DiskCovering.N30.Lower.B17.MarkedEars.MarkedGram.grid q.2) valid (atRow w fs)
    (always_good w fs fun _ h=>reads h) (fun _ _=>rfl)

include hm in
/-- An actual intact eleven-shell one-ear disk supplies the ear-rooted direction,
the lexicographically chosen deep names, thirteen central faces and its actual tariff test. -/
theorem actual (one : ears D=1) :
    ∃p : Motion 11,∃w : Code 11, w.ear=some (0,0) ∧ Synchronized M P hk p whole w ∧
      Mesh M P hk hb p w ∧
      paid w (triples (central (raw M P hk two) p (smaller (raw M P hk two) p)))=false := by
  obtain ⟨p,w,e,sync,mesh,_⟩:=Ears.EarOrigin.physical M P hk hm hb whole one
  refine ⟨p,w,e,sync,mesh,?_⟩
  cases h:paid w (triples (central (raw M P hk two) p (smaller (raw M P hk two) p))) with
  | false=>rfl
  | true=>exact (excluded M P hk two hm hb whole p _ w mesh one h).elim

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource
