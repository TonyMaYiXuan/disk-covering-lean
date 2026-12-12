module

public import DiskCovering.N28.Lower.B17.PortFanGeometry
meta import DiskCovering.N28.Lower.B17.PortFanGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B17.PortFans
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Forms ClippedNinePorts.PortLinks
open B18.SingleDeep.Links (neighbor)
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.B17.MarkedBase

def endpoints (e : Entry) : Shape := ⟨Fin.ofNat 9 e.a,Fin.ofNat 9 e.b,0⟩

def known (e : Entry) : Triangle → Prop
  | .ear i => e.yes.testBit i.val=true
  | .port _ i => i=(endpoints e).a ∨ i=(endpoints e).b
  | .pair side i j => onSide (endpoints e) side i ∧ onSide (endpoints e) side j ∧
      e.no.testBit i.val=true ∧ e.no.testBit j.val=true ∧
      (j=i+1 ∨ (j=i+2 ∧ e.yes.testBit (i+1).val=true))
instance (e : Entry) (f : Triangle) : Decidable (known e f) := by cases f <;> unfold known <;> infer_instance

def possible : List Triangle := (List.finRange 9).flatMap fun i=>
  [.ear i,.port false i,.port true i,.pair false i (i+1),.pair true i (i+1),
    .pair false i (i+2),.pair true i (i+2)]

private theorem fit_ends {s : Shape} {e : Entry} (hf : Fits e s) (hk : e.kind=2) :
    (endpoints e).a=s.a ∧ (endpoints e).b=s.b ∧
    (∀ i : Fin 9,e.yes.testBit i.val=true → neighbor s.tips i=true) ∧
    (∀ i : Fin 9,e.no.testBit i.val=true → neighbor s.tips i=false) := by
  rcases hf.2 with h|⟨h,_⟩|⟨_,ha,hb,_,_,yes,no⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by simp [endpoints,Fin.ofNat,ha,Nat.mod_eq_of_lt s.a.isLt]),
      Fin.ext (by simp [endpoints,Fin.ofNat,hb,Nat.mod_eq_of_lt s.b.isLt]),yes,no⟩

theorem sound_of_fit {e : Entry} {s : Shape} (hf : Fits e s) (hk : e.kind=2)
    (t : Triangle) (ht : known e t) : sound s t := by
  obtain ⟨ha,hb,yes,no⟩:=fit_ends hf hk
  cases t with
  | ear i => exact yes i ht
  | port _ i => simpa only [known,sound,ha,hb] using ht
  | pair side i j =>
    obtain ⟨si,sj,ni,nj,h⟩:=ht
    have sideEq (k) : onSide (endpoints e) side k ↔ onSide s side k := by simp only [onSide,between,ha,hb]
    refine ⟨(sideEq i).mp si,(sideEq j).mp sj,no i ni,no j nj,?_⟩
    exact h.imp_right (fun ⟨hj,hy⟩=>⟨hj,yes _ hy⟩)

theorem span_fit {e : Entry} {s : Shape} (hf : Fits e s) (hk : e.kind=2) (side : Bool) :
    span (endpoints e) side=span s side ∧ arcs (endpoints e) side=arcs s side := by
  obtain ⟨ha,hb,_⟩:=fit_ends hf hk
  simp only [arcs,sideVertices,slot,span,ha,hb,and_self]

def unaffected : Term 86 → Bool
  | .norm i _ => decide (i.val<43)
  | .edge i j _ | .turn i j _ => decide (i.val<43 ∧ j.val<43)

def zeroArea : Charge → Bool
  | .upperArea _ k _ => decide (k=0)
  | _ => false

def extra (e : Entry) : Charge → Bool
  | .face a b c .. => possible.any fun t=>decide (known e t ∧ t.face.a=a ∧ t.face.b=b ∧ t.face.c=c)
  | .upperArea as _ c => [false,true].any fun side=>decide
      (as=arcs (endpoints e) side ∧ (span (endpoints e) side:ℚ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤c)
  | _ => false

def priced (w : Word) (e : Entry) (r : Row) (q : Charge) :=
  (zeroArea q || (genericShape w r q && q.terms.all unaffected)) || extra e q

def text (e : Entry) := ":" ++ toString e.labelIndex ++ ":" ++ (toString e.a ++ "_" ++ toString e.b) ++ ":" ++
  tipText e.yes ++ ":" ++ tipText e.no ++ ":" ++ toString e.debt

def fixedWord (e : Entry) (r : Row) := DiskCovering.N28.Lower.B17.OrientedPorts.unpack 9 (r.key/256^(text e).toList.length)
def fixedChecked (r : Row) :=
  match findEntry r.key with
  | some e => if e.kind=2 then r.charges.all (priced (fixedWord e r) e r) else true
  | none => false

private theorem small_ascii : entries.all (fun e=>decide (ascii (text e)<256^(text e).toList.length))=true := by native_decide

private theorem fold_eq (xs : List Char) (k : Nat) : xs.foldl (fun n c=>256*n+c.toNat) k=
    k*256^xs.length+xs.foldl (fun n c=>256*n+c.toNat) 0 := by
  suffices H : ∀ a b,xs.foldl (fun n c=>256*n+c.toNat) (a+b)=
    a*256^xs.length+xs.foldl (fun n c=>256*n+c.toNat) b by simpa using H k 0
  induction xs with
  | nil => simp
  | cons c xs ih =>
    intro a b
    simp only [List.foldl_cons,List.length_cons,pow_succ]
    rw [show 256*(a+b)+c.toNat=256*a+(256*b+c.toNat) by ring,ih]
    ring

theorem real_prices {e : Entry} (he : e∈entries) (kind : e.kind=2) (w : Word) (hlen : w.length=9)
    (digits : ∀i∈w,i≤6) {r : Row} (key : r.key=originalKey w e)
    (source : ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]?=some r.key)
    (ok : fixedChecked r=true) : r.charges.all (priced w e r)=true := by
  have unique:=List.all_eq_true.mp entry_unique e he
  rw [source] at unique
  have picked : findEntry r.key=some e:=eq_of_beq unique
  have suffix : r.key=B18.K9.Shell.NineShell.Links.suffix (appendDigits "" w) (text e) := by
    simpa [originalKey,kind,text] using key
  have sm:=of_decide_eq_true (List.all_eq_true.mp small_ascii e he)
  have word : fixedWord e r=w := by
    unfold fixedWord
    rw [suffix,B18.K9.Shell.NineShell.Links.suffix,fold_eq]
    change DiskCovering.N28.Lower.B17.OrientedPorts.unpack 9 ((appendDigits "" w*256^_+ascii (text e))/256^_)=w
    rw [Nat.mul_comm (appendDigits "" w),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt sm,Nat.add_zero,←hlen]
    exact DiskCovering.N28.Lower.B17.OrientedPorts.recover w digits
  simpa only [fixedChecked,picked,ite_eq_left kind,word] using ok

end DiskCovering.N28.Lower.B17.PortFans
