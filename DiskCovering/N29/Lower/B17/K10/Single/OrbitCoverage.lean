module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitPoseTransport
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitPoseTransport
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitBaselineWindows
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitBaselineWindows
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanQuotesSeams
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanQuotesSeams

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (sound word)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.Exact.Certificate
open scoped Classical Fin.NatCast

def arrayStream (data:CompactStream.Payload):Array Nat:=
  (CompactStream.parse data (CompactStream.readArray CompactStream.readNat)).getD #[]

def testWindow (pages:Array DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.Page) (page off:Nat) (k:Fin 471) (e:Fin 10) (w:List Int) :=
  match pages[page]? with
  | none=>false
  | some p=>match p.keys[off]? with
    | none=>false
    | some h=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.«matches» k e w h

/-- Tags 1 and above address a geometric check on the signed owner word. The final coverage test requires a positive tag. -/
def test (price:Fin 471→List Int→Bool) (k:Fin 471) (e:Fin 10) (w:List Int) (t:Nat):Bool:=
  if t=0 then true else
  if t≥1000000 then testWindow Window.BaselineWindows.pages ((t-1000000)/128) ((t-1000000)%128) k e w else
  if t≥100 then DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.applies #[] k e w (.named (t-100)) else
  if t≥10 then DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.applies #[] k e w (.tip ((t-10:Nat):Fin 10)) else
  if t=3 then DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.applies #[] k e w .profile else
  if t=2 then price k w else
  if t=1 then DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.applies #[] k e w .winding else false

def wordAt (i:Nat):=restored (book.getD i 0)
def portion (price:Fin 471→List Int→Bool) (k:Fin 471) (e:Fin 10) (tags:Array Nat)
    (off len:Nat):Bool:=(List.range len).all (fun j=>test price k e (wordAt (off+j)) (tags.getD (off+j) 0))

theorem in_portion {price:Fin 471→List Int→Bool} {k:Fin 471} {e:Fin 10} {tags:Array Nat} {off len i:Nat}
    (p:portion price k e tags off len=true) (l:off≤ i) (h:i<off+len):
    test price k e (wordAt i) (tags.getD i 0)=true:=by
  have hi:i-off<len:=by omega
  have atWord:=List.all_eq_true.mp p (i-off) (List.mem_range.mpr hi)
  simpa only [show off+(i-off)=i by omega] using atWord

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv}

theorem no_window (X:Chart C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (p:Central.Classification.SeventeenCentral.Catalog.Pose) (agrees:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p)
    (pages:Array DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.Page) (page off:Nat):
    testWindow pages page off C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p)
      (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear))=false:=by
  unfold testWindow
  cases chosen:pages[page]? with
  | none=>rfl
  | some entry=>
    let w := usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear)
    change (match entry.keys[off]? with
      | none=>false
      | some h=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.«matches» C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p) w h)=false
    cases slot:entry.keys[off]? with
    | none=>rfl
    | some hdr=>exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.rejected C M cap X.ear X.allowed p agrees entry off hdr slot

theorem open_address (X:Chart C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (p:Central.Classification.SeventeenCentral.Catalog.Pose) (agrees:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p)
    (price:Fin 471→List Int→Bool) (sound:∀ k w,price k w=true → DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.bilateral k w=true) (t:Nat)
    (ok:test price C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p)
      (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear)) t=true):t=0:=by
  let w:=usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear)
  let e:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p
  have none (route:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.Route):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.applies #[] C.key e w route=false:=
    X.originalRoutes p agrees #[] (by intro i c h;simp at h) route
  have fee:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.bilateral C.key w=false:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.unblocked _ X.allowed X.passed
  unfold test at ok
  split at ok
  · assumption
  · split at ok
    · rw [no_window X M cap p agrees] at ok;contradiction
    · split at ok
      · rw [none (.named _)] at ok;contradiction
      · split at ok
        · rw [none (.tip _)] at ok;contradiction
        · split at ok
          · rw [none .profile] at ok;contradiction
          · split at ok
            · have cash:=sound _ _ ok;rw [fee] at cash;contradiction
            · split at ok
              · rw [none .winding] at ok;contradiction
              · contradiction

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high original sound word)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open scoped Classical Fin.NatCast

def quote (k:Fin 471) (w:List Int):Bool:=FanQuotes.Seams.priced k w || DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.priced k w

theorem quote_sound (k:Fin 471) (w:List Int) (ok:quote k w=true):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.blocked k w=true:=by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · exact FanQuotes.Seams.sound k w h
  · exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.sound k w h

def scalar (k:Fin 471) (w:List Int):Bool:=quote k w && quote k (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord w)
theorem scalar_sound (k:Fin 471) (w:List Int) (ok:scalar k w=true):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.bilateral k w=true:=by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨quote_sound _ _ a,quote_sound _ _ b⟩

def shapes:List (Fin 471):=[447,451,452,462,464,392,396,410,427,434,459,461]

theorem classified : ∀ k:Fin 471,Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked k=true → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=6 → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k≤7 →
    SinglePair.CompleteFrontier.eliminated k=false → k∈shapes:=by native_decide

def poseOf (n:Nat):Central.Classification.SeventeenCentral.Catalog.Pose:=((n/4:Nat),decide (n/2%2=1),decide (n%2=1))

def newWindow (pages:Array DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.Page) (k:Fin 471) (e:Fin 10) (w:List Int) (addr:Nat):Bool:=
  let h:=poseOf (addr%40)
  decide (h∈DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport.catalogGroups.get k) &&
    testWindow pages (addr/40/128) (addr/40%128) k (recover h e) (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport.actWord h w)

def valid (price:Fin 471→List Int→Bool) (pages:Array DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.Page) (k:Fin 471) (e:Fin 10)
    (w:List Int) (t:Nat):Bool:=
  if 10000000≤t then newWindow pages k e w (t-10000000) else
  decide (t≠0) && test price k e w t

def rangePaid (q:Nat→Bool) (offset count:Nat):= (List.range count).all (fun i=>q (offset+i))

structure Piece (q:Nat→Bool) where
  offset:Nat
  count:Nat
  paid:rangePaid q offset count=true

def spans {q:Nat→Bool} (pieces:Array (Piece q)) (width i:Nat):Bool:=
  match pieces[i/width]? with
  | none=>false
  | some a=>decide (a.offset≤ i ∧ i<a.offset+a.count)

theorem covered {q:Nat→Bool} (pieces:Array (Piece q)) (width i:Nat)
    (z:spans pieces width i=true):q i=true:=by
  unfold spans at z
  cases pos:pieces[i/width]? with
  | none=>simp [pos] at z
  | some a=>
    obtain ⟨l,h⟩:=of_decide_eq_true (by simpa only [pos] using z)
    have ix:i-a.offset<a.count:=by omega
    have val:=List.all_eq_true.mp a.paid (i-a.offset) (List.mem_range.mpr ix)
    simpa only [show a.offset+(i-a.offset)=i by omega] using val

structure Sheet (price:Fin 471→List Int→Bool) (pages:Array DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.Page) where
  key:Fin 471
  ear:Fin 10
  tags:Array Nat
  size:tags.size=179256
  paid:∀ i:Fin book.size,valid price pages key ear (wordAt i.val) (tags.getD i.val 0)=true

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv}

theorem no_new (X:Chart C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (p:Central.Classification.SeventeenCentral.Catalog.Pose) (agrees:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (pages:Array DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.Page) (addr:Nat):
    newWindow pages C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p)
      (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear)) addr=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨groupAt,pay⟩:=Bool.and_eq_true_iff.mp yes
  let h:=poseOf (addr%40)
  have accepted:h∈DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport.catalogGroups.get C.key:=of_decide_eq_true groupAt
  have mem:h∈group C.key:=by simpa only [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport.group_at] using accepted
  have actual:=no_window X M cap (compose p h) ((DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport.agrees_iff p h agrees).mpr mem)
    pages (addr/40/128) (addr/40%128)
  rw [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport.address X.ear p h,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.PoseTransport.word_at X.ear X.allowed p h] at actual
  exact Bool.noConfusion (pay.symm.trans actual)

theorem rejects (X:Chart C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (price:Fin 471→List Int→Bool) (sound:∀ k w,price k w=true → DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.bilateral k w=true)
    (pages:Array DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.Page) (p:Central.Classification.SeventeenCentral.Catalog.Pose) (agrees:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (t:Nat):
    valid price pages C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C X.ear p)
      (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear)) t=false:=by
  unfold valid
  split
  · exact no_new X M cap p agrees pages _
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨non,ok⟩:=Bool.and_eq_true_iff.mp yes
    exact (of_decide_eq_true non) (open_address X M cap p agrees price sound t ok)

private theorem wordAt_of_cuts (i : Fin book.size) (w : List Int)
    (eq : w.toArray=(restored (book[i.val]'i.isLt)).toArray) : w=wordAt i.val := by
  have read : book.getD i.val 0=book[i.val]'i.isLt :=
    (Array.getElem_eq_getD (xs:=book) (h:=i.isLt) 0).symm
  rw [wordAt,read]
  have value := congrArg (Array.toList (α:=Int)) eq
  simpa only [List.toList_toArray] using value

theorem excludes (S:Supply D Q hb cv) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (price:Fin 471→List Int→Bool) (sound:∀ k w,price k w=true → DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger.bilateral k w=true)
    (pages:Array DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.Page)
    (catalogue:∀ k∈shapes,∀ e:Fin 10,∃ s:Sheet price pages,s.key=k ∧ s.ear=e):False:=by
  let H:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.coordinates S.toSupply.toSource
  obtain ⟨X⟩:=S.original
  obtain ⟨lo,hi,_⟩:=S.one_degrees S.one_ear
  have graph:Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.linked H.key=true:=(S.one_live S.one_ear).2.2.1
  have alive:=classified H.key graph lo hi X.marked
  let e:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address H X.ear H.pose
  obtain ⟨s,loc,atEar⟩:=catalogue H.key alive e
  obtain ⟨i,ii⟩:=actual_slot H X.ear X.allowed H.pose
  let w:=usedWord (oriented H.cumulative H.pose) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word X.ear)
  have exactWord : w=wordAt i.val := wordAt_of_cuts i w ii
  have pay := s.paid i
  rw [loc,atEar,←exactWord] at pay
  have no:=rejects X M cap price sound pages H.pose H.agrees (s.tags.getD i.val 0)
  exact Bool.false_ne_true (no.symm.trans pay)

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule
