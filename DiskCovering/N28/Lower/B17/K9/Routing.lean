module

public import DiskCovering.N28.Lower.B17.K9.Angle
public import DiskCovering.N28.Lower.B17.UnmarkedSpan

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.NineUnmarked
open Root (upperRadius)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Energy.Area.Network
open Classification.AnnularReading DiskCovering.N28.Lower.B17.K9.NineBodies Exact.Certificate.CompactData DiskCovering.N28.Lower.Energy.Area.BandWords
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open scoped BigOperators

def decodeFace (n : Nat):Triangle:=
  if n<9 then .ear (Fin.ofNat 9 n)
  else if n<171 then .pair (decide (90≤n)) (Fin.ofNat 9 ((n-9)/9)) (Fin.ofNat 9 (n-9))
  else .port (decide (180≤n)) (Fin.ofNat 9 (n-171))
def readSpec : Reader Spec:=fun c=>do
  let (w,c)←readNat c
  let (key,c)←readNat c
  let (n,c)←readNat c
  let (save,c)←readNat c
  let (cap,c)←readNat c
  let (a,c)←readNat c
  let (b,c)←readNat c
  let (fs,c)←readList readNat c
  return (⟨w,key,n,save,cap != 0,Fin.ofNat 9 a,Fin.ofNat 9 b,fs.map decodeFace⟩,c)
structure Source where
  kind : Nat
  bank : Nat
  slot : Nat
  spec : Spec
deriving Inhabited
def readSource : Reader Source:=fun c=>do
  let (k,c)←readNat c;let (b,c)←readNat c;let (i,c)←readNat c;let (s,c)←readSpec c
  return (⟨k,b,i,s⟩,c)
def digits (key : Nat)(i : Fin 9):=Classification.WordKey.digit 9 key i.val

def siteOf : DiskCovering.N28.Lower.B17.FullAngle.Vertex→Site
 | .anchor i=>siteAt i.val
 | .center j=>siteAt (17+j.val)
 | .witness k=>siteAt (45+k.val)

def authentic (q : Source) (row : Row) : Row:=
  if q.kind=0 then DiskCovering.N28.Lower.B17.DegreePrice.row 9 q.spec.cost row else row
def fitsRow (q : Source) (row : Row):Bool:=
  row.key==q.spec.key && (q.kind != 0 || decide (((DiskCovering.N28.Lower.B17.DegreePrice.row 9 q.spec.cost row).charges.map DiskCovering.N28.Lower.Energy.Area.Network.Charge.budget).sum<0)) &&
    (authentic q row).charges.all (q.spec.test (digits q.spec.word))

def accepts (q : Source):Bool:=Labelled q.spec &&
  if q.kind=2 then DiskCovering.N28.Lower.B17.FullAngle.graphs[q.slot]?.any fun g=>g.key==q.spec.key &&
    (List.finRange 145).all (fun i=>let e:=DiskCovering.N28.Lower.B17.FullAngle.rod g i
      decide (inherited q.spec (digits q.spec.word) (siteOf e.1) (siteOf e.2)) || localLeg q.spec (siteOf e.1) (siteOf e.2))
  else (if q.kind=0 then DiskCovering.N28.Lower.B17.K9.NineShell.blocks else DiskCovering.N28.Lower.B17.Port9.blocks)[q.bank]?.any fun b=>b.2.rows[q.slot]?.any (fitsRow q)

structure Plan where
  word : Nat
  sources : Array Source
  picks : Array Nat
deriving Inhabited
def readPlan : Reader Plan:=fun c=>do
  let (w,c)←readNat c;let (ss,c)←readArray readSource c;let (ps,c)←readArray readNat c
  return (⟨w,ss,ps⟩,c)
def decodePlans (p : Payload):=(Exact.Certificate.CompactData.parse p (readList readPlan)).getD []

def actionOf (n : Nat):Action:=⟨decide ((n/18)%2=1),Fin.ofNat 9 (n/2),decide (n%2=1)⟩
def route (P : Plan) (s : Shape) (n : Nat):Bool:=
  let m:=actionOf n
  P.sources[n/36]?.any fun q=>
    q.spec.word==P.word && m.tracks (List.ofFn (digits P.word)) && q.spec.fit s m

def planCheck (P : Plan):Bool:=
  P.sources.all accepts && shapes.zipIdx.all fun (s,i)=>
    !decide (consistent (List.ofFn (digits P.word)) s) || P.picks[i]?.any (route P s)

noncomputable section
open scoped Classical
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {r : Bool}
variable {S : Reading 9 A.rim.size r} (X : Chart S) (p : Action)

theorem source_excludes (q : Source) (checked : accepts q=true) (hk : q.spec.word=appendDigits "" (word A S))
    (track : p.tracks (word A S)=true) (fit : q.spec.fit X.shape p=true)
    (h17 : C.count=17) (h9 : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) : False:=by
  let T:=p.read S
  have same : digits q.spec.word=(fun i=>A.advance (T.map i)):=by
    have eq:=move_word (S:=S) p track
    funext i
    change q.spec.word = appendDigits "" (word A S) at hk
    rw [hk, ←eq]
    exact Classification.WordKey.of_digits (fun j => A.advance ((p.read S).map j))
      (fun j => lt_of_le_of_lt (DiskCovering.N28.Lower.B17.UnmarkedSpan.at_most_three A ho hn h17 Q ((p.read S).map j)) (by decide)) i
  obtain ⟨O,H⟩:=actual_faces A T h17 (by decide) Q ho
  obtain ⟨ready,result⟩:=Bool.and_eq_true_iff.mp checked
  let z:=assignment X p q.spec O
  by_cases full:q.kind=2
  · rw [ite_eq_left full] at result
    obtain ⟨G,got,checks⟩:=(Option.any_eq_true _ _).mp result
    have rods : DiskCovering.N28.Lower.B17.FullAngle.RodsWithin G (z ∘ siteOf) upperRadius:=by
      intro i
      have legOK:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks).2 i (List.mem_finRange _)
      rw [same] at legOK
      exact leg X p q.spec O H hn ready fit _ _ ((Bool.or_eq_true_iff.mp legOK).imp of_decide_eq_true id)
    obtain ⟨g,u,v,ord⟩:=Angle.ordered O hn (z ∘ siteOf) (by
      intro i
      have l : (siteOf (.anchor i)).val<43:=by have:=i.isLt;change i.val%86<43;omega
      change z (siteOf (.anchor i))=_
      rw [show z (siteOf (.anchor i))=Classification.AnnularRodRows.point A T O (siteOf (.anchor i)) from low X p q.spec O _ l]
      exact Classification.AnnularRodRows.anchor A T O (by decide) i)
    exact Angle.excludes G (List.mem_of_getElem? got) _ rods ord
  · rw [ite_eq_right full] at result
    obtain ⟨b,_,get⟩:=(Option.any_eq_true _ _).mp result
    obtain ⟨row,got,good⟩:=(Option.any_eq_true _ _).mp get
    have basic:=b.2.checked_rows row (List.mem_of_getElem? got)
    obtain ⟨header,pay⟩:=Bool.and_eq_true_iff.mp good
    have cert : check (authentic q row)=true:=by
      by_cases base:q.kind=0
      · have cost:= (Bool.and_eq_true_iff.mp header).2
        have c : decide (((DiskCovering.N28.Lower.B17.DegreePrice.row 9 q.spec.cost row).charges.map DiskCovering.N28.Lower.Energy.Area.Network.Charge.budget).sum<0)=true:=by simpa [base] using cost
        simpa [authentic,base] using DiskCovering.N28.Lower.B17.DegreePrice.checked 9 q.spec.cost row basic (of_decide_eq_true c)
      · simpa [authentic,base] using basic
    rw [same] at pay
    exact DiskCovering.N28.Lower.Energy.Area.Network.excludes (authentic q row) cert z (fun t ht=>paid X p q.spec O h17 h9 Q hu.le hn H ready fit t (List.all_eq_true.mp pay t ht))

include X in
theorem run (P : Plan) (checked : planCheck P=true) (hk : P.word=appendDigits "" (word A S))
    (h17 : C.count=17) (h9 : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) : False:=by
  have dg : digits P.word=(fun i=>A.advance (S.map i)):=by
    funext i;rw [hk];exact Classification.WordKey.of_digits _ (fun j=>by have h:=DiskCovering.N28.Lower.B17.UnmarkedSpan.at_most_three A ho hn h17 Q (S.map j);omega) i
  have len : List.ofFn (digits P.word)=word A S:=by rw [dg];rfl
  have sMem : X.shape∈shapes:=X.admissible
  obtain ⟨i,bnd,hit⟩:=List.mem_iff_getElem.mp sMem
  have accept:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (X.shape,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem bnd,hit]))
  have certain : decide (consistent (List.ofFn (digits P.word)) X.shape)=true:=by rw [len];exact decide_eq_true X.positive
  change (!decide (consistent (List.ofFn (digits P.word)) X.shape) || P.picks[i]?.any (route P X.shape)) = true at accept
  rw [certain] at accept
  obtain ⟨n,_,pass⟩:=(Option.any_eq_true _ _).mp (by simpa using accept)
  obtain ⟨q,get,record⟩:=(Option.any_eq_true _ _).mp pass
  obtain ⟨wq,fit⟩:=Bool.and_eq_true_iff.mp record
  obtain ⟨eq,move⟩:=Bool.and_eq_true_iff.mp wq
  rw [len] at move
  exact source_excludes X (actionOf n) q (Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp checked).1 _ (Array.mem_of_getElem? get))
    ((beq_iff_eq.mp eq).trans hk) move fit h17 h9 Q ho hu hn

end
end DiskCovering.N28.Lower.B17.K9.NineUnmarked
