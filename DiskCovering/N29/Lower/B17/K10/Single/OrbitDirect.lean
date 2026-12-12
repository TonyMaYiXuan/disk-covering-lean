module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitWords
public import DiskCovering.N29.Lower.B17.K10.BoxSchur
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Direct
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset check raw)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Exact.Certificate
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22

structure Record where
  key : Fin 471
  earIndex : Fin 10
  code : Nat
  den : Nat
  owner : Nat
  diagonal : List Int
  weights : List Nat
  deriving Inhabited

def head (c:Record):=packet c.key c.earIndex (restored c.code)
def word (c:Record):=(head c).cuts
def window (c:Record):DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Window:=let v:=Vector.ofFn (fun j:Fin 11=>Central.Classification.SeventeenCentral.SourceRods.read (head c) j.val);⟨v,v⟩
def parts (c:Record):=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.legs c.key c.earIndex (window c)
def filled (c:Record):DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Row:=⟨window c,c.weights,c.den,c.owner,c.diagonal,true⟩
def form (c:Record):=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.form c.key c.earIndex (filled c)

def checked (c:Record):Bool:=
  let f:=form c
  let raw:=Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (head c))
  decide (c.weights.length=151 ∧ (parts c).length=151 ∧ ∀ l∈parts c,l.cost=1 ∧ (l.a,l.b)∈raw) &&
    decide (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape f) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.budget f && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.terms f)

def readRecord : CompactStream.Reader Record := fun cur=>do
  let (k,cur)←CompactStream.readNat cur
  let (e,cur)←CompactStream.readNat cur
  let (w,cur)←CompactStream.readNat cur
  let (den,cur)←CompactStream.readNat cur
  let (ow,cur)←CompactStream.readNat cur
  let (ds,cur)←CompactStream.readMany CompactStream.readInt 17 cur
  let (ws,cur)←CompactStream.readMany CompactStream.readNat 151 cur
  if hk:k<471 then
    if he:e<10 then return (⟨⟨k,hk⟩,⟨e,he⟩,w,den,ow,ds,ws⟩,cur) else none
  else none

def rows (p:CompactStream.Payload):=CompactStream.parse p (CompactStream.readList readRecord)
def paid (p:CompactStream.Payload) (n:Nat):Bool:=match rows p with
  | none=>false
  | some cs=>decide (cs.length=n) && cs.all checked

theorem at_row {p:CompactStream.Payload} {n:Nat} (valid:paid p n=true)
    {cs:List Record} (decoded:rows p=some cs) {c:Record} (mem:c∈cs):checked c=true:=by
  rw [paid,decoded] at valid;exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 c mem

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}

attribute [local irreducible] parts Central.Classification.SeventeenCentral.SourceRods.rods

theorem original {c:Record} (G:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D (head c)) (P:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn G)
    (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (ok:checked c=true):False:=by
  obtain ⟨prev,mat⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨prev,budget⟩:=Bool.and_eq_true_iff.mp prev
  obtain ⟨light,shape⟩:=Bool.and_eq_true_iff.mp prev
  have data : c.weights.length=151 ∧ (parts c).length=151 ∧
      ∀ l∈parts c,l.cost=1 ∧ (l.a,l.b)∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (head c)) :=
    of_decide_eq_true light
  have source := data.2.2
  let f:=form c
  have lo:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.lower f (of_decide_eq_true shape) mat P.points P.winds.unit_length
  apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.exclude_from_lower P M cap f lo budget
  apply priced_energy_bound M.covering.1
  intro q mem
  have prices : f.priced=((parts c).zip c.weights).map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.priced := by
    unfold parts
    rfl
  rw [prices] at mem
  obtain ⟨⟨l,v⟩,belongs,rfl⟩:=List.mem_map.mp mem
  obtain ⟨one,rod⟩:=source l (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.mem_left belongs)
  change length (vsub (P.points l.a) (P.points l.b))≤(l.cost:ℝ)*r
  rw [one,Nat.cast_one,one_mul]
  exact P.bounds (l.a,l.b) rod

/-- A raw integer word invoice applies in every actual chart, including marked shapes absent from the old orbit list. -/
theorem excluded (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (ok:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p:Central.Classification.SeventeenCentral.Catalog.Pose) (agrees:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (c:Record) (valid:checked c=true)
    (shape:c.key=C.key) (ear:c.earIndex=(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p).ear)
    (cuts:word c=(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p).cuts):False:=by
  have same:head c=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p:=by
    have ext (a b:Central.Classification.SeventeenCentral.SourceRods.Word) (s:a.shape=b.shape) (t:a.single=b.single) (e:a.ear=b.ear) (w:a.cuts=b.cuts):a=b:=by cases a;cases b;congr
    exact ext _ _ shape rfl ear cuts
  obtain ⟨H,_,_,G,⟨P⟩⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.physical C M cap E ok p agrees
  have min:CappedMinimum 29 n r (centers (oriented C.cumulative p) d):=by
    cases eq:oriented C.cumulative p with
    | false=>exact M
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  have via {t:Central.Classification.SeventeenCentral.SourceRods.Word} (eq:t=head c) (g:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H t) (x:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn g):False:=by
    subst t;exact original g x min cap valid
  exact via same.symm G P
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Direct
