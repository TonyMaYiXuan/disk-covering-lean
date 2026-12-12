module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedData
public import DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Domain
public import DiskCovering.N28.Lower.Energy.IndexedWords
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedData
meta import DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain
meta import DiskCovering.N28.Lower.B17.ClippedNineShell.Domain
meta import DiskCovering.N28.Lower.Energy.IndexedWords

@[expose] public section

namespace DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedWords
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.IndexedWords DiskCovering.N28.Lower.Energy.Area.Network

/-- Codes 5 and 6 distinguish clipping the first or the second side of a
three-fan. A geometric reflection interchanges these sides. -/
def reflectTag : Nat → Nat | 5 => 6 | 6 => 5 | k => k
def action (m : Move) (w : List Nat) : List Nat :=
  let v := m.word w
  if m.flip then v.map reflectTag else v
def tags : Nat → List Nat | 2 => [4] | 3 => [5,6] | _ => []
def mark (v : List Nat) (j : Fin 9) (tag : Nat) := v.set j.val tag
def choices (v : List Nat) : List (List Nat) :=
  (List.finRange 9).flatMap fun j => (tags (v.getD j.val 0)).map (mark v j)
def bucket (a : Fin 4) : List (List Nat) :=
  ((((words digits 8 (17-a.val)).map (a.val::·)).filter (fun w => w.count 0≤2)).flatMap choices)

def readKeys (p : Exact.Certificate.CompactData.Payload) := (Exact.Certificate.CompactData.parse p (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restKeys := readKeys DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedData.remaining
private def pack (w : List Nat) := w.foldl (fun n d => 8*n+d) 0
private def rotate8 (p x : Nat) := 8*(x%p)+x/p
private def best (p : Nat) : Nat → Nat → Nat → Nat → Nat → Move → Move
  | 0,_,_,_,_,m => m
  | n+1,t,x,y,v,m =>
    let s:=min x y
    let r:Move:=if s<v then ⟨y<x,t⟩ else m
    best p n (t+1) (rotate8 p x) (rotate8 p y) (min s v) r

private def canonical (w : List Nat) : Move :=
  let x:=pack w
  best (8^(w.length-1)) w.length 0 x (pack (w.reverse.map reflectTag)) x ⟨false,0⟩

private def directIndex := Classification.AnnularCensus.lookupIndex id ClippedNineShell.Domain.sourceKeys
private def residualIndex := Classification.AnnularCensus.lookupIndex id restKeys
private def test (w : List Nat) :=
  let m:=canonical w
  let k:=appendDigits "" (action m w)
  decide (m.turn<w.length) && (Classification.AnnularCensus.present (keys:=ClippedNineShell.Domain.sourceKeys) id directIndex k ||
    Classification.AnnularCensus.present (keys:=restKeys) id residualIndex k)
private theorem marked_checked (a : Fin 4) : (bucket a).all test=true :=by
  revert a; native_decide

theorem input_word (v : List Nat) (hn : v.length=9) (hs : v.sum=17)
    (hd : ∀ d ∈ v,d ∈ digits) (hz : v.count 0≤2)
    (j : Fin 9) (tag : Nat) (ht : tag ∈ tags (v.getD j.val 0)) :
    ∃ a,mark v j tag ∈ bucket a := by
  cases v with
  | nil => simp at hn
  | cons a v =>
    have ha := hd a (by simp)
    have h4 : a<4 := by simp [digits] at ha; omega
    have h := complete digits v (fun i hi => hd i (by simp [hi]))
    simp only [List.length_cons,List.sum_cons] at hn hs
    have hlen : v.length=8 := by omega
    have hsum : v.sum=17-a := by omega
    rw [hlen,hsum] at h
    refine ⟨⟨a,h4⟩,List.mem_flatMap.mpr ⟨a::v,?_,?_⟩⟩
    · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,h,rfl⟩,decide_eq_true hz⟩
    · exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨tag,ht,rfl⟩⟩

def residualKey (w : Nat) : Nat := ":base".toList.foldl (fun n c => 256*n+c.toNat) w

theorem rest_checked : restKeys.all (fun w => decide (residualKey w ∈ DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.sourceKeys))=true := by
  native_decide

/-- An arbitrary actual marked slot of a two-fan or three-fan determines an
original catalog word. For the 90 remaining words this statement retains the
baseline's original area charges, whose needed deficit varies with the input. -/
theorem at_marked (v : List Nat) (hn : v.length=9) (hs : v.sum=17)
    (hd : ∀ d ∈ v,d ∈ digits) (hz : v.count 0≤2)
    (j : Fin 9) (tag : Nat) (ht : tag ∈ tags (v.getD j.val 0)) :
    ∃ m : Move,m.turn<(mark v j tag).length ∧
      ((∃ b∈DiskCovering.N28.Lower.B17.ClippedNineShell.blocks, ∃ r∈b.2.rows,r.key=appendDigits "" (action m (mark v j tag)) ∧
        (∀ z : Site → Point,¬ (∀ q ∈ r.charges,q.Physical z))) ∨
       (appendDigits "" (action m (mark v j tag)) ∈ restKeys ∧
        ∃ b∈blocks, ∃ r∈b.2.rows,r.key=residualKey (appendDigits "" (action m (mark v j tag))) ∧
          (∀ z : Site → Point,¬ (∀ q ∈ r.charges,q.Physical z)))) := by
  obtain ⟨a,ha⟩ := input_word v hn hs hd hz j tag ht
  let w:=mark v j tag
  let m:=canonical w
  let k:=appendDigits "" (action m w)
  have hit := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (marked_checked a) w ha)
  refine ⟨m,of_decide_eq_true hit.1,?_⟩
  rcases Bool.or_eq_true_iff.mp hit.2 with hd|hr
  · exact Or.inl (ClippedNineShell.Domain.at_source k (Classification.AnnularCensus.present_mem (keys:=ClippedNineShell.Domain.sourceKeys) id directIndex hd))
  · have hrest := Classification.AnnularCensus.present_mem (keys:=restKeys) id residualIndex hr
    have hp := of_decide_eq_true (List.all_eq_true.mp rest_checked k hrest)
    exact Or.inr ⟨hrest,DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.at_source _ hp⟩

end DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedWords
