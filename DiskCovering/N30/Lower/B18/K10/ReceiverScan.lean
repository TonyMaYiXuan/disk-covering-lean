module

public import DiskCovering.N30.Lower.B18.K10.LayerFares
public import DiskCovering.N30.Lower.B18.K10.Degrees.Prefix
public import DiskCovering.N30.Lower.B18.K10.RootChoice

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache
open scoped BigOperators

abbrev Tag:=Option (Nat×Nat)

def single (t : Tag) (v : Nat) : Word where
  width i:=v-(if t.map Prod.fst=some i.val then 1 else 0)
  skip i j:=decide (t=some (i.val,j.val))

def localGain (t : Tag) (i : Fin 10) (v : Nat) := Degrees.B18Actual.TenDegreeScore.earned (single t v) i

theorem exact_gain (w : Fans.B18Actual.FanChart.Ring) (i : Fin 10) :
    localGain w.ear i (w.steps.getD i.val 0)=Degrees.B18Actual.TenDegreeScore.earned (Fans.B18Actual.FanChart.word w) i:=rfl

def prefixGain (t : Tag) (p : List Nat) :=
  ∑i : Fin 10,if i.val<p.length then localGain t i (p.getD i.val 0) else 0

private theorem left_entry (p rest : List Nat) (i : Nat) (inside : i<p.length) :
    (p++rest).getD i 0=p.getD i 0:=by
  have ext:i<(p++rest).length:=by simp only [List.length_append];omega
  rw [List.getD_eq_getElem p 0 inside,List.getD_eq_getElem (p++rest) 0 ext,List.getElem_append_left inside]

theorem lower (t : Tag) (p rest : List Nat) :
    prefixGain t p≤Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word ⟨p++rest,t⟩):=by
  apply Finset.sum_le_sum
  intro i _
  by_cases inside:i.val<p.length
  · rw [ite_eq_left inside,←left_entry p rest i.val inside]
    exact le_of_eq (exact_gain ⟨p++rest,t⟩ i)
  · rw [ite_eq_right inside]
    exact Nat.zero_le _

def markReady (t : Tag) (p : List Nat) := match t with
  | none=>true
  | some (i,j)=>decide (p.length ≤ i ∨ j+2≤p.getD i 0)

theorem ready (t : Tag) (p rest : List Nat) (ok : t∈Scalar.B18Actual.TenScalarDomain.tags (p++rest)) :
    markReady t p=true:=by
  cases t with
  | none=>rfl
  | some z=>
    obtain ⟨i,j⟩:=z
    apply decide_eq_true
    by_cases inside:i<p.length
    · right
      have part:=List.mem_flatMap.mp ((List.mem_cons.mp ok).resolve_left (by simp))
      obtain ⟨s,_,found⟩:=part
      obtain ⟨v,within,same⟩:=List.mem_map.mp found
      have index:s=i:=congrArg Prod.fst (Option.some.inj same)
      have off:v=j:=congrArg Prod.snd (Option.some.inj same)
      subst s;subst v
      have sub:=List.mem_range.mp within
      rw [left_entry p rest i inside] at sub
      omega
    · exact Or.inl (by omega)

def prefixAllowed (cap : Int) (t : Tag) (p : List Nat) :=
  decide ((prefixGain t p:Int)<cap) && markReady t p

theorem admit_actual (cap : Int) (t : Tag) (p rest : List Nat)
    (ok : t∈Scalar.B18Actual.TenScalarDomain.tags (p++rest)) (lt : (Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word ⟨p++rest,t⟩):Int)<cap) :
    prefixAllowed cap t p=true:=by
  have bound:(prefixGain t p:Int)≤Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word ⟨p++rest,t⟩):=by
    exact_mod_cast lower t p rest
  simp [prefixAllowed,lt_of_le_of_lt bound lt,ready t p rest ok]

theorem mass_bound (n k : Nat) (p : List Nat) (used : p∈Scalar.B18Actual.TenScalarDomain.widths n k) : k≤4*n:=by
  induction n generalizing k p with
  | zero=>
    by_cases h:k=0
    · omega
    · simp [Scalar.B18Actual.TenScalarDomain.widths,h] at used
  | succ n ih=>
    obtain ⟨v,g,rest⟩:=List.mem_flatMap.mp used
    obtain ⟨s,mem,_⟩:=List.mem_map.mp rest
    have smaller:=ih (k-v) s mem
    have edge:=List.mem_range.mp g
    have low:v≤min k 4:=by omega
    have a: v≤4:=low.trans (min_le_right _ _)
    have b: v≤k:=low.trans (min_le_left _ _)
    omega

/-- The four-width trie only holds the current prefix and its at most five successors.
Its pruning uses a nonnegative physical sum and the cut's actual location. -/
def walk (buy : Fans.B18Actual.FanChart.Ring→Bool) (checkPrefix : List Nat→Bool) (cap : Int) (t : Tag) : Nat→Nat→List Nat→Bool
  | 0,k,p=>if decide (k=0) && prefixAllowed cap t p && checkPrefix p then buy ⟨p,t⟩ else true
  | n+1,k,p=>if decide (k≤4*(n+1)) && prefixAllowed cap t p && checkPrefix p then
    (List.range (min k 4+1)).all (fun v=>walk buy checkPrefix cap t n (k-v) (p++[v]))
    else true

theorem member (buy : Fans.B18Actual.FanChart.Ring→Bool) (checkPrefix : List Nat→Bool) (cap : Int) (t : Tag) (n k : Nat) (p rest : List Nat)
    (suffix : rest∈Scalar.B18Actual.TenScalarDomain.widths n k) (tag : t∈Scalar.B18Actual.TenScalarDomain.tags (p++rest))
    (paid : (Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word ⟨p++rest,t⟩):Int)<cap)
    (kept : ∀x y : List Nat,p++rest=x++y → checkPrefix x=true)
    (all : walk buy checkPrefix cap t n k p=true) : buy ⟨p++rest,t⟩=true:=by
  induction n generalizing k p rest with
  | zero=>
    by_cases empty:k=0
    · subst k
      have nil:rest=[]:=by simpa [Scalar.B18Actual.TenScalarDomain.widths] using suffix
      subst rest
      simpa [walk,admit_actual cap t p [] tag paid,kept p [] rfl] using all
    · simp [Scalar.B18Actual.TenScalarDomain.widths,empty] at suffix
  | succ n ih=>
    have room:=mass_bound (n+1) k rest suffix
    obtain ⟨v,within,found⟩:=List.mem_flatMap.mp suffix
    obtain ⟨xs,inside,same⟩:=List.mem_map.mp found
    subst rest
    have admissible:=admit_actual cap t p (v::xs) tag paid
    have checked:=List.all_eq_true.mp (show (List.range (min k 4+1)).all
      (fun z=>walk buy checkPrefix cap t n (k-z) (p++[z]))=true by simpa [walk,room,admissible,kept p (v::xs) rfl] using all) v within
    simpa [List.append_assoc] using ih (k-v) (p++[v]) xs inside (by simpa [List.append_assoc] using tag)
      (by simpa [List.append_assoc] using paid) (fun x y eq=>kept x y (by simpa [List.append_assoc] using eq)) checked

def eval (buy : Fans.B18Actual.FanChart.Ring→Bool) (run : (r : Fans.B18Actual.FanChart.Ring)→StateM Book (Computed (buy r)))
    (checkPrefix : List Nat→Bool) (cap : Int) (t : Tag) : (n k : Nat)→(p : List Nat)→StateM Book (Computed (walk buy checkPrefix cap t n k p))
  | 0,k,p=>do
    if yes:(decide (k=0) && prefixAllowed cap t p && checkPrefix p)=true then
      let result←run ⟨p,t⟩
      return ⟨result.val,by simpa only [walk,yes,ite_true] using result.property⟩
    else
      return ⟨true,by simp [walk,yes]⟩
  | n+1,k,p=>do
    if yes:(decide (k≤4*(n+1)) && prefixAllowed cap t p && checkPrefix p)=true then
      let result←DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.all (fun z=>walk buy checkPrefix cap t n (k-z) (p++[z]))
        (fun z=>eval buy run checkPrefix cap t n (k-z) (p++[z])) (List.range (min k 4+1))
      return ⟨result.val,by simpa only [walk,yes,ite_true] using result.property⟩
    else return ⟨true,by simp [walk,yes]⟩

end DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan
