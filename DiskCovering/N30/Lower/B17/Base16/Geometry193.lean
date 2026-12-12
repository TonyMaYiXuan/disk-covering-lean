module

public import DiskCovering.N30.Lower.B17.Base16.Geometry192
meta import DiskCovering.N30.Lower.B17.Base16.Geometry192
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows
open scoped BigOperators
def slot (i : Fin 26) : Fin 27:=i.castLE (by decide)
def key (i : Fin 26) : List ℕ:=
  match words[i.val]? with
  | some [k,c]=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord k c
  | _=>[]
theorem key_eq (i : Fin 26) : key i=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord (entry (slot i)).shape (entry (slot i)).shift:=by
  change (match words[(slot i).val]? with | some [k,c]=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.decodeWord k c | _=>[])=_
  rw [entry_word];rfl

private theorem kinds : (List.finRange 26).all (fun i=>match words[i.val]? with | some [k,_]=>decide (k≠32) | _=>false)=true:=by native_decide
theorem ordinary_checked (i : Fin 26) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.checkRow (entry (slot i))=true:=by
  have f:=List.all_eq_true.mp kinds i (List.mem_finRange i)
  change (match words[(slot i).val]? with | some [k,_]=>decide (k≠32) | _=>false)=true at f
  rw [entry_word] at f
  have neq : (entry (slot i)).shape≠32:=of_decide_eq_true f
  simpa [checkRow,neq] using entry_checked (slot i)

private theorem last_word : words[26]?=some [32,0]:=by native_decide
theorem chain_checked : Eight.TwoSite.checkFor Chain.bills (entry 26)=true:=by
  have id:=entry_word (26:Fin 27)
  change words[26]?=some (entry 26).word at id
  rw [last_word] at id
  have first : (entry 26).shape=32:=by
    have e:=congrArg (fun x : List ℕ=>x[0]!) (Option.some.inj id)
    exact e.symm
  simpa only [checkRow,first,ite_true] using entry_checked (26:Fin 27)

def candidates := (List.finRange 638).drop 581
def matchesWord (s : Window) (w : List ℕ) : Bool:=decide (s.word.length≤w.length) &&
  (List.range s.word.length).all (fun j=>
    let d:=w[(w.length+4+j-s.mark)%w.length]!
    if j=0 ∨ j+1=s.word.length then decide (s.word[j]!≤d) else decide (s.word[j]! = d))
def twoZero (w : List ℕ) : Prop:=w[4]! = 3 ∧ w[5]! = 0 ∧ w[6]! = 0 ∧ w[7]! = 3 ∧ Chain.ready w=true
instance (w : List ℕ) : Decidable (twoZero w):=inferInstanceAs (Decidable (w[4]! = 3 ∧ w[5]! = 0 ∧ w[6]! = 0 ∧ w[7]! = 3 ∧ Chain.ready w=true))
def route (w : List ℕ) : Bool:=decide (twoZero w) || (List.finRange 26).any (fun i=>decide (key i=w)) ||
  candidates.any (fun i=>let s:=Windows.Domain.quickWindow i; matchesWord s w && fits s w)

theorem routed {w : List ℕ} (yes : route w=true) (ok : Admissible w) (full : ∀i : Fin 26,w≠key i) :
    twoZero w:=by
  rcases Bool.or_eq_true_iff.mp yes with h|old
  · rcases Bool.or_eq_true_iff.mp h with chain|entry
    · exact of_decide_eq_true chain
    · obtain ⟨i,_,f⟩:=List.any_eq_true.mp entry
      exact (full i (of_decide_eq_true f).symm).elim
  · obtain ⟨i,_,a⟩:=List.any_eq_true.mp old
    have test : fits (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.key i) w=true:=by
      simpa only [Windows.Domain.window_eq] using (Bool.and_eq_true_iff.mp a).2
    rw [ok.2 i] at test
    exact (Bool.false_ne_true test).elim

def solo (w : List ℕ) :=(List.range w.length).all (fun j=>decide (j=4 ∨ w[j]!≤2))
def report (w : List ℕ) :=solo w || route w || route (Windows.Domain.opposite w)

def digitsAt (q i spent : ℕ) : List ℕ:=if i=4 then (if spent=q then [3] else []) else
  if (16+spent-q)%16=3 ∨ (16+spent-q)%16=13 then [0,1,2,3] else [0,1,2]

def enumerate : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,spent=>if spent=16 then [[]] else []
  | n+1,q,i,spent=>(digitsAt q i spent).flatMap (fun d=>
    if spent+d≤16 ∧ 16≤spent+d+3*n then (enumerate n q (i+1) (spent+d)).map (d::·) else [])

theorem represented (w : List ℕ) (q i spent : ℕ) (mass : spent+w.sum=16)
    (legal : ∀j : ℕ,j<w.length → w[j]!∈digitsAt q (i+j) (spent+(w.take j).sum)) :
    w∈enumerate w.length q i spent:=by
  induction w generalizing i spent with
  | nil=>have hz : spent=16:=by simpa using mass
         simp [enumerate,hz]
  | cons a v ih=>
    have ha : a∈digitsAt q i spent:=by simpa using legal 0 (by simp)
    have tail (j : ℕ) (hj : j<v.length) : v[j]!∈digitsAt q ((i+1)+j) ((spent+a)+(v.take j).sum):=by
      have g:=legal (j+1) (by simpa using hj)
      simpa only [List.getElem!_cons_succ,List.take_succ_cons,List.sum_cons,Nat.add_assoc,Nat.add_comm 1 j] using g
    have amount : spent+a+v.sum=16:=by simpa [Nat.add_assoc] using mass
    have cap (j : ℕ) (hj : j<v.length) : v[j]!≤3:=by
      have d:=tail j hj
      dsimp only [digitsAt] at d
      split_ifs at d <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at d <;> omega
    have bound : v.sum≤3*v.length:=by
      suffices ∀ (l : List ℕ), (∀ j < l.length, l[j]! ≤ 3) → l.sum ≤ 3 * l.length from this v cap
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx : x ≤ 3 := hl 0 (by simp)
        have hxs : xs.sum ≤ 3 * xs.length := ih (fun j hj => by simpa using hl (j + 1) (by simpa using hj))
        simp only [List.sum_cons, List.length_cons]
        omega
    simp only [List.length_cons,enumerate]
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,?_⟩
    rw [ite_eq_left (show spent+a≤16 ∧ 16≤spent+a+3*v.length by omega)]
    exact List.mem_map.mpr ⟨v,ih (i+1) (spent+a) amount tail,rfl⟩

def acceptedAt (k : ℕ) := (List.range 13).all (fun q=>(enumerate k q 0 0).all report)
set_option maxRecDepth 10000 in
theorem ten : acceptedAt 10=true:=by native_decide
set_option maxRecDepth 10000 in
theorem eleven : acceptedAt 11=true:=by native_decide
set_option maxRecDepth 10000 in
theorem twelve : acceptedAt 12=true:=by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs
end
