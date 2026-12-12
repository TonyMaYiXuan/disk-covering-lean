module

public import DiskCovering.N28.Lower.B17.Sectors.PriceGeometry
meta import DiskCovering.N28.Lower.B17.Sectors.PriceGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors.Price
open Geometry.Basic (length)
open DiskCovering.N28.Lower.B17.Several (I)
open Fin.NatCast
open scoped BigOperators

def ext (s : Span):Finset I:=Finset.univ.filter (fun i=>span s ≤ i.val)
def normal (s : Span) (E : Finset I):=ext s∩DiskCovering.N28.Lower.B17.Several.ordinary E
def tiny (p q : Option I):Finset I:=(p.toList++q.toList).toFinset
theorem represented {E : Finset I} (few:E.card≤2) : ∃p q:Option I,tiny p q=E:=by
  rcases eq_or_lt_of_le few with two|less
  · obtain ⟨i,j,_,rfl⟩:=Finset.card_eq_two.mp two
    exact ⟨some i,some j,by simp [tiny]⟩
  by_cases one:E.card=1
  · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp one
    exact ⟨some i,none,by simp [tiny]⟩
  · have eq:E=∅:=Finset.card_eq_zero.mp (by omega)
    exact ⟨none,none,by simp [tiny,eq]⟩

def active (s : Span) (E : Finset I):List I:=(List.finRange 17).filter
  (fun i=>decide (i∈ext s ∧ i-1∉E))
def cursor (s : Span) (E : Finset I) (j : Nat):I:=((active s E)[j]?).getD 0
def half (s : Span) (E : Finset I) (rev : Bool):Nat:=
  (length s E.card+if rev then 1 else 0)/2
def vertex (s : Span) (E : Finset I) (rev : Bool) (k : Nat):I:=
  cursor s E (if rev then length s E.card-k else k)
def key (s : Span) (E : Finset I) (rev : Bool) (k : Nat):I:=
  cursor s E (if rev then length s E.card-(k+1) else k)
def next (E : Finset I) (j : I):I:=if j∈E then j+2 else j+1
def tally (n : Nat) (mark : Nat→Bool):Nat:=∑k∈Finset.range n,if mark k then 1 else 0
def used (s : Span) (E : Finset I) (rev : Bool):=tally (half s E rev) (fun k=>decide (key s E rev k∈E))

/-- Original labels count once for an ordinary step. A cut uses the first
label for its seam plus the two distinct original owner angles. -/
def atom (t : Fin 3) (E : Finset I) (j x : I):Nat:=
  if t=0 then (if j∈E then 0 else if x=j then 1 else 0)
  else if t=1 then (if j∈E then (if x=j then 1 else 0) else 0)
  else (if x=j then 1 else 0)+(if j∈E then (if x=j+1 then 1 else 0) else 0)
def target (t : Fin 3) (s : Span) (E : Finset I):Finset I:=
  if t=0 then normal s E else if t=1 then E else ext s
def Checks (s : Span) (E : Finset I):Prop:=
  vertex s E false 0=(span s:I) ∧ vertex s E true 0=0 ∧
  used s E false+used s E true=E.card ∧
  (∀ rev:Bool,half s E rev≤8 ∧ ∀ k∈Finset.range (half s E rev),
    let j:=key s E rev k
    (if rev then vertex s E rev (k+1) else vertex s E rev k)=j ∧
    (if rev then vertex s E rev k else vertex s E rev (k+1))=next E j) ∧
  ∀(t:Fin 3) (x:I),
    (∑k∈Finset.range (half s E false),atom t E (key s E false k) x)+
    (∑k∈Finset.range (half s E true),atom t E (key s E true k) x)=if x∈target t s E then 1 else 0
instance (s : Span) (E : Finset I) : Decidable (Checks s E):=by unfold Checks;infer_instance
private theorem tiny_checks (s : Span) : ∀p q:Option I, let E:=tiny p q
    E⊆ext s → (16:I)∉E → (∀j∈E,j+1∉E) → Checks s E:=by revert s; native_decide

theorem checked (s : Span) (E : Finset I) (few : E.card≤2) (support:E⊆ext s)
    (wrap : (16:I)∉E) (space : ∀j∈E,j+1∉E):Checks s E:=by
  obtain ⟨p,q,rfl⟩:=represented few
  exact tiny_checks s p q support wrap space

theorem normal_eq (s : Span) (M : Finset I) (safe : (↑(span s-1:Nat):I)∉M) :
    normal s (ext s∩M)=ext s∩DiskCovering.N28.Lower.B17.Several.ordinary M:=by
  have cut : ∀(s:Span) (j:I),j∈ext s → j-1∉ext s → j-1=(↑(span s-1:Nat):I):=by decide +kernel
  ext j
  by_cases h:j∈ext s
  · have eq:(j-1∈ext s∩M)↔j-1∈M:=by
      constructor
      · exact fun hj=>(Finset.mem_inter.mp hj).2
      · intro hj;refine Finset.mem_inter.mpr ⟨?_,hj⟩
        by_contra miss
        exact safe (cut s j h miss ▸ hj)
    simp [normal,h,DiskCovering.N28.Lower.B17.Several.is_ordinary,eq]
  · simp [normal,h]

private theorem tally_le (n : Nat) (mark : Nat→Bool):tally n mark≤n:=by
  unfold tally
  calc
    _ ≤ ∑ k ∈ Finset.range n, (1 : ℕ) :=
      Finset.sum_le_sum (fun k _ => by cases mark k <;> decide)
    _ = n := by simp
private theorem split (n : Nat) (mark : Nat→Bool) :
    tally (n+1) mark=(if mark 0 then 1 else 0)+tally n (fun k=>mark (k+1)):=by
  rw [tally,Finset.sum_range_succ'];apply Nat.add_comm

theorem walk (s : Span) (n : Nat) (mark : Nat→Bool) (v : Nat→Bin) (score : Nat→ℝ)
    (hn:n≤8) (he:tally n mark≤2)
    (stepPrice : ∀k<n,((if mark k then jump s (band (v k) (v (k+1))) else ordinary s (v k) (v (k+1))):ℝ)≤score k) :
    (V s n (tally n mark) (v 0):ℝ)≤∑k∈Finset.range n,score k:=by
  induction n generalizing mark v score with
  | zero=>simp [tally,base]
  | succ n ih=>
    let m k:=mark (k+1)
    let e:=tally n m
    have total:=split n mark
    change tally (n+1) mark=(if mark 0 then 1 else 0)+e at total
    have e₂:e≤2:=by omega
    have en:e≤n:=tally_le n m
    have tail:=ih m (fun k=>v (k+1)) (fun k=>score (k+1)) (by omega) e₂ (fun k hk=>stepPrice (k+1) (by omega))
    have head:=stepPrice 0 (by omega)
    rw [Finset.sum_range_succ']
    cases hm:mark 0
    · simp only [hm,Bool.false_eq_true,ite_false,Nat.zero_add] at total head
      rw [total]
      have q:(V s (n+1) e (v 0):ℝ)≤(ordinary s (v 0) (v 1):ℝ)+V s n e (v 1):=by
        exact_mod_cast step s ⟨n,by omega⟩ ⟨e,by omega⟩ en (v 0) (v 1)
      linarith only [q,head,tail]
    · simp only [hm,ite_true] at total head
      rw [total,Nat.add_comm 1 e]
      have q:(V s (n+1) (e+1) (v 0):ℝ)≤(jump s (band (v 0) (v 1)):ℝ)+V s n e (v 1):=by
        exact_mod_cast skip s ⟨n,by omega⟩ ⟨e,by omega⟩ en (v 0) (v 1)
      linarith only [q,head,tail]

end DiskCovering.N28.Lower.B17.Sectors.Price
