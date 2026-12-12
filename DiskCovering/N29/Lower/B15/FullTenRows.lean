module

public import DiskCovering.N29.Lower.B15.FullRoute
public import DiskCovering.N29.Lower.B15.FullData
public import DiskCovering.N29.Lower.B15.Bridge.Census
meta import DiskCovering.N29.Lower.B15.FullRoute
meta import DiskCovering.N29.Lower.B15.FullData
meta import DiskCovering.N29.Lower.B15.Bridge.Census

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full)
open Geometry.Basic (length)
open Bridge.Classification.FifteenBridgeTrace.RunBook.Census (choices included)
open scoped Fin.NatCast Classical BigOperators
noncomputable section
abbrev S := Fin 10
abbrev Id := Fin 60

def key (g : S→ℕ) := ∑ j,g j*3^j.val
def address (g : S→ℕ) := ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode oriented).getD #[]).getD (key g) (-1)
def gAt (i : Id) (j : S) := (((DiskCovering.Exact.Certificate.CompactStream.Payload.decode sourceWords).getD #[]).getD i.val 0).toNat / 3^j.val % 3
def price (i : Id) := ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode sourcePrice).getD #[]).getD i.val (-2)
def index (n : ℕ) : Id := ⟨(n/20)%60,by omega⟩
def axis (n : ℕ) (j : S) : S := let s := ((n%10:ℕ):S); if n/10%2=0 then s+j else s-j
def hit (g : S→ℕ) : Bool := let a := address g; let n := a.toNat
  decide (0≤a ∧ n<1200 ∧ (price (index n)=(-1) ∨ 0≤price (index n)) ∧ ∀ j,g j=gAt (index n) (axis n j))
def word (l : List ℕ) (j : S) := l[j.val]?.getD 0
def zeroes (g : S→ℕ) := (Finset.univ.filter (fun j => g j=0)).card
def bank := (choices 10 15).all (fun l => if zeroes (word l)≤1 then hit (word l) else true)
set_option maxHeartbeats 0 in
theorem all_shapes : bank=true := by native_decide

theorem table (g : S→ℕ) (hg : ∀ j,g j≤2) (total : ∑ j,g j=15) (empty : zeroes g≤1) :
    0≤address g ∧ (address g).toNat<1200 ∧
    (price (index (address g).toNat)=(-1) ∨ 0≤price (index (address g).toNat)) ∧
    ∀ j,g j=gAt (index (address g).toNat) (axis (address g).toNat j) := by
  let l := List.ofFn g
  have same : word l=g := by
    funext j
    have len : l.length=10 := List.length_ofFn
    have lt : j.val<l.length := by simpa only [len] using j.isLt
    rw [word,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  have cap (a) (h : a∈l) : a≤2 := by obtain ⟨j,e⟩ := List.mem_ofFn.mp h;exact e ▸ hg j
  have mem := included l cap
  have yes : l∈choices 10 15 := by simpa only [l,List.length_ofFn,List.sum_ofFn,total] using mem
  have test := List.all_eq_true.mp all_shapes l yes
  have check : hit g=true := by simpa only [same,empty,ite_true] using test
  unfold hit at check
  dsimp only at check
  exact of_decide_eq_true check

/-- Input identity at this stage concerns the actual multiplicities. The
owners at the 15 handovers are retained separately by the physical frame. -/
def Selected {m : ℕ} (T : Frame m) := ∀ h : m=10,
  let g : S→ℕ := fun j => multiplicity T (finCongr h.symm j)
  ∃ idx : Id,∃ b : Bool,∃ start : S,
    (price idx=(-1) ∨ 0≤price idx) ∧ ∀ j,g j=gAt idx (if b then start-j else start+j)

theorem original {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {v o : Fin m→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=15}
    {T : Frame m} (B : Reading A hb T) : Selected T := by
  intro h;subst m
  let g := multiplicity T
  have empty : zeroes g≤1 := (B.ten rfl).1
  obtain ⟨_,_,bill,angles⟩ := table g B.caps B.exactSum empty
  let n := (address g).toNat
  refine ⟨index n,decide (n/10%2≠0),((n%10:ℕ):S),bill,?_⟩
  intro j
  by_cases direction : n/10%2=0 <;> simpa [n,g,axis,direction] using angles j

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten
