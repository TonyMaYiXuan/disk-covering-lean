module

public import DiskCovering.N24.Lower.B15.Stride.Response
public import DiskCovering.N24.Lower.B15.Rings.StridePorts
meta import DiskCovering.N24.Lower.B15.Stride.Response
meta import DiskCovering.N24.Lower.B15.Rings.StridePorts

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.Cells
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Rings
open scoped BigOperators

def m (c : Cell) := retained (cellModel c)
def path (c : Cell) := (List.range (cellWord c 4)).map (fun i=>cellWord c (5+i))
def tariffLength (c : Cell) := cellWord c (5+(path c).length)
def tariff (c : Cell) (i : ℕ) := cellWord c (6+(path c).length+i)
def degree (c : Cell) := cellWord c (6+(path c).length+tariffLength c)
def ports (c : Cell) (p : Pair) : ℕ×ℕ := ((ends (cellModel c) p).1.val,(ends (cellModel c) p).2.val)

def host (c : Cell) (h : ℕ) : Fin 8 :=
  (((List.finRange 8).filter fun j=>0<word c j)[h]?).getD 0
def steps (c : Cell) (t : ℕ) := word c (host c ((t+1)%m c))
def cap (c : Cell) (k : ℕ) : ℚ := min (2260001/10000000) ((steps c k:ℚ)*(78888/1000000))
def root (c : Cell) (h j : ℕ) : ℚ :=
  (∑ k∈Finset.univ.filter (fun k : Fin (m c)=>k.val<j),cap c k.val)-
    (if h < j then (∑ k : Fin (m c),cap c k.val)-1 else 0)

abbrev Chart := ℕ→ℕ→ℚ
def split (V : Chart) (a b : ℕ) (side : Bool) : Chart :=
  fun h j=>if h=(if side then b else a) then (V a j+V b j)/2 else V h j
def child (V : Chart) (e : ℕ) := split V (e/16) (e/2%8) (e%2==1)
def vertex (c : Cell) : Chart := (path c).foldl child (root c)

def strideKey (c : Cell) := 390625*cellWord c 0+cellWord c 1

theorem dimension : ∀ c : Cell,m c=7 ∨ m c=8 := by native_decide
theorem parameters : ∀ c : Cell,cellWord c 1<390625 ∧ (modelCore (cellModel c)).val=cellWord c 0 ∧
    degree c≤16 ∧ (∀ h : Fin (m c),guard (cellModel c) (host c h.val)=h.val) ∧
    (∀ i : Fin (m c),0<steps c i.val ∧ steps c i.val≤4) := by native_decide

noncomputable section

def Realizes (K : ℕ) (V : Chart) (y : ℕ→ℝ) : Prop :=
  ∃ x : Fin K→ℝ,(∀ i,0≤x i) ∧ (∑ i,x i)=1 ∧ ∀ j,y j=∑ h,x h*(V h.val j:ℝ)

private theorem split_left {K : ℕ} (V : Chart) (a b : Fin K) (diff : a≠b)
    (x : Fin K→ℝ) (nn : ∀ i,0≤x i) (s : ∑ i,x i=1) (lt : x a≤x b) (y : ℕ→ℝ)
    (reps : ∀ j,y j=∑ h,x h*(V h.val j:ℝ)) :
    Realizes K (split V a.val b.val false) y := by
  let new (h : Fin K):=x h+(if h=a then x a else 0)-(if h=b then x a else 0)
  have bb : b≠a:=Ne.symm diff
  refine ⟨new,fun i=>?_,?_,fun j=>?_⟩
  · by_cases first:i=a
    · subst i;simp [new,diff,nn]
    · by_cases last:i=b
      · subst i;simp [new,bb,sub_nonneg.mpr lt]
      · simp [new,first,last,nn]
  · simp [new,Finset.sum_sub_distrib,Finset.sum_add_distrib,s]
  · let v (i : Fin K) : ℝ:=V i.val j
    have ea (i : Fin K) : new i*(split V a.val b.val false i.val j:ℝ)=
        x i*v i+(if i=a then x a*v b else 0)-(if i=b then x a*v b else 0) := by
      by_cases h:i=a
      · subst i;simp [new,split,v,diff];ring
      · have vi : i.val≠a.val:=fun e=>h (Fin.ext e)
        by_cases f:i=b
        · subst i;simp [new,split,v,bb,vi];ring
        · simp [new,split,v,vi,h,f]
    simp_rw [ea]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp [v,reps]

theorem bisect {K : ℕ} {V : Chart} {y : ℕ→ℝ} (a b : Fin K) (diff : a≠b) (represented : Realizes K V y) :
    Realizes K (split V a.val b.val false) y ∨ Realizes K (split V a.val b.val true) y := by
  obtain ⟨x,nn,total,rep⟩:=represented
  rcases le_total (x a) (x b) with l|r
  · exact Or.inl (split_left V a b diff x nn total l y rep)
  · have h:=split_left V b a (Ne.symm diff) x nn total r y rep
    have eq : split V b.val a.val false=split V a.val b.val true := by
      funext h j;dsimp only [split];simp only [Bool.false_eq_true,ite_false,ite_true];split <;> ring
    exact Or.inr (eq ▸ h)

end
end DiskCovering.N24.Lower.B15.Stride.Cells
