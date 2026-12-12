module

public import DiskCovering.N30.Lower.B18.K9.Shell.CornerPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition
open Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCornerPrice

def positions (A : Array (Nat×Band)) : Std.HashMap Nat (Fin A.size) :=
  (List.finRange A.size).foldl (fun d i=>d.insert A[i].1 i) {}

def expand (A : Array (Nat×Band)) (h : 0<A.size) (n : Nat) :=
  let d:=positions A
  Array.ofFn (fun i : Fin n=>A[d.getD i.val ⟨0,h⟩].2)

theorem expand_good (A : Array (Nat×Band)) (h : 0<A.size) (n : Nat)
    (valid : ∀i : Fin A.size,good A[i].2=true) (i : Fin (expand A h n).size) :
    good (expand A h n)[i]=true := by
  change good (expand A h n)[i.val]=true
  simp only [expand,Array.getElem_ofFn]
  exact valid ((positions A).getD i.val ⟨0,h⟩)

def cover (x l r : Band) := decide (l.lo≤x.lo ∧ x.hi≤r.hi ∧ r.lo≤l.hi ∧ l.lo≤r.lo)
def atBand (A : Array Band) (i : Nat) := A.getD i default

def acceptable (A : Array Band) (q p fee : ℚ) : Nat→Bool→Nat→Nat→Bool
  | 0,_,i,j=>decide (i<A.size ∧ j<A.size ∧ pair q p (atBand A i) (atBand A j)≤fee)
  | n+1,s,i,j=>
    let a:=atBand A i
    let b:=atBand A j
    if i≥A.size ∨ j≥A.size then false else
    if pair q p a b≤fee then true else
    if s then
      cover a (atBand A (2*i)) (atBand A (2*i+1)) &&
        acceptable A q p fee n false (2*i) j && acceptable A q p fee n false (2*i+1) j
    else
      cover b (atBand A (2*j)) (atBand A (2*j+1)) &&
        acceptable A q p fee n true i (2*j) && acceptable A q p fee n true i (2*j+1)

noncomputable section

def within (a : ℝ) (s : Band) := (s.lo:ℝ)≤a ∧ a≤(s.hi:ℝ)
theorem child {v : ℝ} {x l r : Band} (h : cover x l r=true) (inside : within v x) :
    within v l ∨ within v r := by
  obtain ⟨lo,hi,both,_⟩:=of_decide_eq_true h
  by_cases left : v≤(l.hi:ℝ)
  · exact Or.inl ⟨(show (l.lo:ℝ)≤(x.lo:ℝ) by exact_mod_cast lo).trans inside.1,left⟩
  · refine Or.inr ⟨?_,inside.2.trans (by exact_mod_cast hi)⟩
    exact (show (r.lo:ℝ)≤(l.hi:ℝ) by exact_mod_cast both).trans (le_of_not_ge left)

private theorem indices (A : Array Band) (q p fee : ℚ) {i j : Nat} {x y : ℝ}
    (hx : within x (atBand A i)) (hy : within y (atBand A j)) (leI : i<A.size) (leJ : j<A.size)
    (cost : pair q p (atBand A i) (atBand A j)≤fee) :
    ∃u v : Fin A.size,within x A[u] ∧ within y A[v] ∧ pair q p A[u] A[v]≤fee := by
  exact ⟨⟨i,leI⟩,⟨j,leJ⟩,by simpa [atBand,Array.getD_eq_getD_getElem?,leI] using hx,
    by simpa [atBand,Array.getD_eq_getD_getElem?,leJ] using hy,
    by simpa [atBand,Array.getD_eq_getD_getElem?,leI,leJ] using cost⟩

theorem covered (A : Array Band) (q p fee : ℚ) (n : Nat) (s : Bool) (i j : Nat)
    (check : acceptable A q p fee n s i j=true) (x y : ℝ)
    (hx : within x (atBand A i)) (hy : within y (atBand A j)) :
    ∃u v : Fin A.size,within x A[u] ∧ within y A[v] ∧ pair q p A[u] A[v]≤fee := by
  induction n generalizing i j s with
  | zero=>
    obtain ⟨a,b,c⟩:=of_decide_eq_true check
    exact indices A q p fee hx hy a b c
  | succ n ih=>
    simp only [acceptable] at check
    by_cases hov : i≥A.size ∨ j≥A.size
    · simp [hov] at check
    · simp only [hov, ↓reduceIte] at check
      by_cases hprice : pair q p (atBand A i) (atBand A j)≤fee
      · exact indices A q p fee hx hy (by omega) (by omega) hprice
      · simp only [hprice, ↓reduceIte] at check
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at check
          obtain ⟨first,second⟩:=Bool.and_eq_true_iff.mp check
          obtain ⟨split_,low⟩:=Bool.and_eq_true_iff.mp first
          rcases child split_ hy with left|right
          · exact ih _ _ _ low hx left
          · exact ih _ _ _ second hx right
        · simp only [↓reduceIte] at check
          obtain ⟨first,second⟩:=Bool.and_eq_true_iff.mp check
          obtain ⟨split_,low⟩:=Bool.and_eq_true_iff.mp first
          rcases child split_ hx with left|right
          · exact ih _ _ _ low left hy
          · exact ih _ _ _ second right hy

theorem original {n : Nat} {V : RadialStrictVoronoiCover n radius} (f g : V.Face) {x y u v : Fin V.m}
    (xf : x∈f.val) (uf : u∈f.val) (vf : v∈f.val) (yg : y∈g.val) (ug : u∈g.val) (vg : v∈g.val)
    (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) (uv : u≠v)
    (A : Array Band) (valid : ∀i : Fin A.size,good A[i]=true)
    (root : (atBand A 1).lo≤0 ∧ (3141593/1000000:ℚ)≤(atBand A 1).hi)
    (q p fee : ℚ) {depth : Nat} (proof : acceptable A q p fee depth true 1 1=true) :
    area f upperRadius+q*angleAt x f+(area g upperRadius+p*angleAt y g)≤(fee:ℝ) := by
  have all {a : ℝ} (ha : 0≤a ∧ a≤Real.pi) : within a (atBand A 1):=by
    have hpi : (3.141593 : ℝ) ≤ ((atBand A 1).hi : ℝ) := by
      have hq : ((3141593/1000000 : ℚ) : ℝ) ≤ ((atBand A 1).hi : ℝ) := by exact_mod_cast root.2
      norm_num at hq ⊢; exact hq
    exact ⟨(show ((atBand A 1).lo:ℝ)≤0 by exact_mod_cast root.1).trans ha.1,
      ha.2.trans (Real.pi_lt_d6.le.trans hpi)⟩
  obtain ⟨s,t,hs,ht,cost⟩:=covered A q p fee depth true 1 1 proof _ _ (all (angle_domain xf)) (all (angle_domain yg))
  exact (shared f g xf uf vf yg ug vg xu xv yu yv uv q p A[s] A[t] (valid s) (valid t)
    hs.1 hs.2 ht.1 ht.2).trans (by exact_mod_cast cost)

end
end DiskCovering.N30.Lower.B18.K9.Shell.Pairs.B18Actual.NinePairPartition
