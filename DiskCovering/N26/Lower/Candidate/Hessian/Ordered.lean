module

public import DiskCovering.N26.Lower.Candidate.Hessian.Assembly
meta import DiskCovering.N26.Lower.Candidate.Hessian.Assembly

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open Geometry.Basic (length)
open scoped BigOperators

abbrev Tuple := Fin 4 → Anchor
def word (t : Tuple) : List Nat := [(t 0).val,(t 1).val,(t 2).val,(t 3).val]
def wordCode (k : List Nat) : Nat := k.foldl (fun a b => 16*a+b) 0
def decodeTuple (n : Nat) : Tuple :=
  fun i => ⟨(n/16^(3-i.val))%16,Nat.mod_lt _ (by decide)⟩

def codeTuple (t : Tuple) : Fin 65536 :=
  ⟨wordCode (word t),by
    dsimp [wordCode,word,List.foldl]
    have := (t 0).isLt; have := (t 1).isLt; have := (t 2).isLt; have := (t 3).isLt
    omega⟩

def fourDigits : Fin 65536 ≃ Tuple where
  toFun n := decodeTuple n.val
  invFun := codeTuple
  left_inv := by native_decide
  right_inv := by native_decide

def choices (k : List Nat) := k.permutations.eraseDups
def cat := ordinary ++ ((List.range 5).map (pairIndex 0 8)) ++ ((List.range 5).map (pairIndex 6 14))
def codes := cat.flatMap fun k => (choices k).map wordCode

private theorem catalogue_sorted : codes.mergeSort (fun a b => decide (a≤b)) = (List.finRange 65536).map Fin.val := by native_decide

/-- Executable form of the multinomial count used in the coefficient basis. -/
def permutationCount (k : List Nat) : Nat :=
  Nat.multinomial k.toFinset fun a => k.count a

private theorem permutationCount_eq (k : List Nat) :
    permutationCount k = (k : Multiset Nat).countPerms := by
  unfold permutationCount Multiset.countPerms
  rw [Finsupp.multinomial_eq, Multiset.toFinsupp_support]
  have support : (k : Multiset Nat).toFinset = k.toFinset := by
    ext a
    simp
  rw [support]
  apply Nat.multinomial_congr
  intro a _
  simp

def catalogOK (k : List Nat) : Bool :=
  decide ((choices k).length=permutationCount k) &&
    (choices k).all (fun w => decide (w.Perm k ∧ word (decodeTuple (wordCode w))=w))

private theorem catalog_checked : cat.all catalogOK=true := by native_decide

private theorem ordinary_nodup : ordinary.Nodup := by native_decide

noncomputable section

def monomial (x : Anchor → ℝ) (k : List Nat) : ℝ :=
  (k.map fun j => if h : j<16 then x ⟨j,h⟩ else 0).prod

private theorem monomial_word (x : Anchor → ℝ) (t : Tuple) :
    monomial x (word t)=Energy.Simplex.QuarticSimplex.weight x t := by
  simp [monomial,word,Energy.Simplex.QuarticSimplex.weight,Fin.prod_univ_succ,Fin.eta]

private theorem fold_total (m : Mode) (k : List Nat) (n : Nat) :
    k.foldl (fun count i => count+(if m.positive.testBit i then 5 else 0)+(if m.negative.testBit i then 1 else 0)) n =
    n+(k.map fun i => (if m.positive.testBit i then 5 else 0)+(if m.negative.testBit i then 1 else 0)).sum := by
  induction k generalizing n with
  | nil => simp
  | cons i l ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih]; omega

private theorem matrix_perm (k l : List Nat) (h : k.Perm l) : plainMatrix actual k=plainMatrix actual l := by
  have hs (m : Mode) : scaleFor actual m k=scaleFor actual m l := by
    unfold scaleFor
    simp only [fold_total,zero_add]
    rw [(h.map _).sum_eq]
  simp [plainMatrix,hs]

private theorem eval_perm (x : Anchor → ℝ) (v : Fin 15 → ℝ) {k l : List Nat} (h : k.Perm l) :
    monomial x k*directionValue k v = monomial x l*directionValue l v := by
  unfold monomial directionValue
  rw [(h.map _).prod_eq,matrix_perm _ _ h]

private theorem flat_sum_map {X Y : Type*} (L : List X) (f : X → List Y) (g : Y → ℝ) :
    ((L.flatMap f).map g).sum=(L.map fun i => ((f i).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons,ih]

private theorem cat_term_sum (x : Anchor → ℝ) (v : Fin 15 → ℝ) (k : List Nat) (hk : k∈cat) :
    ((choices k).map fun w =>
      monomial x (word (decodeTuple (wordCode w)))*directionValue (word (decodeTuple (wordCode w))) v).sum =
      basis x k*directionValue k v := by
  have h := List.all_eq_true.mp catalog_checked k hk
  simp only [catalogOK,Bool.and_eq_true,decide_eq_true_eq,permutationCount_eq] at h
  have hg : ((choices k).map fun w =>
      monomial x (word (decodeTuple (wordCode w)))*directionValue (word (decodeTuple (wordCode w))) v) =
      (choices k).map (fun _ => monomial x k*directionValue k v) := by
    apply List.map_congr_left
    intro w hw
    obtain ⟨hp,hi⟩ := of_decide_eq_true (List.all_eq_true.mp h.2 w hw)
    rw [hi]
    exact eval_perm _ _ hp
  rw [hg]
  simp [h.1,basis,monomial,nsmul_eq_mul,mul_assoc]

private theorem cat_sums (x : Anchor → ℝ) (v : Fin 15 → ℝ) :
    (cat.map fun k => basis x k*directionValue k v).sum=checkedQuartic x v := by
  have pair (a b : Nat) (h : (a=0 ∧ b=8) ∨ (a=6 ∧ b=14)) :
      (((List.range 5).map (pairIndex a b)).map fun k => basis x k*directionValue k v).sum =
      faceValue a b (x ⟨a%16,Nat.mod_lt _ (by decide)⟩) (x ⟨b%16,Nat.mod_lt _ (by decide)⟩) v := by
    have counts : ∀ j : Fin 5, permutationCount (pairIndex a b j.val) = Nat.choose 4 j.val := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    have h0 : permutationCount (pairIndex a b 0) = 1 := counts 0
    have h1 : permutationCount (pairIndex a b 1) = 4 := counts 1
    have h2 : permutationCount (pairIndex a b 2) = 6 := counts 2
    have h3 : permutationCount (pairIndex a b 3) = 4 := counts 3
    have h4 : permutationCount (pairIndex a b 4) = 1 := counts 4
    simp only [List.range_succ,List.range_zero,List.map_append,List.sum_append,List.map_nil,
      List.sum_nil,List.map_cons,List.sum_cons,add_zero,basis,←permutationCount_eq,h0,h1,h2,h3,h4]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      norm_num [faceValue,faceQuartic,pairIndex,List.replicate_succ]
      ring
  simp only [cat,List.map_append,List.sum_append,checkedQuartic]
  rw [pair 0 8 (Or.inl ⟨rfl,rfl⟩),pair 6 14 (Or.inr ⟨rfl,rfl⟩),←List.sum_toFinset _ ordinary_nodup]
  rfl

/-- Enumerating the 24 permutations inside each occupied coefficient family
    gives all 16⁴ ordered polarization tuples exactly once. -/
theorem checked_ordered (x : Anchor → ℝ) (v : Fin 15 → ℝ) :
    checkedQuartic x v=Energy.Simplex.QuarticSimplex.average x (fun t => directionValue (word t) v) := by
  let term := fun n => monomial x (word (decodeTuple n))*directionValue (word (decodeTuple n)) v
  have hperm : codes.Perm ((List.finRange 65536).map Fin.val) := by
    rw [←catalogue_sorted]
    exact (List.mergeSort_perm _ _).symm
  have hor := ((hperm.map term).sum_eq)
  rw [codes,flat_sum_map] at hor
  have hinner : (cat.map (fun k => (((choices k).map wordCode).map term).sum)) =
      cat.map (fun k => basis x k*directionValue k v) := by
    apply List.map_congr_left
    intro k hk
    simpa [term,List.map_map,Function.comp_def] using cat_term_sum x v k hk
  rw [hinner,cat_sums] at hor
  rw [hor]
  simp only [List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_apply,term,
    monomial_word,Energy.Simplex.QuarticSimplex.average]
  exact Equiv.sum_comp fourDigits (fun t => Energy.Simplex.QuarticSimplex.weight x t*directionValue (word t) v)

end
end DiskCovering.N26.Lower.Candidate.Hessian
