module

public import DiskCovering.N28.Lower.Energy.BandWords

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.WordKey
open DiskCovering.N28.Lower.Energy.Area.BandWords

def step (acc d : Nat) := 256*acc+48+d
def digit (k key i : Nat) := key/256^(k-1-i)%256-48

private theorem add_prefix (w : List Nat) (p a : Nat) :
    w.foldl step (p+a)=p*256^w.length+w.foldl step a := by
  induction w generalizing p a with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons,List.length_cons,pow_succ]
    rw [show step (p+a) h=(256*p)+step a h by unfold step; ring,ih]
    ring

theorem encode_prefix (name : String) (w : List Nat) :
    appendDigits name w=ascii name*256^w.length+appendDigits "" w := by
  change w.foldl step (ascii name) = ascii name * 256^w.length + w.foldl step 0
  simpa only [Nat.add_zero] using add_prefix w (ascii name) 0

private theorem leadingDigits (w : List Nat) (p : Nat) (bound : ∀ t∈w,t<208) :
    w.foldl step p/256^w.length=p := by
  induction w generalizing p with
  | nil => simp
  | cons a tail ih =>
    have ha := bound a List.mem_cons_self
    have ht := ih (step p a) (fun t h => bound t (List.mem_cons_of_mem _ h))
    simp only [List.length_cons, List.foldl_cons, pow_succ, ← Nat.div_div_eq_div_mul]
    rw [ht]
    unfold step
    omega

theorem prefix_of_digits (name : String) (w : List Nat) (small : ∀ t∈w,t<208) :
    appendDigits name w/256^w.length=ascii name := by
  exact leadingDigits w (ascii name) small

private theorem read (w : List Nat) (p : Nat) (bound : ∀ t∈w,t<208) (i : Fin w.length) :
    digit w.length (w.foldl step p) i.val = w[i.val] := by
  induction w generalizing p with
  | nil => exact Fin.elim0 i
  | cons a tail ih =>
    have ht (t) (h : t∈tail) := bound t (List.mem_cons_of_mem _ h)
    have ha := bound a List.mem_cons_self
    cases i using Fin.cases with
    | zero =>
      simp only [digit, List.length_cons, Fin.val_zero, Nat.succ_sub_one, Nat.sub_zero,
        List.foldl_cons, List.getElem_cons_zero]
      rw [leadingDigits tail (step p a) ht]
      unfold step
      omega
    | succ i =>
      have h := ih (step p a) ht i
      simpa [digit, Nat.sub_sub, Nat.add_comm] using h

theorem of_digits {k : Nat} (g : Fin k → Nat) (bound : ∀ i,g i<208) (i : Fin k) :
    digit k (appendDigits "" (List.ofFn g)) i.val=g i := by
  let w := List.ofFn g
  have hw : w.length=k := List.length_ofFn
  have h := read w 0 (fun d hd => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd; exact bound j)
    (Fin.cast hw.symm i)
  change digit k ((List.ofFn g).foldl step 0) i.val = g i
  simpa [w] using h

end DiskCovering.N28.Lower.Classification.WordKey
