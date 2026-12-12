module

public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section

/-!
A finite cyclic diameter certificate. Only triples of labels are checked;
there is no enumeration of all subsets. An arbitrary set is placed in a
single common window by taking the minimum of a signed lift around one of
its labels. This distinguishes a simultaneous window from pairwise bounds.
-/
namespace DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow

def forward {B : ℕ} (a b : Fin B) : ℕ :=
  if a.val≤b.val then b.val-a.val else B-a.val+b.val

def distance {B : ℕ} (a b : Fin B) : ℕ :=
  let d := (a.val-b.val)+(b.val-a.val)
  min d (B-d)

def lift {B : ℕ} (w : ℕ) (base a : Fin B) : ℤ :=
  let t := forward base a
  if t≤w then (t:ℤ) else (t:ℤ)-(B:ℤ)

def check (B w : ℕ) : Bool := decide (∀base a b : Fin B,
  distance base a≤w → distance base b≤w → distance a b≤w →
  lift w base a≤lift w base b → forward a b≤w)

/-- One verified triple table suffices for EVERY finite subset, irrespective
of its cardinality or repeated physical occurrences in a support word. -/
theorem common_window {B w : ℕ} (hc : check B w=true) (hB : 0<B)
    (S : Finset (Fin B)) (hp : ∀a∈S, ∀b∈S, distance a b≤w) :
    ∃a : Fin B, ∀b∈S, forward a b≤w := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨base,hbase⟩ := hs
    let T : Finset ℤ := S.image (lift w base)
    have ht : T.Nonempty := ⟨lift w base base, Finset.mem_image.mpr ⟨base, hbase, rfl⟩⟩
    have hmin : T.min' ht∈T := Finset.min'_mem T ht
    obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hmin
    refine ⟨a,?_⟩
    intro b hb
    have hle : lift w base a≤lift w base b := by
      rw [hea]
      exact Finset.min'_le T _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
    exact (of_decide_eq_true hc) base a b
      (hp base hbase a ha) (hp base hbase b hb) (hp a ha b hb) hle
  · refine ⟨⟨0,hB⟩,?_⟩
    intro b hb
    exact (hs ⟨b,hb⟩).elim

end DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
