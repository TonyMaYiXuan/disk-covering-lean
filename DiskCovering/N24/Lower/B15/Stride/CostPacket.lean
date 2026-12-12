module

public import DiskCovering.N24.Lower.B15.Stride.Cells
public import DiskCovering.N24.Lower.B16.StressPacket
public import DiskCovering.Exact.Certificate.IndexedBlocks

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.RadialCost
open DiskCovering.Geometry.Basic (length)
open Exact.Certificate.CompactStream

structure Template where
  degree : ℕ
  knots : Array ℚ
  values : Array Int
  deriving Inhabited

def readTemplate : Reader Template := fun c=>do
  let (d,c) ← readNat c
  let (a,c) ← readArray B16.StressPacket.readRat c
  let (b,c) ← readArray readInt c
  return (⟨d,a,b⟩,c)

def sorted (v : List ℕ) := v.mergeSort (fun a b=>decide (a≤b))
def rank (v : List ℕ) := ((sorted v).zipIdx.map fun (a,i)=>(a+i).choose (i+1)).sum
def Template.upper (t : Template) (v : List ℕ) : ℚ := (t.values.getD (rank v) 0:ℚ)/10^9

def tuples : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_=>[[]]
  | d+1,m,v=>(List.range' v (m-v)).flatMap (fun j=>(tuples d m j).map (j::·))

theorem member {v : List ℕ} {lo m d : ℕ} (cnt : v.length=d) (ord : v.Pairwise (·≤·))
    (range : ∀ i ∈ v, lo ≤ i ∧ i < m) : v∈tuples d m lo := by
  induction v generalizing d lo with
  | nil => subst d;simp [tuples]
  | cons j v ih =>
    cases d with
    | zero => simp at cnt
    | succ d =>
      have hj:=range j (by simp)
      obtain ⟨head,tail⟩:=List.pairwise_cons.mp ord
      have rest:=ih (by simpa using cnt) tail (lo:=j) (fun k mem=>⟨head k mem,(range k (List.mem_cons_of_mem _ mem)).2⟩)
      exact List.mem_flatMap.mpr ⟨j,List.mem_range'.mpr ⟨j-lo,by omega,by simp;omega⟩,List.mem_map.mpr ⟨v,rest,rfl⟩⟩

theorem sorted_mem (m d : ℕ) (v : List ℕ) (len : v.length=d) (cap : ∀ k ∈ v, k < m) : sorted v∈tuples d m 0 := by
  have perm:=(List.mergeSort_perm v (fun a b : ℕ=>decide (a≤b)))
  apply member (perm.length_eq.trans len)
  · exact List.pairwise_mergeSort' _ _
  · intro j hj;exact ⟨Nat.zero_le _,cap j (perm.mem_iff.mp hj)⟩

theorem sorted_perm_eq {u v : List ℕ} (h : u.Perm v) : sorted u=sorted v := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_mergeSort' _ _
  · exact List.pairwise_mergeSort' _ _
  · exact (List.mergeSort_perm u _).trans (h.trans (List.mergeSort_perm v _).symm)

def templateTest (test : Template → List ℕ → Bool) (t : Template) :=
  (tuples t.degree t.knots.size 0).all (test t)

end DiskCovering.N24.Lower.B15.Stride.RadialCost
