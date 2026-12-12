module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Leaves.K9.LeafNineTariff Model.ZeroBoxRows

def next (edges : List Edge) (v : Nat) : Finset Nat:=
  (edges.filterMap fun (a,b)=>if v=a then some b else if v=b then some a else none).toFinset

def reach (edges : List Edge) (src : Nat) : Nat→Finset Nat
  | 0=>{src}
  | n+1=>let prev:=reach edges src n;prev∪prev.biUnion (next edges)

def direct (edges : List Edge) (s : Segment) : Prop:=
  1≤s.2.2 ∧ ((s.1,s.2.1)∈edges ∨ (s.2.1,s.1)∈edges)
instance (edges : List Edge) (s : Segment) : Decidable (direct edges s):=by unfold direct;infer_instance

def fits (edges : List Edge) (s : Segment) :=
  decide (direct edges s) || decide (s.2.1∈reach edges s.1 s.2.2)

theorem distance (edges : List Edge) (x : Nat→Point) (U : ℝ) (pos : 0≤U)
    (legs : ∀a∈edges,sqDist (x a.1) (x a.2)≤U^2) (v j t : Nat) (mem : t∈reach edges v j) :
    length (vsub (x v) (x t))≤(j:ℝ)*U:=by
  have unit {a b : Nat} (ne : b∈next edges a) : length (vsub (x a) (x b))≤U:=by
    obtain ⟨⟨c,d⟩,e,hit⟩:=List.mem_filterMap.mp (List.mem_toFinset.mp ne)
    have eq:sqDist (x a) (x b)≤U^2:=by
      dsimp only at hit
      split at hit
      next h=>have k:=Option.some.inj hit;subst a;subst b;exact legs _ e
      next _=>
        split at hit
        next h=>
          have k:=Option.some.inj hit;subst a;subst b
          have sw:sqDist (x d) (x c)=sqDist (x c) (x d):=by unfold sqDist;ring
          rw [sw];exact legs _ e
        next _=>contradiction
    have h:=length_sq (vsub (x a) (x b))
    change length (vsub (x a) (x b))^2=sqDist (x a) (x b) at h
    exact (sq_le_sq₀ (length_nonneg _) pos).mp (h.trans_le eq)
  induction j generalizing t with
  | zero=>
    have eq:t=v:=Finset.mem_singleton.mp mem
    subst t;simp [length,vsub,sqNorm]
  | succ j ih=>
    rcases Finset.mem_union.mp mem with before|step
    · have h:=ih _ before;push_cast;nlinarith only [h,pos]
    · obtain ⟨a,prev,edge⟩:=Finset.mem_biUnion.mp step
      have h:=ih _ prev
      have u:=unit edge
      have tri:=length_vsub_triangle (x v) (x a) (x t)
      push_cast;nlinarith only [h,u,tri]

theorem square (edges : List Edge) (z : Fin 88→Point)
    (rods : ∀e∈edges,sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2)
    (s : Segment) (ok : fits edges s=true) :
    sqDist (z (node s.1)) (z (node s.2.1))≤(s.2.2:ℝ)^2*(U:ℝ)^2:=by
  rcases Bool.or_eq_true_iff.mp ok with one|path
  · obtain ⟨lo,edge⟩:=of_decide_eq_true one
    have hn : (1:ℝ)≤s.2.2:=by exact_mod_cast lo
    have rate : (1:ℝ)≤(s.2.2:ℝ)^2:=by nlinarith only [hn,sq_nonneg ((s.2.2:ℝ)-1)]
    have cap : (U:ℝ)^2≤(s.2.2:ℝ)^2*(U:ℝ)^2:=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right rate (sq_nonneg (U:ℝ))
    apply le_trans _ cap
    rcases edge with f|b
    · exact rods _ f
    · have sw:sqDist (z (node s.1)) (z (node s.2.1))=sqDist (z (node s.2.1)) (z (node s.1)):=by unfold sqDist;ring
      rw [sw];exact rods _ b
  · have h:=distance edges (fun i=>z (node i)) _ (by norm_num [U]) rods _ _ _ (of_decide_eq_true path)
    have sq:=pow_le_pow_left₀ (length_nonneg _) h 2
    rwa [length_sq,mul_pow] at sq

end DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths
