module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxMesh

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh Model.ZeroBoxRows Model.ZeroBoxMesh
open Leaves.K9.LeafNineTariff
open scoped Fin.NatCast

def inBox {k : ℕ} (b : Box) (w : Code k) : Bool:=
  let cumul:=(List.ofFn (advance w)).scanl (·+·) 0
  cumul.zipIdx.all (fun (x,j)=>decide (b.lo.getD j 100≤x ∧ x≤b.hi.getD j 0))

def admissible {k : ℕ} [NeZero k] (fs : List Triangle) (w : Code k) (b : Box) :=
  inBox b w && lifts w fs b

def byModel (all : List Box) (model : Nat) := all.filter (fun b=>b.model==model)

def accepted {k : ℕ} [NeZero k] (all : List Box) (model : Nat) (fs : List Triangle) (w : Code k) :=
  (byModel all model).any (admissible fs w)

theorem accepted_sound {k : ℕ} [NeZero k] (all : List Box) (model : Nat) (fs : List Triangle) (w : Code k)
    (ok : accepted all model fs w=true) : ∃b∈all,b.model=model ∧ lifts w fs b=true:=by
  obtain ⟨b,bm,ac⟩:=List.any_eq_true.mp ok
  obtain ⟨m,eq⟩:=List.mem_filter.mp bm
  exact ⟨b,m,beq_iff_eq.mp eq,(Bool.and_eq_true_iff.mp ac).2⟩

theorem triangle_mem (fs : Cells) (n : Nat) (t : Triangle) (h : t∈triangles n fs) :
    ({t.1,t.2.1,t.2.2}:Cell)∈fs:=by
  obtain ⟨a,_,m⟩:=List.mem_flatMap.mp h
  obtain ⟨b,_,m⟩:=List.mem_flatMap.mp m
  obtain ⟨c,_,p⟩:=List.mem_filterMap.mp m
  split at p
  next ok=> obtain rfl:=Option.some.inj p;exact ok.2.2
  next _=>contradiction

theorem there (ts : Finset (Finset (Fin 13))) (t : Triangle)
    (mem : t∈triangles 13 (ts.image (Finset.image Fin.val))) :
    ({(t.1:Fin 13),(t.2.1:Fin 13),(t.2.2:Fin 13)}:Finset _)∈ts:=by
  obtain ⟨f,fm,eq⟩:=Finset.mem_image.mp (triangle_mem _ _ t mem)
  have back: (f.image Fin.val).image (fun j : Nat=>(j:Fin 13))=f:=by
    rw [Finset.image_image]
    simp [Function.comp_def]
  have orig:=congrArg (Finset.image (fun j : Nat=>(j:Fin 13))) eq
  rw [back,Finset.image_insert,Finset.image_insert,Finset.image_singleton] at orig
  exact orig ▸ fm

end DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup
