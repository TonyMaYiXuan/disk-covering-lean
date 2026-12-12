module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroMovedDisk
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def inverse (s : Motion 11) : Motion 11:=⟨if s.back then s.start else -s.start,s.back⟩
def transformed (s : Motion 11) (fs : Cells) : Cells:=
  fs.image fun f=>f.image (fun u : ℕ=>(turn (inverse s) false (u:Fin 13)).val)

private theorem cancellation : ∀(j : Fin 11) (b : Bool) (v : Fin 13),
    turn ⟨j,b⟩ false (turn (inverse ⟨j,b⟩) false v)=v ∧
    turn (inverse ⟨j,b⟩) false (turn ⟨j,b⟩ false v)=v:=by native_decide

def stable (fs : Cells) (s : Motion 11) (flip : Bool) : Prop :=
  ∀ t∈fs, t.image (fun u : ℕ=>(turn s flip (u:Fin 13)).val)∈fs
instance (fs : Cells) (s : Motion 11) (flip : Bool) : Decidable (stable fs s flip) := by
  unfold stable
  infer_instance

private theorem rename_injective : ∀(i : Fin 11) (b f : Bool) (x y : Fin 13),
    turn ⟨i,b⟩ f x=turn ⟨i,b⟩ f y → x=y:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem mounted {p : Motion 11} {fs : Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : Network M P hk p fs inside) (s : Motion 11) :
    Network M P hk (after p s) (transformed s fs) (inside ∘ turn s false):=by
  obtain ⟨j,b⟩:=s
  let s:Motion 11:=⟨j,b⟩
  constructor
  · apply N.distinct.comp
    exact Function.LeftInverse.injective (fun x=>(cancellation j b x).2)
  · intro x;exact N.interior _
  · intro i
    change inside (turn s false (Rings.RingRows.shellLabel i))=_
    rw [turn_shell,Rings.RingRows.shellLabel,N.shallow,receiver,receiver,after_site]
  · intro t tm v vm
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp tm
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp vm
    exact (turn (inverse s) false (i:Fin 13)).isLt
  · intro t tm
    obtain ⟨f,mem,rfl⟩:=Finset.mem_image.mp tm
    obtain ⟨F,hit,eq⟩:=N.original f mem
    refine ⟨F,hit,eq.trans ?_⟩
    rw [Finset.image_image]
    apply Finset.image_congr
    intro v _
    let x:=turn (inverse s) false (v:Fin 13)
    have id:(x.val:Fin 13)=x:=Fin.ext (Nat.mod_eq_of_lt x.isLt)
    change inside (v:Fin 13)=inside (turn s false (x.val:Fin 13))
    rw [id];exact congrArg inside (cancellation j b (v:Fin 13)).1.symm

/-- Transport the same physical inputs along any symmetry of their actual face complex.
The two measured deep sites can be exchanged together with a reflection of the shell. -/
theorem stabilized {p : Motion 11} {fs : Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : Network M P hk p fs inside) (s : Motion 11) (flip : Bool) (ok : stable fs s flip) :
    Network M P hk (after p s) fs (inside ∘ turn s flip):=by
  constructor
  · exact N.distinct.comp (fun _ _ h=>rename_injective s.start s.back flip _ _ h)
  · intro i;exact N.interior _
  · intro j
    change inside (turn s flip (Rings.RingRows.shellLabel j))=_
    rw [turn_shell,Rings.RingRows.shellLabel,N.shallow,receiver,receiver,after_site]
  · exact N.bounds
  · intro t h
    obtain ⟨f,mem,eq⟩:=N.original _ (ok t h)
    refine ⟨f,mem,eq.trans ?_⟩
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    exact congrArg inside (Fin.ext (Nat.mod_eq_of_lt (turn s flip (x:Fin 13)).isLt))

include hm hb in
theorem mesh {p : Motion 11} {w : Code 11} (H : Synchronized M P hk p whole w)
    (none : ears D=0) (s : Motion 11) :
    Synchronized M P hk (after p s) whole (copyWord w s):=by
  obtain ⟨v,V⟩:=Rings.RingMesh.physical M P hk (after p s) whole hm hb (by omega)
  have step : v.step=(copyWord w s).step:=by
    funext j;apply Fin.ext
    change advance v j=advance w (s.site j)
    rw [V.steps,H.steps,receiver,receiver,after_site]
  have flag:=V.flag
  have ve:v.ear=Option.none:=by cases e:v.ear <;> simp_all
  have eq:v=copyWord w s:=by cases v;cases w;simp_all [copyWord]
  exact eq ▸ V

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroMovedDisk
