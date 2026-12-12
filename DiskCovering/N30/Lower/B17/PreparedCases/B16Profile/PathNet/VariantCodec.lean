module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Codec
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Transport
meta import DiskCovering.N30.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net (Accept Network Node Record checkAccept_sound node)

structure Mapping where
  src : ℕ
  dest : ℕ
  shift : Fin 16
  flip : Bool
  indices : Array ℤ
def Mapping.vertex (r : Mapping) (i : Node) : Node := node ((r.indices.getD i.val 0).toNat)
def Mapping.index (r : Mapping) (e : Fin 152) : Fin 152 :=
  ⟨((r.indices.getD (85+e.val) 0).toNat)%152,Nat.mod_lt _ (by decide)⟩
def Mapping.Correct (r : Mapping) (family : ℕ→Network) : Prop :=
  (∀ i : Fin 16,r.vertex (node i.val)=node (perm r.shift r.flip i).val) ∧
  ∀ k : Fin 152,let e:=family r.src k
    let j:=family r.dest (r.index k)
    (r.vertex e.1,r.vertex e.2)=j ∨ (r.vertex e.2,r.vertex e.1)=j
instance (r : Mapping) (f : ℕ→Network) : Decidable (r.Correct f) := by unfold Mapping.Correct; infer_instance
theorem Mapping.install {r : Mapping} {f : ℕ→Network} (h : r.Correct f) : Nonempty (Variant (f r.src) (f r.dest)) :=
  ⟨⟨r.vertex,r.shift,r.flip,h.1,fun e=>⟨r.index e,h.2 e⟩⟩⟩

/-- Shared integer row codec. Checking includes the actual family key. -/
def validate (family : ℕ→Network) (r : Record) : Bool := DiskCovering.N30.Lower.NativeKernel.NativeNet.checkAccept (family r.k) r.data
theorem validate_sound {family : ℕ→Network} {r : Record} (h : validate family r = true) :
    Accept (family r.k) r.data := checkAccept_sound h
def validateMap (family : ℕ→Network) (r : Mapping) : Bool := decide (r.Correct family)
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net
