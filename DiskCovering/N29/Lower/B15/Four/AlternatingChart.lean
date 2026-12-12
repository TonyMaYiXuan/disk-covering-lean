module

public import DiskCovering.N29.Lower.B15.Four.PortTraceExit
meta import DiskCovering.N29.Lower.B15.Four.PortTraceExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement face_transport inside offset oldHand oldOwner oldShell oldSite outside raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt hit table)
open Geometry.Rod (orient)
open Port.Align (shift)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open Fin.NatCast
open scoped Classical
noncomputable section
abbrev TypeId:=Fin 3
abbrev Bit:=Fin 2
def row (k : TypeId) : Census.Index.Id:=![6131,6135,6152] k
def unitId (k : TypeId) (b : Bit) : J:=⟨2*k.val+b.val,by omega⟩
def back (b : Bit) (j : CoreSite) : CoreSite:=
  if h : j.val<10 then shellId ((⟨j.val,h⟩:S)-(b.val:S)) else j
def embed (b : Bit) : CoreSite ↪ CoreSite:=⟨back b,(by decide : ∀ b : Bit,Function.Injective (back b)) b⟩

def scan (r t : Bool) (a l : S) (f : Bool) (h : S) (b : Bit):=
  decide ((∀ i,gAt 59 i=K10.Classification.OwnerAnnulus.Fifteen.Ten.raw 59 f h i) ∧ ∀ i : S,shift t l (oldShell f h i)=shift r a (i-(b.val:S)))

/-- The ten symmetries of the real word (1,2)^5 leave exactly two possible
shell parities in the source network, including opposite clock directions. -/
theorem full : ∀ (r t : Bool) (a l : S),∃ (f : Bool) (h : S) (b : Bit),scan r t a l f h b=true:=by native_decide

theorem atlas : ∀ (k : TypeId) (b : Bit) (i : H),central (table (unitId k b) i) →
    (verts (table (unitId k b) i)).image (fun j=>back b (coreAt j))∈Census.Index.cells (row k):=by native_decide

theorem anew {r : ℝ} (U : Placement (gAt 59) r) (f : Bool) (h : S) (g : ∀ i,gAt 59 i=K10.Classification.OwnerAnnulus.Fifteen.Ten.raw 59 f h i) :
    ∃ W : Placement (gAt 59) r,(∀ i,W.center (inside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (U.center (inside (oldShell f h i)))) ∧
      (∀ i,W.center (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (U.center (outside (oldOwner (offset 59 f h) f i)))):=by
  let a:=offset 59 f h
  let z:=fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (U.center (oldSite 59 f h i))
  let q:=fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (U.anchor (oldHand a f i))
  obtain ⟨G,ord⟩:=Bridge.Classification.FifteenBridgeTrace.RunBook.ordering f _ _ (Bridge.Classification.FifteenBridgeTrace.RunBook.shift U.order a)
  have cs : ∀ i,K10.Classification.OwnerAnnulus.Fifteen.Ten.code (inside i)=.inl i:=by decide
  have co : ∀ i,K10.Classification.OwnerAnnulus.Fifteen.Ten.code (outside i)=.inr i:=by decide
  have inside' (i) : z (inside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (U.center (inside (oldShell f h i))):=by simp [z,oldSite,cs]
  have outside' (i) : z (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (U.center (outside (oldOwner a f i))):=by simp [z,oldSite,co,a]
  have ends : ∀ (b : Bool) (l i : O),oldOwner l b i=(if b then oldHand l b i+1 else oldHand l b i) ∧
      oldOwner l b (i+1)=(if b then oldHand l b i else oldHand l b i+1):=by decide
  refine ⟨⟨z,q,G,ord,?_,?_⟩,inside',outside'⟩
  · intro i
    have w:=U.seam (oldHand a f i)
    simp only [outside',q,dist_orient,(ends f a i).1,(ends f a i).2]
    cases f <;> simp_all
  · intro cell mem
    have hit:=face_transport 59 f h cell mem
    rw [←funext g] at hit
    obtain ⟨w,legs⟩:=U.face _ hit
    exact ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,fun i hi=>by change sqDist (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f _) _≤_;rw [dist_orient];exact legs _ (Finset.mem_image_of_mem _ hi)⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional
