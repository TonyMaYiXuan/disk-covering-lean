module

public import DiskCovering.N29.Lower.B15.Four.IndexRead
public import DiskCovering.N29.Lower.B15.Four.AnnulusPorts
meta import DiskCovering.N29.Lower.B15.Four.IndexRead
meta import DiskCovering.N29.Lower.B15.Four.AnnulusPorts

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (face_rods raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open Geometry.Basic (cross dot)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped Classical BigOperators

def shift (rev : Bool) (a i : S) := if rev then a-i else a+i
theorem bij (rev : Bool) (a : S) : Function.Bijective (shift rev a):=
  (by decide : ∀ r : Bool,∀ a : S,Function.Bijective (shift r a)) rev a

noncomputable def eqv (rev : Bool) (a : S) : S ≃ S:=Equiv.ofBijective _ (bij rev a)
theorem coefficients (k : PortIndex) (r : Bool) (a i j : S) :
    rr k (shift r a i) (shift r a j)=rr k i j ∧ ii k (shift r a i) (shift r a j)=
      (if r then -(ii k i j) else ii k i j):=
  (by native_decide : ∀ k : PortIndex,∀ r : Bool,∀ a i j : S,
    rr k (shift r a i) (shift r a j)=rr k i j ∧ ii k (shift r a i) (shift r a j)=
      (if r then -(ii k i j) else ii k i j)) k r a i j

theorem covariant (k : PortIndex) (w : S→Point) (r : Bool) (a : S) :
    raw k (fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient r (w (shift r a i)))=raw k w:=by
  let e:=eqv r a
  let t:=fun i j:S=>(rr k i j:ℝ)*dot (w i) (w j)-(ii k i j:ℝ)*cross (w i) (w j)
  have each (i j) : (rr k i j:ℝ)*dot (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient r (w (shift r a i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient r (w (shift r a j)))-
      (ii k i j:ℝ)*cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient r (w (shift r a i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient r (w (shift r a j)))=t (e i) (e j):=by
    change _=(rr k (shift r a i) (shift r a j):ℝ)*_-(ii k (shift r a i) (shift r a j):ℝ)*_
    rw [(coefficients k r a i j).1,(coefficients k r a i j).2]
    cases r <;> simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,dot,cross,eqv,e]; ring
  simp only [raw,each]
  change (∑ i,∑ j,t (e i) (e j))=∑ i,∑ j,t i j
  have inner (i : S) : (∑ j,t (e i) (e j))=∑ j,t (e i) j:=e.sum_comp (t (e i))
  simp_rw [inner]
  exact e.sum_comp (fun i=>∑ j,t i j)

/-- The exact source (154) is the unchanged full catalogue address 6131. -/
theorem disk : Finset.univ.image faceAt=Census.Index.cells 6131:=by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- The positive lookup retains the actual cyclic start and direction of
the ten outer vertices as well as the entire sixteen-face graph. -/
theorem read {v : S→Fin n} (Z : Census.Tour.Named D Q v) {H : Census.Index.Hit}
    (found : Census.Index.lookup Z.plan.faces=some H) :
    ∃ B : Census.Index.Reading H.1 D Q,∃ a : S,∀ i,B.site (shellId i)=v (shift H.2.1 a i):=by
  obtain ⟨id,r,a,p⟩:=H
  let ρ : Fin 14 ↪ Fin 14:=⟨Census.Tariff.relabel r a p,Census.Tariff.relabel_injective r a p⟩
  let b:=ρ.trans Z.label
  have hi (i : Fin 4) : b (deepId i)=Z.label (deepId (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.rename p i)):=by simp [b,ρ,Census.Tariff.relabel,deepId]
  have lo (i : S) : b (shellId i)=Z.label (shellId (if r then a-i else a+i)):=by
    simp [b,ρ,Census.Tariff.relabel,shellId,i.isLt]
  have rim (i : S) : b (shellId i)∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.shellSet D Q:=by rw [lo,Z.shell];exact Z.rim _
  have faces : (Census.Index.cells id).image (fun f=>f.image b)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.central D Q:=by
    have eq := Census.Index.lookup_sound (H:=(id,r,a,p)) found
    unfold Census.Index.forward Census.Tariff.orbit at eq
    change (Census.Index.cells id).image (fun f => f.image ρ)=Z.plan.faces at eq
    have mm := congrArg (fun G : Finset (Finset (Fin 14)) => G.image (fun f => f.image Z.label)) eq
    have mm' := mm.trans Z.cells
    simp only [Finset.image_image,Function.comp_def] at mm'
    exact mm'
  refine ⟨⟨b,rim,fun i=>(hi i).symm ▸ Z.deep _,faces⟩,Z.start+a,?_⟩
  intro i
  change b (shellId i)=_
  rw [lo,Z.shell]
  apply congrArg v
  exact (by decide : ∀ (c a i : S) (f : Bool),c+(if f then a-i else a+i)=shift f (c+a) i) Z.start a i r

theorem lift (B : Census.Index.Reading 6131 D Q) (M : CappedMinimum 29 n r d) (τ : Point→Point)
    (isom : ∀ a b,sqDist (τ a) (τ b)=sqDist a b) :
    ∃ z : V→Point,(∀ i,z (shellSite i)=τ (d (B.site (shellId i)))) ∧
      ∀ e : Rod,sqDist (z (co (labelAt e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2:=by
  have face (i : Fin 16) : (faceAt i).image B.site∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.central D Q:=
    B.faces ▸ Finset.mem_image_of_mem _ (disk ▸ Finset.mem_image_of_mem faceAt (Finset.mem_univ i))
  have source (i : Fin 16):=D.face_rods M.covering (Finset.mem_filter.mp (face i)).1
  choose witness _ cost using source
  let z : V→Point:=fun i=>if h : i.val<14 then τ (d (B.site ⟨i.val,h⟩)) else τ (witness ⟨i.val-14,by omega⟩)
  have src (i) : z (co i)=τ (d (B.site i)):=by simp [z,co,i.isLt]
  have endpt (i) : z (witnessId i)=τ (witness i):=by simp [z,witnessId]
  refine ⟨z,fun i=>src _,?_⟩
  intro e
  let h : Fin 16:=⟨e.val/3,by omega⟩
  have sel : labelAt e∈faceAt h:=by dsimp [labelAt,faceAt,h];split_ifs <;> simp
  rw [src,endpt,isom]
  exact (cost h _ (Finset.mem_image_of_mem B.site sel)).1

/-- Separate cyclic starts and both directions are retained on the actual annulus
and the central graph. Reflecting the *entire* central chart preserves its
48 rods and compensates for reversing the skew signed coefficient. -/
theorem same_shell {v : S→Fin n} (B : Census.Index.Reading 6131 D Q) (M : CappedMinimum 29 n r d)
    (s t f : Bool) (a b : S) (source : ∀ i,B.site (shellId i)=v (shift s a i))
    (u : S→Point) (outer : ∀ i,u i=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (v (shift t b i)))) :
    ∃ z : V→Point,(∀ k,raw k (fun i=>z (shellSite i))=raw k u) ∧
      (∃ rev : Bool,∃ start : S,∀ i,z (shellSite i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev (u (shift rev start i))) ∧
      ∀ e : Rod,sqDist (z (co (labelAt e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2:=by
  have compose : ∀ (s t : Bool) (a b : S),∃ rev : Bool,∃ start : S,∀ i,
      shift s a i=shift t b (shift rev start i):=by native_decide
  obtain ⟨rev,start,eq⟩:=compose s t a b
  obtain ⟨z,shell,legs⟩:=lift B M (fun x=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f x)) (fun x y=>by rw [dist_orient,dist_orient])
  have aligned (i) : z (shellSite i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev (u (shift rev start i)):=by rw [shell,source,eq,outer]
  exact ⟨z,fun k=>by simpa only [aligned] using covariant k u rev start,⟨rev,start,aligned⟩,legs⟩

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align
