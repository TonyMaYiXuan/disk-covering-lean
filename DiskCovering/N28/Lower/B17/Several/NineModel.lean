module

public import DiskCovering.N28.Lower.B17.K10.Orientation
public import DiskCovering.N28.Lower.B17.Several.NineSearch
public import DiskCovering.N28.Lower.B16.LowDegree.PortBalance
meta import DiskCovering.N28.Lower.B17.Several.NineSearch
meta import DiskCovering.N28.Lower.B16.LowDegree.PortBalance

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.UnmarkedRing Classification.AnnularReading Classification.OneDeepPatch Geometry.Basic.OrthogonalPhase
open DiskCovering.N28.Lower.B17.Several.NineChart (Node Tile sh)
open K10.TenBodies (Body)
open K10.TenOrientation (Triple)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open scoped Classical BigOperators

def ren (r s : Bool) (t : Fin 9):Equiv.Perm Node where
  toFun:=place r s t
  invFun:=place r s (if r then t else -t)
  left_inv i:=by revert r s t i;decide +kernel
  right_inv i:=by revert r s t i;decide +kernel

def tiles (b : Body):=(b.faces.map K10.TenOrientation.corners).toFinset
def select (t : Triple) : Fin 3→Node:=![t.1,t.2.1,t.2.2]
def good (b : Body):Prop:=b.faces.length=11 ∧ ∀ t∈b.faces,Function.Injective (select t)
instance (b : Body):Decidable (good b):=by unfold good;infer_instance
private theorem input:portBodies.all (fun b=>decide (good b))=true:=by native_decide

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

private theorem included : bodies.toList.all (fun b=>decide (b∈portBodies.toList))=true:=by native_decide

structure Model (A : Frame d σ C) where
  body : Body
  inventory : body∈portBodies.toList
  reverse : Bool
  S : Reading 9 A.rim.size reverse
  T : Chart A 11
  rim : ∀ i,T.node (sh i)=A.rim.vertex (S.map i)
  patch : tiles body=T.patch

private def read {u : Bool} (S : Reading 9 A.rim.size u) (r : Bool) (t : Fin 9):Reading 9 A.rim.size (u.xor r):=by
  let perm : Equiv.Perm (Fin 9) :=
    if r then ⟨fun i => t-i, fun i => t-i, sub_sub_cancel t, sub_sub_cancel t⟩
    else Equiv.addLeft t
  refine ⟨perm.trans S.map, fun i => ?_⟩
  have forward : t+(i+1)=t+i+1 := (add_assoc t i 1).symm
  have backward : t-(i+1)+1=t-i := by rw [sub_add_eq_sub_sub, sub_add_cancel]
  cases u <;> cases r <;> simp only [finRotate_apply i]
  · change S.map (t+(i+1)) = finRotate _ (S.map (t+i))
    rw [forward]
    simpa only [finRotate_apply (t+i), Bool.false_eq_true, ite_false] using S.step (t+i)
  · change finRotate _ (S.map (t-(i+1))) = S.map (t-i)
    have st : S.map (t-(i+1)+1) = finRotate _ (S.map (t-(i+1))) := by
      simpa only [finRotate_apply (t-(i+1)), Bool.false_eq_true, ite_false] using S.step (t-(i+1))
    rw [backward] at st
    exact st.symm
  · change finRotate _ (S.map (t+(i+1))) = S.map (t+i)
    rw [forward]
    simpa only [finRotate_apply (t+i), ite_true] using S.step (t+i)
  · change S.map (t-(i+1)) = finRotate _ (S.map (t-i))
    have st : finRotate _ (S.map (t-(i+1)+1)) = S.map (t-(i+1)) := by
      simpa only [finRotate_apply (t-(i+1)), ite_true] using S.step (t-(i+1))
    rw [backward] at st
    exact st.symm

private theorem relabel {rev : Bool} (S : Reading 9 A.rim.size rev) (L : DiskCovering.N28.Lower.B17.Several.NineChart.FrameSites S)
    (b : Body) (listed : b∈portBodies.toList) (r s : Bool) (t : Fin 9)
    (layout : image b r s t=L.T.patch) : ∃ M : Model A,M.body=b :=by
  let P:=ren r s t
  let T : Chart A 11:=⟨P.toEmbedding.trans L.T.node,by
    rw [←Finset.map_map,Finset.map_univ_equiv,L.T.image]⟩
  refine ⟨⟨b,listed,_,read S r t,T,?_,?_⟩,rfl⟩
  · intro i
    change L.T.node (place r s t (sh i))=_
    have cast : (sh i).val=i.val:=Nat.mod_eq_of_lt (by have:=i.isLt;omega)
    let perm : Fin 9→Fin 9:=fun j=>if r then t-j else t+j
    have placeEq:place r s t (sh i)=sh (perm i):=by simp [place,cast,i.isLt,perm]
    rw [placeEq,L.onShell]
    cases r <;>rfl
  · have pushed (f:Tile) : T.push f=L.T.push (f.map P.toEmbedding):=by simp [T,Classification.OneDeepPatch.Chart.push,Finset.map_map]
    have mem (f:Tile) : f∈T.patch ↔ f.map P.toEmbedding∈L.T.patch :=by
      simp only [Classification.OneDeepPatch.Chart.patch,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,pushed,Finset.card_map]
    have eq (v:Triple) : (K10.TenOrientation.corners v).map P.toEmbedding={place r s t v.1,place r s t v.2.1,place r s t v.2.2}:=by simp [K10.TenOrientation.corners,P,ren]
    ext f
    rw [mem,←layout]
    simp only [tiles,image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩;exact ⟨v,hv,(eq v).symm⟩
    · rintro ⟨v,hv,phys⟩
      exact ⟨v,hv,Finset.map_injective P.toEmbedding ((eq v).trans phys)⟩

theorem model (h17 : C.count=17) (h9 : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (many : 2≤Fintype.card (OwnerFace d)) : ∃ M : Model A,M.body∈bodies.toList :=by
  let S:=Classification.AnnularOrbit.base A h9
  let L:=DiskCovering.N28.Lower.B17.Several.NineChart.chart S h17 h9 Q
  obtain ⟨b,seen,r,s,t,layout⟩:=actual L false h9 h17 Q hu hn hp
    (fun i hi=>DiskCovering.N28.Lower.B17.Several.NineChart.deepDegrees S L h17 hu hn many hp i hi)
  obtain ⟨M,e⟩:=relabel S L b (of_decide_eq_true (List.all_eq_true.mp included b seen)) r s t layout
  have mem : b ∈ bodies.toList := seen
  exact ⟨M, e.symm ▸ mem⟩

theorem single_model (h17 : C.count=17) (h9 : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E) (one : Fintype.card (OwnerFace d)=1) :
    Nonempty (Model A) :=by
  let S:=Classification.AnnularOrbit.base A h9
  let L:=DiskCovering.N28.Lower.B17.Several.NineChart.chart S h17 h9 Q
  obtain ⟨b,seen,r,s,t,layout⟩:=actual L true h9 h17 Q hu hn hp (by
    intro i hi
    rw [L.T.degree_inside,B16.LowDegree.InsideDegree.deep_count A _ (L.inDeep i hi)]
    exact DiskCovering.N28.Lower.B17.OneEar.degree T h17 one hn hp (L.inDeep i hi))
  obtain ⟨M,_⟩:=relabel S L b seen r s t layout
  exact ⟨M⟩

variable (M : Model A)
theorem schema :good M.body:=of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp input _ (by simpa using M.inventory))
theorem member {t : Triple} (ht : t∈M.body.faces) : K10.TenOrientation.corners t∈M.T.patch:=
  M.patch ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
def physical (t : Triple) (ht:t∈M.body.faces):VoronoiFace d:=
  ⟨M.T.push (K10.TenOrientation.corners t),(Finset.mem_filter.mp (Finset.mem_filter.mp (member M ht)).2).1⟩
theorem vertices (t : Triple) (ht:t∈M.body.faces) :
    (physical M t ht).val={M.T.node t.1,M.T.node t.2.1,M.T.node t.2.2}:=by
  simp [physical,Classification.OneDeepPatch.Chart.push,K10.TenOrientation.corners]
def pt (i:Node):Point:=reflected M.reverse (d (M.T.node i))
def supporter (i:Fin 9):Point:=reflected M.reverse (d (A.rim.support (M.S.edge i)))
theorem original (f:VoronoiFace d) (hf:f.val⊆originalBlock A.root):
    ∃t∈M.body.faces,M.T.push (K10.TenOrientation.corners t)=f.val:=by
  have hit:f.val∈faceSets d (originalBlock A.root):=Finset.mem_filter.mpr ⟨f.property,hf⟩
  obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp (M.T.push_patch.symm ▸ hit)
  rw [←M.patch] at hv
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
  exact ⟨t,ht,eq⟩

end
end DiskCovering.N28.Lower.B17.Several.Nine
