module

public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Reduction
public import DiskCovering.N30.Lower.Classification.OriginalShape
meta import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Reduction
meta import DiskCovering.N30.Lower.Classification.OriginalShape

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps
open scoped BigOperators
noncomputable section

def price : B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.48,2.4516,0.648⟩

private theorem valid : B17Profile.Switch.SeventeenProfile.check (t:=price) 22 true ⟨0,2048,0,2048⟩=true := by native_decide

private theorem face_support (x : ℝ) (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x-0.648*x≤0.699 := by
  have p:=check_sound (k:=-0.648) (cap:=0.699) 20 (x:=x) (a:=0) (b:=13/4) (by native_decide)
    (by norm_num; exact ⟨hx.1,by linarith [hx.2,Real.pi_lt_d2]⟩)
  norm_num at p ⊢
  linarith only [p]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem no_owner_faces (root : InteriorVertex D.center) (hn : D.m=29) (hb : D.B=16) (hU : D.rho<upperRadius) :
    layer D (Q D) 0=∅ := by
  let span:=mixed_span_sixteen D hb hU
  rw [←all_ears D span root]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e hi
  obtain ⟨f,_,mem⟩:=Finset.mem_biUnion.mp hi
  rcases (lists D span f).shape with ⟨_,_,_,empty⟩|⟨i,ear,_,_⟩
  · rw [empty] at mem; exact Finset.notMem_empty _ mem
  · exact DiskCovering.N30.Lower.Classification.OwnerTriangle.adjacent_faces_ne D hn hb hU i ear.same.symm

theorem singles (root : InteriorVertex D.center) (hn : D.m=29) (hb : D.B=16) (hU : D.rho<upperRadius) :
    Finset.univ.image (face D)=layer D (Q D) 1 := by
  ext f
  constructor
  · intro H
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp H
    let v:=face D i
    obtain ⟨a,b,ab⟩:=boundary_labels D i
    have pair : ({O D i,O D (N D i)}:Finset _)⊆v.val\Q D:=by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_sdiff.mpr ⟨a,out D i⟩,Finset.mem_sdiff.mpr ⟨b,out D _⟩⟩
    have le:=Finset.card_le_card pair
    rw [Finset.card_pair ab] at le
    have pos : (v.val∩Q D).card≠0:=by
      intro zero
      have mem : v∈layer D (Q D) 0:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩
      rw [no_owner_faces D root hn hb hU] at mem
      exact Finset.notMem_empty _ mem
    have ct:=Finset.card_sdiff_add_card_inter v.val (Q D)
    have cf:=v.card
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (v.val∩Q D).card=1; omega⟩
  · intro H
    obtain ⟨i,hi|h⟩:=bundle D (mixed_span_sixteen D hb hU) H
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    · exact (DiskCovering.N30.Lower.Classification.OwnerTriangle.adjacent_faces_ne D hn hb hU i h.same.symm).elim

variable {ρ : ℝ} (M : StrictModel ρ)

theorem tax_bound (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (S : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P)
    (hall : originalBlock M.root=Q M.diagram) (k : P.size=10 ∨ P.size=11) :
    coreTax M.diagram < if P.size=11 then 0.17 else 0.77 := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ann:=annulus_at M 0.648 0.699 face_support (by norm_num [upperRadius,upperRadiusQ]:0<upperRadius) hU.le P hall
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [hall]
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [hall]
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [hall]
  simp only [hl1,hl2,hnc] at ann
  let cap:=fun f : D.Face=>chordCapacity 0.648 (normalizedChord D upperRadius (Q D) f)
  have each (i : Fin D.B) : cap (face D i)=chordCapacity 0.648 (B17Profile.Switch.SeventeenProfile.chord D i) := by
    have mem : face D i∈layer D (Q D) 1:=by
      rw [←singles D M.root hn hb hU]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨a,b,ne⟩:=boundary_labels D i
    have H:=chord_of_pair D (Finset.mem_filter.mp mem).2 ne a b (out D i) (out D _) upperRadius
    exact congrArg (chordCapacity 0.648) H
  have paid:=B17Profile.Switch.SeventeenProfile.boundary_price_at D price (by norm_num [price]) (by norm_num [price]) valid hU
  have sum : (∑ f∈layer D (Q D) 1,cap f)=∑ i,chordCapacity 0.648 (B17Profile.Switch.SeventeenProfile.chord D i):=by
    rw [←singles D M.root hn hb hU,Finset.sum_image (DiskCovering.N30.Lower.Classification.OwnerTriangle.faces_injective D hn hb hU).injOn]
    exact Finset.sum_congr rfl (fun i _=>each i)
  change _ ≤ (∑ f∈layer D (Q D) 1,cap f)+(P.size:ℝ)*0.699-0.648*(2*Real.pi) at ann
  rw [sum] at ann
  have areas:=B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [no_owner_faces D M.root hn hb hU,Finset.sum_empty,zero_add,B17Profile.Outer.SeventeenProfile.total] at areas
  have taxes:=B17Profile.Outer.SeventeenProfile.tax_area D hU
  have count:=S.faces
  have pt:=owner_partition D
  change D.B+(Q M.diagram).card=D.m at pt
  rw [←hall] at pt
  have cnt : (layer D (Q D) 3).card+P.size=24 := by rw [core_card,←hall]; dsimp only [D] at pt ⊢; omega
  rw [show (D.B:ℝ)=16 from by exact_mod_cast hb] at paid
  rcases k with k|k
  · have C : (layer D (Q D) 3).card=14:=by omega
    rw [C] at taxes; rw [k] at ann ⊢
    norm_num [price] at paid ann taxes ⊢
    linarith only [paid,ann,taxes,areas,Real.pi_gt_d6]
  · have C : (layer D (Q D) 3).card=13:=by omega
    rw [C] at taxes; rw [k] at ann ⊢
    norm_num [price] at paid ann taxes ⊢
    linarith only [paid,ann,taxes,areas,Real.pi_gt_d6]

theorem classified (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    ∃ P,DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P ∧ originalBlock M.root=Q M.diagram ∧
      ((P.size=10 ∧ (deepSites M.diagram.center).card=3 ∧ coreTax M.diagram<0.77) ∨
       (P.size=11 ∧ (deepSites M.diagram.center).card=2 ∧ coreTax M.diagram<0.17 ∧ Six M)) := by
  obtain ⟨P,S,all,t⟩:=DiskCovering.N30.Lower.Classification.OriginalShape.sixteen_29 M hn hb
  have bound:=tax_bound M hn hb P S all (t.imp And.left And.left)
  refine ⟨P,S,all,?_⟩
  rcases t with ⟨k,d⟩|⟨k,d⟩
  · rw [k,ite_eq_right (by decide : (10:ℕ)≠11)] at bound; exact Or.inl ⟨k,d,bound⟩
  · rw [k,ite_eq_left rfl] at bound
    exact Or.inr ⟨k,d,bound,fun z hz=>degree_six M hz (DiskCovering.N30.Lower.Classification.OwnerTriangle.deep_degree_all M.diagram hn
      (Or.inl hb) (M.diagram.rho_lt.trans radius_lt_upperRadius) hz) (by linarith)⟩

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
