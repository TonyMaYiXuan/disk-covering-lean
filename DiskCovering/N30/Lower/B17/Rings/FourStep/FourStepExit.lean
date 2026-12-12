module

public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepPrice
public import DiskCovering.N30.Lower.B17.OneDeep.Nine.Prices
public import DiskCovering.N30.Lower.Classification.ShortCapsMaximalTax

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Rings.FourStep
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Mothers.FourStep
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs B16.StarFaceGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def edgeIndex (k : Fin D.B) (j : Fin 13) := path D k (4+j.val)
def edgeFaces (k : Fin D.B):=Finset.univ.image fun j : Fin 13=>face D (edgeIndex D k j)

theorem listed (D : RadialStrictVoronoiCover n Root.radius) {k : Fin D.B} (T : Bridge D k (path D k 4)) (hb : D.B=17) (hn : D.m≤30) :
    edgeFaces D k⊆outsideFaces D T ∧ Function.Injective (fun j : Fin 13=>face D (edgeIndex D k j)):=by
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have span:=mixed_span_seventeen D hb hn hU
  have no (e : D.Face) (he : e∈outsideFaces D T) (pure : IsOwnerFace D e) : False:=by
    obtain ⟨f,H,m⟩:=owner_touch_mixed D span ⟨T.middle,T.inside⟩ e pure
    have hf:=layer_of_link D pure H m
    obtain ⟨j,s|ear⟩:=bundle D span hf
    · exact single_no_ear D hf s pure H
    have same:=double_ear_unique D hf ear pure H
    exact ear_outside D T ear (same ▸ he) hb hn hU
  have inj:=path_injOn D k (k:=17) hb.ge
  have out (j : Fin 13) : face D (edgeIndex D k j)∈outsideFaces D T:=by
    apply Classification.ShortCaps.MaxPrice.exterior_face D T (by omega)
    intro hit
    obtain ⟨t,ht,e⟩:=Finset.mem_image.mp hit
    have t4:=Finset.mem_range.mp ht
    have e':=inj (Finset.mem_range.mpr (by omega : t<17))
      (Finset.mem_range.mpr (by have :=j.isLt;omega : 4+j.val<17)) e
    omega
  refine ⟨?_,?_⟩
  · intro f hf;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf;exact out j
  · intro j l eq
    have eq':=equal_owner_edge D eq (Finset.not_subset.mp (no _ (out j)))
    have off:=inj (Finset.mem_range.mpr (by have :=j.isLt;omega : 4+j.val<17))
      (Finset.mem_range.mpr (by have :=l.isLt;omega : 4+l.val<17)) eq'
    exact Fin.ext (by omega)

theorem boundary_face (D : RadialStrictVoronoiCover n Root.radius) (j : Fin D.B) : area (face D j) upperRadius≤chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
  obtain ⟨a,b,ne⟩:=boundary_labels D j
  exact face_on_chord D (face D j) ne.symm b a

/-- The first and last of the thirteen exterior edges pay the very same
endpoint charges as the cap. All eleven other edges pay the ordinary price. -/
theorem thirteen (D : RadialStrictVoronoiCover n Root.radius) (k : Fin D.B) (hb : D.B=17) :
    15.875*arcTurn D k 4 13-11*4.413-2*3.562-endPrice D k-endPrice D (path D k 4)+
      (∑ j : Fin 13,area (face D (edgeIndex D k j)) upperRadius) ≤arcCross D k 4 13/(2*upperRadius^2):=by
  let E:=edgeIndex D k
  let T (j : Fin 13):=edgeTurn D (E j)
  let A (j : Fin 13):=edgeCross D (E j)/(2*upperRadius^2)
  let F (j : Fin 13):=area (face D (E j)) upperRadius
  let S:=((Finset.univ : Finset (Fin 13)).erase 0).erase 12
  have sc : S.card=11:=by decide
  have add (f : Fin 13→ℝ) : (∑j∈S,f j)+f 0+f 12=∑j,f j:=by
    have h:=Finset.sum_erase_add (Finset.univ.erase (0:Fin 13)) f (by decide : (12:Fin 13)∈Finset.univ.erase 0)
    have g:=Finset.sum_erase_add (Finset.univ : Finset (Fin 13)) f (Finset.mem_univ 0)
    change (∑j∈S,f j)+f 12=_ at h
    linarith only [h,g]
  have per (j : Fin 13) : 15.875*T j-4.413+F j≤A j:=by
    dsimp only [T,F,A];linarith only [boundary_face D (E j),ordinary D (E j)]
  have bill:=Finset.sum_le_sum (s:=S) (fun j _=>per j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,sc,nsmul_eq_mul,Nat.cast_ofNat] at bill
  have last : N D (E 12)=k:=by
    change D.boundary.next (path D k 16)=k
    rw [←path_step D k 16]
    apply Fin.ext
    rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    simp only [show 16+1=D.B by omega,Nat.add_mod_right,Nat.mod_eq_of_lt k.isLt]
  have first:=marked_ordinary D (E 0) (path D k 4) (Or.inl rfl)
  have tail:=marked_ordinary D (E 12) k (Or.inr last.symm)
  have one : 15.875*T 0-3.562-endPrice D (path D k 4)+F 0≤A 0:=by
    dsimp only [T,F,A];linarith only [first,boundary_face D (E 0)]
  have two : 15.875*T 12-3.562-endPrice D k+F 12≤A 12:=by
    dsimp only [T,F,A];linarith only [tail,boundary_face D (E 12)]
  have tt : (∑j,T j)=arcTurn D k 4 13:=by
    have h:=Fin.sum_univ_eq_sum_range (fun j=>DiskCovering.Geometry.Basic.SignedAngle.value (point D k (4+j)) (point D k (4+j+1))) 13
    simp only [T,E,edgeIndex,arcTurn,point,path_step,edgeTurn] at h ⊢
    exact h
  have aa : (∑j,A j)=arcCross D k 4 13/(2*upperRadius^2):=by
    dsimp only [A];rw [←Finset.sum_div]
    apply congrArg (fun v : ℝ=>v/(2*upperRadius^2))
    have h:=Fin.sum_univ_eq_sum_range (fun j=>cross (point D k (4+j)) (point D k (4+j+1))) 13
    simp only [E,edgeIndex,edgeCross,arcCross,point,path_step] at h ⊢
    exact h
  change _+∑j,F j≤_
  linarith only [bill,one,two,add T,add A,add F,tt,aa]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=M.diagram.interiorSites)

/-- Neither rim face is inside the four-step cap. Each contains a different
shell site from the middle of the separator, and no second site is inside. -/
theorem rim_out {i : Fin P.size} (hb : M.diagram.B=17) (hn : M.diagram.m≤30)
    (four : B18.Planar.B18Actual.RunGeometry.steps M P whole i=4) (span : MixedSpan M.diagram) :
    let D:=M.diagram;let T:=four_bridge M P whole span i four
    P.outsideFace (previous P i)∈outsideFaces D T ∧ P.outsideFace i∈outsideFaces D T ∧
    P.outsideFace (previous P i)≠P.outsideFace i ∧
    ∀j : Fin P.size,P.outsideFace j∉edgeFaces D (B18.Planar.B18Actual.RunGeometry.first M P i):=by
  let D:=M.diagram;let T:=four_bridge M P whole span i four
  have empty:=Finset.card_eq_zero.mp ((large_cap_counts D (l:=13) (by dsimp only [D];omega) (by decide)
    ⟨by dsimp only [D];omega,by dsimp only [D];omega⟩ hn T (D.rho_lt.trans radius_lt_upperRadius)).2.1 rfl)
  have away {g : D.Face} {j : Fin P.size} (ne : P.vertex j≠P.vertex i) (mem : P.vertex j∈g.val) : g∈outsideFaces D T:=by
    apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩;intro cap
    have inside : P.vertex j∈insideSites D T:=Finset.mem_filter.mpr
      ⟨whole ▸ (Finset.mem_inter.mp (P.vertex_mem j)).1,ne,g,cap,mem⟩
    simp only [empty,Finset.notMem_empty] at inside
  have prev:=P.consecutive_ne D.normalizedCover (previous P i)
  rw [next_previous] at prev
  have next:=P.consecutive_ne D.normalizedCover i
  refine ⟨away prev (by rw [P.outside_vertices];simp),away next.symm (by rw [P.outside_vertices];simp),
    (rim_faces_injective M P).ne (fun eq=>prev (congrArg P.vertex eq)),?_⟩
  intro j hit
  obtain ⟨l,_,eq⟩:=Finset.mem_image.mp hit
  obtain ⟨a,b,ne⟩:=boundary_labels D (edgeIndex D (B18.Planar.B18Actual.RunGeometry.first M P i) l)
  have notO (u : Fin D.B) (k : Fin P.size) : O D u≠P.vertex k:=
    (nonowner_ne D (whole ▸ (Finset.mem_inter.mp (P.vertex_mem k)).1) u).symm
  rw [eq,P.outside_vertices] at a b
  simp only [Finset.mem_insert,Finset.mem_singleton,notO,false_or] at a b
  exact ne (a.trans b.symm)

end
end DiskCovering.N30.Lower.B17.Rings.FourStep

namespace DiskCovering.N30.Lower.B17.Rings.FourStep
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open Mothers.FourStep
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile B16.StarFaceGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=M.diagram.interiorSites)

/-- On the very same filled exterior there are thirteen distinct edge faces,
two additional rim faces, and at most twenty-two others. Their true areas
contradict the four-step cap plus the complement of its original angular sum. -/
theorem impossible (hm : M.diagram.m=30) (hb : M.diagram.B=17) (i : Fin P.size)
    (four : B18.Planar.B18Actual.RunGeometry.steps M P whole i=4) : False:=by
  let D:=M.diagram
  let k:=B18.Planar.B18Actual.RunGeometry.first M P i
  let a:=point D k 0;let b:=point D k 4;let s:=D.center (P.vertex i)
  let f:=P.outsideFace (previous P i);let g:=P.outsideFace i
  let span:=mixed_span_seventeen D hb hm.le (D.rho_lt.trans radius_lt_upperRadius)
  let T:=four_bridge M P whole span i four
  let G:=edgeFaces D k;let I:=insert f (insert g G);let A:=fun h : D.Face=>area h upperRadius
  obtain ⟨hf,hg,fg,fresh⟩:=rim_out M P whole hb hm.le four span
  have nf : f∉G:=fresh _;have ng : g∉G:=fresh _
  obtain ⟨gsub,inj⟩:=listed D T hb hm.le
  have sub : I⊆outsideFaces D T:=Finset.insert_subset hf (Finset.insert_subset hg gsub)
  have count : I.card=15:=by
    dsimp only [I]
    rw [Finset.card_insert_of_notMem (Finset.mem_insert.not.mpr (not_or.mpr ⟨fg,nf⟩)),Finset.card_insert_of_notMem ng]
    dsimp only [G,edgeFaces]
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have low:=span_le_cap_faces D (by decide : 0<4) (by dsimp only [D];omega : 4<D.B) T
  have total:=(diagram_faces D).2
  have rest : (outsideFaces D T\I).card≤22:=by
    rw [Finset.card_sdiff_of_subset sub,count,outsideFaces,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,show Fintype.card D.Face=D.faces.card from Fintype.card_coe _]
    dsimp only [D] at total low ⊢
    omega
  have cost:=Finset.sum_le_sum (s:=outsideFaces D T\I) (fun h _=>OneDeep.Nine.inner_price D (D.rho_lt.trans radius_lt_upperRadius) h)
  change (∑h∈outsideFaces D T\I,A h)≤_ at cost
  rw [Finset.sum_const,nsmul_eq_mul] at cost
  have paidR:=mul_le_mul_of_nonneg_right (show ((outsideFaces D T\I).card:ℝ)≤22 by exact_mod_cast rest)
    (by norm_num : (0:ℝ)≤1.2991)
  have charge:=Finset.sum_sdiff sub (f:=A)
  have si : (∑h∈I,A h)=A f+A g+∑j : Fin 13,A (face D (edgeIndex D k j)):=by
    dsimp only [I]
    rw [Finset.sum_insert (Finset.mem_insert.not.mpr (not_or.mpr ⟨fg,nf⟩)),Finset.sum_insert ng]
    dsimp only [G,edgeFaces]
    rw [Finset.sum_image inj.injOn]
    ring
  rw [si] at charge
  have hull:=thirteen D k hb
  rw [remaining_turn D T (by dsimp only [D];omega : 4+13=D.B) (by decide) (D.rho_lt.trans radius_lt_upperRadius)] at hull
  have cap:=physical M P whole hm hb i four
  change 15.875*DiskCovering.Geometry.Basic.SignedAngle.value a b+endPrice D k+endPrice D (path D k 4)-15.402+A f+A g≤
    (cross a s+cross s b)/(2*upperRadius^2) at cap
  change 15.875*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value a b)-11*4.413-2*3.562-endPrice D k-endPrice D (path D k 4)+
    (∑j : Fin 13,A (face D (edgeIndex D k j)))≤arcCross D k 4 13/(2*upperRadius^2) at hull
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have single (f : D.Face) : Classification.ShortCaps.faceFlux D f=2*upperRadius^2*A f:=by
    rw [show Classification.ShortCaps.faceFlux D f=_ from Classification.OwnerAreaBudget.face_flux_eq D f]
    change 2*D.rho^2*area f D.rho=2*upperRadius^2*area f upperRadius
    unfold area;field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',u.ne']
  have exterior:=outside_flux D (by dsimp only [D];omega : 4+13=D.B) (by decide) (by dsimp only [D];omega) T
  change arcCross D k 4 13+cross a s+cross s b=∑h∈outsideFaces D T,Classification.ShortCaps.faceFlux D h at exterior
  simp_rw [single] at exterior
  rw [←Finset.mul_sum] at exterior
  have normalized : arcCross D k 4 13/(2*upperRadius^2)+(cross a s+cross s b)/(2*upperRadius^2)=
      ∑h∈outsideFaces D T,A h:=by
    rw [←add_div,←add_assoc,exterior,mul_div_cancel_left₀ _ (show 2*upperRadius^2≠0 by positivity)]
  linarith only [hull,cap,charge,cost,paidR,normalized,Real.pi_gt_d6]

theorem steps_le_three (hm : M.diagram.m=30) (hb : M.diagram.B=17) (i : Fin P.size) :
    B18.Planar.B18Actual.RunGeometry.steps M P whole i≤3:=by
  have span:=mixed_span_seventeen M.diagram hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  have bound:=(B18.Planar.B18Actual.RunGeometry.prefix_cap_of_span M P whole ⟨by omega,by omega⟩ hm.le span i _ le_rfl).1
  change B18.Planar.B18Actual.RunGeometry.steps M P whole i≤4 at bound
  have no : B18.Planar.B18Actual.RunGeometry.steps M P whole i≠4:=impossible M P whole hm hb i
  omega

end
end DiskCovering.N30.Lower.B17.Rings.FourStep
