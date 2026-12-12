module

public import DiskCovering.N30.Lower.B17.Mothers.OneEarFaces

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers.OneEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B18.TwoEars Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem neighbors (i : Fin D.B) (hb : 4≤D.B) :
    ∃a b : Fin D.B,a≠b ∧ a∉slots D i ∧ b∉slots D i ∧ N D a=i ∧ b=N D (N D i):=by
  let a:=(finRotate D.B).symm i
  have ai : N D a=i:=by change D.boundary.next a=i;rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary];exact (finRotate D.B).apply_symm_apply _
  have h1 : path D a 1=i:=(path_step D a 0).trans ai
  have h2 : path D a 2=N D i:=by rw [path_step D a 1,h1]
  have h3 : path D a 3=N D (N D i):=by rw [path_step D a 2,h2]
  have inj:=path_injOn D a (k:=4) (by omega)
  have ne (j k : ℕ) (jh : j<4) (kh : k<4) (d : j≠k) : path D a j≠path D a k:=
    fun h=>d (inj (Finset.mem_range.mpr jh) (Finset.mem_range.mpr kh) h)
  refine ⟨path D a 0,path D a 3,ne 0 3 (by decide) (by decide) (by decide),?_,?_,ai,h3⟩
  · simp only [slots,Finset.mem_insert,Finset.mem_singleton]
    rintro (h|h)
    · exact ne 0 1 (by decide) (by decide) (by decide) (h.trans h1.symm)
    · exact ne 0 2 (by decide) (by decide) (by decide) (h.trans h2.symm)
  · simp only [slots,Finset.mem_insert,Finset.mem_singleton]
    rintro (h|h)
    · exact ne 3 1 (by decide) (by decide) (by decide) (h.trans h1.symm)
    · exact ne 3 2 (by decide) (by decide) (by decide) (h.trans h2.symm)

/-- Each of the two ordinary edges adjoining the cut pays the price at its original common endpoint. -/
theorem account_count (p : ℝ) (hp : 0≤p) (v : Fin D.B→ℝ) (m plain marked cut : ℝ)
    (regular : ∀j,m*edgeTurn D j-plain≤edgeCross D j/(2*upperRadius^2)-chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (rated : ∀j z,z=j ∨ z=N D j →
      m*edgeTurn D j-marked+v z≤edgeCross D j/(2*upperRadius^2)-chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (priced : ∀(f : Subscribers D) (j : Fin D.B),Ear D f.val j→
      m*(edgeTurn D j+edgeTurn D (N D j))-cut-v j-v (N D (N D j))≤
        cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)-dueAt D p f.val)
    {span : MixedSpan D} (A : Cut D span) (remaining : ℕ) (hb : D.B=remaining+4) :
    m*(2*Real.pi)-(remaining:ℝ)*plain-2*marked-cut+(∑ f∈layer D (Q D) 1,dueAt D p f)+
      (∑ f∈layer D (Q D) 0,area f upperRadius)≤∑ f : D.Face,area f upperRadius:=by
  obtain ⟨a,b,ab,aa,bb,an,be⟩:=neighbors D A.i (by omega)
  let E:=Finset.univ\slots D A.i
  let S:=E\{a,b}
  let V:=fun j=>edgeCross D j/(2*upperRadius^2)
  let K:=fun j=>chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  let C:=cross (D.center (O D A.i)) (D.center (O D (N D (N D A.i))))/(2*upperRadius^2)
  have diff : A.i≠N D A.i:=fun h=>(boundary_labels D A.i).2.2 (congrArg (O D) h)
  have sub : ({a,b}:Finset (Fin D.B))⊆E:=Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,aa⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bb⟩))
  have count : S.card=remaining:=by
    dsimp only [S,E]
    rw [Finset.card_sdiff_of_subset sub,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      slots,Finset.card_pair diff,Finset.card_pair ab,Finset.card_univ,Fintype.card_fin,hb]
    omega
  have sumE (f : Fin D.B→ℝ) : (∑j∈E,f j)+(f A.i+f (N D A.i))=∑j,f j:=by
    simpa only [E,slots,Finset.sum_pair diff] using Finset.sum_sdiff (Finset.subset_univ (slots D A.i)) (f:=f)
  have sumS (f : Fin D.B→ℝ) : (∑j∈S,f j)+(f a+f b)=∑j∈E,f j:=by
    simpa only [S,Finset.sum_pair ab] using Finset.sum_sdiff sub (f:=f)
  have left:=rated a A.i (Or.inr an.symm)
  have right:=rated b (N D (N D A.i)) (Or.inl be.symm)
  change _≤V a-K a at left
  change _≤V b-K b at right
  have localCut:=priced A.x A.i A.link
  change _≤C-dueAt D p A.x.val at localCut
  have each (j : Fin D.B) : m*edgeTurn D j-plain≤V j-K j:=regular j
  have ordinary:=Finset.sum_le_sum (s:=S) (fun j _=>each j)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,count,nsmul_eq_mul] at ordinary
  have corner : area (face D A.i) upperRadius=V A.i+V (N D A.i)-C:=by
    dsimp only [V,C,edgeCross];rw [←add_div,←sub_div]
    exact (eq_div_iff (by norm_num [upperRadius,upperRadiusQ] : 2*upperRadius^2≠0)).mpr
      (by simpa only [mul_comm] using ear_identity D A.link)
  have bill:=ordinary_faces D A p hp
  change _≤dueAt D p A.x.val+∑j∈E,K j at bill
  have fullV : (∑j,V j)=∑f : D.Face,area f upperRadius:=by
    change (∑j,edgeCross D j/(2*upperRadius^2))=_
    rw [Classification.B17Profile.Outer.SeventeenProfile.total,←Finset.sum_div]
    rfl
  have t:=sumE (edgeTurn D)
  rw [full_turns] at t
  have t1:=congrArg (fun x : ℝ=>m*x) t
  have t2:=congrArg (fun x : ℝ=>m*x) (sumS (edgeTurn D))
  rw [A.original,Finset.sum_singleton]
  linarith only [bill,ordinary,left,right,localCut,t1,t2,sumS K,sumS V,sumE V,corner,fullV]

theorem account (p : ℝ) (hp : 0≤p) (v : Fin D.B→ℝ) (m plain marked cut : ℝ)
    (regular : ∀j,m*edgeTurn D j-plain≤edgeCross D j/(2*upperRadius^2)-chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (rated : ∀j z,z=j ∨ z=N D j →
      m*edgeTurn D j-marked+v z≤edgeCross D j/(2*upperRadius^2)-chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (priced : ∀(f : Subscribers D) (j : Fin D.B),Ear D f.val j→
      m*(edgeTurn D j+edgeTurn D (N D j))-cut-v j-v (N D (N D j))≤
        cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)-dueAt D p f.val)
    {span : MixedSpan D} (A : Cut D span) (hb : D.B=17) :
    m*(2*Real.pi)-13*plain-2*marked-cut+(∑ f∈layer D (Q D) 1,dueAt D p f)+
      (∑ f∈layer D (Q D) 0,area f upperRadius)≤∑ f : D.Face,area f upperRadius:=
  account_count D p hp v m plain marked cut regular rated priced A 13 (by omega)

end
end DiskCovering.N30.Lower.B17.Mothers.OneEar
