module

public import DiskCovering.N30.Lower.B18.TwoEarsSubscribers

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length_nonneg)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.B18.OriginalEars Classification.BoundaryFacePrices B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem regular_chords_at (p : ℝ) (hp : 0≤p) {span : MixedSpan D} (A : TwoCuts D span) :
    (∑f∈(Finset.univ : Finset (Subscribers D))\{A.x,A.y},chordCapacity p (normalizedChord D upperRadius (Q D) f.val))≤
      ∑ j∈Finset.univ\slots D A.i A.j,chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
  let S:=(Finset.univ : Finset (Subscribers D))\{A.x,A.y}
  let E:=Finset.univ\slots D A.i A.j
  have source (f : ↑S) : ∃ j : Fin D.B,face D j=f.val.val ∧ j∉slots D A.i A.j:=
    ordinary_source D A f.val (fun e=>(Finset.mem_sdiff.mp f.property).2 (by simp [e]))
      (fun e=>(Finset.mem_sdiff.mp f.property).2 (by simp [e]))
  let J:=fun f : ↑S => (source f).choose
  have hit (f : ↑S) : face D (J f)=f.val.val ∧ J f∉slots D A.i A.j:=
    (source f).choose_spec
  have inj : Function.Injective J:=fun f g same=>Subtype.ext (Subtype.ext ((hit f).1.symm.trans
    ((congrArg (face D) same).trans (hit g).1)))
  let K:=fun j=>chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  have cost (f : ↑S) : chordCapacity p (normalizedChord D upperRadius (Q D) f.val.val)=K (J f):=by
    obtain ⟨u,v,uv⟩:=boundary_labels D (J f)
    rw [(hit f).1] at u v
    exact congrArg (chordCapacity p) (chord_of_pair D (Finset.mem_filter.mp f.val.property).2 uv u v (out D _) (out D _) upperRadius)
  have inclusion : Finset.univ.image J⊆E:=by
    intro j hj;obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hit f).2⟩
  have pos (j : Fin D.B) : 0≤K j:=by
    let d:=Classification.B17Profile.Switch.SeventeenProfile.chord D j
    have n : 0≤d:=div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
    exact (add_nonneg (mul_nonneg n (by positivity : 0≤1+Real.sqrt (1-d^2))) (mul_nonneg hp (Real.arcsin_nonneg.mpr n))).trans (le_max_left _ _)
  have upper:=Finset.sum_le_sum_of_subset_of_nonneg (f:=K) inclusion (fun j _ _=>pos j)
  rw [Finset.sum_image inj.injOn] at upper
  have convertS : (∑ f∈S,chordCapacity p (normalizedChord D upperRadius (Q D) f.val))≤∑ j∈E,K j:=by
    rw [Finset.sum_subtype S (fun _=>Iff.rfl) (fun f=>chordCapacity p (normalizedChord D upperRadius (Q D) f.val))]
    simpa only [←cost] using upper
  exact convertS

theorem regular_chords {span : MixedSpan D} (A : TwoCuts D span) :
    (∑f∈(Finset.univ : Finset (Subscribers D))\{A.x,A.y},H D f.val)≤
      ∑ j∈Finset.univ\slots D A.i A.j,chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=regular_chords_at D (1/2) (by norm_num) A

def dueAt (p : ℝ) (f : D.Face):=chordCapacity p (normalizedChord D upperRadius (Q D) f)

theorem original_soo_at (p : ℝ) (hp : 0≤p) {span : MixedSpan D} (A : TwoCuts D span) :
    (∑ f∈layer D (Q D) 1,dueAt D p f)≤dueAt D p A.x.val+dueAt D p A.y.val+
      ∑ j∈Finset.univ\slots D A.i A.j,chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j) := by
  let S:=(Finset.univ : Finset (Subscribers D))\{A.x,A.y}
  have convertS:=regular_chords_at D p hp A
  change (∑f∈S,dueAt D p f.val)≤_ at convertS
  have parts:=Finset.sum_sdiff (Finset.subset_univ ({A.x,A.y}:Finset (Subscribers D))) (f:=fun f=>dueAt D p f.val)
  change (∑ f∈S,dueAt D p f.val)+_= _ at parts
  rw [Finset.sum_pair A.diff,←Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (dueAt D p)] at parts
  linarith only [convertS,parts]

theorem original_soo {span : MixedSpan D} (A : TwoCuts D span) :
    (∑ f∈layer D (Q D) 1,H D f)≤H D A.x.val+H D A.y.val+
      ∑ j∈Finset.univ\slots D A.i A.j,chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j) :=
  original_soo_at D (1/2) (by norm_num) A

theorem component_at (p : ℝ) (hp : 0≤p) (x : InteriorVertex D.center) (count : ℕ) (hc : D.B=count+6) (hb : D.B=17 ∨ D.B=18) (two : ears D=2)
    (span : MixedSpan D) (m b c : ℝ)
    (regular : ∀j,m*edgeTurn D j-b≤edgeCross D j/(2*upperRadius^2)-chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (combined : ∀(f : Subscribers D) (j u : Fin D.B),Ear D f.val j→(u=N D (N D j) ∨ N D u=j) →
      m*(edgeTurn D u+edgeTurn D j+edgeTurn D (N D j))-c≤edgeCross D u/(2*upperRadius^2)+
      cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)-
      chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D u)-dueAt D p f.val) :
    m*(2*Real.pi)-(count:ℝ)*b-2*c+(∑f∈layer D (Q D) 1,dueAt D p f)+(∑f∈layer D (Q D) 0,area f upperRadius)≤
      ∑f : D.Face,area f upperRadius:=by
  obtain ⟨A⟩:=two_cuts D span x two
  obtain ⟨a,b₂,ab,an,bn,at',bt⟩:=neighbor_edges_of_count D A hb
  let G:=slots D A.i A.j
  let E:=(Finset.univ : Finset (Fin D.B))\G
  let U:=E\{a,b₂}
  have incl : ({a,b₂}:Finset (Fin D.B))⊆E:=Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,an⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bn⟩))
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff
  rw [A.lx,A.ly] at dis
  have ne (j : Fin D.B) : j≠N D j:=fun h=>(boundary_labels D j).2.2 (congrArg (O D) h)
  have card : U.card=count:=by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset incl]
    dsimp only [E]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ G)]
    dsimp only [G,slots]
    rw [Finset.card_union_of_disjoint dis,Finset.card_pair (ne A.i),Finset.card_pair (ne A.j),
      Finset.card_pair ab,Finset.card_univ,Fintype.card_fin]
    change D.boundary.count=count+6 at hc
    omega
  have outerSum (K : Fin D.B→ℝ) : (∑ j∈U,K j)+(K a+K b₂)=∑ j∈E,K j:=by
    simpa only [Finset.sum_pair ab] using Finset.sum_sdiff incl (f:=K)
  have allSum (K : Fin D.B→ℝ) :
      (∑ j∈E,K j)+((K A.i+K (N D A.i))+(K A.j+K (N D A.j)))=∑ j,K j:=by
    simpa only [E,G,slots,Finset.sum_union dis,Finset.sum_pair (ne A.i),Finset.sum_pair (ne A.j)] using
      Finset.sum_sdiff (Finset.subset_univ G) (f:=K)
  let V:=fun j=>edgeCross D j/(2*upperRadius^2)
  let K:=fun j=>chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  let C:=fun j=>cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)
  have left:=combined A.x A.i a A.first at'
  have right:=combined A.y A.j b₂ A.second bt
  have pay:=Finset.sum_le_sum (s:=U) (fun j _=>regular j)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,card,nsmul_eq_mul] at pay
  have earsArea (f : Subscribers D) (j : Fin D.B) (ear : Ear D f.val j) :
      area (face D j) upperRadius=V j+V (N D j)-C j :=by
    dsimp only [V,C,edgeCross]
    rw [←add_div,←sub_div]
    exact (eq_div_iff (by norm_num [upperRadius,upperRadiusQ] : 2*upperRadius^2≠0)).mpr
      (by simpa only [mul_comm] using ear_identity D ear)
  have combinedA:=earsArea A.x A.i A.first
  have combinedB:=earsArea A.y A.j A.second
  have bill:=original_soo_at D p hp A
  change _≤dueAt D p A.x.val+dueAt D p A.y.val+∑ j∈E,K j at bill
  have fullV : (∑ j,V j)=∑ f : D.Face,area f upperRadius:=by
    change (∑ j,edgeCross D j/(2*upperRadius^2))=_
    rw [total,←Finset.sum_div]
    rfl
  have turn:=allSum (edgeTurn D)
  rw [full_turns] at turn
  have weighted:=congrArg (fun t : ℝ=>m*t) turn
  have pairTurn:=congrArg (fun t : ℝ=>m*t) (outerSum (edgeTurn D))
  rw [A.original,Finset.sum_pair A.distinct]
  linarith only [left,right,pay,bill,outerSum V,allSum V,outerSum K,pairTurn,weighted,
    fullV,combinedA,combinedB,Real.pi_gt_d6]

theorem component_count (x : InteriorVertex D.center) (count : ℕ) (hc : D.B=count+6) (hb : D.B=17 ∨ D.B=18) (two : ears D=2)
    (span : MixedSpan D) (m b c : ℝ)
    (regular : ∀j,m*edgeTurn D j-b≤edgeCross D j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (combined : ∀(f : Subscribers D) (j u : Fin D.B),Ear D f.val j→(u=N D (N D j) ∨ N D u=j) →
      m*(edgeTurn D u+edgeTurn D j+edgeTurn D (N D j))-c≤edgeCross D u/(2*upperRadius^2)+
      cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)-
      chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D u)-H D f.val) :
    m*(2*Real.pi)-(count:ℝ)*b-2*c+(∑f∈layer D (Q D) 1,H D f)+(∑f∈layer D (Q D) 0,area f upperRadius)≤
      ∑f : D.Face,area f upperRadius:=
  component_at D (1/2) (by norm_num) x count hc hb two span m b c regular combined

theorem component_account (x : InteriorVertex D.center) (hb : D.B=18) (two : ears D=2)
    (span : MixedSpan D) (m b c : ℝ)
    (regular : ∀j,m*edgeTurn D j-b≤edgeCross D j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
    (combined : ∀(f : Subscribers D) (j u : Fin D.B),Ear D f.val j→(u=N D (N D j) ∨ N D u=j) →
      m*(edgeTurn D u+edgeTurn D j+edgeTurn D (N D j))-c≤edgeCross D u/(2*upperRadius^2)+
      cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)-
      chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D u)-H D f.val) :
    m*(2*Real.pi)-12*b-2*c+(∑f∈layer D (Q D) 1,H D f)+(∑f∈layer D (Q D) 0,area f upperRadius)≤
      ∑f : D.Face,area f upperRadius:=
  component_count D x 12 (by omega) (Or.inr hb) two span m b c regular combined

theorem complete_boundary (x : InteriorVertex D.center) (hb : D.B=18) (two : ears D=2)
    (hU : D.rho<upperRadius) (span : MixedSpan D) :
    20.28+(∑ f∈layer D (Q D) 1,H D f)+(∑ f∈layer D (Q D) 0,area f upperRadius)≤∑ f : D.Face,area f upperRadius := by
  have low:=component_account D x hb two span 8.4 1.9005 4.846
    (fun j=>by
      have h:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true tariff.ordinary checked.angle checked.slope checked.switch (Classification.B17Profile.Switch.SeventeenProfile.physical D j hU).some
      simpa [tariff,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using h)
    (fun f j u h side=>by
      rcases side with e|e
      · exact component D hU f.property h u u (Or.inl rfl) (Or.inr e)
      · exact component D hU f.property h u j (Or.inr e.symm) (Or.inl rfl))
  linarith only [low,Real.pi_gt_d6]

variable {ρ : ℝ} (M : StrictModel ρ)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

theorem ring_floor (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=Q M.diagram) :
    20.28+Real.pi-(P.size:ℝ)*0.8224≤∑ f∈layer M.diagram (Q M.diagram) 3,area f upperRadius:=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have bill:=complete_boundary D M.root hb two hU (independent_only M hm hb).1
  have ann:=annulus M (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P whole
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [whole]
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [whole]
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [whole]
  simp only [hl1,hl2,hnc] at ann
  dsimp only [H] at bill
  linarith only [layers D (fun f=>area f upperRadius),ann,bill]

end
end DiskCovering.N30.Lower.B18.TwoEars
