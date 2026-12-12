module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapOriginal
meta import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapOriginal

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPosition
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B18.Planar.B18Actual Rings.RingMesh Unmarked.Model.ZeroCutWords DiskCovering.N30.Lower.B17.Ears.Caps.EarCapOriginal DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPartition DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing Cuts.CutPrices Cuts.CutOwners
open scoped Classical Fin.NatCast
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=11) (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

theorem onArc (hb:M.diagram.B=17) (i:Fin M.diagram.B) (m:Fin 9) (j:Ix):
    order M hb i j∈steps D i m.val ↔ j.val<m.val:=by
  rw [←DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPartition.to_arc M hb i m]
  constructor
  · intro hit
    obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp hit
    exact (order M hb i).injective eq ▸ (Finset.mem_filter.mp ht).2
  · intro lt
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)

theorem marked_layout (hb:M.diagram.B=17) (ear:ears D=1) (i:Fin M.diagram.B) (m:Fin 9) (pos:0<m.val) (w:Fin 4)
    (e:Fin M.diagram.B) (off:e∉steps D i m.val) (nextOff:N D e∉steps D i m.val) (atEar:starts D e):
    ∃a:Ix,m.val≤a.val ∧ a.val≤15 ∧ Aligned M ⟨m,some a,w⟩ hb i:=by
  let L:=order M hb i
  let a:=L.symm e
  have eq:L a=e:=L.apply_symm_apply e
  have rm:m.val≤a.val:=by
    by_contra! h
    exact off (eq ▸ (onArc M hb i m a).mpr h)
  have low:(a+1).val≥m.val:=by
    by_contra! h
    have real:N D e=L (a+1):=by rw [←eq];exact DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPartition.next M hb i a
    exact nextOff (real.symm ▸ (onArc M hb i m (a+1)).mpr h)
  have lim:a.val≤15:=by
    have closed:∀j:Ix,j.val=16→(j+1:Ix)=0:=by decide
    by_contra! h
    have a16:a.val=16:=by have:=a.isLt;omega
    rw [closed a a16] at low
    norm_num at low
    omega
  refine ⟨a,rm,lim,?_,?_⟩
  · intro z _ off0 off1
    apply B18.Caps.Quad.B18Actual.QuadOuter.mixed_edge D
    intro pure
    have here:=(pure_iff D _).mp pure
    have orig:=(pure_iff D _).mp (tag D e atEar).link.pure
    obtain ⟨t,card⟩:=Finset.card_eq_one.mp ear
    rw [card,Finset.mem_singleton] at here orig
    obtain h|h:=tag_indices D (tag D e atEar) (L z) (here.trans orig.symm)
    · have id:=L.injective (h.trans eq.symm)
      exact off0 (congrArg some id.symm)
    · have R:N D e=L (a+1):=by rw [←eq];exact DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPartition.next M hb i a
      have id:=L.injective (h.trans R)
      have back:a=z-1:=by rw [id];simp
      exact off1 (congrArg some back)
  · intro j same
    have aeq:a=j:=Option.some.inj same
    subst j
    exact eq.symm ▸ atEar

/-- Both positions of an oriented cap are read from its actual receiving shells.
The first alternative puts the only pure ear inside; the second supplies the
two distinct complementary edges that carry it. -/
theorem from_chord (hm:M.diagram.m=30) (hb:M.diagram.B=17) (ear:ears D=1) (a:Fin 11) (q:Bool)
    (edge:VoronoiAdjacent M.diagram.center (B18.K10.B18Actual.TenCuts.vertex M P hk a 0) (B18.K10.B18Actual.TenCuts.vertex M P hk a (width q:Fin 11)))
    (scope:(q=true ∧ total (step M P hk whole) a q=2 ∨ q=false ∧ total (step M P hk whole) a q=6) ∧
      (∀_W:Classification.ThreeEdge.Cut D (beginOwner M P whole a) (path D (beginOwner M P whole a) (total (step M P hk whole) a q)),
       ∀j∉steps D (beginOwner M P whole a) (total (step M P hk whole) a q),face D j∈layer D (Q D) 1) ∨
      (((q=true ∧ 2≤total (step M P hk whole) a q) ∨ (q=false ∧ 7≤total (step M P hk whole) a q)) ∧ total (step M P hk whole) a q≤8 ∧
       ∃e:Fin M.diagram.B,e∉steps D (beginOwner M P whole a) (total (step M P hk whole) a q) ∧
        N D e∉steps D (beginOwner M P whole a) (total (step M P hk whole) a q) ∧ starts D e)):False:=by
  let i:=beginOwner M P whole a
  let m:=total (step M P hk whole) a q
  let w:=width q
  have p:1≤m ∧ m≤8:=by
    rcases scope with ⟨h,_⟩|⟨k,r,_⟩
    · rcases h with ⟨_,h⟩|⟨_,h⟩ <;> change m=_ at h <;> omega
    · rcases k with ⟨_,l⟩|⟨_,l⟩ <;> exact ⟨by omega,r⟩
  let mf:Fin 9:=⟨m,by omega⟩
  let wf:Fin 4:=⟨w,by cases q <;> decide⟩
  have size:(w:Fin 11)=2 ∨ (w:Fin 11)=3:=by cases q <;> decide
  have wval:(w:Fin 11).val=w:=by cases q <;> decide
  have mix:=mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨f,j,L,R⟩:=adjacent_faces M P hk whole mix a q
  obtain ⟨W,h,aF,pF,pG,sG,sJ,bJ,fg,fj,gj,off,hi,cap⟩:=Unmarked.ZeroCutFaces.original_cut M P whole (Or.inr rfl) hk hm hb a (w:Fin 11) size i m p.1 p.2 edge f j L R
  obtain ⟨_,many⟩:=cap
  rw [wval] at many
  rcases scope with ⟨k,quiet⟩|⟨shape,high,z,absent,absent',start⟩
  · let g:Layout:=⟨mf,none,wf⟩
    have K:kept g:=by
      rcases k with ⟨d,distance⟩|⟨d,distance⟩
      · exact Or.inl ⟨by simp [g,wf,w,width,d],distance⟩
      · exact Or.inr ⟨by simp [g,wf,w,width,d],distance⟩
    have aligned:Aligned M g hb i:=by
      refine ⟨?_,by simp [g]⟩
      intro j h _ _
      exact quiet W _ (fun inc=>(Nat.not_lt_of_ge h) ((onArc M hb i mf j).mp inc))
    exact DiskCovering.N30.Lower.B17.Ears.Caps.EarCapOriginal.excluded M hm hb mix g (Or.inl K) W f h j aF pF pG sG sJ bJ fg fj gj off hi many aligned
  · obtain ⟨z0,sl,sh,aligned⟩:=marked_layout M hb ear i mf (by change 0<m; omega) wf z absent absent' start
    let g:Layout:=⟨mf,some z0,wf⟩
    have K:legal g:=by
      rcases shape with ⟨d,l⟩|⟨d,l⟩
      · have id:w=3:=by simp [w,width,d]
        by_cases short:m≤5
        · exact Or.inl ⟨id,l,short,sl,sh⟩
        · exact Or.inr ⟨Or.inl ⟨id,by change 6≤m;omega⟩,sl,sh⟩
      · exact Or.inr ⟨Or.inr ⟨by simp [g,wf,w,width,d],l⟩,sl,sh⟩
    exact DiskCovering.N30.Lower.B17.Ears.Caps.EarCapOriginal.excluded M hm hb mix g K W f h j aF pF pG sG sJ bJ fg fj gj off hi many aligned

end
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPosition
