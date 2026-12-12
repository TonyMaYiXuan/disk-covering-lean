module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Net
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Net

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile B16Profile.SixteenProfile.Rim
open scoped BigOperators
noncomputable section

def swap (k : Fin 3) : Fin 3:=if k=0 then 0 else if k=1 then 2 else 1
/-- Fix the transition into colour zero before checking the seven interior
letters. The position before it is colour two in these coordinates. -/
def interiorWord (u : Fin 7 → Fin 3) (i : I) : Fin 3 :=
  if i.val = 0 then 0 else if h : i.val < 8 then u ⟨i.val-1, by omega⟩ else 2

private theorem rooted_words : ∀ u : Fin 7 → Fin 3,
    let w := interiorWord u
    (∀ j, DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j ≤ 4) → (∀ j, DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w j ≤ 2) →
    (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0 = 1 → ∀ i, w i = paint 1 4 i) ∧
    (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0 = 2 → (∀ i, w i = paint 2 3 i) ∨ (∀ i, w i = paint 2 4 i)) ∧
    ((∀ j, DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j = 3) → ∀ i, w i = paint 3 3 i) := by
  native_decide

private theorem start_zero (w : I → Fin 3) (pos : 0 < DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0)
    (cap : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0 ≤ 4) : ∃ k : I, w k = 0 ∧ w (k+8) ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp pos
  have atZero : w a = 0 := (Finset.mem_filter.mp ha).2
  obtain ⟨b, hb⟩ : ∃ b : I, w b ≠ 0 := by
    by_contra! all
    have full : Finset.univ.filter (fun i => w i = 0) = Finset.univ := by
      ext i
      simp [all i]
    simp [DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq, full] at cap
  by_contra! atPrev
  have step (i : I) (h : w i ≠ 0) : w (finRotate 9 i) ≠ 0 := by
    intro z
    have back := atPrev (finRotate 9 i) z
    have prev : finRotate 9 i + 8 = i := by
      rw [finRotate_apply, add_assoc, show (1+8 : I) = 0 by decide, add_zero]
    exact h (prev ▸ back)
  have iter (n : ℕ) : w (((finRotate 9)^[n]) b) ≠ 0 := by
    induction n with
    | zero => exact hb
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have reached : (finRotate 9)^[(a-b).val] b = a := by
    rw [← finCycle_eq_finRotate_iterate]
    change b + (a-b) = a
    abel
  have gone := iter (a-b).val
  rw [reached] at gone
  exact gone atZero

def Matches (w : I → Fin 3) (a b : ℕ) : Prop :=
  ∃ k : I, (∀ i, w (k+i) = paint a b i) ∨ (∀ i, w (k+i) = swap (paint a b i))

private theorem normalized_words (w : I → Fin 3) (pos : 0 < DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0)
    (cap : ∀ j, DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j ≤ 4) (cuts : ∀ j, DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w j ≤ 2) :
    (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0 = 1 → Matches w 1 4) ∧
    (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0 = 2 → Matches w 2 3 ∨ Matches w 2 4) ∧
    ((∀ j, DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j = 3) → Matches w 3 3) := by
  classical
  obtain ⟨k, first, last⟩ := start_zero w pos (cap 0)
  let e : Fin 3 ≃ Fin 3 := if w (k+8) = 1 then Equiv.swap 1 2 else Equiv.refl _
  let v := fun i : I => e (w (k+i))
  have fixes : e 0 = 0 := by
    by_cases h : w (k+8) = 1 <;> simp [e,h]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have endLabel : v 8 = 2 := by
    rcases (show w (k+8) = 1 ∨ w (k+8) = 2 by omega) with h|h <;> simp [v,e,h,Equiv.swap_apply_left]
  have firstLabel : v 0 = 0 := by simpa [v,first] using fixes
  let u := fun j : Fin 7 => v ⟨j.val+1,by omega⟩
  have word : interiorWord u = v := by
    funext i
    fin_cases i <;> first | exact firstLabel.symm | exact endLabel.symm | rfl
  have label (i : I) (j : Fin 3) : v i = j ↔ w (k+i) = e.symm j := by
    change e _ = _ ↔ _
    constructor
    · intro h
      simpa using congrArg e.symm h
    · intro h
      rw [h,e.apply_symm_apply]
  have freq (j : Fin 3) : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq v j = DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w (e.symm j) := by
    apply Finset.card_equiv (Equiv.addLeft k)
    intro i
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.coe_addLeft] using label i j
  have boundary (j : Fin 3) : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts v j = DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w (e.symm j) := by
    apply Finset.card_equiv (Equiv.addLeft k)
    intro i
    change (_ ∈ Finset.univ.filter _) ↔ (k+i ∈ Finset.univ.filter _)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,label,DiskCovering.N30.Lower.Classification.EighteenFan.Bands.rotate]
  have read := rooted_words u
  rw [word] at read
  obtain ⟨one,two,three⟩ := read (fun j => (freq j).trans_le (cap _))
    (fun j => (boundary j).trans_le (cuts _))
  have hz : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq v 0 = DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0 := by
    have fixedInverse : e.symm 0 = 0 := e.injective (by rw [e.apply_symm_apply,fixes])
    simpa only [fixedInverse] using freq 0
  have transport (a b : ℕ) (h : ∀ i, v i = paint a b i) : Matches w a b := by
    refine ⟨k,?_⟩
    by_cases s : w (k+8) = 1
    · right
      intro i
      have back := congrArg e.symm (h i)
      have acts (j : Fin 3) : e.symm j = swap j := by
        fin_cases j <;> simp [e,s,swap]
        · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      calc
        w (k+i) = e.symm (paint a b i) := by simpa only [v,Equiv.symm_apply_apply] using back
        _ = swap (paint a b i) := acts _
    · left
      intro i
      simpa only [v,e,ite_eq_right s,Equiv.refl_apply] using h i
  exact ⟨fun h => transport _ _ (one (hz.trans h)),
    fun h => (two (hz.trans h)).imp (transport _ _) (transport _ _),
    fun h => transport _ _ (three (fun j => (freq j).trans (h _)))⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
def Seams (a b : ℕ) : Prop:=∀j : Fin 3,paint a b ((finRotate 9).symm (port a b j))=j ∧
  paint a b (port a b j)=finRotate 3 j

/-- Every matched clockwise three-band word supplies its original thirteen faces.
The four-degree and surviving central classifications use this same marking. -/
theorem with_word (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    {x : Fin M.diagram.m} (hx : x∈t.val) :
    ∃w : I→Fin 3,DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0+3=(neighbors M.diagram.center x).card ∧
      (∀j,∃v∈t.val,DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j+3=(neighbors M.diagram.center v).card) ∧ (∀j,DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w j≤2) ∧
      ∀a b : ℕ,Seams a b → (∃ k : I,(∀i,w (k+i)=paint a b i) ∨ (∀i,w (k+i)=swap (paint a b i))) →
        Nonempty (Marking M P hk a b):=by
  let D:=M.diagram
  obtain ⟨R⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.original M P hk whole (DiskCovering.N30.Lower.Classification.EighteenEar.no_shell_face M P hk hb.le whole)
  obtain ⟨y,z,yz,others⟩:=Finset.card_eq_two.mp (show (t.val.erase x).card=2 by rw [Finset.card_erase_of_mem hx,t.card])
  have yy : y∈t.val.erase x:=by rw [others];simp
  have zz : z∈t.val.erase x:=by rw [others];simp
  obtain ⟨yx,hy⟩:=Finset.mem_erase.mp yy
  obtain ⟨zx,hz⟩:=Finset.mem_erase.mp zz
  have labels:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover t yx.symm zx.symm yz hx hy hz
  let site : Fin 3→Fin D.m:=![x,y,z]
  have inj : Function.Injective site:=by intro i j;fin_cases i <;> fin_cases j <;> simp [site,yx,yx.symm,zx,zx.symm,yz,yz.symm]
  have hits (j : Fin 3) : site j∈t.val:=by fin_cases j <;> simp [site,labels]
  let coord:=fun i=>R.W.apex (index R.T i)
  let w:=fun i : I=>if coord i=x then (0:Fin 3) else if coord i=y then 1 else 2
  have readWord (i : I) : site (w i)=coord i:=by
    have atD:=R.W.depth (index R.T i)
    rw [←fd,labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at atD
    change coord i=x ∨ coord i=y ∨ coord i=z at atD
    rcases atD with h|h|h <;> simp [site,w,h,yx,zx,yz.symm]
  have eq (i : I) (j : Fin 3) : w i=j ↔ coord i=site j:=⟨fun h=>(readWord i).symm.trans (congrArg site h),
    fun h=>inj ((readWord i).trans h)⟩
  have freq (j : Fin 3) : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j+3=(neighbors D.center (site j)).card:=by
    have tally : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j=(fiber M P R.W (site j)).card:=by simp only [DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq,eq];exact tour_frequency M P R.W R.T _
    rw [tally];exact triangle_charge M P hk hb hn whole t fd (site j) (hits j) R
  have two (j : Fin 3) : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w j≤2:=by
    have same : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w j=(border R.W R.T (site j)).card:=by simp only [DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts,ne_eq,eq,border,coord]
    rw [same];exact triangle_borders R.W R.T t fd (site j) (fd ▸ hits j)
  refine ⟨w,freq 0,fun j=>⟨site j,hits j,freq j⟩,two,?_⟩
  intro a b' seams choice
  obtain ⟨k,choice⟩:=choice
  have stamp (v : Fin 3→Fin D.m) (unique : Function.Injective v) (mem : ∀j,v j∈t.val)
      (word : ∀i,coord (k+i)=v (paint a b' i)) : Nonempty (Marking M P hk a b'):=by
    let b:=R.T.site k
    have moved (i : I) : DiskCovering.N30.Lower.Classification.TwoFanTours.index hk b i=R.T.site (k+i):=by simp [DiskCovering.N30.Lower.Classification.TwoFanTours.index,b,R.site]
    refine ⟨⟨b,v,?_,?_,⟨t,?_⟩,unique,fun j => fd ▸ mem j⟩⟩
    · intro i
      have f:=consecutive R.W R.T (k+i)
      rw [R.inner] at f
      change (P.insideFace (R.T.site (k+i))).val={_,_,coord (k+i)} at f
      simpa only [DiskCovering.N30.Lower.Classification.TwoFanTours.vertex,moved,DiskCovering.N30.Lower.Classification.EighteenFan.Bands.rotate,word] using f
    · intro j
      let v1:=port a b' j;let v0:=(finRotate 9).symm v1
      have ends : paint a b' v0=j ∧ paint a b' v1=finRotate 3 j:=
        seams j
      have rot : finRotate 9 (k+v0)=k+v1:=by rw [DiskCovering.N30.Lower.Classification.EighteenFan.Bands.rotate];simp [v0]
      have last:= (B16Profile.SixteenProfile.Rim.direction R.W R.T (k+v0)).2
      have first:= (B16Profile.SixteenProfile.Rim.direction R.W R.T (k+v1)).1
      change VoronoiAdjacent D.center (coord (k+v0)) (P.vertex (R.T.site (finRotate 9 (k+v0)))) at last
      change VoronoiAdjacent D.center (coord (k+v1)) (P.vertex (R.T.site (k+v1))) at first
      rw [word,ends.1,rot] at last
      rw [word,ends.2] at first
      have edge:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D t (unique.ne ((show ∀u : Fin 3,u≠finRotate 3 u by decide) j)) (mem j) (mem _)
      exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points edge
        (by simpa only [DiskCovering.N30.Lower.Classification.TwoFanTours.vertex,moved,v1] using first) (by simpa only [DiskCovering.N30.Lower.Classification.TwoFanTours.vertex,moved,v1] using last.symm)
    · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover t (unique.ne (by decide : (0:Fin 3)≠1))
        (unique.ne (by decide : (0:Fin 3)≠2)) (unique.ne (by decide : (1:Fin 3)≠2)) (mem 0) (mem 1) (mem 2)
  rcases choice with direct|flip
  · exact stamp site inj hits (fun i=>(readWord _).symm.trans (congrArg site (direct i)))
  · have perm : Function.Injective swap:=by decide +kernel
    exact stamp (site ∘ swap) (inj.comp perm) (fun j=>hits _) (fun i=>(readWord _).symm.trans (congrArg site (flip i)))

theorem four (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    {x : Fin M.diagram.m} (hx : x∈t.val) (degree : (neighbors M.diagram.center x).card=4) :
    Nonempty (Marking M P hk 1 4):=by
  obtain ⟨w,fx,charge,two,stamp⟩:=with_word M P hk hb hn whole t fd hx
  have bound (j : Fin 3) : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j≤4:=by
    obtain ⟨u,hu,paid⟩:=charge j
    have ceiling:=DiskCovering.N30.Lower.Classification.EighteenFan.Five.triangle_seven M P hk hb hn whole t fd u hu
    omega
  exact stamp 1 4 (by unfold Seams;decide +kernel) ((normalized_words w (by omega) bound two).1 (by omega))

/-- Five-valent root. Both clockwise orders of the two unequal remaining
runs keep their original shell positions. -/
theorem uneven (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    {x : Fin M.diagram.m} (hx : x∈t.val) (degree : (neighbors M.diagram.center x).card=5) :
    Nonempty (Marking M P hk 2 3) ∨ Nonempty (Marking M P hk 2 4) := by
  obtain ⟨w,fx,charge,two,stamp⟩ := with_word M P hk hb hn whole t fd hx
  have bound (j : Fin 3) : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j ≤ 4 := by
    obtain ⟨v,mem,hit⟩ := charge j
    have upper := DiskCovering.N30.Lower.Classification.EighteenFan.Five.triangle_seven M P hk hb hn whole t fd v mem
    omega
  rcases (normalized_words w (by omega) bound two).2.1 (by omega) with h|h
  · exact Or.inl (stamp 2 3 (by unfold Seams; decide +kernel) h)
  · exact Or.inr (stamp 2 4 (by unfold Seams; decide +kernel) h)

theorem equal_runs (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    (degree : ∀ x ∈ t.val, (neighbors M.diagram.center x).card=6) :
    Nonempty (Marking M P hk 3 3) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < t.val.card by rw [t.card]; decide)
  obtain ⟨w,fx,charge,two,stamp⟩ := with_word M P hk hb hn whole t fd hx
  have freq (j : Fin 3) : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w j = 3 := by
    obtain ⟨v,mem,h⟩ := charge j
    have := degree v mem
    omega
  have all := normalized_words w (by rw [freq]; decide) (fun j => by rw [freq]; decide) two
  exact stamp 3 3 (by unfold Seams; decide +kernel) (all.2.2 freq)

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle
