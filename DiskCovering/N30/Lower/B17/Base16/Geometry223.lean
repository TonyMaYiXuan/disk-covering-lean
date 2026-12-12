module

public import DiskCovering.N30.Lower.B17.Base16.Geometry199
public import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.Geometry219
public import DiskCovering.N30.Lower.B17.Base16.Geometry222
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r)

theorem outside {i : Fin D.B} {k : ℕ} (C : Cut D i (path D i k))
    {x y : Fin D.m} (adj : VoronoiAdjacent D.center x y) (inner : x∈D.interiorSites)
    (one : capChain D C (edgeOfAdjacent adj)=1) :
    ∃ f : D.Face, x∈f.val ∧ y∈f.val ∧ f∉capFaces D C := by
  let F:=Finset.univ.filter fun f : D.Face=>x∈f.val ∧ y∈f.val
  have count : F.card=2 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp inner) adj
  obtain ⟨f,g,ne,fs⟩ := Finset.card_eq_two.mp count
  have ofF {f : D.Face} (mem : f∈F) : touch f (edgeOfAdjacent adj) := by
    obtain ⟨l,r⟩ := (Finset.mem_filter.mp mem).2
    exact Finset.insert_subset_iff.mpr ⟨l,Finset.singleton_subset_iff.mpr r⟩
  have fF : f∈F := by rw [fs];simp
  have gF : g∈F := by rw [fs];simp
  obtain ⟨xf,yf⟩ := (Finset.mem_filter.mp fF).2
  obtain ⟨xg,yg⟩ := (Finset.mem_filter.mp gF).2
  by_cases h : f∈capFaces D C
  · refine ⟨g,xg,yg,?_⟩
    intro hg
    have coeff := cap_edge D C (edgeOfAdjacent adj)
    rw [one,edgeCoefficient_eq_filter,two_touch D ne (ofF fF) (ofF gF),Finset.sum_pair ne] at coeff
    exact (show ∀ a b : ZMod 2, a≠0 → b≠0 → a+b≠1 by decide) _ _
      (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hg).2 coeff
  · exact ⟨f,xf,yf,h⟩

theorem left_one {i : Fin D.B} {k : ℕ} (C : Cut D i (path D i k)) :
    capChain D C (edgeOfAdjacent C.left.symm)=1 := by
  let e:=edgeOfAdjacent C.left.symm
  have p : C.p∈e.val := by simp [e,edgeOfAdjacent]
  have o : D.boundary.owner i∈e.val := by simp [e,edgeOfAdjacent]
  have m : e≠edgeOfAdjacent C.middle.symm := by
    intro eq
    have bad := eq ▸ o
    change D.boundary.owner i∈({C.s,C.p}:Finset _) at bad
    rcases Finset.mem_insert.mp bad with s|p
    · exact Classification.ShortCaps.nonowner_ne D C.s_inside i s.symm
    · exact Classification.ShortCaps.nonowner_ne D C.p_inside i (Finset.mem_singleton.mp p).symm
  have r : e≠edgeOfAdjacent C.right.symm := by
    intro eq
    have bad := eq ▸ p
    change C.p∈({D.boundary.owner (path D i k),C.s}:Finset _) at bad
    rcases Finset.mem_insert.mp bad with o|s
    · exact Classification.ShortCaps.nonowner_ne D C.p_inside _ o
    · exact C.middle.1 (Finset.mem_singleton.mp s)
  change capChain D C e=1
  simp only [capChain,Pi.add_apply,outer_zero D C.p_inside p,atom,ite_eq_right r,ite_eq_right m,
    show (if e=edgeOfAdjacent C.left.symm then (1:ZMod 2) else 0)=1 from ite_eq_left rfl,zero_add]

/-- Every nonowner label of a selected triangle is in its shell window.
The root and the flank are real triangles on the opposite side of the cut. -/
structure Placed (U : Finset (Fin D.m)) (L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap D) : Prop where
  bound : ∀ f∈L.fs D,∀ x∈f.val,x∈D.interiorSites → x∈U
  vertices : ({L.C.p,L.C.s}:Finset _)⊆U
  rootCore : L.root.val⊆D.interiorSites
  keepRoot : L.root∉L.fs D
  keepLeg : L.leg∉L.fs D

private theorem place {i : Fin D.B} {k : ℕ} (C : Cut D i (path D i k)) (hb : D.B=16)
    (lo : 0<k) (hi : k+10≤D.B) (two : 2≤(insideSites D C).card) {U : Finset (Fin D.m)}
    (ends : ({C.p,C.s}:Finset _)⊆U)
    (labels : ∀ f∈capFaces D C,∀ x∈f.val,x∈D.interiorSites → x∈U)
    (central : ∀ f : D.Face, C.p∈f.val → C.s∈f.val → f.val⊆D.interiorSites) :
    ∃ L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap D, Placed D U L := by
  let j : Fin 6:=⟨k-1,by omega⟩
  have eq : (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.row j).span=k := (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.params j).1.trans (by dsimp [j];omega)
  have rev : edgeOfAdjacent C.middle = edgeOfAdjacent C.middle.symm :=
    Subtype.ext (Finset.pair_comm _ _)
  have one : capChain D C (edgeOfAdjacent C.middle)=1 := by
    rw [rev,interior_chain D C _ (Finset.insert_subset_iff.mpr ⟨C.s_inside,Finset.singleton_subset_iff.mpr C.p_inside⟩)]
    exact ite_eq_left rfl
  obtain ⟨root,pf,sf,rf⟩ := outside D C C.middle C.p_inside one
  obtain ⟨leg,pl,ol,lf⟩ := outside D C C.left.symm C.p_inside (left_one D C)
  have transfer : ∀ (t : ℕ) (e : k=t), ∃ C₁ : Cut D i (path D i t),
      C₁.p=C.p ∧ C₁.s=C.s ∧ capFaces D C₁=capFaces D C ∧ insideSites D C₁=insideSites D C := by
    intro t e
    subst t
    exact ⟨C,rfl,rfl,rfl,rfl⟩
  obtain ⟨A,ap,as',afs,ais⟩ := transfer _ eq.symm
  let L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap D := ⟨i,j,A,root,leg,ap.symm ▸ pf,as'.symm ▸ sf,Or.inl ⟨ol,ap.symm ▸ pl⟩,ais.symm ▸ two⟩
  refine ⟨L,?_,?_,central root pf sf,?_,?_⟩
  · change ∀ f∈capFaces D A, _
    rw [afs]
    exact labels
  · change ({A.p,A.s}:Finset _)⊆U
    rwa [ap,as']
  · change root∉capFaces D A
    rwa [afs]
  · change leg∉capFaces D A
    rwa [afs]

private theorem middle_three {m : ℕ} [NeZero m] (sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m) :
    middle (3 : Fin m) = {1, 2} := by
  ext x
  have h3 : (3 : Fin m).val = 3 % m := rfl
  have h1 : (1 : Fin m).val = 1 % m := rfl
  have h2 : (2 : Fin m).val = 2 % m := rfl
  simp only [middle, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, h3, h1, h2]
  rcases sz with rfl | rfl | rfl <;> omega

private theorem quad_all_10 : ∀ d : Fin 10, d≠0 →
    (∃ u∈({0,1,2,3}:Finset (Fin 10)),∃ t∈({0,1,2,3}:Finset (Fin 10)),u=d+t) →
    (d∈middle 3 → d+3∉({0,1,2,3}:Finset _) → False) →
    (d+3∈middle 3 → d∉({0,1,2,3}:Finset _) → False) →
    (d=3 ∨ d+3=0) := by decide

private theorem quad_all_11 : ∀ d : Fin 11, d≠0 →
    (∃ u∈({0,1,2,3}:Finset (Fin 11)),∃ t∈({0,1,2,3}:Finset (Fin 11)),u=d+t) →
    (d∈middle 3 → d+3∉({0,1,2,3}:Finset _) → False) →
    (d+3∈middle 3 → d∉({0,1,2,3}:Finset _) → False) →
    (d=3 ∨ d+3=0) := by decide

private theorem quad_all_12 : ∀ d : Fin 12, d≠0 →
    (∃ u∈({0,1,2,3}:Finset (Fin 12)),∃ t∈({0,1,2,3}:Finset (Fin 12)),u=d+t) →
    (d∈middle 3 → d+3∉({0,1,2,3}:Finset _) → False) →
    (d+3∈middle 3 → d∉({0,1,2,3}:Finset _) → False) →
    (d=3 ∨ d+3=0) := by decide

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "G" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {m : ℕ} [instM : NeZero m] (hk : P.size=m)

def window (i : Fin m) : Finset (Fin M.diagram.m) := ({0,1,2,3}:Finset (Fin m)).image (vertex M P hk i)

include T in
private theorem placed (hm : M.diagram.m=30) (hb : M.diagram.B=16) (i : Fin m)
    (adj : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i 3)) :
    ∃ L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap G, Placed G (window M P hk i) L := by
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  let v:=vertex M P hk i
  obtain ⟨W,H⟩ := DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.sector M P hk i T hm hb 3 (by show 2 ≤ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) (by show 2 * (3 % m) ≤ m; rcases sz with rfl|rfl|rfl <;> omega) adj
  have inside (j : Fin m) (h : j∈({1,2}:Finset _)) : v j∈insideSites G W.C :=
    (H.inside j).mpr ((middle_three sz).symm ▸ h)
  have between : ({v 1,v 2}:Finset _)⊆insideSites G W.C := Finset.insert_subset_iff.mpr
    ⟨inside 1 (by simp),Finset.singleton_subset_iff.mpr (inside 2 (by simp))⟩
  have count : ({v 1,v 2}:Finset _).card=2 := Finset.card_pair ((vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by show 1 % m ≠ 2 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  have full := Finset.eq_of_subset_of_card_le between (W.small.trans_eq count.symm)
  have win (j : Fin m) (h : j∈({0,1,2,3}:Finset _)) : v j∈window M P hk i :=
    Finset.mem_image.mpr ⟨j,h,rfl⟩
  have base : ({W.C.p,W.C.s}:Finset _)={v 0,v 3} := (Finset.pair_comm _ _).trans (congrArg Subtype.val H.base)
  have ends : ({W.C.p,W.C.s}:Finset _)⊆window M P hk i := by
    rw [base]
    exact Finset.insert_subset_iff.mpr ⟨win 0 (by simp),Finset.singleton_subset_iff.mpr (win 3 (by simp))⟩
  refine place G W.C hb H.ownerSpan.1 H.ownerSpan.2 (count ▸ Finset.card_le_card between) ends ?_ ?_
  · intro f hf x xf xi
    by_cases p : x=W.C.p
    · exact ends (by simp [p])
    by_cases s : x=W.C.s
    · exact ends (by simp [s])
    have mem : x∈insideSites G W.C := Finset.mem_filter.mpr ⟨xi,p,s,f,hf,xf⟩
    rw [←full,Finset.mem_insert,Finset.mem_singleton] at mem
    exact mem.elim (fun e=>e.symm ▸ win 1 (by simp)) (fun e=>e.symm ▸ win 2 (by simp))
  · intro f p s
    by_contra external
    have touch : touch f W.base := Finset.insert_subset_iff.mpr ⟨s,Finset.singleton_subset_iff.mpr p⟩
    have core : W.base.val⊆Q G := Finset.insert_subset_iff.mpr ⟨W.C.s_inside,Finset.singleton_subset_iff.mpr W.C.p_inside⟩
    obtain ⟨t,e⟩ := exposed M P T.full W.base core f touch external
    exact DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.chord_off M P hk i sz 3 (by show 2 ≤ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) (by show 2 * (3 % m) ≤ m; rcases sz with rfl|rfl|rfl <;> omega) adj t (H.base ▸ e)

private theorem priced {U V : Finset (Fin D.m)} (L K : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap D)
    (A : Placed D U L) (B : Placed D V K) (dis : Disjoint U V) (zero : ears D=0) :
    DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Separate D L K := by
  have someSite (f : D.Face) : (f.val∩D.interiorSites).Nonempty := by
    by_contra empty
    have count := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
    have mem : f∈layer D (Q D) 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩
    exact Finset.notMem_empty f ((Finset.card_eq_zero.mp zero) ▸ mem)
  have outsideOther {U V : Finset (Fin D.m)} {L K : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap D}
      (A : Placed D U L) (B : Placed D V K) (h : Disjoint U V) {f : D.Face} (p : L.C.p∈f.val) :
      f∉K.fs D := fun hit=>Finset.disjoint_left.mp h (A.vertices (by simp)) (B.bound f hit _ p L.C.p_inside)
  have anyLeg (L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap D) : L.C.p∈L.leg.val ∨ L.C.s∈L.leg.val :=
    L.flank.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.1)
  have outsideLeg {U V : Finset (Fin D.m)} {L K : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap D}
      (A : Placed D U L) (B : Placed D V K) (h : Disjoint U V) : L.leg∉K.fs D := by
    rcases anyLeg L with hl|hl
    · exact outsideOther A B h hl
    · exact fun hit=>Finset.disjoint_left.mp h (A.vertices (by simp)) (B.bound _ hit _ hl L.C.s_inside)
  have noRoot (K L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap D) {U : Finset (Fin D.m)} (A : Placed D U L) : K.leg≠L.root :=
    fun e=>K.flank.elim (fun h=>out D K.i (A.rootCore (e ▸ h.1))) (fun h=>out D _ (A.rootCore (e ▸ h.2)))
  have union : Disjoint ({L.C.p,L.C.s}:Finset _) {K.C.p,K.C.s} := Finset.disjoint_left.mpr
    (fun _ ha hb=>Finset.disjoint_left.mp dis (A.vertices ha) (B.vertices hb))
  refine ⟨?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro f fl fk
    obtain ⟨x,xf⟩ := someSite f
    obtain ⟨xf,xi⟩ := Finset.mem_inter.mp xf
    exact Finset.disjoint_left.mp dis (A.bound f fl x xf xi) (B.bound f fk x xf xi)
  · intro eq
    have left : ({L.C.p,L.C.s}:Finset _)⊆K.root.val :=
      eq ▸ Finset.insert_subset_iff.mpr ⟨L.pr,Finset.singleton_subset_iff.mpr L.sr⟩
    have right : ({K.C.p,K.C.s}:Finset _)⊆K.root.val := Finset.insert_subset_iff.mpr ⟨K.pr,Finset.singleton_subset_iff.mpr K.sr⟩
    have impossible := Finset.card_le_card (Finset.union_subset left right)
    rw [Finset.card_union_of_disjoint union,Finset.card_pair L.C.middle.1,Finset.card_pair K.C.middle.1,K.root.card] at impossible
    omega
  · intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact fun h=>(Finset.mem_union.mp h).elim A.keepRoot (outsideOther A B dis L.pr)
    · exact fun h=>(Finset.mem_union.mp h).elim (outsideOther B A dis.symm K.pr) B.keepRoot
    · exact fun h=>(Finset.mem_union.mp h).elim A.keepLeg (outsideLeg A B dis)
    · exact fun h=>(Finset.mem_union.mp h).elim (outsideLeg B A dis.symm) B.keepLeg
  · intro f hf h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf h
    rcases hf with rfl|rfl
    · exact h.elim (noRoot L L A) (noRoot L K B)
    · exact h.elim (noRoot K L A) (noRoot K K B)

include T in
/-- Two original three-step chords on disjoint shell windows are physically
impossible, including all six possible widths of either owner arc. -/
theorem no_disjoint (hm : M.diagram.m=30) (hb : M.diagram.B=16) (i j : Fin m)
    (a : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i 3))
    (b : VoronoiAdjacent M.diagram.center (vertex M P hk j 0) (vertex M P hk j 3)) :
    ¬Disjoint (window M P hk i) (window M P hk j) := by
  intro dis
  obtain ⟨L,A⟩ := placed M P T hk hm hb i a
  obtain ⟨K,B⟩ := placed M P T hk hm hb j b
  exact DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.impossible G L K hm hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
    (priced G L K A B dis (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb))

abbrev Chord (i : Fin m) := VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i 3)

theorem of_faces (sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m) (i : Fin m) (faces : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Faces M P hk i 3) : Chord M P hk i := by
  let v:=vertex M P hk i
  have ne := (vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by show 0 % m ≠ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) : (0 : Fin m) ≠ 3)
  rcases faces with ⟨bad,_⟩|⟨_,h⟩
  · rcases sz with rfl|rfl|rfl <;> norm_num at bad
  · rcases h with ⟨_,f⟩|⟨f,_⟩
    · let g : M.diagram.Face:=⟨{v 0,v 2,v 3},f⟩
      exact Classification.NineShellEars.face_adjacent G g ne (by simp [g, v]) (by simp [g, v])
    · let g : M.diagram.Face:=⟨{v 0,v 1,v 3},f⟩
      exact Classification.NineShellEars.face_adjacent G g ne (by simp [g, v]) (by simp [g, v])

include T in
/-- Distinct genuine quadrilateral caps share precisely one shell endpoint.
Crossing bases are ruled out by propagation in the actual face filling. -/
theorem neighbors (hm : M.diagram.m=30) (hb : M.diagram.B=16) (i j : Fin m) (ne : i≠j)
    (a : Chord M P hk i) (b : Chord M P hk j) : j=i+3 ∨ i=j+3 := by
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  let shell:=Separator.SmallSide.site M P hk
  let q:=j-i
  have periodic (d : Fin m) : i+(q+d)=j+d := by dsimp only [q];abel
  obtain ⟨W,H⟩ := DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.sector M P hk i T hm hb 3 (by show 2 ≤ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) (by show 2 * (3 % m) ≤ m; rcases sz with rfl|rfl|rfl <;> omega) a
  let v:=vertex M P hk i
  have indexEq (d : Fin m) : v (q+d)=vertex M P hk j d := congrArg shell (periodic d)
  have corner : VoronoiAdjacent M.diagram.center (v q) (v (q+3)) := by
    have e:= indexEq 0
    rw [add_zero] at e
    rw [e,indexEq 3]
    exact b
  have noCross {l h : Fin m} (lmem : l∈middle (3:Fin m)) (hmem : h∉({0,1,2,3}:Finset _))
      (rod : VoronoiAdjacent M.diagram.center (v l) (v h)) : False := by
    have off : v h∉W.base.val := by
      rw [H.base]
      change v h∉({v 0,v 3}:Finset _)
      simp only [Finset.mem_insert,Finset.mem_singleton]
      intro eq;rcases eq with eq|eq <;> { rw [(vertex_inj M P hk i) eq] at hmem; exact hmem (by simp) }
    have inside:=neighbor_inside W ((H.inside l).mpr lmem) (Finset.mem_filter.mp (site_mem M P hk (i+h))).1 off rod
    have mid:=(H.inside h).mp inside
    exact hmem ((by rw [middle_three sz]; intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto : middle (3:Fin m)⊆({0,1,2,3}:Finset _)) mid)
  have overlap : ∃ u∈({0,1,2,3}:Finset (Fin m)),∃ t∈({0,1,2,3}:Finset (Fin m)), u=q+t := by
    have hit:= no_disjoint M P T hk hm hb i j a b
    by_contra! no
    apply hit
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,e⟩:=Finset.mem_image.mp hx
    obtain ⟨t,ht,f⟩:=Finset.mem_image.mp hy
    exact no u hu t ht ((vertex_inj M P hk i) ((e.trans f.symm).trans (indexEq t).symm))
  have all : ∀ d : Fin m, d≠0 →
      (∃ u∈({0,1,2,3}:Finset (Fin m)),∃ t∈({0,1,2,3}:Finset (Fin m)),u=d+t) →
      (d∈middle 3 → d+3∉({0,1,2,3}:Finset _) → False) →
      (d+3∈middle 3 → d∉({0,1,2,3}:Finset _) → False) →
      (d=3 ∨ d+3=0) := by
    rcases sz with rfl|rfl|rfl
    · rw [show instM = (inferInstance : NeZero 10) from rfl]; exact quad_all_10
    · rw [show instM = (inferInstance : NeZero 11) from rfl]; exact quad_all_11
    · rw [show instM = (inferInstance : NeZero 12) from rfl]; exact quad_all_12
  have pos : q≠0 := by intro z;have e:=periodic 0;exact ne (by simpa only [z,add_zero] using e)
  rcases all q pos overlap (fun l h=>noCross l h corner) (fun l h=>noCross l h corner.symm) with f|f
  · left;have e:=periodic 0;simpa only [add_zero,f] using e.symm
  · right;have e:=periodic 3;simpa only [f,add_zero] using e

include T in
/-- At seven SSS faces there are exactly two distinct three-step base chords.
Their two original four-shell windows meet at a single endpoint. -/
theorem seven_pair (hk : P.size=12) (hm : M.diagram.m=30) (hb : M.diagram.B=16) (caps : (shellTriangles G).card=7) :
    ∃ i : Fin 12, ∀ t : Fin 12, Chord M P hk t ↔ t=i ∨ t=i+3 := by
  obtain ⟨a,b,ne,fa,fb⟩ := DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.two_quads M P T hk hm hb caps
  have ca:=of_faces M P hk (Or.inr (Or.inr rfl)) a fa
  have cb:=of_faces M P hk (Or.inr (Or.inr rfl)) b fb
  have classify {i j : Fin 12} (eq : j=i+3) (ci : Chord M P hk i) (cj : Chord M P hk j) :
      ∀ t : Fin 12, Chord M P hk t ↔ t=i ∨ t=i+3 := by
    subst j
    intro t
    constructor
    · intro ct
      by_contra! bad
      obtain ⟨neq,neq'⟩:=bad
      have x:=neighbors M P T hk hm hb i t neq.symm ci ct
      have y:=neighbors M P T hk hm hb (i+3) t neq'.symm cj ct
      exact (show ∀ a t:Fin 12,t≠a → t≠a+3 → (t=a+3 ∨ a=t+3) →
        (t=(a+3)+3 ∨ a+3=t+3) → False by decide) i t neq neq' x y
    · rintro (rfl|rfl)
      · exact ci
      · exact cj
  rcases neighbors M P T hk hm hb a b ne ca cb with eq|eq
  · exact ⟨a,classify eq ca cb⟩
  · exact ⟨b,classify eq cb ca⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped Classical
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m}
variable (R : Ring D a x)

abbrev Fan (i : Fin R.K) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.Data D.center (fun f=>f∉collarSet R) (R.shell i)
  (R.shell (following R i)) (R.shell (previous R i))

theorem face_count (i : Fin R.K) (S : Fan R i) : S.length-1=(LongCells.SixPlain.Strips.Eleven.innerStar R i).card:=by
  have eq : Finset.univ.image S.face=LongCells.SixPlain.Strips.Eleven.innerStar R i:=by
    ext f
    constructor
    · intro member
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp member
      exact Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr (by rw [S.face_vertices];simp),S.face_allowed j⟩
    · intro member
      obtain ⟨inside,inner⟩:=Finset.mem_sdiff.mp member
      obtain ⟨j,rfl⟩:=S.face_complete f inner ((mem_star _ _).mp inside)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  rw [←eq,Finset.card_image_of_injective _ S.face.injective,Finset.card_univ,Fintype.card_fin]

variable {ρ : ℝ} (M : StrictModel ρ)

private theorem transport (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    ∀ (a : Fin M.diagram.B) (x : Fin M.diagram.m) (R : Ring M.diagram a x) (i : Fin R.K), Nonempty (Fan R i):=by
  intro a x R i
  obtain ⟨P,T⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hm hb
  choose atIndex shell step using DiskCovering.N30.Lower.B17.Base16.B16.SixWord.tip_edge M P T.full R
  have link (j : Fin R.K) : atIndex (following R j)=finRotate P.size (atIndex j):=
    P.vertex.injective ((shell _).trans (step j).symm)
  have before : atIndex (previous R i)=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P (atIndex i):=by
    apply (finRotate P.size).injective
    rw [←link,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]
    exact congrArg atIndex ((finRotate R.K).apply_symm_apply i)
  have same : (fun f : M.diagram.Face=>f.val⊆originalBlock M.root)=(fun f=>f∉collarSet R):=by
    funext f
    apply propext
    constructor
    · intro sub used
      have hi : f∈Classification.B17Profile.SeventeenProfile.layer M.diagram M.diagram.interiorSites 3:=Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by
          have sub' : f.val⊆M.diagram.interiorSites := by change f.val⊆interiorSites M.diagram.center; rwa [←T.full]
          rw [Finset.inter_eq_left.mpr sub',f.card]⟩
      have free : f∈Finset.univ\collarSet R:=(LongCells.SixPlain.Strips.Eleven.pure_faces R hm hb).symm ▸ hi
      exact (Finset.mem_sdiff.mp free).2 used
    · intro inside
      exact T.full.symm ▸ LongCells.SixPlain.Strips.Eleven.inner_vertices R hm hb inside
  have path:=DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T (atIndex i)
  change DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.Data _ (fun f=>f.val⊆originalBlock M.root) _ _ _ at path
  rw [same,←before,←link,shell,shell,shell] at path
  exact ⟨path⟩

/-- Every shell star of the actual six-rod limiting model is available with
all its original central witnesses in cyclic order, including stars that
meet one or both marked flanks. -/
theorem original (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    let G:=(Classification.MinimumStress.original M).val
    ∀ (a : Fin G.B) (x : Fin G.m) (R : Ring G a x) (s : Fin R.K),Nonempty (Fan R s):=by
  dsimp only
  rw [M.trace_initial]
  exact transport M hm hb

open Classification.MinimumStress Classification.FaceStressModel

/-- Every low unmarked site in the five remaining words has at least two
inner faces. The single-face certificates are charged to the true full star. -/
theorem at_least_two (hm : M.diagram.m = 30) (hb : M.diagram.B = 16)
    {w : Leg (Classification.MinimumStress.original M).val → ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    {C : MinimumCell M w} {h : C.band = .six} (two : C.inside = 2) (H : FullReadings M C h)
    (size : H.rim.K = 11) (rev : Bool) (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords)
    (s : Fin H.rim.K) (off : s ≠ H.rim.mark)
    (degree : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (Classification.MinimumStress.original M).val.center (H.rim.shell s)).card ≤ 5) :
    2 ≤ (LongCells.SixPlain.Strips.Eleven.innerStar H.rim s).card := by
  let j := (LongCells.SixPlain.Strips.Whole.tour H.rim rev).symm s
  have atS : LongCells.SixPlain.Strips.Whole.index H.rim rev j.val = s := by
    change LongCells.SixPlain.Strips.Whole.tour H.rim rev ⟨j.val % H.rim.K, _⟩ = s
    rw [show (⟨j.val % H.rim.K, _⟩ : Fin H.rim.K) = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
    exact (LongCells.SixPlain.Strips.Whole.tour H.rim rev).apply_symm_apply s
  have away : j.val ≠ 4 := by
    intro eq
    rw [eq,LongCells.SixPlain.Strips.Whole.mark_index] at atS
    exact off atS.symm
  obtain ⟨K,_⟩ := H.roots rev
  have low := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four (Classification.MinimumStress.original M).val.normalizedCover
    (Classification.MinimumStress.original M).val.prepared.private_points
    (H.rim.shell s) (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (H.rim.interior s))
  have pos := (LongCells.SixPlain.Strips.Eleven.inner_nonempty H.rim s).card_pos
  by_contra! short
  apply LongCells.SixPlain.Strips.Eleven.Supplement.Short.reject M H.rim K (M.trace_initial.symm ▸ hb) hm hb S A two size
    H.filling H.legs (j:=j.val) (d:=(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (Classification.MinimumStress.original M).val.center (H.rim.shell s)).card)
    (by have := j.isLt; omega) away ?_ (by omega) ?_ word
  · rw [atS]
  · rw [atS]
    omega

/-- The low centre in a surviving six-rod reading has a named fan of two
or three original inner faces. Its endpoints are the two original rim
neighbours, and its length fixes the true full degree of this very centre. -/
theorem low (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    {w : Leg (Classification.MinimumStress.original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (C : MinimumCell M w) (h : C.band=.six) (two : C.inside=2) :
    ∃ H : FullReadings M C h,H.rim.K=11 ∧ ∃ rev : Bool,LongCells.SixPlain.Strips.Whole.digits H.rim rev∈LongCells.SixPlain.Strips.Inside.finalWords ∧
      ∃ (s : Fin H.rim.K) (f : Fan H.rim s),s≠H.rim.mark ∧ 3≤f.length ∧ f.length≤4 ∧
        f.length-1+H.rim.count s+2=(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (Classification.MinimumStress.original M).val.center (H.rim.shell s)).card ∧
        (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (Classification.MinimumStress.original M).val.center (H.rim.shell s)).card≤5 := by
  obtain ⟨H,size,⟨dir,word,⟨s,off,degree⟩,_⟩,_⟩:=LongCells.SixPlain.Strips.Eleven.original M hm hb S A C h two
  obtain ⟨f⟩:=original M hm hb _ _ H.rim s
  have count:=LongCells.SixPlain.Strips.Eleven.inner_count H.rim (M.trace_initial.symm ▸ hb) s
  rw [←face_count H.rim s f] at count
  have inner := at_least_two M hm hb S A two H size dir word s off degree
  rw [← face_count H.rim s f] at inner
  exact ⟨H,size,dir,word,s,f,off,by omega,by omega,count,degree⟩

open LongCells.SixPlain.Strips.Eleven.Supplement

/-- The two orientations of each named original face in the shell fan.
In the unreversed rim reading the fan is traversed from its last endpoint. -/
theorem face_marks {a : Fin (Classification.MinimumStress.original M).val.B} {x : Fin (Classification.MinimumStress.original M).val.m}
    (R : Ring (Classification.MinimumStress.original M).val a x) (s : Fin R.K) (f : Fan R s)
    (i : Fin (f.length - 1)) :
    let l := f.vertex ⟨i.val, by have := i.isLt; omega⟩
    let r := f.vertex ⟨i.val + 1, by have := i.isLt; omega⟩
    LongCells.Double.Source.Mark (Classification.MinimumStress.original M).val false (f.face i) r (R.shell s) l ∧
      LongCells.Double.Source.Mark (Classification.MinimumStress.original M).val true (f.face i) l (R.shell s) r := by
  let j : Fin f.length := ⟨i.val, by have := i.isLt; omega⟩
  let k : Fin f.length := ⟨i.val + 1, by have := i.isLt; omega⟩
  have distinct : f.vertex k ≠ f.vertex j := by
    intro h
    have e := congrArg Fin.val (f.vertex.injective h)
    change i.val + 1 = i.val at e
    omega
  have third : f.vertex k ∈ (f.face i).val := by rw [f.face_vertices]; simp [k]
  have mark : LongCells.Double.Source.Mark (Classification.MinimumStress.original M).val false (f.face i)
      (R.shell s) (f.vertex j) (f.vertex k) :=
    ⟨f.face_direction i, third, f.vertex_ne k, distinct⟩
  exact ⟨LongCells.SixPlain.Strips.Windows.rotate_mark M (LongCells.SixPlain.Strips.Windows.rotate_mark M mark),
    ⟨f.face_direction i, third, distinct, f.vertex_ne k⟩⟩

/-- Only internal fan vertices are used to locate a chord to the marked
shell. The slot order agrees with the rotated certificate word. -/
def chartKind {s : Fin R.K} (f : Fan R s) (rev ear : Bool) (j d : ℕ) : Kind :=
  let vertices := List.ofFn (fun k => f.vertex k)
  let path := if rev then vertices else vertices.reverse
  if d = 4 ∨ f.length - 1 = 1 then .plain
  else if j = 3 ∨ j = 5 then (if ear then .adjacentEar else .adjacentNonEar)
  else if path[1]? = some (R.shell R.mark) then .chordFirst
  else if f.length - 1 = 3 ∧ path[2]? = some (R.shell R.mark) then .chordSecond
  else if ear then .disjointEar else .disjointNonEar

theorem chart_kind_mem {s : Fin R.K} (f : Fan R s) (rev ear : Bool) (j d : ℕ)
    (off : j ≠ 4) (degree : 4 ≤ d) (slot : j < R.K)
    (ident : LongCells.SixPlain.Strips.Whole.index R rev j = s)
    (count : f.length - 1 + R.count s + 2 = d) :
    chartKind R f rev ear j d ∈ shellKinds (LongCells.SixPlain.Strips.Whole.digits R rev) j d := by
  have digit := LongCells.SixPlain.Strips.Whole.slot_eq R rev slot
  rw [ident] at digit
  have low := f.length_ge_two
  have faces : d - (R.count s + 2) = f.length - 1 := by omega
  have valid : ¬ (j = 4 ∨ f.length - 1 = 0 ∨ R.count s = 0 ∧ f.length - 1 < 2) := by omega
  rw [shellKinds, digit, faces, ite_eq_right valid, chartKind]
  split_ifs <;> simp_all

/-- Real shell fans select a row of the bank on their own original word,
except for the three named adjacent non-ear cases sent to the Euler count. -/
theorem price_route {s : Fin R.K} (f : Fan R s) (rev ear : Bool)
    (eleven : R.K = 11) (word : LongCells.SixPlain.Strips.Whole.digits R rev ∈ LongCells.SixPlain.Strips.Inside.finalWords)
    (off : s ≠ R.mark) (small : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (R.shell s)).card ≤ 5)
    (hb : D.B = 16) :
    let j := ((LongCells.SixPlain.Strips.Whole.tour R rev).symm s).val
    let d := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (R.shell s)).card
    let k := chartKind R f rev ear j d
    Deferred (LongCells.SixPlain.Strips.Whole.digits R rev) j d k ∨
      ∃ i : Fin 125, Matches (chartAt i.val) (LongCells.SixPlain.Strips.Whole.digits R rev) j d k := by
  let pos := (LongCells.SixPlain.Strips.Whole.tour R rev).symm s
  change Deferred _ pos.val _ _ ∨ ∃ i : Fin 125, Matches (chartAt i.val) _ pos.val _ _
  have id : LongCells.SixPlain.Strips.Whole.index R rev pos.val = s := by
    change LongCells.SixPlain.Strips.Whole.tour R rev ⟨pos.val % R.K, _⟩ = s
    rw [show (⟨pos.val % R.K, _⟩ : Fin R.K) = pos from Fin.ext (Nat.mod_eq_of_lt pos.isLt)]
    exact (LongCells.SixPlain.Strips.Whole.tour R rev).apply_symm_apply s
  have away : pos.val ≠ 4 := by
    intro e
    rw [e, LongCells.SixPlain.Strips.Whole.mark_index] at id
    exact off id.symm
  have lo := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four D.normalizedCover D.prepared.private_points
    (R.shell s) (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (R.interior s))
  have count := LongCells.SixPlain.Strips.Eleven.inner_count R hb s
  rw [← face_count R s f] at count
  apply shell_row word (by have := pos.isLt; omega) (by omega)
  exact chart_kind_mem R f rev ear pos.val _ away lo pos.isLt id count

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end
