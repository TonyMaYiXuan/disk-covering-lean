module

public import DiskCovering.N24.Lower.B14.LeafFaceCharge
public import DiskCovering.N24.Lower.B14.LeafRounding
public import DiskCovering.N24.Lower.B14.AnnularLabels
public import DiskCovering.N24.Lower.B14.LeafCoreFrames
public import DiskCovering.N24.Lower.B14.LeafLayoutPhysical
meta import DiskCovering.N24.Lower.B14.LeafFaceCharge
meta import DiskCovering.N24.Lower.B14.LeafCoreFrames
meta import DiskCovering.N24.Lower.B14.LeafLayoutPhysical

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafOriginalCore
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.LeafCoreFrame DiskCovering.N24.Lower.B14.LeafCore DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14.PlacedStress
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

theorem same_core (F : Frame) (ear : Bool) :
    DiskCovering.N24.Lower.B14.LeafLayouts.core (F.group ear)=DiskCovering.N24.Lower.B14.LeafLayouts.core (F.group false) ∧
    DiskCovering.N24.Lower.B14.LeafRoutes.root (F.group ear)=DiskCovering.N24.Lower.B14.LeafRoutes.root (F.group false) := by
  rcases F with ⟨i,rev,b⟩
  fin_cases i <;> cases ear <;> exact ⟨rfl,rfl⟩

def Named (hk : C.rim.size=8) (F : Frame) (site : Fin 24 ↪ Fin D.m) : Prop :=
  site 22=C.root.val ∧
    ∀ i : Fin 8,site ⟨14+i.val,by have := i.isLt; omega⟩=vertex D C hk (F.shell i)

theorem shell_injective (F : Frame) : Function.Injective F.shell := by
  intro i j eq
  have E := congrArg Fin.val eq
  have I := i.isLt
  have J := j.isLt
  have B := F.base.isLt
  apply Fin.ext
  cases dir : F.reflected <;> simp only [LeafCoreFrame.Frame.shell,dir,Bool.false_eq_true,ite_false,ite_true] at E <;> omega

/-- The four physical roles produce a single injection of all 24 labels.
The price variables 0 through 9 correspond, in order, to its last ten
sites, all of which are original interior sites. -/
theorem named_sites (hk : C.rim.size=8) (F : Frame) (P : Placement D C)
    (a : Fin D.m) (outside : a∈outerNonowners C) :
    ∃ site : Fin 24 ↪ Fin D.m,Named D C hk F site ∧
      (∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i)) ∧
      site 23=a ∧ (∀ j : Fin 10,site (Fin.natAdd 14 j)∈interiorSites D.center) := by
  obtain ⟨ain,aout⟩ := Finset.mem_sdiff.mp outside
  let A : Fin 14 ↪ Fin D.m := ⟨fun i=>D.boundary.owner (P.O i),D.owner_injective.comp P.O.injective⟩
  let B : Fin 8 ↪ Fin D.m := ⟨fun i=>vertex D C hk (F.shell i),by
    intro i j eq
    apply shell_injective F
    have same := congrArg Fin.val (C.rim.vertex.injective eq)
    exact Fin.ext same⟩
  have bs (i) : B i∈shellSites D.center :=
    (Finset.mem_inter.mp (C.rim.vertex_mem ((F.shell i).cast hk.symm))).2
  have bb (i) : B i∈originalBlock C.root :=
    (Finset.mem_inter.mp (C.rim.vertex_mem ((F.shell i).cast hk.symm))).1
  have ar : C.root.val≠a := fun e=>aout (e ▸ origin_mem C.root)
  let J : Fin 2 ↪ Fin D.m := ⟨fun i=>if i=0 then C.root.val else a,by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have J0 : J 0 = C.root.val := by
    change (if (0 : Fin 2) = 0 then C.root.val else a) = C.root.val
    exact ite_eq_left rfl
  have J1 : J 1 = a := by
    change (if (1 : Fin 2) = 0 then C.root.val else a) = a
    exact ite_eq_right (by decide)
  have sep (i j) : B i≠J j := by
    intro eq
    fin_cases j
    · have e : B i=C.root.val := eq.trans J0
      exact C.rootDeep (e ▸ bs i)
    · have e : B i=a := eq.trans J1
      exact aout (e ▸ bb i)
  let Q := DiskCovering.N24.Lower.B14.NoAttachment.appendSites B J sep
  have QJ (j : Fin 2) : Q (Fin.natAdd 8 j) = J j := by simp [Q,DiskCovering.N24.Lower.B14.NoAttachment.appendSites]
  have interior (j : Fin 10) : Q j∈interiorSites D.center := by
    refine Fin.addCases (m:=8) (n:=2) ?_ ?_ j
    · intro i; simpa [Q,DiskCovering.N24.Lower.B14.NoAttachment.appendSites] using originalBlock_subset C.root (bb i)
    · intro i
      rw [QJ]
      fin_cases i
      · exact J0.symm ▸ C.root.property
      · exact J1.symm ▸ ain
  have disjoint (i j) : A i≠Q j := fun eq=>mem_interiorSites.mp (interior j)
    (eq ▸ D.boundary.owner_boundary (P.O i))
  let site := DiskCovering.N24.Lower.B14.NoAttachment.appendSites A Q disjoint
  have tail (j : Fin 10) : site (Fin.natAdd 14 j)=Q j := by simp [site,DiskCovering.N24.Lower.B14.NoAttachment.appendSites]
  have root : site 22=C.root.val := by
    change site (Fin.natAdd 14 (Fin.natAdd 8 (0 : Fin 2)))=C.root.val
    exact (tail _).trans ((QJ _).trans J0)
  have leaf : site 23=a := by
    change site (Fin.natAdd 14 (Fin.natAdd 8 (1 : Fin 2)))=a
    exact (tail _).trans ((QJ _).trans J1)
  refine ⟨site,⟨root,?_⟩,?_,leaf,fun j=>(tail j).symm ▸ interior j⟩
  · intro i
    change site (Fin.natAdd 14 (Fin.castAdd 2 i))=B i
    rw [tail]; simp [Q,DiskCovering.N24.Lower.B14.NoAttachment.appendSites]
  · intro i
    change site (Fin.castAdd 10 i)=A i
    simp [site,DiskCovering.N24.Lower.B14.NoAttachment.appendSites]

def rootSlot (F : Frame) := (⟨DiskCovering.N24.Lower.B14.LeafRoutes.root (F.group false)%8,by omega⟩ : Fin 8)

/-- Both possible ear states use the same rooted core. The frame remembers
the actual shell phase and direction, the original root, and the realization
of every canonical central triangle under any embedding of those sites. -/
def Framed (hk : C.rim.size=8) (r : Fin C.rim.size) : Prop :=
  ∃ F : Frame,F.shell (rootSlot F)=r.cast hk ∧
    ∀ (site : Fin 24 ↪ Fin D.m),Named D C hk F site →
      ∀ (ear : Bool) (t : ℕ),t∈DiskCovering.N24.Lower.B14.LeafLayouts.core (F.group ear) → HasOriginalFace D site t

theorem actual (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8)
    (hd : (deepSites D.center).card=1) (r : Fin C.rim.size) : Framed D C hk r := by
  obtain ⟨f,g,_,off,fc,gc,ne,n,images⟩ := original_pairs D C hR hb hk hd
  let L := labels D C hk
  obtain ⟨F,bound⟩ := has_frame covered fc gc ne n (r.cast hk)
  obtain ⟨rt,rows⟩ := Bool.and_eq_true_iff.mp bound
  refine ⟨F,of_decide_eq_true rt,?_⟩
  intro site named ear t tm
  rw [(same_core F ear).1] at tm
  obtain ⟨ranges,H⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows t tm)
  obtain ⟨la,ab,bc,hi⟩ := of_decide_eq_true ranges
  let a : Fin 24 := ⟨t/576,by omega⟩
  let b : Fin 24 := ⟨t/24%24,by omega⟩
  let c : Fin 24 := ⟨t%24,by omega⟩
  have ab' : a<b := ab
  have bc' : b<c := bc
  have id : t=tripleCode a b c := by dsimp [a,b,c,tripleCode]; omega
  have name (v : Fin 24) (lo : 14≤v.val) (lt : v.val<22) (vocc : DiskCovering.N24.Lower.B14.LeafLayouts.has t v.val=true)
      (q : D.Face) (inc : decodedLabels F t=L q) : site v∈q.val := by
    let j : Fin 8 := ⟨v.val-14,by omega⟩
    have loc : 14+j.val=v.val := by dsimp [j]; omega
    have valEq : (⟨14+j.val,by have := j.isLt; omega⟩ : Fin 24)=v := Fin.ext loc
    have inside : F.shell j∈decodedLabels F t := Finset.mem_image.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,loc.symm ▸ vocc⟩,rfl⟩
    rw [inc] at inside
    have realSite : site v=vertex D C hk (F.shell j) := by simpa only [valEq] using named.2 j
    rw [realSite]; exact (Finset.mem_filter.mp inside).2
  have xa : DiskCovering.N24.Lower.B14.LeafLayouts.has t a.val=true := decide_eq_true (Or.inl rfl)
  have xb : DiskCovering.N24.Lower.B14.LeafLayouts.has t b.val=true := decide_eq_true (Or.inr (Or.inl rfl))
  have xc : DiskCovering.N24.Lower.B14.LeafLayouts.has t c.val=true := decide_eq_true (Or.inr (Or.inr rfl))
  have finish (u : D.Face) (ma : site a∈u.val) (mb : site b∈u.val) (mc : site c∈u.val) :
      HasOriginalFace D site t :=
    ⟨a,b,c,u,ab',bc',id,face_vertices_of_three D.normalizedCover u
      (site.injective.ne ab'.ne) (site.injective.ne (ab'.trans bc').ne) (site.injective.ne bc'.ne) ma mb mc⟩
  by_cases deep : t%24=22
  · rw [ite_eq_left deep] at H
    have m := of_decide_eq_true H
    rw [images] at m
    obtain ⟨u,um,e⟩ := Finset.mem_image.mp m
    have valEq : c=22 := Fin.ext deep
    have mc : site c∈u.val := by rw [valEq,named.1]; exact (Finset.mem_filter.mp um).2
    exact finish u (name a la (by dsimp [a]; omega) xa u e.symm)
      (name b (by dsimp [b]; omega) (by dsimp [b]; omega) xb u e.symm) mc
  · rw [ite_eq_right deep] at H
    have q : ∃ u : D.Face,decodedLabels F t=L u := by
      rcases of_decide_eq_true H with p|p
      · exact ⟨f,p⟩
      · exact ⟨g,p⟩
    obtain ⟨u,e⟩ := q
    exact finish u (name a la (by dsimp [a]; omega) xa u e)
      (name b (by dsimp [b]; omega) (by dsimp [b]; omega) xb u e)
      (name c (by dsimp [c]; omega) (by dsimp [c]; omega) xc u e)


/-- For a complete admissible fan description, the 2,936 residual keys
contradict its actual outer faces. Any remaining key identifies its price
row in the original indexed catalogue, with both fan code and cap preserved. -/
def PriceReading (hk : C.rim.size=8) (F : Frame) : Prop :=
  ∀ (ear : Bool) (w : List ℕ) (rr leaf cap left : ℕ),
    let g := F.group ear
    let code := DiskCovering.N24.Lower.B14.LeafDomain.fanCode (DiskCovering.N24.Lower.B14.LeafRoutes.root g) w rr leaf
    let sig := DiskCovering.N24.Lower.B14.LeafDomain.signature code cap
    w.length=7 → (∀ x∈w,1≤x ∧ x≤3) → rr≤1 → (leaf=2 ∨ leaf=3) → cap≤10 →
    DiskCovering.N24.Lower.B14.LeafDomain.allowed (DiskCovering.N24.Lower.B14.LeafRoutes.root g) (DiskCovering.N24.Lower.B14.LeafRoutes.ear g) w rr leaf cap=true →
    left<2 → left≤DiskCovering.N24.Lower.B14.LeafLayouts.fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g) →
    ∀ (P : Placement D C) (site : Fin 24 ↪ Fin D.m),Named D C hk F site →
      (∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i)) →
      (ear=false → ∀ t∈DiskCovering.N24.Lower.B14.LeafLayouts.outer (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left,HasOriginalFace D site t) →
      ∃ i : Fin (DiskCovering.N24.Lower.B14.LeafRoutes.table g).val.size,
        let q := (DiskCovering.N24.Lower.B14.LeafRoutes.table g).val.get i
        q.fanCode=code ∧ q.capId=cap ∧ leafCheck DiskCovering.N24.Lower.B14.Leaf.actual (q.toLeaf (DiskCovering.N24.Lower.B14.LeafRoutes.terms g))=true ∧
          DiskCovering.N24.Lower.B14.LeafRounding.Pays (q.toLeaf (DiskCovering.N24.Lower.B14.LeafRoutes.terms g)) ∧ DiskCovering.N24.Lower.B14.LeafFaceCharge.Prices D (q.toLeaf (DiskCovering.N24.Lower.B14.LeafRoutes.terms g))

private theorem missing_bounds : (List.finRange 40).all (fun g=>
    (DiskCovering.N24.Lower.B14.LeafRoutes.missed g).all (fun k=>decide (k<16777216 ∧ DiskCovering.N24.Lower.B14.LeafRoutes.ear g=0)))=true := by native_decide

theorem missed_bound (g : Fin 40) {sig : ℕ} (m : sig∈DiskCovering.N24.Lower.B14.LeafRoutes.missed g) : sig<16777216 :=
  (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp missing_bounds g (List.mem_finRange _)) sig m)).1

theorem group_ear (F : Frame) (ear : Bool) : DiskCovering.N24.Lower.B14.LeafRoutes.ear (F.group ear)=ear.toNat := by
  rcases F with ⟨i,rev,b⟩
  fin_cases i <;> cases ear <;> rfl

theorem actual_price (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8)
    (F : Frame) (faces : ∀ (site : Fin 24 ↪ Fin D.m),Named D C hk F site →
      ∀ (ear : Bool) (t : ℕ),t∈DiskCovering.N24.Lower.B14.LeafLayouts.core (F.group ear) → HasOriginalFace D site t) :
    PriceReading D C hk F := by
  intro ear w rr leaf cap left
  let g := F.group ear
  let code := DiskCovering.N24.Lower.B14.LeafDomain.fanCode (DiskCovering.N24.Lower.B14.LeafRoutes.root g) w rr leaf
  let sig := DiskCovering.N24.Lower.B14.LeafDomain.signature code cap
  dsimp only
  intro len small rs ls capbound legal lsmall lfit P site named own outer
  have member : sig∈DiskCovering.N24.Lower.B14.LeafDomain.keys (DiskCovering.N24.Lower.B14.LeafRoutes.root g) (DiskCovering.N24.Lower.B14.LeafRoutes.ear g) :=
    DiskCovering.N24.Lower.B14.LeafDomain.covers _ _ _ _ _ _ len small rs ls capbound legal
  rcases DiskCovering.N24.Lower.B14.LeafRoutes.all_profiles g member with ⟨i,hit⟩ | missing
  · let q := (DiskCovering.N24.Lower.B14.LeafRoutes.table g).val.get i
    have ok := (DiskCovering.N24.Lower.B14.LeafRoutes.table g).property i
    have facts := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    have cid : q.capId≤10 := facts.2
    change 16*q.fanCode+q.capId=16*code+cap at hit
    have accepted := DiskCovering.N24.Lower.B14.LeafRoutes.row_checked g i
    have fan_eq : q.fanCode = code := by omega
    have cap_eq : q.capId = cap := by omega
    exact ⟨i,fan_eq,cap_eq,accepted,DiskCovering.N24.Lower.B14.LeafRounding.pays _ accepted,DiskCovering.N24.Lower.B14.LeafFaceCharge.actual D hR accepted⟩
  · have M := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp missing_bounds g (List.mem_finRange _)) sig missing)
    have no : ear=false := by
      have eq := M.2
      rw [group_ear] at eq
      cases ear <;> simp_all
    obtain ⟨l,bound,G,S,L⟩ := find_layout missing M.1 lsmall lfit
    apply False.elim (refute_layout P site hR hb own l bound ?_)
    intro t belongs
    rw [G,S,L] at belongs
    rcases List.mem_append.mp belongs with core | out
    · exact faces site named ear t core
    · exact outer no t out

/-- The root frame selected from the actual two shell faces feeds both
the original core triangles and their admissible price or area exits. -/
def Completion (hk : C.rim.size=8) (r : Fin C.rim.size) (a : Fin D.m) : Prop :=
  ∃ F : Frame,F.shell (rootSlot F)=r.cast hk ∧
    (∀ (site : Fin 24 ↪ Fin D.m),Named D C hk F site →
      ∀ (ear : Bool) (t : ℕ),t∈DiskCovering.N24.Lower.B14.LeafLayouts.core (F.group ear) → HasOriginalFace D site t) ∧
    PriceReading D C hk F ∧
    ∀ P : Placement D C,∃ site : Fin 24 ↪ Fin D.m,Named D C hk F site ∧
      (∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i)) ∧
      site 23=a ∧ (∀ j : Fin 10,site (Fin.natAdd 14 j)∈interiorSites D.center)

theorem completion (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8)
    (hd : (deepSites D.center).card=1) (r : Fin C.rim.size)
    (a : Fin D.m) (outside : a∈outerNonowners C) : Completion D C hk r a := by
  obtain ⟨F,cut,triangles⟩ := actual D C hR hb hk hd r
  exact ⟨F,cut,triangles,actual_price D C hR hb hk F triangles,
    fun P=>named_sites D C hk F P a outside⟩

end
end DiskCovering.N24.Lower.B14.LeafOriginalCore
