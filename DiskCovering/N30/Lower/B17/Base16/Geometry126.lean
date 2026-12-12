module

public import DiskCovering.N30.Lower.B17.Base16.Geometry037
public import DiskCovering.N30.Lower.B17.Base16.Geometry125
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) (a : Fin D.B)

theorem owner_next (i : ℕ) : VoronoiAdjacent D.center (owner D a i) (owner D a (i+1)):=by
  rw [owner,owner,path_step]
  exact ⟨D.boundary.neighbor_labels_ne (by have hh := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) (path D a i),
    D.boundary.switch (path D a i),(D.boundary.switch_cells (path D a i)).1,(D.boundary.switch_cells (path D a i)).2⟩

theorem owner_delta (hb : D.B=16) {i j : ℕ} (lo : i≤j) (hi : j≤5) :
    delta D (path D a i) (path D a j)=j-i:=by
  have ha:=a.isLt
  simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,hb] at ha ⊢
  omega

def ownerDiagonal (k i : ℕ) := i+2≤k ∧ VoronoiAdjacent D.center (owner D a i) (owner D a (i+2))

private theorem ear_face (k i : ℕ) (edge : ownerDiagonal D a k i) :
    ∃ f : D.Face, f.val={owner D a i,owner D a (i+1),owner D a (i+2)} ∧
      f∈Classification.B17Profile.SeventeenProfile.layer D (Classification.B17Profile.Outer.SeventeenProfile.Q D) 0:=by
  obtain ⟨f,h⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points
    (owner_next D a i) (owner_next D a (i+1)) edge.2.symm
  refine ⟨f,h,(Classification.B17Profile.Outer.SeventeenProfile.pure_iff D f).mp ?_⟩
  rw [IsOwnerFace,h]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩

theorem unique_diagonal {k i j : ℕ} (hb : D.B=16) (hk : k≤5)
    (few : Classification.B17Profile.Outer.SeventeenProfile.ears D≤1) (hi : ownerDiagonal D a k i) (hj : ownerDiagonal D a k j) : i=j:=by
  obtain ⟨f,ef,fi⟩:=ear_face D a k i hi
  obtain ⟨g,eg,gi⟩:=ear_face D a k j hj
  have fg : f=g:=Finset.card_le_one.mp few f fi g gi
  have both:=ef.symm.trans ((congrArg Subtype.val fg).trans eg)
  have first {u v : ℕ} (hu : u+2≤k) (hv : v+2≤k)
      (mem : owner D a u∈({owner D a v,owner D a (v+1),owner D a (v+2)} : Finset _)) : v≤u:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with e|e|e
    all_goals have eq:=owner_injective D hb (by omega : u<6) (by omega) e;omega
  have ij:=first hi.1 hj.1 (both ▸ Finset.mem_insert_self _ _)
  have ji:=first hj.1 hi.1 (both.symm ▸ Finset.mem_insert_self _ _)
  omega

structure Boundary (k : ℕ) where
  ear : Strip.Ear
  limit : ear=4 ∨ ear.val+2≤k
  read : ∀ i j : Vertex,i.val≤k → j.val≤k → (ownerWire ear i j=true ↔
    VoronoiAdjacent D.center (owner D a i.val) (owner D a j.val))

theorem owner_edges {k : ℕ} (hb : D.B=16) (hk : k≤5) (few : Classification.B17Profile.Outer.SeventeenProfile.ears D≤1) :
    Nonempty (Boundary D a k):=by
  obtain ⟨e,lim,mark⟩ : ∃ e : Strip.Ear,(e=4 ∨ e.val+2≤k) ∧
      ∀ q : ℕ,ownerDiagonal D a k q ↔ e.val<4 ∧ q=e.val:=by
    by_cases h : ∃t,ownerDiagonal D a k t
    · obtain ⟨t,ht⟩:=h
      have low:=ht.1
      refine ⟨⟨t,by omega⟩,Or.inr low,fun q=>⟨fun hq=>⟨by change t<4;omega,unique_diagonal D a hb hk few hq ht⟩,?_⟩⟩
      rintro ⟨_,rfl⟩
      exact ht
    · exact ⟨4,Or.inl rfl,fun q=>⟨fun yes=>(h ⟨q,yes⟩).elim,fun z=>False.elim ((by decide : ¬(4:ℕ)<4) z.1)⟩⟩
  refine ⟨⟨e,lim,?_⟩⟩
  have forward {i j : ℕ} (ij : i≤j) (jk : j≤k) : VoronoiAdjacent D.center (owner D a i) (owner D a j) ↔
      i+1=j ∨ (e.val<4 ∧ i=e.val ∧ j=e.val+2):=by
    constructor
    · intro h
      have step:=owner_steps_sixteen D hb (D.rho_lt.trans radius_lt_upperRadius) h
      rw [owner_delta D a hb ij (by omega)] at step
      rcases (show i+1=j ∨ i+2=j by omega) with next|next
      · exact Or.inl next
      · have hq:=(mark i).mp ⟨by omega,next.symm ▸ h⟩
        exact Or.inr ⟨hq.1,hq.2,by omega⟩
    · rintro (rfl|⟨el,ii,jj⟩)
      · exact owner_next D a i
      · have edge:=((mark i).mpr ⟨el,ii⟩).2
        rwa [show j=i+2 by omega]
  intro i j hi hj
  by_cases ij : i.val≤j.val
  · rw [forward ij hj]
    simp only [ownerWire,decide_eq_true_eq]
    omega
  · have sym : VoronoiAdjacent D.center (owner D a i.val) (owner D a j.val) ↔
        VoronoiAdjacent D.center (owner D a j.val) (owner D a i.val):=⟨fun h=>h.symm,fun h=>h.symm⟩
    rw [sym,forward (by omega : j.val ≤ i.val) hi]
    simp only [ownerWire,decide_eq_true_eq]
    omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell loadedPins minimum_anchors originalRuns unforced_exact)
open Root (radius)
open DiskCovering.Geometry.Basic (vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.MinimumWeights
open Classification.MinimumStress Classification.FaceStressModel B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} {m : ℕ}
variable (R : Ring D a x m)

def steps (i : Fin R.K) := offset R.mark i m (R.count i)
def siteAt (j : ℕ) := (finRotate R.K)^[j] R.mark
def walked (j : ℕ) := ∑k∈Finset.range j,steps R (siteAt R k)

theorem path_merge (o : Fin D.B) (p q : ℕ) : path D (path D o p) q=path D o (p+q):=by
  rw [Nat.add_comm p q,path,path,path,Function.iterate_add_apply]

theorem starting_at (j : ℕ) : R.base (siteAt R j)=path D a (walked R j):=by
  induction j with
  | zero=>simpa [siteAt,walked,path] using R.start
  | succ j ih=>
    have adj : siteAt R (j+1)=finRotate R.K (siteAt R j):=Function.iterate_succ_apply' _ _ _
    rw [adj,R.next,ih,path_merge]
    simp only [walked,Finset.sum_range_succ,steps]

theorem outside_offsets (s : Fin R.K) (h : s≠R.mark) (j : ℕ) : offset R.mark s m j=j:=by
  simp [offset,advance,h]

theorem step_count (side : m=1 ∨ m=2) (s : Fin R.K) :
    steps R s=R.count s+(if s=R.mark then 1 else 0):=by
  by_cases eq : s=R.mark
  · subst s
    rcases side with h|h <;> simp [steps,R.value,offset,advance,h,Finset.sum_range_succ]
  · simp only [steps,outside_offsets R s eq,ite_eq_right eq,add_zero]

theorem whole_walk (side : m=1 ∨ m=2) : walked R R.K=16:=by
  let E:=Equiv.ofBijective (rotateAt R.mark) (rotateAt_bijective R.mark)
  have moved:=E.sum_comp (steps R)
  change (∑i : Fin R.K,steps R (siteAt R i.val))=∑s,steps R s at moved
  rw [walked,←Fin.sum_univ_eq_sum_range,moved]
  simp_rw [step_count R side]
  simp [Finset.sum_add_distrib,R.mass]

theorem nonmarked (side : m=1 ∨ m=2) {s : Fin R.K} (off : s≠R.mark) (j : ℕ) (hj : j<R.count s) :
    ∃ k : ℕ,3≤k ∧ k<16 ∧ path D (R.base s) j=path D a k:=by
  obtain ⟨u,tag⟩:=(rotateAt_bijective R.mark).surjective s
  change siteAt R u.val=s at tag
  have pos : 0<u.val:=by
    by_contra! no
    have eq : u.val=0:=by omega
    rw [eq] at tag
    exact off tag.symm
  have mono {i j : ℕ} (h : i≤j) : walked R i≤walked R j:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) (fun v _ _=>Nat.zero_le _)
  have initial : walked R 1=3:=by
    simp [walked,siteAt,step_count R side,R.value]
  have first:=mono (show 1≤u.val from pos)
  rw [initial] at first
  have lo : 3≤walked R u.val:=first
  have end' : walked R u.val+R.count s=walked R (u.val+1):=by
    simp only [walked,Finset.sum_range_succ,tag,step_count R side s,ite_eq_right off,add_zero]
  have endBound:=mono (show u.val+1≤R.K from u.isLt)
  rw [whole_walk R side,←end'] at endBound
  refine ⟨walked R u.val+j,by omega,by omega,?_⟩
  rw [←tag,starting_at,path_merge]

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable (C : MinimumCell M w)

theorem unique_run (hb : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    originalRuns M w={DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.runName M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.asGap M C)}:=by
  let d:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.runName M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.asGap M C)
  have hit : d∈originalRuns M w:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.asGap M C,rfl,rfl⟩
  have one:=at_most_one_run M hb hn S A
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hit)
  simpa [d] using one

theorem positive_at (hb : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) {i : Fin (original M).val.B} (k : ℕ) (lo : 3≤k) (hi : k<16)
    (whereAt : i=path (original M).val ((original M).val.boundary.next C.first) k) :
    0<radialWeight (scaled M) w i:=by
  let D:=(original M).val
  have count : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  have last : i=afterPin M C.first (1+k):=by
    rw [whereAt,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary]
    change (finRotate D.B)^[k] ((finRotate D.B)^[1] C.first)=(finRotate D.B)^[1+k] C.first
    rw [Nat.add_comm 1 k,Function.iterate_add_apply]
  by_contra! no
  have miss : i∉loadedPins M w:=fun h=>no.not_gt (Finset.mem_filter.mp h).2
  have u:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,miss⟩
  rw [unforced_exact M S A,unique_run M C hb hn S A,Finset.singleton_biUnion] at u
  obtain ⟨j,jb,jp⟩:=Finset.mem_image.mp u
  change j∈Finset.Ico 1 (C.inside+2) at jb
  obtain ⟨lp,rp⟩:=Finset.mem_Ico.mp jb
  change afterPin M C.first j=i at jp
  rw [last] at jp
  by_cases seam : k=15
  · have around : afterPin M C.first (1+k)=C.first:=by
      apply Fin.ext
      rw [afterPin,finRotate_iterate_val,seam]
      rw [show (1+15 : ℕ)=((original M).val).B by exact count.symm,Nat.add_mod_right,Nat.mod_eq_of_lt C.first.isLt]
    rw [around] at jp
    have collision:=sweep_inj M C.first 16 count.ge (Finset.mem_range.mpr (by omega : j<16))
      (Finset.mem_range.mpr (by decide : 0<16)) jp
    omega
  · have collision:=sweep_inj M C.first 16 count.ge (Finset.mem_range.mpr (by omega : j<16))
      (Finset.mem_range.mpr (by omega : 1+k<16)) jp
    omega

/-- Every ordinary compressed port outside the marked fan has its two
adjacent original unit incidences and the reflected rod to its actual shell. -/
theorem original_rod (hb : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) {x : Fin (original M).val.m} {e : ℕ}
    (R : Ring (original M).val ((original M).val.boundary.next C.first) x e)
    (side : e=1 ∨ e=2) (s : Fin R.K) (off : s≠R.mark) (j : ℕ) (inRun : j<R.count s) :
    let D:=(original M).val
    let i:=path D (R.base s) j
    let p:=originalPin M i
    let u:=originalCenter M (D.boundary.owner i)
    let v:=originalCenter M (D.boundary.owner (D.boundary.next i))
    sqDist p u=(optimalRadius M.count)^2 ∧ sqDist p v=(optimalRadius M.count)^2 ∧
      sqDist (originalCenter M (R.shell s)) (v.1+u.1-p.1,v.2+u.2-p.2)≤(optimalRadius M.count)^2:=by
  let D:=(original M).val
  let i:=path D (R.base s) j
  let sh:=R.shell s
  let H:=S.pins.balanced
  have b16 : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  obtain ⟨k,lo,hi,read⟩:=nonmarked R side off j inRun
  have pos:=positive_at M C hb hn S A two k lo hi read
  have pin:=end_sides_of_unique M H i pos (by omega : 2≤D.B) (fun _ h=>A.injective h)
  obtain ⟨f,tags,_⟩:=R.soo s j inRun
  simp only [outside_offsets R s off] at tags
  have go : path D (R.base s) (j+1)=D.boundary.next i:=path_step D _ _
  rw [go] at tags
  have diff (v : Fin D.B) : sh≠D.boundary.owner v:=by
    intro eq
    have orig:=R.interior s
    change sh∈D.interiorSites at orig
    rw [eq] at orig
    exact Classification.B17Profile.Outer.SeventeenProfile.out D v orig
  have h:=cap_of_load M H i (by omega : 2≤D.B) (fun _ h=>A.injective h) pos f sh
    (by rw [tags];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (by rw [tags];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (by rw [tags];exact Finset.mem_insert_self _ _) (diff _) (diff _)
  let z:=scaled M
  let l:=z.c (D.boundary.owner i)
  let r:=z.c (D.boundary.owner (D.boundary.next i))
  let p:=z.q i
  let U:=optimalRadius M.count
  have lift (q : Point) (d : Point) : sqDist (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M q) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M d)=U^2*sqDist q d:=
    sqDist_scale _ _ _
  have ref : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M (r.1+l.1-p.1,r.2+l.2-p.2)=
      ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M r).1+(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M l).1-(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M p).1,
       (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M r).2+(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M l).2-(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world M p).2):=by
    dsimp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world,vsmul];exact Prod.ext (by ring) (by ring)
  have target:=mul_le_mul_of_nonneg_left h (sq_nonneg U)
  change U^2*sqDist (z.c sh) (r.1+l.1-p.1,r.2+l.2-p.2)≤U^2*1 at target
  rw [←lift,ref,mul_one] at target
  have endpoint (b : Bool) : sqDist (originalPin M i) (originalCenter M (site (.inr (i,b))))=U^2:=by
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world_pin,←DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world_site,lift]
    cases b
    · rw [pin.1,mul_one]
    · rw [pin.2.1,mul_one]
  exact ⟨endpoint false,endpoint true,by simpa only [r,l,p,z,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world_site,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.world_pin] using target⟩

def OrdinaryRods (w : Leg (original M).val→ℝ) : Prop:=
  ∀ (C : MinimumCell M w),C.inside=2 →
  ∀ (x : Fin (original M).val.m) (m : ℕ) (R : Ring (original M).val ((original M).val.boundary.next C.first) x m),
  m=1 ∨ m=2 → ∀s : Fin R.K,s≠R.mark → ∀j : ℕ,j<R.count s →
    let D:=(original M).val
    let i:=path D (R.base s) j
    let p:=originalPin M i
    let u:=originalCenter M (D.boundary.owner i)
    let v:=originalCenter M (D.boundary.owner (D.boundary.next i))
    sqDist p u=(optimalRadius M.count)^2 ∧ sqDist p v=(optimalRadius M.count)^2 ∧
      sqDist (originalCenter M (R.shell s)) (v.1+u.1-p.1,v.2+u.2-p.2)≤(optimalRadius M.count)^2

theorem rods {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hn : M.count≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ OrdinaryRods M w:=by
  obtain ⟨w,S,A⟩:=minimum_anchors M hb hn
  exact ⟨w,S,fun C two _ _ R=>original_rod M C hb hm S A two R⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart
open scoped BigOperators Classical
noncomputable section

def inward (z : Site→Point) (j : ℕ) : Point :=
  ((z (own j)).1+(z (own (j+1))).1-(z (pin (j+1))).1,
   (z (own j)).2+(z (own (j+1))).2-(z (pin (j+1))).2)

/-- Only the three nonroot switches, two flanking SSO triangles and the
seven-face complement depend on the position of the triple. -/
structure FanRows (k : ℕ) (z : Site→Point) (r : ℝ) : Prop where
  mirrors : ∀ j<3,sqDist (z (node 35)) (inward z (k+j))≤r^2
  before : ∀ i∈corners (left k),sqDist (z (node 38)) (z (node i))≤r^2
  after : ∀ i∈corners (right k),sqDist (z (node 39)) (z (node i))≤r^2
  budget : valuation z (cycle own)-((selected k).map (fun f=>4*LongCells.Double.LocalLedger.turn z f)).sum≤8*r^2*(35*(triCap:ℝ))

theorem mirrorValue (j : ℕ) (z : Site→Point) :
    valuation z (formRod (mirrorLeg j))=8*sqDist (z (node 35)) (inward z j) := by
  dsimp only [valuation];rw [formRod,incidence_value]
  simp [mirrorLeg,DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,sqDist,inward];ring

theorem det (f : Tri) (z : Site→Point) :
    valuation z (triangle f)=4*LongCells.Double.LocalLedger.turn z f := triangle_value z _ _ _

theorem rod_eq {z : Site→Point} {r : ℝ} {w : ℕ} {f : Tri}
    (real : ∀ i∈corners f,sqDist (z (node w)) (z (node i))=r^2)
    {v : Vec} (hit : v∈faceRods w f) : valuation z (formRod v)=8*r^2 := by
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hit
  rw [distVec,distance,real i hi]
  norm_num

theorem rod_le {z : Site→Point} {r : ℝ} {w : ℕ} {f : Tri}
    (real : ∀ i∈corners f,sqDist (z (node w)) (z (node i))≤r^2)
    {v : Vec} (hit : v∈faceRods w f) : valuation z (formRod v)≤8*r^2 := by
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hit
  rw [distVec,distance]
  exact mul_le_mul_of_nonneg_left (real i hi) (by norm_num)

theorem probedTurn {q : Tri} (mem : q∈cornersOfChain (four 0 32).chain) :
    TurnAt (four 0 32) q := by
  change q∈[(0,16,32),(16,32,18),(32,18,3)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨0,rfl,rfl,rfl⟩
  · exact ⟨1,rfl,rfl,rfl⟩
  · exact ⟨2,rfl,rfl,rfl⟩

theorem powerKind {p : ℕ×ℕ} (hp : p∈power) :
    (∃ i : Fin 16,p=(16+i.val,1)) ∨ PowerAt (four 0 32) p := by
  have all : power.all (fun p=>decide ((∃ i : Fin 16,p=(16+i.val,1)) ∨ PowerAt (four 0 32) p))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all p hp)

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r" => optimalRadius M.count

theorem pin_rod (hb : (((original M).val).B)=16) (a : Fin 16) (rev : Bool) (y : Site→Point)
    {p : ℕ×Vec} (mem : p∈pinRods)
    (costAt : ∀ j : Fin 16,j.val=p.1 → switchCost M (idx M hb a rev j)=r^2) :
    valuation (circleChart M hb a rev y) (formRod p.2)=8*r^2 := by
  obtain ⟨v,vr,list⟩:=List.mem_flatMap.mp mem
  let i : Fin 16:=⟨v,List.mem_range.mp vr⟩
  let z:=circleChart M hb a rev y
  have nodePin : node v=pin i.val := by simp [pin,i,Nat.mod_eq_of_lt (List.mem_range.mp vr)]
  have nodeOwner : node (16+v)=own i.val := by simp [own,i,Nat.mod_eq_of_lt (List.mem_range.mp vr)]
  have next : node ((v+1)%16)=pin (i+1).val := by change node ((v+1)%16)=node (((v+1)%16)%16);rw [Nat.mod_mod]
  have eq:=both_edges M hb a rev y i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at list
  rcases list with rfl|rfl
  · rw [distVec,distance,nodePin,nodeOwner,eq.1,costAt i rfl]
    norm_num
  · rw [distVec,distance,next,nodeOwner,eq.2,costAt (i+1) rfl]
    norm_num

theorem fixedPin (hb : (((original M).val).B)=16) (a : Fin 16) (rev : Bool) (y : Site→Point)
    (costAt : ∀ j : Fin 16,j≠1 → j≠2 → switchCost M (idx M hb a rev j)=r^2)
    {p : ℕ×Vec} (mem : p∈pinRods) (one : p.1≠1) (two : p.1≠2) :
    valuation (circleChart M hb a rev y) (formRod p.2)=8*r^2 := by
  apply pin_rod M hb a rev y mem
  intro j eq
  exact costAt j (fun h=>one (eq.symm.trans (congrArg Fin.val h))) (fun h=>two (eq.symm.trans (congrArg Fin.val h)))

/-- Both sides of a loose switch refer to the same original switch cost. -/
theorem looseTie (hb : (((original M).val).B)=16) (a : Fin 16) (rev : Bool) (y : Site→Point) {j : ℕ} (loose : j=1 ∨ j=2) :
    valuation (circleChart M hb a rev y) (tie j)=0 := by
  let z:=circleChart M hb a rev y
  rcases loose with rfl|rfl
  · let e:= (both_edges M hb a rev y (0:Fin 16)).2
    let f:= (both_edges M hb a rev y (1:Fin 16)).1
    rw [tie];dsimp only [valuation];rw [value_append,neg,value_scale]
    change valuation z (formRod (leg (pin 1) (own (1+15))))+(-1:ℤ)*valuation z (formRod (leg (pin 1) (own 1)))=0
    rw [distance,distance]
    change sqDist (z (pin 1)) (z (own 0))=switchCost M (idx M hb a rev 1) at e
    change sqDist (z (pin 1)) (z (own 1))=switchCost M (idx M hb a rev 1) at f
    change 8*sqDist (z (pin 1)) (z (own 0))+(-1:ℤ)*(8*sqDist (z (pin 1)) (z (own 1)))=0
    rw [e,f];ring
  · let e:= (both_edges M hb a rev y (1:Fin 16)).2
    let f:= (both_edges M hb a rev y (2:Fin 16)).1
    rw [tie];dsimp only [valuation];rw [value_append,neg,value_scale]
    change valuation z (formRod (leg (pin 2) (own (2+15))))+(-1:ℤ)*valuation z (formRod (leg (pin 2) (own 2)))=0
    rw [distance,distance]
    change sqDist (z (pin 2)) (z (own 1))=switchCost M (idx M hb a rev 2) at e
    change sqDist (z (pin 2)) (z (own 2))=switchCost M (idx M hb a rev 2) at f
    change 8*sqDist (z (pin 2)) (z (own 1))+(-1:ℤ)*(8*sqDist (z (pin 2)) (z (own 2)))=0
    rw [e,f];ring

def MeasuredExit {w : Leg ((original M).val)→ℝ} (hb : (((original M).val).B)=16) (C : MinimumCell M w) (ear kernel : (((original M).val).Face)) (rev : Bool) : Prop :=
  ∀ tail : Site→Point,∃ a y,
    let z:=circleChart M hb a rev y
    a=C.first.cast hb+(if rev then 3 else 0) ∧
    Wired M z (four 0 32) 34 [ear] [kernel] ∧
    (∀ F : Finset (((original M).val).Face),valuation z (cycle own)-8*∑ f∈F,B15.PositiveCells.OriginalRows.originalArea M f ≤
      8*((42-F.card:ℕ):ℝ)*(triCap:ℝ)*r^2) ∧
    (∀ v : Site,35≤v.val → circleChart M hb a rev y v=reflect rev (tail v)) ∧
    ∀ k,2≤k → k≤9 → ¬FanRows k (circleChart M hb a rev y) r

theorem mounted {w : Leg ((original M).val)→ℝ} {C : MinimumCell M w} {ear kernel : (((original M).val).Face)} {recv : Fin (((original M).val).m)}
    (hb : (((original M).val).B)=16) (rev : Bool) (H : Ready M hb C ear kernel recv rev) : MeasuredExit M hb C ear kernel rev := by
  intro tail
  obtain ⟨a,y,phase,further,_,_,_,_,wired,_,ringRows,_,_,tight,powerRows,turnRows,wall,residual,_⟩:=H tail
  let z:=circleChart M hb a rev y
  have cap : CapBill M (z:=z) 34 (16,17,18) ear := by
    have proof:=wired.capRows
    change List.Forall₂ _ [((16,17,18),34)] [ear] at proof
    exact (List.forall₂_cons.mp proof).1
  have root : RootBill M (z:=z) ⟨32,(16,18,33),17⟩ kernel := by
    have proof:=wired.rootRows
    change List.Forall₂ (RootBill M (z:=z)) [⟨32,(16,18,33),17⟩] [kernel] at proof
    exact (List.forall₂_cons.mp proof).1
  have ownPower (p : ℕ×ℕ) (mem : p∈power) : sqNorm (z (node p.1))+(p.2:ℝ)*r^2≤1 := by
    rcases powerKind mem with ⟨i,rfl⟩|path
    · have tag : node (16+i.val)=own i.val := by simp [own,Nat.mod_eq_of_lt i.isLt]
      simpa only [tag,Nat.cast_one,one_mul] using wall i
    · exact powerRows p path
  have reference : valuation z (formRod (distVec 0 16))=8*r^2 := by
    exact fixedPin M hb a rev y tight (p:=(0,distVec 0 16)) (by decide) (by decide) (by decide)
  have fixedEq (v : Vec) (hv : v∈fixed) : valuation z (formRod v)=8*r^2 := by
    rcases List.mem_append.mp hv with pin|kernelLeg
    · obtain ⟨p,h,rfl⟩:=List.mem_map.mp pin
      have ok:=List.mem_filter.mp h
      have lim : p.1≠1 ∧ p.1≠2:=of_decide_eq_true ok.2
      exact fixedPin M hb a rev y tight (List.mem_of_mem_drop ok.1) lim.1 lim.2
    · exact rod_eq root.rods kernelLeg
  have baseRod (v : Vec) (hv : v∈base) : Fits z r (chargeRod v) := by
    simp only [base,List.mem_append,List.mem_singleton,or_assoc] at hv
    rcases hv with pin|rootLeg|capLeg|rfl
    · obtain ⟨p,h,rfl⟩:=List.mem_map.mp pin
      exact boundary_bills z r (fun i=>(ringRows i).1) (fun i=>(ringRows i).2) _
        (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩))
    · simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
      change valuation z (formRod v)≤8*(0+r^2*1)
      simpa only [mul_one,zero_add] using (rod_eq root.rods rootLeg).le
    · simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
      change valuation z (formRod v)≤8*(0+r^2*1)
      simpa only [mul_one,zero_add] using rod_le cap.rods capLeg
    · simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
      change valuation z (formRod (LongCells.Double.Layout.mirror ⟨32,(16,18,33),17⟩))≤8*(0+r^2*1)
      rw [LongCells.Double.LocalLedger.image_mirror,mul_one,zero_add]
      exact mul_le_mul_of_nonneg_left root.mirrored (by norm_num)
  have allFaces : valuation z (cycle own)≤8*42*(triCap:ℝ)*r^2 := by
    have h:=residual (∅ : Finset (((original M).val).Face))
    simp only [Finset.sum_empty,Finset.card_empty,Nat.sub_zero,mul_zero,sub_zero] at h
    simpa using h
  refine ⟨a,y,phase,wired,residual,further,?_⟩
  intro k lo hi actual
  apply original_exit M hb a rev y k lo hi
  intro coupon mem
  change Fits z r coupon
  simp only [chargeList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  rcases mem with legsPaid|pins|radial|equal|bend|positive|rfl|rfl|rfl|rfl
  · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp legsPaid
    simp only [legs,List.mem_append,or_assoc] at hv
    rcases hv with original|mirror|before|after
    · exact baseRod v original
    · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp mirror
      simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
      change valuation z (formRod (mirrorLeg (k+j)))≤8*(0+r^2*1)
      rw [mirrorValue,mul_one,zero_add]
      exact mul_le_mul_of_nonneg_left (actual.mirrors j (List.mem_range.mp hj)) (by norm_num)
    · simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
      change valuation z (formRod v)≤8*(0+r^2*1)
      simpa only [zero_add,mul_one] using rod_le actual.before before
    · simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
      change valuation z (formRod v)≤8*(0+r^2*1)
      simpa only [zero_add,mul_one] using rod_le actual.after after
  · exact boundary_bills z r (fun i=>(ringRows i).1) (fun i=>(ringRows i).2) _ (List.mem_append_right _ pins)
  · obtain ⟨p,h,rfl⟩:=List.mem_map.mp radial
    simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    change valuation z (diag (node p.1)++neg (diag (pin 0)))≤8*(0+r^2*((-(p.2:ℚ):ℚ):ℝ))
    dsimp only [valuation];rw [value_append,neg,value_scale]
    change valuation z (diag (node p.1))+(-1:ℤ)*valuation z (diag (pin 0))≤8*(0+r^2*((-(p.2:ℚ):ℚ):ℝ))
    have r0 : sqNorm (z (pin 0))=1:=by simpa only [Fin.val_zero] using (ringRows 0).1
    rw [diagonal,diagonal,r0]
    push_cast
    nlinarith only [ownPower p h]
  · obtain ⟨v,h,rfl⟩:=List.mem_map.mp equal
    simp only [Fits,LongCells.Double.cost,↓reduceIte,Rat.cast_zero]
    change valuation z (formRod v++neg (formRod (distVec 0 16)))=8*(0+r^2*0)
    dsimp only [valuation];rw [value_append,neg,value_scale]
    change valuation z (formRod v)+(-1:ℤ)*valuation z (formRod (distVec 0 16))=8*(0+r^2*0)
    rw [reference,fixedEq v h]
    norm_num
  · obtain ⟨f,h,rfl⟩:=List.mem_map.mp bend
    simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    change valuation z (triangle f)≤8*(0+r^2*0)
    rw [det];linarith only [turnRows f (probedTurn h)]
  · obtain ⟨f,h,rfl⟩:=List.mem_map.mp positive
    have plus : 0≤LongCells.Double.LocalLedger.turn z f := by
      rcases List.mem_cons.mp h with eq|inRoot
      · subst f;exact cap.positive
      · exact root.positive f inRoot
    simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    change valuation z (neg (triangle f))≤8*(0+r^2*0)
    dsimp only [valuation];rw [neg,value_scale]
    change (-1:ℤ)*valuation z (triangle f)≤8*(0+r^2*0)
    rw [det];norm_num only [Int.cast_neg,Int.cast_one]
    linarith only [plus]
  · simp only [Fits,LongCells.Double.cost,↓reduceIte,Rat.cast_zero]
    change valuation z (tie 1)=8*(0+r^2*0)
    rw [looseTie M hb a rev y (Or.inl rfl)];ring
  · simp only [Fits,LongCells.Double.cost,↓reduceIte,Rat.cast_zero]
    change valuation z (tie 2)=8*(0+r^2*0)
    rw [looseTie M hb a rev y (Or.inr rfl)];ring
  · simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    change valuation z (cycle own)≤8*(0+r^2*((42*triCap:ℚ):ℝ))
    push_cast
    linarith only [allFaces]
  · simp only [Fits,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    change valuation z (cycle own++neg ((selected k).flatMap triangle))≤8*(0+r^2*((35*triCap:ℚ):ℝ))
    dsimp only [valuation];rw [value_append,neg,value_scale]
    change valuation z (cycle own)+(-1:ℤ)*valuation z ((selected k).flatMap triangle)≤8*(0+r^2*((35*triCap:ℚ):ℝ))
    rw [sum_value]
    simp only [det,Int.cast_neg,Int.cast_one,Rat.cast_mul,Rat.cast_ofNat]
    linarith only [actual.budget]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice
end
