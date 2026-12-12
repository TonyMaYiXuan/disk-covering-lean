module

public import DiskCovering.N24.Lower.B16.InnerFaces
public import DiskCovering.N24.Lower.B16.FanPath
public import DiskCovering.N24.Lower.B16.RoutedIncidence
public import DiskCovering.N24.Lower.B16.CoreFamilies

@[expose] public section

namespace DiskCovering.N24.Lower.B16.FanExit
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.RoutedFans DiskCovering.N24.Lower.B16.RoutedIncidence DiskCovering.N24.Lower.B16.ProfileDirectory DiskCovering.N24.Lower.B16.CoreFamilies DiskCovering.N24.Lower.B16.OriginalRodLabels

private theorem combine (s t : Port) (r f : Bool) (i : Port) :
    DiskCovering.N24.Lower.B16.CyclicClock.owner s r (DiskCovering.N24.Lower.B16.CyclicClock.owner t f i)=
      DiskCovering.N24.Lower.B16.CyclicClock.owner (DiskCovering.N24.Lower.B16.CyclicClock.owner s r t) (xor r f) i := by
  apply Fin.ext
  cases r <;> cases f <;> simp [DiskCovering.N24.Lower.B16.CyclicClock.owner] <;> omega

def cut (a : Assignment) : Port := ⟨a.outer%16,by omega⟩

private theorem permute_owner (a : Assignment) (i : Port) :
    permute a i.val=(DiskCovering.N24.Lower.B16.CyclicClock.owner (cut a) a.flipped i).val := by
  have hi:=i.isLt
  cases hf : a.flipped <;> simp [permute,DiskCovering.N24.Lower.B16.CyclicClock.owner,cut,hf,hi] <;> omega

noncomputable def shellAction (a : Fin 14) : Fin 7 ≃ Fin 7 :=
  let move (i : Fin 7) : Fin 7 :=
    ⟨(a.val%7+(if a.val<7 then i.val else 7-i.val))%7,by omega⟩
  Equiv.ofBijective move (Finite.injective_iff_bijective.mp (by
    intro i j e
    apply Fin.ext
    have H:=congrArg Fin.val e
    dsimp only [move] at H
    by_cases flip : a.val<7 <;> simp only [flip,ite_true,ite_false] at H <;> omega))

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (hb : D.B=16) (C : ActualAnnulus D)

theorem terminal_exit (hu : D.rho≤comparisonRadius) {f p k a t} (fit : Fits f p k a t)
    (s : ℕ→Fin D.m) (base : Port) (rev : Bool)
    (owner : ∀ i : Port,s i.val=D.boundary.owner (DiskCovering.N24.Lower.B16.PathExclusion.port D hb (DiskCovering.N24.Lower.B16.CyclicClock.owner base rev i)))
    (deep : s 23=C.root.val)
    (read : ∀ tri∈full f p k,∃ g : D.Face,∀ j∈tri,s j∈g.val) : False := by
  classical
  obtain ⟨filler⟩:=DiskCovering.N24.Lower.B16.RoutedIncidence.filler D C
  obtain ⟨g,hg⟩:=choose_faces D t.rods (fun v=>s (permute a v)) filler (matching D fit s read)
  let shift:=DiskCovering.N24.Lower.B16.CyclicClock.owner base rev (cut a)
  let X : DiskCovering.N24.Lower.B16.DihedralTerminals.Match D hb t.rods shift (xor rev a.flipped) :=
    { sites:=fun v=>s (permute a v.val)
      faces:=g
      owners:=by
        intro i
        change s (permute a i.val)=_
        rw [permute_owner,owner,combine]
      incidence:=hg }
  cases t with
  | stress i =>
    apply DiskCovering.N24.Lower.B16.DihedralTerminals.stress D hb hu C i X
    simpa [X,permute] using deep
  | path i => exact DiskCovering.N24.Lower.B16.DihedralTerminals.path D hb hu i X
  | phase i => exact DiskCovering.N24.Lower.B16.DihedralPhase.phase D hb hu i X

/-- The zero-price branch consumes an actual graph at a specific offset.
A priced profile has no geometric offset obligation. -/
structure Placement (f : DiskCovering.N24.Lower.B16.Profile.Family) (p : DiskCovering.N24.Lower.B16.Profile.Row) where
  position : ℕ
  position_lt : position<width f p
  sites : ℕ→Fin D.m
  base : Port
  reversed : Bool
  owners : ∀ i : Port,sites i.val=D.boundary.owner (DiskCovering.N24.Lower.B16.PathExclusion.port D hb (DiskCovering.N24.Lower.B16.CyclicClock.owner base reversed i))
  root : sites 23=C.root.val
  faces : ∀ tri∈full f p position,∃ g : D.Face,∀ j∈tri,sites j∈g.val

noncomputable section

open scoped BigOperators Classical
open DiskCovering.N24.Lower.B16.FanCount DiskCovering.N24.Lower.B16.ShellFans DiskCovering.N24.Lower.B16.CapRows DiskCovering.N24.Lower.B16.CoreCatalogue

private theorem act_injective (a : Fin 14) : Function.Injective (act a) := by
  intro v w eq
  have h:=congrArg Fin.val eq
  apply Fin.ext
  by_cases va : v.val<7 <;> by_cases wa : w.val<7 <;> by_cases flip : a.val<7 <;>
    simp only [act,va,wa,flip,ite_true,ite_false] at h <;> omega

private theorem pattern_degree (i : Fin 12) (a : Fin 14) :
    ((pattern i a).filter (fun f=>(7:Fin 8)∈f)).card=DiskCovering.N24.Lower.B16.CoreFamilies.degree i := by
  have fixed : act a (7:Fin 8)=7 := by simp [act]
  have keeps (f : Finset (Fin 8)) : (7:Fin 8)∈f.image (act a) ↔ (7:Fin 8)∈f := by
    constructor
    · intro h
      obtain ⟨x,hx,e⟩:=Finset.mem_image.mp h
      exact (act_injective a (e.trans fixed.symm)) ▸ hx
    · intro h
      exact Finset.mem_image.mpr ⟨7,h,fixed⟩
  rw [transport,Finset.filter_image,Finset.card_image_of_injective _ (Finset.image_injective (act_injective a))]
  exact congrArg Finset.card (Finset.filter_congr (fun f _=>keeps f))

/-- Counting unordered faces of the labelled prototype at slot seven gives
the degree of the original deep site, including after a common reflection. -/
theorem classified_degree (L : DiskCovering.N24.Lower.B16.CoreLabels.Labels D C) {i : Fin 12} {a : Fin 14}
    (classified : (DiskCovering.N24.Lower.B16.CoreLabels.family D C L).image vertices=pattern i a) :
    DiskCovering.N24.Lower.B16.CoreFamilies.degree i=DiskCovering.N24.Lower.B16.CentralStarBudget.degree D C := by
  classical
  let enc (f : D.Face):=vertices (DiskCovering.N24.Lower.B16.CoreLabels.encoded D C L f)
  have source : L.site (7:Fin 8)=C.root.val := by
    have d:=L.deep 0
    change L.site (7:Fin 8)∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center at d
    simpa only [C.unique_deep,Finset.mem_singleton] using d
  have e (f : D.Face) (hf : f∈DiskCovering.N24.Lower.B16.CoreLabels.original D C) (v : Fin 8) :
      v∈enc f ↔ L.site v∈f.val := DiskCovering.N24.Lower.B16.CoreIncidence.occurs D C L hf v
  have inj : Set.InjOn enc (DiskCovering.N24.Lower.B16.CoreLabels.original D C : Set _) := by
    intro f hf g hg eq
    apply Subtype.ext
    ext v
    by_cases hv : v∈DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock C.root
    · let k:=DiskCovering.N24.Lower.B16.CoreLabels.index D C L v
      have recover : L.site k=v := DiskCovering.N24.Lower.B16.CoreLabels.recover D C L hv
      rw [←recover,←e f hf k,←e g hg k,eq]
    · exact ⟨fun h=>False.elim (hv ((Finset.mem_filter.mp hf).2 h)),
        fun h=>False.elim (hv ((Finset.mem_filter.mp hg).2 h))⟩
  have central : (DiskCovering.N24.Lower.B16.CoreLabels.original D C).image enc=pattern i a := by
    simpa only [DiskCovering.N24.Lower.B16.CoreLabels.family,Finset.image_image,enc,Function.comp_def] using classified
  have physical : (DiskCovering.N24.Lower.B16.CoreLabels.original D C).filter (fun f=>(7:Fin 8)∈enc f)=DiskCovering.N24.Lower.B16.CentralStarBudget.star D C := by
    ext f
    constructor
    · intro h
      obtain ⟨hf,hit⟩:=Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,source ▸ (e f hf 7).mp hit⟩
    · intro h
      have hf : f∈DiskCovering.N24.Lower.B16.CoreLabels.original D C:=DiskCovering.N24.Lower.B16.CentralStarBudget.star_sub D C h
      exact Finset.mem_filter.mpr ⟨hf,(e f hf 7).mpr (source.symm ▸ (Finset.mem_filter.mp h).2)⟩
  rw [←pattern_degree i a,←central,Finset.filter_image,Finset.card_image_of_injOn
    (inj.mono (Finset.filter_subset _ _)),physical,DiskCovering.N24.Lower.B16.CentralStarBudget.star_card]

/-- Count each ear at its own physical fan and original SOO position. -/
def fanEars (i : Fin C.rim.size) : ℕ :=
  ((Finset.univ : Finset (Fin (steps D C hb i))).filter (fun k=>physicalSpan D C hb ⟨i,k⟩=2)).card

theorem ear_partition_public :
    (∑ i,fanEars D hb C i)=(DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)).card := by
  rw [DiskCovering.N24.Lower.B16.CapBudget.ears,Finset.card_filter,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.card_filter _ _

private theorem fits_ofFn {n : ℕ} (t y : Fin n → ℕ) (h : ∀ i,y i≤t i) :
    fits (List.ofFn t) (List.ofFn y)=true := by
  induction n with
  | zero => simp [fits]
  | succ n ih =>
    have tail:=ih (fun i=>t i.succ) (fun i=>y i.succ) (fun i=>h i.succ)
    simpa only [List.ofFn_succ,fits,List.zip_cons_cons,List.all_cons,decide_eq_true (h 0),
      Bool.true_and] using tail

/-- The directory sees the two lists in precisely the same shell order. Any
single common renumbering of the seven shell sites preserves the totals. -/
theorem profile_counts (hR : R≤comparisonRadius)
    (short : ∀ p,physicalSpan D C hb p≤2) (order : Fin 7 ≃ Fin C.rim.size) :
    let t:=List.ofFn (fun i=>steps D C hb (order i))
    let y:=List.ofFn (fun i=>fanEars D hb C (order i))
    t.length=7 ∧ y.length=7 ∧ t.sum+y.sum=16 ∧ y.sum=(DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)).card ∧
      (∀ v∈t,1≤v) ∧ fits t y=true := by
  dsimp only
  have bounded (i : Fin C.rim.size) : fanEars D hb C i≤steps D C hb i := by
    simpa only [fanEars,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_le Finset.univ (fun k : Fin (steps D C hb i)=>physicalSpan D C hb ⟨i,k⟩=2))
  have calcSpan (p : Position D C hb) :
      physicalSpan D C hb p=1+(if physicalSpan D C hb p=2 then 1 else 0) := by
    have hp:=DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hR p
    have ls:=short p
    change (DiskCovering.N24.Lower.B16.OwnerSpans.span D C hb p).toNat≤2 at ls
    change (DiskCovering.N24.Lower.B16.OwnerSpans.span D C hb p).toNat=1+(if (DiskCovering.N24.Lower.B16.OwnerSpans.span D C hb p).toNat=2 then 1 else 0)
    split <;> omega
  have total:=physicalSpan_sum D C hb hR
  have rewriteSum : (∑ p,physicalSpan D C hb p)=
      (∑ i,steps D C hb i)+(DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)).card := by
    calc
      _ = ∑ p : Position D C hb, (1+(if physicalSpan D C hb p=2 then 1 else 0) : ℕ) :=
        Finset.sum_congr rfl (fun p _=>calcSpan p)
      _ = _ := by
        rw [Finset.sum_add_distrib,DiskCovering.N24.Lower.B16.CapBudget.ears,Finset.card_filter]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Position,
          Fintype.card_sigma,Fintype.card_fin,Nat.cast_id]
  rw [rewriteSum] at total
  have ts : (List.ofFn (fun i=>steps D C hb (order i))).sum=∑ i,steps D C hb i := by
    rw [List.sum_ofFn];exact order.sum_comp _
  have ys : (List.ofFn (fun i=>fanEars D hb C (order i))).sum=(DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)).card := by
    rw [List.sum_ofFn,←ear_partition_public D hb C];exact order.sum_comp _
  refine ⟨List.length_ofFn,List.length_ofFn,by rw [ts,ys];exact total,ys,?_,?_⟩
  · exact List.forall_mem_ofFn_iff.mpr (fun i=>steps_pos D C hb (order i))
  · exact fits_ofFn _ _ (fun i=>bounded (order i))

def shellOrder (a : Fin 14) : Fin 7 ≃ Fin C.rim.size :=
  (shellAction a).trans (finCongr C.size.symm)

theorem shellSlot (L : DiskCovering.N24.Lower.B16.CoreLabels.Labels D C) (a : Fin 14) (i : Fin 7) :
    L.site (act a (Fin.castAdd 1 i))=C.rim.vertex (shellOrder (D:=D) (C:=C) a i) := by
  have s:=DiskCovering.N24.Lower.B16.CoreLabels.shell_cast D C L C.size (shellAction a i)
  have e : act a (Fin.castAdd 1 i)=Fin.castAdd 1 (shellAction a i) := by
    apply Fin.ext
    simp only [act,Fin.val_castAdd,i.isLt,ite_true]
    rfl
  exact (congrArg L.site e).trans s

/-- Core, reflection, and both price coordinates read from one shell
enumeration. These data come entirely from the true fan and its cap bound. -/
structure Geometry where
  family : Fin 12
  labels : DiskCovering.N24.Lower.B16.CoreLabels.Labels D C
  action : Fin 14
  matched : (DiskCovering.N24.Lower.B16.CoreLabels.family D C labels).image vertices=
    (faces (source family)).image (fun f=>f.image (act action))
  short : ∀ p,physicalSpan D C hb p≤2
  earCount : (source family).ears=(DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)).card

theorem geometry (hR : R≤comparisonRadius)
    (rows : ∀ p,intercept (physicalSpan D C hb p)+DiskCovering.N24.Lower.B16.CapBudget.slope*sector D C hb p≤scalar D C hb p) :
    Nonempty (Geometry D hb C) := by
  obtain ⟨short,count,noFour,five⟩:=DiskCovering.N24.Lower.B16.CapRows.actual D C hb hR rows
  obtain ⟨L,i,a,eq,hits⟩:=DiskCovering.N24.Lower.B16.CoreFamilies.actual D C hR hb
  have degree:=classified_degree D C L eq
  rcases hits with four|many
  · exact False.elim (noFour (degree.symm.trans four))
  · let e : Fin 3:=⟨(DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)).card,by omega⟩
    obtain ⟨j,ears,matchFaces⟩:=many e (fun f=>five (degree.symm.trans f))
    exact ⟨⟨j,L,a,matchFaces,short,ears⟩⟩

def Geometry.counts (G : Geometry D hb C) :=
  List.ofFn (fun i=>steps D C hb (shellOrder (D:=D) (C:=C) G.action i))
def Geometry.earCounts (G : Geometry D hb C) :=
  List.ofFn (fun i=>fanEars D hb C (shellOrder (D:=D) (C:=C) G.action i))

def Geometry.site (G : Geometry D hb C) (i : DiskCovering.N24.Lower.B16.Profile.I) := G.labels.site (act G.action i)

theorem Geometry.injective (G : Geometry D hb C) : Function.Injective (DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G) :=
  G.labels.site.injective.comp (act_injective G.action)

theorem Geometry.interior (G : Geometry D hb C) (i : DiskCovering.N24.Lower.B16.Profile.I) :
    DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G i∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
  apply DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock_subset C.root
  rw [←G.labels.image]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (act G.action i))

theorem Geometry.coreFaces (G : Geometry D hb C) (g : DiskCovering.N24.Lower.B16.Profile.Face) (mem : g∈(source G.family).faces) :
    ∃ f∈DiskCovering.N24.Lower.B16.CoreLabels.original D C,∀ k∈onSites g,DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G k∈f.val := by
  have row : onSites g∈faces (source G.family) := List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,mem,rfl⟩)
  have mapped:=Finset.mem_image_of_mem (fun f : Finset (Fin 8)=>f.image (act G.action)) row
  rw [←G.matched] at mapped
  obtain ⟨t,ht,matchRow⟩:=Finset.mem_image.mp mapped
  obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
  refine ⟨f,hf,?_⟩
  intro k hk
  apply (DiskCovering.N24.Lower.B16.CoreIncidence.occurs D C G.labels hf (act G.action k)).mp
  change act G.action k∈vertices (DiskCovering.N24.Lower.B16.CoreLabels.encoded D C G.labels f)
  rw [matchRow]
  exact Finset.mem_image_of_mem _ hk

def edgeOrder (a : Fin 14) : Fin 7≃Fin C.rim.size :=
  (if a.val<7 then Equiv.refl _ else finRotate 7).trans (shellOrder (D:=D) (C:=C) a)

theorem shellMove (a : Fin 14) (i : Fin 7) :
    if a.val<7 then finRotate C.rim.size (shellOrder (D:=D) (C:=C) a i)=
      shellOrder (D:=D) (C:=C) a (finRotate 7 i)
    else finRotate C.rim.size (shellOrder (D:=D) (C:=C) a (finRotate 7 i))=
      shellOrder (D:=D) (C:=C) a i := by
  have val (j : Fin 7) : (shellOrder (D:=D) (C:=C) a j).val=
      (a.val%7+(if a.val<7 then j.val else 7-j.val))%7 := rfl
  split <;> rename_i h <;> apply Fin.ext <;>
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,val,C.size,h,ite_true,ite_false] <;>
    have hi:=i.isLt <;> have ha:=a.isLt <;> omega

theorem Geometry.rim_labels (G : Geometry D hb C) {g : DiskCovering.N24.Lower.B16.Profile.Face} {t : DiskCovering.N24.Lower.B16.Profile.Side} (m : t∈DiskCovering.N24.Lower.B16.Profile.sides g) :
    let j:=edgeOrder (D:=D) (C:=C) G.action (DiskCovering.N24.Lower.B16.InnerFaces.rootSide t)
    (C.rim.outsideFace j).val={DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G t.1,DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G t.2.1,C.rim.support j} := by
  let ord:=shellOrder (D:=D) (C:=C) G.action
  obtain ⟨_,a,b,adj⟩:=DiskCovering.N24.Lower.B16.InnerFaces.side_coords m
  let x : Fin 7:=⟨t.1.val,a⟩
  let y : Fin 7:=⟨t.2.1.val,b⟩
  have left : DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G t.1=C.rim.vertex (ord x) := by
    have eq : t.1=Fin.castAdd 1 x:=Fin.ext rfl
    exact (congrArg (DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G) eq).trans (shellSlot D C G.labels G.action x)
  have right : DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G t.2.1=C.rim.vertex (ord y) := by
    have eq : t.2.1=Fin.castAdd 1 y:=Fin.ext rfl
    exact (congrArg (DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G) eq).trans (shellSlot D C G.labels G.action y)
  have one (z w : Fin 7) (sw : finRotate 7 z=w) :
      let j:=edgeOrder (D:=D) (C:=C) G.action z
      (C.rim.outsideFace j).val={C.rim.vertex (ord z),C.rim.vertex (ord w),C.rim.support j} := by
    have motion:=shellMove (D:=D) (C:=C) G.action z
    by_cases forward : G.action.val<7
    · simp only [ite_eq_left forward,sw] at motion
      change (C.rim.outsideFace _).val=_
      rw [C.rim.outside_vertices]
      simp only [edgeOrder,forward,ite_true,Equiv.trans_apply,Equiv.refl_apply,motion,ord]
    · simp only [ite_eq_right forward,sw] at motion
      change (C.rim.outsideFace _).val=_
      rw [C.rim.outside_vertices]
      simp only [edgeOrder,forward,ite_false,Equiv.trans_apply,sw,motion,ord,Finset.insert_comm]
  by_cases f : (t.1.val+1)%7=t.2.1.val
  · have z : DiskCovering.N24.Lower.B16.InnerFaces.rootSide t=x:=Fin.ext (by simp only [DiskCovering.N24.Lower.B16.InnerFaces.rootSide,f,ite_true,Nat.mod_eq_of_lt a,x])
    have sw : finRotate 7 x=y:=Fin.ext (by rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];exact f)
    dsimp only
    rw [z,left,right]
    exact one x y sw
  · have z : DiskCovering.N24.Lower.B16.InnerFaces.rootSide t=y:=Fin.ext (by simp only [DiskCovering.N24.Lower.B16.InnerFaces.rootSide,f,ite_false,Nat.mod_eq_of_lt b,y])
    have sw : finRotate 7 y=x:=Fin.ext (by rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];exact adj.resolve_left f)
    dsimp only
    rw [z,left,right]
    exact (one y x sw).trans (Finset.insert_comm ..)

def Geometry.realFace (G : Geometry D hb C) (g : DiskCovering.N24.Lower.B16.Profile.Face) :=
  if h : g∈(source G.family).faces then Classical.choose (DiskCovering.N24.Lower.B16.FanExit.Geometry.coreFaces D hb C G g h)
  else C.rim.outsideFace ⟨0,by rw [C.size];decide⟩

theorem Geometry.realFace_spec (G : Geometry D hb C) {g : DiskCovering.N24.Lower.B16.Profile.Face} (m : g∈(source G.family).faces) :
    DiskCovering.N24.Lower.B16.FanExit.Geometry.realFace D hb C G g∈DiskCovering.N24.Lower.B16.CoreLabels.original D C ∧
    (DiskCovering.N24.Lower.B16.FanExit.Geometry.realFace D hb C G g).val=(onSites g).image (DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G) := by
  have h:=Classical.choose_spec (DiskCovering.N24.Lower.B16.FanExit.Geometry.coreFaces D hb C G g m)
  rw [DiskCovering.N24.Lower.B16.FanExit.Geometry.realFace,dite_eq_left m]
  refine ⟨h.1,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro v vm
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp vm
    exact h.2 k hk
  · obtain ⟨ab,bc⟩:=(DiskCovering.N24.Lower.B16.InnerFaces.shape_book G.family).2.2.1 g m
    rw [Finset.card_image_of_injective _ (DiskCovering.N24.Lower.B16.FanExit.Geometry.injective D hb C G),DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.card]
    simp [onSites,ab.ne,bc.ne,(ab.trans bc).ne]

/-- The labelled central list visits every actual CCP face once, and its
seven rim occurrences visit every actual exterior SSO face once, under the
same reflection as the fan counts. -/
theorem Geometry.faceRows (G : Geometry D hb C) :
    Nonempty (DiskCovering.N24.Lower.B16.InnerFaces.Rows D (DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G) C G.family) := by
  let site:=DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G
  let core:=DiskCovering.N24.Lower.B16.FanExit.Geometry.realFace D hb C G
  let perm:=edgeOrder (D:=D) (C:=C) G.action
  let rid (t : DiskCovering.N24.Lower.B16.Profile.Side):=perm (DiskCovering.N24.Lower.B16.InnerFaces.rootSide t)
  let L:=(source G.family).faces
  have facts:=DiskCovering.N24.Lower.B16.InnerFaces.shape_book G.family
  have spec:=fun g (h : g∈L)=>DiskCovering.N24.Lower.B16.FanExit.Geometry.realFace_spec D hb C G h
  have nodup : (L.map core).Nodup := by
    have eq : (L.map core).map Subtype.val=(L.map onSites).map (fun s=>s.image site) := by
      simp only [List.map_map]
      exact List.map_congr_left (fun g hg=>(spec g hg).2)
    apply List.Nodup.of_map Subtype.val
    rw [eq]
    exact facts.1.map (Finset.image_injective (DiskCovering.N24.Lower.B16.FanExit.Geometry.injective D hb C G))
  have enumerated : (L.map core).toFinset=DiskCovering.N24.Lower.B16.CentralStarBudget.patch D C := by
    apply Finset.eq_of_subset_of_card_le
    · intro f m
      obtain ⟨g,hm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp m)
      exact (spec g hm).1
    · rw [List.toFinset_card_of_nodup nodup,List.length_map]
      have n : (DiskCovering.N24.Lower.B16.CentralStarBudget.patch D C).card=7 := (DiskCovering.N24.Lower.B14.central_face_card _ _).trans C.face_count
      exact le_of_eq (n.trans facts.2.1.symm)
  refine ⟨⟨core,fun t=>C.rim.outsideFace (rid t),fun t=>C.rim.support (rid t),?_,
    (fun g _ t h=>DiskCovering.N24.Lower.B16.FanExit.Geometry.rim_labels D hb C G h),?_,?_,?_⟩⟩
  · intro g h
    simpa only [onSites,Finset.image_insert,Finset.image_singleton] using (spec g h).2
  · intro t k eq
    exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (DiskCovering.N24.Lower.B16.FanExit.Geometry.interior D hb C G k) (eq.symm ▸ C.rim.support_outer (rid t))
  · intro q
    simp only [←enumerated,List.sum_toFinset q nodup,List.map_map,Function.comp_def,L]
  · intro q
    let Q (i : Fin 7):=q (C.rim.outsideFace (perm i))
    have all:=(facts.2.2.2.map Q).sum_eq
    rw [List.map_map,←List.ofFn_eq_map,List.sum_ofFn] at all
    exact all.trans (perm.sum_comp (fun i=>q (C.rim.outsideFace i)))

def Geometry.reverse (G : Geometry D hb C) := decide (7≤G.action.val)

def Geometry.base (G : Geometry D hb C) : Port :=
  let i:=shellOrder (D:=D) (C:=C) G.action 0
  let j : Fin (steps D C hb i+1):=if DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse D hb C G then Fin.last _ else 0
  ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨DiskCovering.N24.Lower.B16.FanPath.node D C hb i j,DiskCovering.N24.Lower.B16.FanPath.node_boundary D C hb i j⟩).cast hb

def Geometry.address (G : Geometry D hb C) (n : ℕ) : Fin D.m :=
  if outer : n<16 then D.boundary.owner (DiskCovering.N24.Lower.B16.PathExclusion.port D hb
    (DiskCovering.N24.Lower.B16.CyclicClock.owner (DiskCovering.N24.Lower.B16.FanExit.Geometry.base D hb C G) (DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse D hb C G) ⟨n,outer⟩))
  else if inner : n<24 then DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G ⟨n-16,by omega⟩ else C.root.val

theorem innerAddress (G : Geometry D hb C) (k : DiskCovering.N24.Lower.B16.Profile.I) :
    DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G (16+k.val)=DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G k := by
  have lower : ¬16+k.val<16 := by omega
  have upper : 16+k.val<24 := by have := k.isLt; omega
  rw [DiskCovering.N24.Lower.B16.FanExit.Geometry.address,dite_eq_right lower,dite_eq_left upper]
  exact congrArg (DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G) (Fin.ext (by
    change 16 + k.val - 16 = k.val
    omega))

private theorem deepAddress (G : Geometry D hb C) : DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G 23=C.root.val := by
  rw [show 23=16+(7:DiskCovering.N24.Lower.B16.Profile.I).val by decide,innerAddress]
  have d:=G.labels.deep 0
  change G.labels.site (7:Fin 8)∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center at d
  rw [C.unique_deep,Finset.mem_singleton] at d
  simpa [DiskCovering.N24.Lower.B16.FanExit.Geometry.site,act] using d

def Geometry.selectedOffset (G : Geometry D hb C) : ℕ :=
  if h : (DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)).Nonempty then
    let e:=Classical.choose h
    if DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse D hb C G then steps D C hb e.1-1-e.2.val else e.2.val
  else 0


theorem Geometry.digits (G : Geometry D hb C) (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G)) (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) (i : Fin 7) :
    digit p.t i.val=steps D C hb (shellOrder (D:=D) (C:=C) G.action i) ∧
    digit p.y i.val=fanEars D hb C (shellOrder (D:=D) (C:=C) G.action i) := by
  let ord:=shellOrder (D:=D) (C:=C) G.action
  let t (j : Fin 7):=steps D C hb (ord j)
  let y (j : Fin 7):=fanEars D hb C (ord j)
  have total:=DiskCovering.N24.Lower.B16.FanCount.count D C hb hr
  have tsmall (j : Fin 7) : t j<17 := by
    have le:=Finset.single_le_sum (f:=steps D C hb) (fun v _=>Nat.zero_le (steps D C hb v)) (Finset.mem_univ (ord j))
    dsimp only [t];omega
  have ysmall (j : Fin 7) : y j<17 := by
    have b:=Finset.card_filter_le (Finset.univ : Finset (Fin (steps D C hb (ord j))))
      (fun k=>physicalSpan D C hb ⟨ord j,k⟩=2)
    change ((Finset.univ : Finset _).filter _).card<17
    simp only [Finset.card_univ,Fintype.card_fin] at b
    exact b.trans_lt (tsmall j)
  rw [pt,py]
  exact ⟨DiskCovering.N24.Lower.B16.OuterLedger.extract_digit t tsmall i,DiskCovering.N24.Lower.B16.OuterLedger.extract_digit y ysmall i⟩

theorem Geometry.offset_lt (G : Geometry D hb C) (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1)
    (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G)) (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) :
    DiskCovering.N24.Lower.B16.FanExit.Geometry.selectedOffset D hb C G<width (source G.family) p := by
  let E:=DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)
  let ord:=shellOrder (D:=D) (C:=C) G.action
  have num : E.card=(source G.family).ears:=G.earCount.symm
  have digits:=DiskCovering.N24.Lower.B16.FanExit.Geometry.digits D hb C G hr p pt py
  by_cases nonempty : E.Nonempty
  · let e:=Classical.choose nonempty
    have hE : e∈E:=Classical.choose_spec nonempty
    have cap : physicalSpan D C hb e=2:=(Finset.mem_filter.mp hE).2
    let i:=ord.symm e.1
    have first (j : Fin 7) : 0<digit p.y j.val ↔ j=i := by
      rw [(digits j).2,fanEars,Finset.card_pos]
      constructor
      · rintro ⟨k,hk⟩
        have eq : (⟨ord j,k⟩:DiskCovering.N24.Lower.B16.FanCount.Position D C hb)=e :=
          Finset.card_le_one.mp (num.trans_le one) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩) _ hE
        exact ord.injective ((congrArg Sigma.fst eq).trans (ord.apply_symm_apply e.1).symm)
      · rintro rfl
        have liftEar (z : Position D C hb) (hz : physicalSpan D C hb z = 2)
            (a : Fin C.rim.size) (ha : a = z.1) :
            ((Finset.univ : Finset (Fin (steps D C hb a))).filter
              (fun k => physicalSpan D C hb ⟨a,k⟩ = 2)).Nonempty := by
          obtain ⟨j,k⟩ := z
          change a = j at ha
          subst a
          exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
        exact liftEar e cap (ord i) (ord.apply_symm_apply _)
    have idx : earSite p=i.val := by
      let test:=fun n=>decide (0<digit p.y n)
      cases eq : (List.range 7).find? test with
      | none =>
        have neg:=(List.find?_eq_none.mp eq) i.val (List.mem_range.mpr i.isLt)
        exact False.elim (neg (decide_eq_true ((first i).mpr rfl)))
      | some j =>
        have jlim:=List.mem_range.mp (List.mem_of_find?_eq_some eq)
        have htest : test j = true := List.find?_some (p := test) eq
        have yes : 0 < digit p.y j := of_decide_eq_true htest
        have same:=congrArg Fin.val ((first ⟨j,jlim⟩).mp yes)
        change ((List.range 7).find? test).getD 7=i.val
        rw [eq]
        exact same
    have existsEar:=Finset.card_pos.mpr nonempty
    have pos : (source G.family).ears≠0:=by omega
    rw [width,ite_eq_right pos,idx,(digits i).1,ord.apply_symm_apply]
    change (if h : E.Nonempty then _ else 0)<steps D C hb e.1
    rw [dite_eq_left nonempty]
    change (if DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse D hb C G then steps D C hb e.1 - 1 - e.2.val
      else e.2.val) < steps D C hb e.1
    split <;> have := e.2.isLt <;> omega
  · have empty:=Finset.not_nonempty_iff_eq_empty.mp nonempty
    have z : (source G.family).ears=0:=by rw [←num,empty,Finset.card_empty]
    rw [DiskCovering.N24.Lower.B16.FanExit.Geometry.selectedOffset,dite_eq_right nonempty,width,ite_eq_left z]
    decide

/-- The only residual comparison concerns the exterior face rosters in
their common cyclic chart. All centre, shell, deep, and core identifications
are fixed by the classified actual fan. -/
def Geometry.aligned (G : Geometry D hb C) (p : DiskCovering.N24.Lower.B16.Profile.Row) : Prop :=
  let k:=DiskCovering.N24.Lower.B16.FanExit.Geometry.selectedOffset D hb C G
  ∀ i : Fin 7,∀ tri∈fanFaces p k i.val,
      tri.image (DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G)∈DiskCovering.N24.Lower.B16.FanPath.faces D C hb

theorem Geometry.placement (G : Geometry D hb C) (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1)
    (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G)) (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G))
    (aligned : DiskCovering.N24.Lower.B16.FanExit.Geometry.aligned D hb C G p) : Nonempty (Placement D hb C (source G.family) p) := by
  refine ⟨⟨DiskCovering.N24.Lower.B16.FanExit.Geometry.selectedOffset D hb C G,DiskCovering.N24.Lower.B16.FanExit.Geometry.offset_lt D hb C G hr p one pt py,DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G,
    DiskCovering.N24.Lower.B16.FanExit.Geometry.base D hb C G,DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse D hb C G,?_,deepAddress D hb C G,?_⟩⟩
  · intro i
    exact dite_eq_left i.isLt
  · intro t member
    rcases List.mem_append.mp (List.mem_toFinset.mp member) with central|fan
    · obtain ⟨g,hg,rfl⟩:=List.mem_map.mp central
      obtain ⟨f,_,mem⟩:=DiskCovering.N24.Lower.B16.FanExit.Geometry.coreFaces D hb C G g hg
      refine ⟨f,?_⟩
      intro j hj
      simp only [triple,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> rw [innerAddress]
      exacts [mem _ (Finset.mem_insert_self _ _),
        mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))]
    · obtain ⟨i,hi,hit⟩:=List.mem_flatMap.mp fan
      obtain ⟨f,face⟩:=DiskCovering.N24.Lower.B16.FanPath.actual D C hb hr (aligned ⟨i,List.mem_range.mp hi⟩ t hit)
      refine ⟨f,?_⟩
      intro j ht
      rw [face]
      exact Finset.mem_image_of_mem _ ht

end
end DiskCovering.N24.Lower.B16.FanExit
