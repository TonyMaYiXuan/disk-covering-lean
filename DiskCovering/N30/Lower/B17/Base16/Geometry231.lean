module

public import DiskCovering.N30.Lower.B16.K12.FourData
meta import DiskCovering.N30.Lower.B16.K12.FourData
meta import DiskCovering.N30.Lower.B17.Base16.Geometry228
public import DiskCovering.N30.Lower.B17.Base16.Geometry230
meta import DiskCovering.N30.Lower.B17.Base16.Geometry230
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {rev : Bool}

theorem low_at_flank (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) (s : Fin H.rim.K) (off : s≠H.rim.mark)
    (small : (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card≤5) :
    s=LongCells.SixPlain.Strips.Whole.index H.rim rev 3 ∨ s=LongCells.SixPlain.Strips.Whole.index H.rim rev 5 := by
  let j := (LongCells.SixPlain.Strips.Whole.tour H.rim rev).symm s
  have atS : LongCells.SixPlain.Strips.Whole.index H.rim rev j.val = s := by
    change LongCells.SixPlain.Strips.Whole.tour H.rim rev ⟨j.val % H.rim.K,_⟩ = s
    rw [show (⟨j.val % H.rim.K,_⟩ : Fin H.rim.K) = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
    exact (LongCells.SixPlain.Strips.Whole.tour H.rim rev).apply_symm_apply s
  have off4 : j.val≠4 := by intro eq; rw [eq,LongCells.SixPlain.Strips.Whole.mark_index] at atS; exact off atS.symm
  have floor := five_floor M hn hb S A two H hk word s off
  have degree := Nat.le_antisymm small floor
  by_cases j3 : j.val=3
  · exact Or.inl ((congrArg (LongCells.SixPlain.Strips.Whole.index H.rim rev) j3).symm.trans atS).symm
  by_cases j5 : j.val=5
  · exact Or.inr ((congrArg (LongCells.SixPlain.Strips.Whole.index H.rim rev) j5).symm.trans atS).symm
  have lim : j.val<11 := by have :=j.isLt; omega
  have width := (original_census M hn hb S A two H hk word).2.1 s off degree
  have digit := LongCells.SixPlain.Strips.Whole.slot_eq H.rim rev j.isLt
  rw [atS] at digit
  have pos : (LongCells.SixPlain.Strips.Whole.digits H.rim rev)[j.val]! ≠ 0 :=
    fun z => (LongCells.SixPlain.Strips.Eleven.Supplement.Separate.zero_adjacent word lim z).elim j3 j5
  have count := LongCells.SixPlain.Strips.Eleven.inner_count H.rim (M.trace_initial.symm ▸ hb) s
  obtain ⟨t⟩ := original M hn hb _ _ H.rim s
  rw [← face_count H.rim s t] at count
  exact (no_nonadjacent_double M hn hb S A two H hk word lim ⟨j3,off4,j5⟩ s atS t (by omega) degree).elim

/-- At most three true five-stars remain. They lie at the two adjacent
shell sites and at most one deep site. The inequality becomes an equality
for every non-ear core, and both adjacent shell sites then have degree five. -/
theorem adjacent_census (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) (T : LongCells.SixPlain.Strips.Inside.Sides M H.rim rev) :
    (LongCells.SixPlain.Strips.Eleven.atDegree H.rim 5).card ≤ 3 ∧ (T.left ≠ T.right →
      LongCells.SixPlain.Strips.Eleven.valence (D:=(Classification.MinimumStress.original M).val) (H.rim.shell H.rim.mark)=8 ∧
      (LongCells.SixPlain.Strips.Eleven.atDegree H.rim 5).card=3 ∧
      LongCells.SixPlain.Strips.Eleven.valence (D:=(Classification.MinimumStress.original M).val) (H.rim.shell (LongCells.SixPlain.Strips.Whole.index H.rim rev 3))=5 ∧
      LongCells.SixPlain.Strips.Eleven.valence (D:=(Classification.MinimumStress.original M).val) (H.rim.shell (LongCells.SixPlain.Strips.Whole.index H.rim rev 5))=5 ∧
      ∃ z ∈ deepSites (((Classification.MinimumStress.original M).val).center), LongCells.SixPlain.Strips.Eleven.valence (D:=(Classification.MinimumStress.original M).val) z=5 ∧ (z=T.y ∨ z=T.z)) := by
  let R := H.rim
  let left := R.shell (LongCells.SixPlain.Strips.Whole.index R rev 3)
  let right := R.shell (LongCells.SixPlain.Strips.Whole.index R rev 5)
  let deep := (deepSites (((Classification.MinimumStress.original M).val).center)).filter (fun u => LongCells.SixPlain.Strips.Eleven.valence (D:=(Classification.MinimumStress.original M).val) u=5)
  let possible := ({left,right} : Finset (Fin (((Classification.MinimumStress.original M).val).m))) ∪ deep
  have deepFew : deep.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    have ⟨pIn,pDegree⟩ := Finset.mem_filter.mp hp
    have ⟨qIn,qDegree⟩ := Finset.mem_filter.mp hq
    exact LongCells.SixPlain.Strips.Eleven.Deep.unique_deep_low M hn hb S A two H word T pIn qIn pDegree.le qDegree.le
  have pairCap : ({left,right}:Finset _).card ≤ 2 :=
    (Finset.card_insert_le left {right}).trans_eq (by simp)
  have number : possible.card ≤ 3 := by
    have bound := Finset.card_union_le ({left,right}:Finset _) deep
    change (({left,right}:Finset _)∪deep).card≤3
    omega
  have locations : LongCells.SixPlain.Strips.Eleven.atDegree R 5 ⊆ possible := by
    intro u hu
    obtain ⟨mem,degree⟩ := Finset.mem_filter.mp hu
    have ⟨off,inside⟩ := Finset.mem_erase.mp mem
    by_cases sh : u∈shellSites (((Classification.MinimumStress.original M).val).center)
    · rw [← R.shell_image] at sh
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp sh
      have away : s≠R.mark := fun eq => off (congrArg R.shell eq)
      rcases low_at_flank M hn hb S A two H hk word s away degree.le with s3 | s5
      · apply Finset.mem_union_left
        rw [s3]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_union_left
        rw [s5]; simp [right, R]
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inside,sh⟩,degree⟩)
  have low := (Finset.card_le_card locations).trans number
  refine ⟨low,?_⟩
  intro nonEar
  have d0 := (original_census M hn hb S A two H hk word).1
  have yz := (LongCells.SixPlain.Strips.Eleven.Deep.original M hn hb S A two H word T).1
  have hm : (((Classification.MinimumStress.original M).val).m)=30 := M.trace_initial.symm ▸ hn
  have b : (((Classification.MinimumStress.original M).val).B)=16 := M.trace_initial.symm ▸ hb
  have large := (LongCells.SixPlain.Strips.Eleven.three_faces M R hm b T.leftMark T.rightMark T.left_inner T.right_inner nonEar yz).1
  rw [LongCells.SixPlain.Strips.Whole.mark_index] at large
  have nc := LongCells.SixPlain.Strips.Eleven.inner_count R b R.mark
  rw [R.center] at nc
  have eq := LongCells.SixPlain.Strips.Eleven.euler_equality R hm b hk
    (by change 8≤(neighbors (((Classification.MinimumStress.original M).val).center) (R.shell R.mark)).card; omega)
    (by rw [show R = H.rim from rfl, d0, Finset.card_empty]) low
  have complete := Finset.eq_of_subset_of_card_le locations (by omega)
  have hLeft : left ∈ LongCells.SixPlain.Strips.Eleven.atDegree R 5 := by rw [complete]; exact Finset.mem_union_left _ (by simp)
  have hRight : right ∈ LongCells.SixPlain.Strips.Eleven.atDegree R 5 := by rw [complete]; exact Finset.mem_union_left _ (by simp)
  have nonempty : deep.Nonempty := by
    apply Finset.card_pos.mp
    have bound := Finset.card_union_le ({left,right}:Finset _) deep
    have tot : possible.card=3 := complete ▸ eq.2.1
    change (({left,right}:Finset _)∪deep).card=3 at tot
    omega
  obtain ⟨z,hz⟩ := nonempty
  obtain ⟨zd,z5⟩ := Finset.mem_filter.mp hz
  exact ⟨eq.1,eq.2.1,(Finset.mem_filter.mp hLeft).2,(Finset.mem_filter.mp hRight).2,
    z,zd,z5,((LongCells.SixPlain.Strips.Eleven.Deep.original M hn hb S A two H word T).2 z zd z5.le).2⟩

/-- The priced deep witness in the simultaneous Euler equality eliminates
three full non-ear words and identifies its side on the second surviving word. -/
theorem nonEar_words (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) (T : LongCells.SixPlain.Strips.Inside.Sides M H.rim rev)
    (nonEar : T.left≠T.right) :
    LongCells.SixPlain.Strips.Whole.digits H.rim rev=LongCells.SixPlain.Strips.Eleven.Supplement.Separate.exceptional₀ ∨
      LongCells.SixPlain.Strips.Whole.digits H.rim rev=LongCells.SixPlain.Strips.Eleven.Supplement.Separate.exceptional₁ ∧ T.z∈deepSites (((Classification.MinimumStress.original M).val).center) ∧
        (neighbors (((Classification.MinimumStress.original M).val).center) T.z).card=5 := by
  obtain ⟨_,_,_,_,z,deep,degree,side⟩ := (adjacent_census M hn hb S A two H hk word T).2 nonEar
  have avoid := (LongCells.SixPlain.Strips.Eleven.Deep.original_degree M hn hb S A two H word T deep degree.le).2
  rcases side with l | r
  · have allowed := LongCells.SixPlain.Strips.Eleven.Supplement.Separate.deep_word word false (avoid.1 l)
    exact Or.inl (allowed.resolve_right (fun h => by cases h.2))
  · rcases LongCells.SixPlain.Strips.Eleven.Supplement.Separate.deep_word word true (avoid.2 r) with first | last
    · exact Or.inl first
    · exact Or.inr ⟨last.1,r ▸ deep,r ▸ degree⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B17.Base16.B16.ElevenColors
noncomputable section

def boundary (A:Finset I) := Finset.univ.filter (fun i:I=>¬(i∈A ↔ i-1∈A))
def starts (A:Finset I) := Finset.univ.filter (fun i:I=>i∈A ∧ i-1∉A)
def arc (A:Finset I) : Prop := ∃s:I,s∈starts A ∧ ∀i:I,s+i∈A ↔ i.val<A.card

instance (A:Finset I) : Decidable (arc A):=by unfold arc;infer_instance

theorem cyclic (A:Finset I) (used:A.Nonempty) (proper:A≠Finset.univ)
    (few:(boundary A).card≤3) : arc A := by
  have checked : (Finset.univ:Finset I).powerset.checkAll (fun U=>decide
    (U.Nonempty → U≠Finset.univ → (boundary U).card≤3 → arc U))=true := by native_decide
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp checked A (Finset.mem_powerset.mpr (Finset.subset_univ _))) used proper few

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deep" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=16)
local notation "w" => paint M P T hk C hm hb

def run (d:Fin M.diagram.m) := Finset.univ.filter (fun i:I=>w i=d)
def jumps := Finset.univ.filter (fun i:I=>w i≠w (i-1))
def rims (x y z:Fin M.diagram.m) := (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x y∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x z)∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M y z

theorem colors {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z) (triangle:edgeCount D x y z=3) :
    (jumps M P T hk C hm hb).card=3 ∧
    (jumps M P T hk C hm hb).image (site M P hk)=rims M x y z ∧
    ∀d∈deep,arc (run M P T hk C hm hb d) := by
  classical
  let J:=jumps M P T hk C hm hb
  let V:=rims M x y z
  let siteAt:=site M P hk
  have inject : Function.Injective siteAt:=fun i j e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  have tri : VoronoiAdjacent M.diagram.center x y ∧ VoronoiAdjacent M.diagram.center x z ∧ VoronoiAdjacent M.diagram.center y z:=by
    unfold edgeCount at triangle
    split_ifs at triangle <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
  have dx : x∈deep:=by rw [H.names];simp
  have dy : y∈deep:=by rw [H.names];simp
  have dz : z∈deep:=by rw [H.names];simp
  have one {a b:Fin M.diagram.m} (a1:a∈deep) (b1:b∈deep) (ad:VoronoiAdjacent M.diagram.center a b) :
      (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M a b).card=1:=by
    have h:=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.port_count M H a1 b1 ad).1;rw [ite_eq_left triangle] at h;exact h
  have cap : V.card≤3:=by
    have s:=Finset.card_union_le (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x y) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x z)
    have u:=Finset.card_union_le (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x y∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x z) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M y z)
    rw [one dx dy tri.1,one dx dz tri.2.1] at s
    rw [one dy dz tri.2.2] at u
    change ((DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x y∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x z)∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M y z).card≤3
    omega
  have includeSites : J.image siteAt⊆V := by
    intro t ht
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
    have different:=(Finset.mem_filter.mp hi).2
    obtain ⟨_,first,last⟩:=transition M P T hk C hm hb i different
    have pick (j:I) : w j=x ∨ w j=y ∨ w j=z:=by
      simpa only [H.names,Finset.mem_insert,Finset.mem_singleton] using colored M P T hk C hm hb j
    have hit {a b:Fin M.diagram.m} (l:VoronoiAdjacent M.diagram.center a (siteAt i)) (r:VoronoiAdjacent M.diagram.center b (siteAt i)) :
        siteAt i∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M a b := Finset.mem_filter.mpr ⟨site_mem M P hk i,l,r⟩
    change siteAt i∈(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x y∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M x z)∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M y z
    simp only [Finset.mem_union]
    rcases pick i with fx|fy|fz <;> rcases pick (i-1) with gx|gy|gz
    all_goals first
      | exact (different (fx.trans gx.symm)).elim
      | exact (different (fy.trans gy.symm)).elim
      | exact (different (fz.trans gz.symm)).elim
      | exact Or.inl (Or.inl (hit (fx ▸ first) (gy ▸ last)))
      | exact Or.inl (Or.inl (hit (gx ▸ last) (fy ▸ first)))
      | exact Or.inl (Or.inr (hit (fx ▸ first) (gz ▸ last)))
      | exact Or.inl (Or.inr (hit (gx ▸ last) (fz ▸ first)))
      | exact Or.inr (hit (fy ▸ first) (gz ▸ last))
      | exact Or.inr (hit (gy ▸ last) (fz ▸ first))
  have size:=Finset.card_le_card includeSites
  rw [Finset.card_image_of_injective _ inject] at size
  have three : ((deepSites M.diagram.center).card)=3 := by rw [H.names];simp [H.distinct.1,H.distinct.2.1,H.distinct.2.2]
  have cycles (d:Fin M.diagram.m) (dd:d∈deep) : arc (run M P T hk C hm hb d) := by
    let A:=run M P T hk C hm hb d
    obtain ⟨i,hit⟩:=onto_triangle M P T hk C hm hb H triangle d dd
    have lost : ¬deep⊆{d}:=fun sub=>by have := Finset.card_le_card sub;rw [Finset.card_singleton,three] at this;omega
    obtain ⟨e,de,ed⟩:=Finset.not_subset.mp lost
    obtain ⟨j,eq⟩:=onto_triangle M P T hk C hm hb H triangle e de
    have notAll : A≠Finset.univ:=fun all=>ed (Finset.mem_singleton.mpr (eq.symm.trans
      (Finset.mem_filter.mp (show j∈A from all.symm ▸ Finset.mem_univ j)).2))
    have cut : boundary A⊆J:=by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun same=>?_⟩
      apply (Finset.mem_filter.mp ht).2
      simp only [A,run,Finset.mem_filter,Finset.mem_univ,true_and,same]
    exact cyclic A ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩ notAll
      ((Finset.card_le_card cut).trans (size.trans cap))
  have all : deep⊆J.image w:=by
    intro d dd
    obtain ⟨s,first,_⟩:=cycles d dd
    obtain ⟨yes,no⟩:=(Finset.mem_filter.mp first).2
    have hit:=(Finset.mem_filter.mp yes).2
    have switch : w s≠w (s-1):=fun eq=>no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans hit⟩)
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,switch⟩,hit⟩
  have low:=(Finset.card_le_card all).trans Finset.card_image_le
  rw [three] at low
  have eq : J.card=3:=by omega
  exact ⟨eq,Finset.eq_of_subset_of_card_le includeSites (by rw [Finset.card_image_of_injective _ inject,eq];exact cap),cycles⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenLocal
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Separator.SmallSide DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open B15.PositiveCells.FourCensus (graphAt)
abbrev I := Fin 10
abbrev J := Fin 4
abbrev Band := DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10

def endpoints (B:Finset Band) (i:I) := B.filter fun s=>s.1=i ∨ s.1+s.2=i

private def ordered (A:Finset I) : Bool := let B:=bands A
  decide (B.image Prod.fst=A → ∀i∈A,∃s∈B,∃u∈B,s.1+s.2=i ∧ u.1=i ∧ s≠u ∧ endpoints B i={s,u})

set_option maxRecDepth 100000 in
private theorem order_ok : (Finset.univ:Finset I).powerset.checkAll ordered=true := by native_decide

def adjacent (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (R:Finset J) (p:J) := R.filter (fun q=>graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) p q)

def acyclic (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (R:Finset J) : Prop :=
  ∀p∈R,∀q∈R,∀d∈R,graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) p q=true →
    graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) q d=true → graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) d p=false
instance (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (R:Finset J) : Decidable (acyclic t R) := by unfold acyclic;infer_instance

def Path (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (R:Finset J) (a b:J) (top:J) (order:J→J) : Prop :=
  order 0=a ∧ order top=b ∧ (Finset.univ.filter (fun i=>i≤top)).image order=R ∧
    (∀i j:J,i<j → j≤top → order i≠order j) ∧
    (∀i j:J,i≤top → j≤top → graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) (order i) (order j)=decide (i.val+1=j.val ∨ j.val+1=i.val)) ∧
    ((DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t).filter (fun e=>e.1∈R ∧ e.2∈R)).card=top.val
instance (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (R:Finset J) (a b top:J) (order:J→J) : Decidable (Path t R a b top order) := by
  unfold Path;infer_instance

set_option maxRecDepth 100000 in
private theorem walks : ∀(t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind)(R:Finset J)(a b:J),a∈R → b∈R → acyclic t R →
    (∀j∈R,(if a=j then 1 else 0)+(if b=j then 1 else 0)+(adjacent t R j).card=2) →
      ∃(k:J)(p:J→J),Path t R a b k p := by native_decide

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=10)
variable {t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind} {v:J ↪ Fin M.diagram.m} {C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk} {flip:Band→Bool}
variable (H:DiskCovering.N30.Lower.B17.Base16.B16.TenTable.Table M P hk t v C flip)

def sites (v : J ↪ Fin M.diagram.m) (i : I) : Finset J := by
  classical
  exact Finset.univ.filter (fun d : J => VoronoiAdjacent M.diagram.center (site M P hk i) (v d))

include H in
private theorem no_triangle (i:I) : acyclic t (sites M P hk v i) := by
  classical
  intro a ha b hb c hc ab bc
  cases ca:graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) c a
  · rfl
  · exfalso
    let s:=site M P hk i
    have sa:VoronoiAdjacent M.diagram.center s (v a):=(Finset.mem_filter.mp ha).2
    have sb:VoronoiAdjacent M.diagram.center s (v b):=(Finset.mem_filter.mp hb).2
    have sc:VoronoiAdjacent M.diagram.center s (v c):=(Finset.mem_filter.mp hc).2
    have A:=(H.geometry.adjacent a b).mpr ab
    have B:=(H.geometry.adjacent b c).mpr bc
    have E:=(H.geometry.adjacent c a).mpr ca
    let name:J→Fin M.diagram.m:=![s,v a,v b,v c]
    have adj (j k:J) (ne:j≠k) : VoronoiAdjacent M.diagram.center (name j) (name k) := by
      fin_cases j <;> fin_cases k <;> first
        | exact (ne rfl).elim | exact sa | exact sb | exact sc | exact sa.symm | exact sb.symm | exact sc.symm
        | exact A | exact B | exact E | exact A.symm | exact B.symm | exact E.symm
    let e:J ↪ Fin M.diagram.m:=⟨name,fun j k eq=>by by_contra ne;exact (adj j k ne).1 eq⟩
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.no_four_clique M.diagram.normalizedCover M.diagram.prepared.private_points e adj

include H in
private theorem other (i:I) (j:J) :
    (adjacent t (sites M P hk v i) j).image v=DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.other M (site M P hk i) (v j) := by
  classical
  ext d
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨r,g⟩:=Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨H.geometry.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (Finset.mem_filter.mp r).2,(H.geometry.adjacent j q).mpr g⟩
  · intro h
    obtain ⟨deep,sa,edge⟩:=Finset.mem_filter.mp h
    obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp (H.geometry.labels.symm ▸ deep)
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,sa⟩,(H.geometry.adjacent j q).mp edge⟩,rfl⟩

include H in
theorem route (i:I) (on:i∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) :
    ∃(l r:Band)(a b k:J)(p:J→J),
      l∈bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) ∧ r∈bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) ∧
      l.1+l.2=i ∧ r.1=i ∧ color M P hk C l=v a ∧ color M P hk C r=v b ∧
      Path t (sites M P hk v i) a b k p := by
  classical
  let A:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk
  let B:=bands A
  have hits:B.image Prod.fst=A := by
    change (bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).image Prod.fst=_
    rw [←all_bands M P hk C,Finset.image_image];exact C.starts
  have tested:=(Finset.checkAll_eq_true _ _).mp order_ok A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  obtain ⟨l,hl,r,hr,last,first,ne,ends⟩:=(of_decide_eq_true tested) hits i on
  have pick (u:Band) (hu:u∈B) (atEnd:u.1=i ∨ u.1+u.2=i) :
      ∃j∈sites M P hk v i,color M P hk C u=v j := by
    dsimp only [B, A] at hu
    obtain ⟨f,_,e⟩:=Finset.mem_image.mp ((all_bands M P hk C).symm ▸ hu)
    let R:=C.row f
    have de:=R.isDeep
    obtain ⟨j,_,dj⟩:=Finset.mem_image.mp (H.geometry.labels.symm ▸ de)
    have ds:(site M P hk i)≠R.deep:=fun h=>(Finset.mem_sdiff.mp de).2 (h ▸ site_mem M P hk i)
    have sha:site M P hk i∈f.val.val := by
      rw [R.labels]
      rcases atEnd with a|b
      · have s:R.start=i:=(congrArg Prod.fst e).trans a
        simp [Separator.SmallSide.vertex,s]
      · have s:R.start+R.gap=i:=(congrArg (fun z:Band=>z.1+z.2) e).trans b
        simp [Separator.SmallSide.vertex,s]
    have spoke:=Classification.NineShellEars.face_adjacent D f.val ds sha (by rw [R.labels];simp)
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dj.symm ▸ spoke⟩,by rw [←e,color_at];exact dj.symm⟩
  obtain ⟨a,am,la⟩:=pick l hl (Or.inr last)
  obtain ⟨b,bm,rb⟩:=pick r hr (Or.inl first)
  have localDegree (j:J) (jR:j∈sites M P hk v i) :
      (if a=j then 1 else 0)+(if b=j then 1 else 0)+(adjacent t (sites M P hk v i) j).card=2 := by
    have eq:=H.spokes i j (Finset.mem_filter.mp jR).2
    have incid:DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.incident M P hk C i (v j)=(endpoints B i).filter (fun u=>color M P hk C u=v j) := by
      ext u
      simp only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.incident,endpoints,B,A,Finset.mem_filter]
      exact ⟨fun ⟨h1,h2,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨h1,h2,h3⟩⟩
    have card:((endpoints B i).filter (fun u=>color M P hk C u=v j)).card=
        (if a=j then 1 else 0)+(if b=j then 1 else 0) := by
      rw [ends]
      by_cases x:a=j <;> by_cases y:b=j <;>
        simp only [Finset.filter_insert,Finset.filter_singleton,la,rb,v.injective.eq_iff,
          x,y,↓reduceIte,Finset.mem_singleton,ne,not_false_eq_true,Finset.notMem_empty,
          Finset.card_insert_of_notMem,Finset.card_singleton,Finset.card_empty]
    rw [incid,card,←other M P hk H i j,Finset.card_image_of_injective _ v.injective] at eq
    exact eq
  obtain ⟨k,p,path⟩:=walks t (sites M P hk v i) a b am bm (no_triangle M P hk H i) localDegree
  exact ⟨l,r,a,b,k,p,hl,hr,last,first,la,rb,path⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenLocal
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue
open scoped BigOperators
noncomputable section

abbrev Mdl := Fin 768
abbrev V := Fin 26
abbrev R := Fin 26
abbrev Edge := V×V

def data := DiskCovering.N30.Lower.B16.K12.TwelveFourData.rows.decode.getD #[]
def lookup := DiskCovering.N30.Lower.B16.K12.TwelveFourData.index.decode.getD #[]
def enc (m : Mdl) (i : R) := (data[26*m.val+i.val]?.getD 0).toNat
def corners (m : Mdl) (i : R) : V×V×V :=
  let k:=enc m i
  (⟨k%26,Nat.mod_lt _ (by decide)⟩,⟨(k/26)%26,Nat.mod_lt _ (by decide)⟩,⟨(k/676)%26,Nat.mod_lt _ (by decide)⟩)
def fset (m : Mdl) (i : R) :=
  let t:=corners m i;({t.1,t.2.1,t.2.2}:Finset V)
def embed (i : Z) : V := Fin.castAdd 12 i
def orig (m : Mdl) := (Finset.univ : Finset (Fin 14)).image (fun i=>fset m (embed i))
def head (i : Fin 4) : R := Fin.castAdd 22 i
def tail (i : Fin 22) : R := ⟨4+i.val,by omega⟩
def rim (j : I) : V := ⟨14+j.val,by omega⟩
def charge (m : Mdl) (i : Fin 22) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.Fee :=
  DiskCovering.N30.Lower.B16.K12.TwelveFourData.charges[(enc m (tail i))/17576]?.getD ⟨0,0,0,0,0,0⟩
def edge (a b : V) : Edge := (min a b,max a b)
def side (m : Mdl) (i : Fin 4) : Edge :=
  let t:=corners m (head i);edge t.2.1 t.2.2
def coeff (m : Mdl) (i : Fin 22) (e : Edge) : ℚ :=
  let t:=corners m (tail i);let w:=charge m i
  (if e=edge t.2.2 t.2.1 then w.x else 0)+(if e=edge t.1 t.2.2 then w.y else 0)+
    (if e=edge t.2.1 t.1 then w.z else 0)

set_option maxRecDepth 100000 in
theorem coefficients : ∀m:Mdl,∀e:Edge,
    (∑i:Fin 22,coeff m i e)=∑j:Fin 4,if e=side m j then (1/4:ℚ) else 0 := by native_decide

def localRows (m : Mdl) : Prop :=
  (∀j:Fin 4,(corners m (head j)).1=12) ∧
  (∀i:Fin 22,12∉fset m (tail i)) ∧
  (∀i:R,(fset m i).card=3) ∧
  (∀j:I,(corners m (rim j)).1=rim j ∧ fset m (rim j)={rim j,embed (shell j),embed (shell (j+1))}) ∧
  (∀i:Fin 22,(charge m i).a=(if 14≤(tail i).val then -0.664 else 0) ∧
    (charge m i).b=0 ∧ 0≤(charge m i).cap) ∧
  (∑i:Fin 22,(charge m i).cap)<24.31
instance (m : Mdl) : Decidable (localRows m) := by unfold localRows;infer_instance

theorem verified : ∀m:Mdl,localRows m := by native_decide

set_option maxRecDepth 100000 in
theorem allScalar : DiskCovering.N30.Lower.B16.K12.TwelveFourData.charges.all (fun w=>
    DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.tree w 32 true 0 3.1416 0 3.1416)=true := by native_decide

private theorem inData : ∀m:Mdl,∀i:Fin 22, (enc m (tail i))/17576<DiskCovering.N30.Lower.B16.K12.TwelveFourData.charges.size := by native_decide

theorem scalar (m : Mdl) (i : Fin 22) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.tree (charge m i) 32 true 0 3.1416 0 3.1416=true := by
  have h:=inData m i
  have q:=Array.all_eq_true.mp allScalar ((enc m (tail i))/17576) h
  simpa [charge,h] using q

def product (m : Mdl) (i : Fin 22) (d : Edge→ℝ) : ℝ :=
  let t:=corners m (tail i);let w:=charge m i
  (w.x:ℝ)*d (edge t.2.2 t.2.1)+(w.y:ℝ)*d (edge t.1 t.2.2)+(w.z:ℝ)*d (edge t.2.1 t.1)

/-- Every price on an internal rod cancels, leaving precisely one fourth of
each of the four sides of the original four-star. -/
theorem cancel (m : Mdl) (d : Edge→ℝ) :
    (∑i:Fin 22,product m i d)=(1/4:ℝ)*∑j:Fin 4,d (side m j) := by
  have one (i : Fin 22) : (∑e:Edge,(coeff m i e:ℝ)*d e)=product m i d := by
    simp only [coeff,product,Rat.cast_add,apply_ite (Rat.cast (K:=ℝ)),Rat.cast_zero,add_mul,
      ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  have other (e : Edge) : (∑i:Fin 22,(coeff m i e:ℝ))=∑j:Fin 4,if e=side m j then (1/4:ℝ) else 0 := by
    have h := congrArg (Rat.cast (K:=ℝ)) (coefficients m e)
    simp only [apply_ite (Rat.cast (K:=ℝ)),Rat.cast_sum,Rat.cast_div,Rat.cast_one,
      Rat.cast_ofNat,Rat.cast_zero] at h
    exact h
  simp_rw [←one]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,other,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [←Finset.mul_sum]

def shifted (s : I) (swap : Bool) (v : Z) : Z :=
  if h : v.val<12 then shell (s+⟨v.val,h⟩) else if swap then (if v=12 then 13 else 12) else v

def fourOK (A X : Finset I) (B : Finset Band) : Prop :=
  4≤12-A.card ∧ 12-A.card≤6 ∧ B.image Prod.fst=A ∧ (B.filter (fun s=>s.2.val=3)).card≤1 ∧
    (∀b∈B,∀t:I,owns b t=true → (t∈X ↔ b.1∈X)) ∧
    ((B.filter (fun b=>b.1∈X)).card=2 ∨ (B.filter (fun b=>b.1∉X)).card=2)

instance (A X : Finset I) (B : Finset Band) : Decidable (fourOK A X B) := by unfold fourOK;infer_instance

def flips (A : Finset I) (s l : I) := decide (((bands A).filter (fun b=>b.1∈sample s l)).card≠2)
def origin (A : Finset I) (s l : I) := if flips A s l then s+l else s
def idCode (A : Finset I) (s l : I) (f : Bool) :=
  let mask:=∑j∈A,2^(j-origin A s l).val
  (lookup[2*mask+(if f then 1 else 0)]?.getD 0).toNat

def chartOK (A : Finset I) (s l : I) (f : Bool) : Bool :=
  let k:=idCode A s l f
  let idx:=k-1
  if h : idx<768 then decide (0<k ∧ orig ⟨idx,h⟩=
    (raw A (sample s l) (fun _=>f)).image (Finset.image (fun j=>embed (shifted (-origin A s l) (flips A s l) j))))
  else false

def domainCheck (A : Finset I) : Bool := (Finset.univ : Finset I).checkAll (fun s=>(Finset.univ : Finset I).checkAll
  (fun l=>if fourOK A (sample s l) (bands A) then chartOK A s l false && chartOK A s l true else true))

set_option maxRecDepth 1000000 in
theorem total : (Finset.univ:Finset I).powerset.checkAll domainCheck=true := by native_decide

theorem chart (A : Finset I) (s l : I) (f : Bool) (ok : fourOK A (sample s l) (bands A)) :
    ∃m:Mdl,orig m=(raw A (sample s l) (fun _=>f)).image
      (Finset.image (fun j=>embed (shifted (-origin A s l) (flips A s l) j))) := by
  have all:=(Finset.checkAll_eq_true _ _).mp total A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  change (Finset.univ:Finset I).checkAll _=true at all
  have both:=(Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp all s (Finset.mem_univ _)) l (Finset.mem_univ _)
  rw [ite_eq_left ok,Bool.and_eq_true] at both
  have h : chartOK A s l f=true := by cases f;exact both.1;exact both.2
  dsimp only [chartOK] at h
  by_cases hh : idCode A s l f - 1 < 768
  · rw [dite_eq_left hh] at h
    exact ⟨_,(of_decide_eq_true h).2⟩
  · rw [dite_eq_right hh] at h
    contradiction

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels
end
