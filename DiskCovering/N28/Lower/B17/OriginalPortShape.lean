module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut
public import DiskCovering.N28.Lower.B17.ClippedNinePorts.PortLinks
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment
public import DiskCovering.N28.Lower.B17.DeepChains
public import DiskCovering.N28.Lower.Classification.ActualWord

@[expose] public section

namespace DiskCovering.N28.Lower.B17.TwoDeep
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Rod.TwoLayerBoundaryCount
open B18.SingleDeep.Links (site near_of_adjacent)
open ClippedNinePorts.PortLinks
open scoped Classical
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

/-- A real shell ear tip needs at least two distinct outside owners. With a
zero advance there would be only one outside neighbor and its two shell sides. -/
theorem tip_positive {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y}) (hne : x≠y)
    (hQ : originalBlock A.root=interiorSites d) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (i : Fin 9) (ht : Tip A h9 i) :
    0<A.advance (Fin.cast h9.symm i) := by
  let v:=site A h9
  let j:=Fin.cast h9.symm i
  by_contra! zero
  change A.advance j≤0 at zero
  have h0 : A.advance j=0 := Nat.eq_zero_of_le_zero zero
  let t : Fin (A.advance j+1) := ⟨0,by omega⟩
  let w:=C.owner (A.ownerAt hQ j t)
  have vi := (Finset.mem_inter.mp (A.rim.vertex_mem j)).1
  have hvi : v i∉unitBoundaryCells d := mem_interiorSites.mp (originalBlock_subset A.root vi)
  have h4:=interior_degree_at_least_four A.diagram.normalized hp (v i) hvi
  have sub : neighbors d (v i) ⊆ {v (i-1),v (i+1),w} := by
    intro z hz
    have hadj:=mem_neighbors.mp hz
    by_cases hzB : z∈unitBoundaryCells d
    · obtain ⟨a,ha⟩:=(C.owner_range z).mp hzB
      obtain ⟨F,hiF,hzF⟩:=neighbor_has_face A.diagram.normalized hvi hz
      have ne : C.owner a≠A.rim.vertex j := by
        rw [ha]
        exact hadj.1.symm
      have member : C.owner a∈F.val := by simpa only [ha] using hzF
      have outside : ¬F.val⊆originalBlock A.root := fun h =>
        mem_interiorSites.mp (originalBlock_subset A.root (h member)) (C.owner_boundary a)
      let P:=A.star j
      obtain ⟨l,hl⟩ := Geometry.UnitDiskVoronoi.VoronoiStarCut.vertex_index P F outside hiF member ne
      have separate (v : Fin A.rim.size) : C.owner a≠A.rim.vertex v := by
        intro eq
        have interior:=originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem v)).1
        exact mem_interiorSites.mp interior (eq ▸ C.owner_boundary a)
      have positive : 0<l.val := by
        by_contra! bad
        have e : l=⟨0,by have h := P.length_ge_two; omega⟩ := by
          apply Fin.ext
          exact Nat.eq_zero_of_le_zero bad
        rw [e,P.first_eq] at hl
        exact separate _ hl.symm
      have before : l.val+1<P.length := by
        by_contra! bad
        have e : l=⟨P.length-1,(by have h := P.length_ge_two; omega)⟩ :=
          Fin.ext (by
            have hi : l.val<P.length := l.isLt
            change P.length≤l.val+1 at bad
            change l.val = P.length-1
            omega)
        rw [e,P.last_eq] at hl
        exact separate _ hl.symm
      let k : Fin (A.advance j+1) := ⟨l.val-1,by change l.val-1<P.length-3+1;omega⟩
      have slot : A.slot j k=l :=by apply Fin.ext;change l.val-1+1=l.val;omega
      have hk : A.ownerAt hQ j k=a := C.owner_injective
        ((A.ownerAt_eq hQ j k).trans ((congrArg P.vertex slot).trans hl))
      have kt : k=t := Fin.ext (by have := k.isLt; dsimp [t]; omega)
      have he : z=w := by unfold w; rw [←kt,hk,ha]
      simp [he]
    · have hmem : z∈originalBlock A.root := by rw [hQ]; exact mem_interiorSites.mpr hzB
      rcases label A h9 hd hmem with he|he|⟨k,hk⟩
      · subst z
        have no:=no_deep_at_tip A h9 hd hne hu hn hp ht
        have eq : i-1+1=i := sub_add_cancel i 1
        exact (no (by simpa only [eq] using symm hadj)).elim
      · subst z
        have no:=no_deep_at_tip A h9 (hd.trans (Finset.pair_comm _ _)) hne.symm hu hn hp ht
        have eq : i-1+1=i := sub_add_cancel i 1
        exact (no (by simpa only [eq] using symm hadj)).elim
      · rw [←hk] at hadj ⊢
        rcases near_of_adjacent A h9 hu hn hadj with e|e|e|e
        · simp [v,e]
        · have e' : k=i-1 := by rw [e]; simp
          simp [v,e']
        · have st : Starts A h9 i := by simpa only [Starts,←e] using hadj
          exact (disjoint_ears A h9 hp (i-1) ht (by simpa only [sub_add_cancel] using st)).elim
        · have st : Starts A h9 k := by simpa only [Starts,←e] using symm hadj
          have eq : k+1=i-1 :=
            (by decide +kernel : ∀ a b : Fin 9,a=b+2 → b+1=a-1) i k e
          exact (disjoint_ears A h9 hp k st (by simpa only [eq,Tip] using ht)).elim
  have hc := Finset.card_le_card sub
  have h3 : ({v (i-1),v (i+1),w}:Finset _).card≤3 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  omega

def retainedAdvance : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | g => g

/-- A word read in the current physical shell order matches the zero-tip
condition automatically. Tags 4,5,6 denote an observed clipped fan; an
unmarked zero is exactly a zero outside advance. -/
theorem physical_consistency {x y : Fin 28} {h9 : A.rim.size=9} (P : Ports A h9 x y)
    (hd : deepSites d={x,y}) (hne : x≠y) (hQ : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (w : List Nat) (hread : ∀ i : Fin 9,retainedAdvance (w.getD i.val 0)=A.advance (Fin.cast h9.symm i)) :
    consistent w (shapeOf (colour A (h9:=h9) x y) P.first P.second) := by
  intro i hi hzero
  have ht : colour A (h9:=h9) x y i=0 := by
    simpa only [shapeOf,tipMask,B18.K9.Shell.NineShell.Links.neighbor_maskOf,decide_eq_true_eq] using hi
  exact (Nat.ne_of_gt (tip_positive A h9 hd hne hQ hu hn hp i ((tip_colour A h9 hd hne hu hn hp i).mp ht)))
    (by simpa only [hzero,retainedAdvance] using (hread i).symm)

/-- The original row's two DDS endpoints and all its known ear and non-ear
labels come from this Voronoi diagram. No port predicate or area estimate
is supplied to the finite source lookup. -/
theorem original_price {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hQ : originalBlock A.root=interiorSites d) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (b : Bank) (hb : b∈banks)
    (hread : ∀ i : Fin 9,retainedAdvance (b.word.getD i.val 0)=A.advance (Fin.cast h9.symm i)) :
    ∃ P : Ports A h9 x y,Routed b.word (shapeOf (colour A (h9:=h9) x y) P.first P.second) := by
  obtain ⟨P⟩ := original_ports A h9 hd hne hu hn hp
  exact ⟨P,routed b hb _ (Ports.allowed_shape A P hd hne hu hn hp)
    (physical_consistency A P hd hne hQ hu hn hp b.word hread)⟩

theorem actual_price {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hQ : originalBlock A.root=interiorSites d) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (_hx : (neighbors d x).card≤8) (_hy : (neighbors d y).card≤8)
    (b : Bank) (hb : b∈banks)
    (hread : ∀ i : Fin 9,retainedAdvance (b.word.getD i.val 0)=A.advance (Fin.cast h9.symm i)) :
    ∃ P : Ports A h9 x y,Routed b.word (shapeOf (colour A (h9:=h9) x y) P.first P.second) :=
  original_price A h9 hd hne hQ hu hn hp b hb hread

theorem saturated17 {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9)
    (hd : deepSites d={x,y}) (hne : x≠y) : originalBlock A.root=interiorSites d := by
  let Q := originalBlock A.root
  have diff : Q \ shellSites d=deepSites d := by
    ext i
    simp only [Finset.mem_sdiff,deepSites]
    exact ⟨fun h=>⟨originalBlock_subset A.root h.1,h.2⟩,fun h=>⟨A.deep (Finset.mem_sdiff.mpr h),h.2⟩⟩
  have hq := Finset.card_sdiff_add_card_inter Q (shellSites d)
  rw [diff,hd,Finset.card_pair_eq_two_iff.mpr hne,←A.rim.size_eq_shell_card,h9] at hq
  have hi := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h17] at hi
  apply Finset.eq_of_subset_of_card_le (originalBlock_subset A.root)
  change (interiorSites d).card≤Q.card
  omega

include A in
theorem star_pays {x y : Fin 28} (hd : deepSites d={x,y}) (hu : σ<upperRadius) (hp : PrivateWitnesses d σ)
    (s : Shape) (hs : allowed s) (e : Entry) (hf : Fits e s)
    (degs : (leftDegree s=(neighbors d x).card ∧ rightDegree s=(neighbors d y).card) ∨
      (leftDegree s=(neighbors d y).card ∧ rightDegree s=(neighbors d x).card)) :
    ∃ center ∈ ({x,y}:Finset _),(e.debt:ℝ)/10000*σ^2 ≤ B16.LowDegree.DeepPayment.deficit d σ center := by
  have hdebt:=hf.1
  unfold loss at hdebt
  have hmax : e.debt≤max (degreeLoss (neighbors d x).card) (degreeLoss (neighbors d y).card) := by
    rcases degs with ⟨he,he'⟩|⟨he,he'⟩
    · simpa only [he,he'] using hdebt
    · simpa only [he,he',max_comm (degreeLoss (neighbors d y).card)] using hdebt
  obtain ⟨_,_,_,_,_,_,hleft,_,hright⟩:=hs
  obtain ⟨hx,hy⟩ : (neighbors d x).card≤9 ∧ (neighbors d y).card≤9 := by
    rcases degs with ⟨e,f⟩|⟨e,f⟩
    · exact ⟨e ▸ hleft,f ▸ hright⟩
    · exact ⟨f ▸ hright,e ▸ hleft⟩
  have bound (i : Fin 28) (hdi : i∈deepSites d) (hsize : (neighbors d i).card≤9)
      (hfee : e.debt≤degreeLoss (neighbors d i).card) :
      (e.debt:ℝ)/10000*σ^2≤B16.LowDegree.DeepPayment.deficit d σ i := by
    have hI:=mem_interiorSites.mp (Finset.mem_sdiff.mp hdi).1
    have hlow:=interior_degree_at_least_four A.diagram.normalized hp i hI
    have hr : σ<1/2 := hu.trans (by norm_num [upperRadius,upperRadiusQ])
    have paid:=DiskCovering.N28.Lower.B17.StarLoss.physical A.diagram.normalized hI hlow hsize
    have rate : degreeLoss (neighbors d i).card ≤ DiskCovering.N28.Lower.B17.StarLoss.units (neighbors d i).card := by
      generalize he : (neighbors d i).card=k at hlow hsize ⊢
      interval_cases k <;> decide
    have hfee' := hfee.trans rate
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by exact_mod_cast hfee') (by norm_num)) (sq_nonneg σ)).trans paid
  rcases le_max_iff.mp hmax with he|he
  · exact ⟨x,by simp,bound x (by rw [hd]; simp) hx he⟩
  · exact ⟨y,by simp,bound y (by rw [hd]; simp) hy he⟩

/-- Every paid deficit in the selected true source is provided by the actual
incident faces of one specific deep site. The radius is the physical radius
of this diagram and both matrix area caps are explicitly retained. -/
theorem actual_paid_price {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (b : Bank) (hb : b∈banks)
    (hread : ∀ i : Fin 9,retainedAdvance (b.word.getD i.val 0)=A.advance (Fin.cast h9.symm i)) :
    ∃ (P : Ports A h9 x y) (e : Entry), ∃ block∈DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks, ∃ r∈block.2.rows,
      Fits e (shapeOf (colour A (h9:=h9) x y) P.first P.second) ∧
      r.key=originalKey b.word e ∧ areaFits e r=true ∧
      (∀ z : DiskCovering.N28.Lower.Energy.Area.Network.Site → Point,¬ (∀ q∈r.charges,q.Physical z)) ∧
      ∃ center ∈ ({x,y}:Finset _),(e.debt:ℝ)/10000*σ^2 ≤ B16.LowDegree.DeepPayment.deficit d σ center := by
  obtain ⟨P,e,_,hf,block,hb',r,hr,hkey,_,hfits,hex⟩ :=
    original_price A h9 hd hne (saturated17 A h17 h9 hd hne) hu hn hp b hb hread
  refine ⟨P,e,block,hb',r,hr,hf,hkey,hfits,hex,?_⟩
  exact star_pays A hd hu hp _ (Ports.allowed_shape A P hd hne hu hn hp) e hf (Ports.true_degrees A P hd hne hu hn hp)

end
end DiskCovering.N28.Lower.B17.TwoDeep
