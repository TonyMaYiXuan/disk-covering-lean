module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Cone
public import DiskCovering.N30.Lower.B17.Base16.Geometry009
public import DiskCovering.N30.Lower.B17.Base16.Geometry016
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.B18.OriginalEarsCaps

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (IsolatedGap MinimumCell physical)
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.LocalBalance B15.PositiveCells
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

/-- Six through ten original gaps place the two anchor rays at least a right
angle apart. Their chord exceeds six normalized rod lengths. -/
theorem distant_pins (hb : M.diagram.B=16) (i : Fin (original M).val.B) (k : ℕ)
    (lo : 6≤k) (hi : k≤10) :
    6<length (vsub ((scaled M).q i) ((scaled M).q (afterPin M i k))) := by
  let D:=(original M).val
  let s:=scaled M
  have count : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  let A:=sweptArcs M i k
  have inj:=sweep_inj M i k (by change k≤D.B;omega)
  have size : A.card=k:=(Finset.card_image_of_injOn inj).trans (Finset.card_range _)
  have other : (Finset.univ\A).card≤10:=by
    have hB : (original M).val.B = 16 := count
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,size];omega
  have tariff (T : Finset (Fin D.B)) (hT : T.card≤10) :
      (∑ j∈T,assignedArc M j)≤7*Real.pi/10:=by
    have each (j : Fin D.B) : assignedArc M j≤7*Real.pi/100:=by linarith only [(common_gap_bound M j).2,Real.pi_pos]
    have sum:=Finset.sum_le_sum (s:=T) (fun j _=>each j)
    simp only [Finset.sum_const,nsmul_eq_mul] at sum
    have n : (T.card:ℝ)≤10:=by exact_mod_cast hT
    linarith only [sum,mul_le_mul_of_nonneg_right n (show 0≤7*Real.pi/100 by positivity)]
  have cap:=tariff A (size.symm ▸ hi)
  have back:=tariff _ other
  have whole:=Finset.sum_sdiff (Finset.subset_univ A) (f:=assignedArc M)
  have sweepSum : (∑ j∈A,assignedArc M j)=sweep M i k:=Finset.sum_image inj
  rw [sweepSum] at cap
  rw [sweepSum,(assigned_budget M).1] at whole
  have cos:=Real.cos_nonpos_of_pi_div_two_le_of_le
    (by linarith only [whole,back,Real.pi_pos] : Real.pi/2≤2*sweep M i k)
    (by linarith only [cap,Real.pi_pos])
  have dotCap : dot (s.q i) (s.q (afterPin M i k))≤0:=by
    rw [(sweep_frame_any M i k).1];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) cos
  have rpos : 0<optimalRadius M.count:=by linarith only [M.above_fifth]
  have scale : 9/2≤s.Q:=by
    change 9/2≤(optimalRadius M.count)⁻¹
    apply (le_inv_comm₀ (by norm_num) rpos).mpr
    exact (radius_bound M).le.trans (by norm_num [upperRadius,upperRadiusQ])
  have bound:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/2) scale 2
  have dist (a b : Point) : (length (vsub a b))^2=sqNorm a+sqNorm b-2*dot a b:=by
    rw [length_sq];dsimp [sqNorm,vsub,dot];ring
  have distEq:=dist (s.q i) (s.q (afterPin M i k))
  rw [(admissible M).2.1,(admissible M).2.1] at distEq
  by_contra! no
  have upper:=pow_le_pow_left₀ (length_nonneg _) no 2
  linarith only [upper,distEq,dotCap,bound]

private theorem near {C : MinimumCell M w} (H : Balanced (scaled M) w) (six : C.band=.six)
    (s2 : C.inside=2) :
    let q:=(scaled M).q
    let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 3
    length (vsub (q C.first) p)≤3 ∧ length (vsub (q (afterPin M C.first 4)) p)≤3 := by
  let z:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
  have rod {a b : Point} (l : LoadedStep (scaled M) w a b) : length (vsub a b)≤1:=by
    apply DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (by norm_num)
    rw [one_pow]
    obtain ⟨j,h,fwd|rev⟩:=l
    · rw [fwd.1,fwd.2,show ∀ a b : Point,sqDist a b=sqDist b a by intros;dsimp [sqDist];ring]
      exact (unit_of_positive H j h).le
    · rw [rev.1,rev.2];exact (unit_of_positive H j h).le
  have first : z 0=(scaled M).q C.first:=C.ends.1
  have last : z 6=(scaled M).q (afterPin M C.first 4):=by
    have idx : ((6:Fin 7).cast (congrArg (·+1) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six)))=Fin.last (2*C.pairs):=
      Fin.ext (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six)
    simpa only [z,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point,idx,s2] using
      (show C.points ((6:Fin 7).cast (congrArg (·+1) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six)))=
        (scaled M).q (afterPin M C.first (C.inside+2)) from
          (congrArg C.points idx).trans C.ends.2)
  dsimp only
  rw [←first,←last]
  constructor
  · have r0 : length (vsub (z 0) (z 1)) ≤ 1 := rod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 0)
    have r1 : length (vsub (z 1) (z 2)) ≤ 1 := rod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 1)
    have r2 : length (vsub (z 2) (z 3)) ≤ 1 := rod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 2)
    change length (vsub (z 0) (z 3)) ≤ 3
    linarith only [r0,r1,r2,length_vsub_triangle (z 0) (z 1) (z 2),length_vsub_triangle (z 0) (z 2) (z 3)]
  · have r5 : length (vsub (z 6) (z 5)) ≤ 1 := rod (loaded_symm (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 5))
    have r4 : length (vsub (z 5) (z 4)) ≤ 1 := rod (loaded_symm (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 4))
    have r3 : length (vsub (z 4) (z 3)) ≤ 1 := rod (loaded_symm (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 3))
    change length (vsub (z 6) (z 3)) ≤ 3
    linarith only [r5,r4,r3,length_vsub_triangle (z 6) (z 5) (z 4),length_vsub_triangle (z 6) (z 4) (z 3)]

def asGap (C : MinimumCell M w) : IsolatedGap M w :=
  ⟨C.first,C.inside,C.room,C.isolatedL,C.isolatedR,C.loadL,C.loadR,C.gap⟩

/-- The two real middle sites are distinct for every pair of eligible six-rod
cells. If they agreed, four boundary pins would lie within three rods of a
single point, including a pair separated by six through ten original gaps. -/
theorem middle_apart (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C E : MinimumCell M w)
    (ne : C.first≠E.first) (c6 : C.band=.six) (e6 : E.band=.six) (c2 : C.inside=2) (e2 : E.inside=2) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C c6 3≠DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M E e6 3 := by
  intro shared
  obtain ⟨k,hit,lo,hi⟩:=original_offset M (asGap M C) (asGap M E) ne
  change afterPin M C.first k.val=E.first at hit
  have B : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  change C.inside+2≤k.val at lo
  change k.val+E.inside+2≤(original M).val.B at hi
  have c:=near M S.pins.balanced c6 c2
  have e:=near M S.pins.balanced e6 e2
  rw [←shared] at e
  let mid:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C c6 3
  let q:=(scaled M).q
  have bad {i j : Fin (original M).val.B} {t : ℕ} (a : length (vsub (q i) mid)≤3)
      (b : length (vsub (q j) mid)≤3) (ab : afterPin M i t=j) (small : 6≤t) (large : t≤10) : False:=by
    have f:=distant_pins M hb i t small large
    rw [ab] at f
    have flip : length (vsub mid (q j))=length (vsub (q j) mid):=
      DiskCovering.Geometry.Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq (by dsimp [sqDist];ring)
    linarith only [a,b,flip,f,length_vsub_triangle (q i) mid (q j)]
  have add (i : Fin (original M).val.B) (a b : ℕ) :
      afterPin M (afterPin M i b) a=afterPin M i (a+b):=(Function.iterate_add_apply _ _ _ _).symm
  by_cases low : k.val<6
  · exact bad c.1 e.2 (show afterPin M C.first (4+k.val)=afterPin M E.first 4 by rw [←add,hit]) (by omega) (by omega)
  by_cases high : 10<k.val
  · exact bad c.2 e.1 (show afterPin M (afterPin M C.first 4) (k.val-4)=E.first by
      rw [add,show k.val-4+4=k.val by omega,hit]) (by omega) (by omega)
  exact bad c.1 e.1 hit (by omega) (by omega)

def SeparateCenters (w : Leg (original M).val→ℝ) : Prop := ∀ (C E : MinimumCell M w),
  C.first≠E.first → ∀ (c6 : C.band=.six) (e6 : E.band=.six), C.inside=2 → E.inside=2 →
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C c6 3≠DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M E e6 3

theorem distinct_centers (hb : M.diagram.B=16) : ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ SeparateCenters M w:=by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,middle_apart M hb S⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced minimum_price)
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress
open Classification.FaceStressModel Classification.MinimumWeights Classification.LocalBalance Classification.OwnerWindows
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation B15.PositiveCells
open scoped Classical
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i : Fin D.B}

abbrev owner (i : Fin D.B) (j : ℕ) := D.boundary.owner (path D i j)

private theorem internal (hb : D.B=16)
    (adj : VoronoiAdjacent D.center (owner D i 0) (owner D i 2)) : Classification.OwnerChord.Internal D adj := by
  have cut {b : ℕ} (size : b=16) : ∀ i t : Fin b,
      ¬(t=i ∧ finRotate b t=(finRotate b)^[2] i) ∧ ¬(t=(finRotate b)^[2] i ∧ finRotate b t=i) := by
    subst b;decide +kernel
  intro t eq
  have sep:=cut hb i t
  have ne:=D.boundary.neighbor_labels_ne (by have hh := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) t
  rcases unordered_pair D ne (congrArg Subtype.val eq) with pos|rev
  · exact sep.1 ⟨D.boundary.owner_injective (congrArg Prod.fst pos),
      by simpa only [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,path,Function.iterate_zero,id_eq] using D.boundary.owner_injective (congrArg Prod.snd pos)⟩
  · exact sep.2 ⟨D.boundary.owner_injective (congrArg Prod.fst rev),
      by simpa only [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,path,Function.iterate_zero,id_eq] using D.boundary.owner_injective (congrArg Prod.snd rev)⟩

private theorem across {a b : Fin D.m} (adj : VoronoiAdjacent D.center a b)
    (diag : ∀t,outerRod D t≠DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent adj)
    (ear : D.Face) (back : (b,a)∈directedEdges (positiveTriangle ear)) :
    ∃ f : D.Face,(a,b)∈directedEdges (positiveTriangle f) := by
  by_contra! missing
  have rim : (b,a)∈DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face)
      (fun f=>directedEdges (positiveTriangle f)):=Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨ear,Finset.mem_univ _,back⟩,fun mark=>by
      obtain ⟨f,_,h⟩:=Finset.mem_biUnion.mp mark
      exact missing f h⟩
  rw [full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at rim
  obtain ⟨u,_,eq⟩:=Finset.mem_image.mp rim
  apply diag u
  apply Subtype.ext
  change ({D.boundary.owner u,D.boundary.owner (D.boundary.next u)}:Finset (Fin D.m))={a,b}
  rw [show D.boundary.owner u=b from congrArg Prod.fst eq,
    show D.boundary.owner (D.boundary.next u)=a from congrArg Prod.snd eq,Finset.pair_comm]

structure Faces (i : Fin D.B) (ear kernel : D.Face) : Prop where
  chord : VoronoiAdjacent D.center (owner D i 0) (owner D i 2)
  cap : Classification.OwnerChord.cap D chord={ear}
  labels : ear.val={owner D i 0,owner D i 1,owner D i 2}
  sole : ∀ f : D.Face,IsOwnerFace D f ↔ f=ear
  forward : (owner D i 0,owner D i 2)∈directedEdges (positiveTriangle kernel)
  reverse : (owner D i 2,owner D i 0)∈directedEdges (positiveTriangle ear)
  residual : kernel∉Classification.OwnerChord.cap D chord
  third : ∃ x∈D.interiorSites,kernel.val={owner D i 0,owner D i 2,x}

theorem original_faces (hb : D.B=16) (hm : D.m≤30) (root : InteriorVertex D.center)
    (adj : VoronoiAdjacent D.center (owner D i 0) (owner D i 2)) :
    ∃ ear kernel : D.Face,Faces D i ear kernel := by
  have diag:=internal D hb adj
  obtain ⟨ear,cap,tags⟩:=DiskCovering.N30.Lower.B18.OriginalEars.two_cap_of_internal D (by omega) adj diag
  change ear.val={owner D i 0,owner D i 1,owner D i 2} at tags
  let a:=owner D i 0
  let y:=owner D i 1
  let b:=owner D i 2
  have vertices : a∈ear.val ∧ y∈ear.val ∧ b∈ear.val:=by rw [tags];simp [a,y,b]
  have ay : a≠y:=by
    change D.boundary.owner i≠D.boundary.owner (path D i 1)
    rw [path_step D i 0];exact (Classification.B17Profile.Outer.SeventeenProfile.boundary_labels D i).2.2
  have yb : y≠b:=by
    change D.boundary.owner (path D i 1)≠D.boundary.owner (path D i 2)
    rw [path_step D i 1];exact (Classification.B17Profile.Outer.SeventeenProfile.boundary_labels D _).2.2
  have rim : y=D.boundary.owner (D.boundary.next i):=congrArg D.boundary.owner (path_step D i 0)
  have turn : 0<orient (D.center a) (D.center y) (D.center b):=by
    rw [rim]
    exact boundary_face_third_left D.boundary D.normalizedCover D.rho_half i ear vertices.1
      (rim ▸ vertices.2.1) vertices.2.2 adj.1.symm (rim ▸ yb.symm)
  have back : (b,a)∈directedEdges (positiveTriangle ear):=directed_edge_of_third_left D.normalizedCover ear
    adj.1.symm yb.symm ay vertices.2.2 vertices.1 vertices.2.1
    (by simpa only [orient_rotate (D.center b) (D.center a) (D.center y)] using turn)
  obtain ⟨kernel,fwd⟩:=across D adj diag ear back
  have pure : IsOwnerFace D ear:=by
    rw [IsOwnerFace,tags,Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩
  have bound:=Classification.OriginalEarPrice.sixteen_at_most_one D root hm hb (D.rho_lt.trans radius_lt_upperRadius)
  have sole (f : D.Face) : IsOwnerFace D f ↔ f=ear:=by
    refine ⟨fun h=>Finset.card_le_one_iff.mp bound ((Classification.B17Profile.Outer.SeventeenProfile.pure_iff D f).mp h)
      ((Classification.B17Profile.Outer.SeventeenProfile.pure_iff D ear).mp pure),fun e=>e.symm ▸ pure⟩
  have ne : kernel≠ear:=by
    intro same
    exact positive_no_reverse D.normalizedCover ear (same ▸ fwd) back
  obtain ⟨x,xm,no⟩:=Finset.not_subset.mp (fun h : IsOwnerFace D kernel=>ne ((sole kernel).mp h))
  obtain ⟨_,_,ka,kb,_⟩:=directed_edge_owners D.normalizedCover kernel fwd
  have ax : a≠x:=fun e=>no (e ▸ (D.boundary.owner_boundary i : a∈D.boundaryOwners))
  have bx : b≠x:=fun e=>no (e ▸ (D.boundary.owner_boundary (path D i 2) : b∈D.boundaryOwners))
  exact ⟨ear,kernel,adj,cap,tags,sole,fwd,back,by simpa only [cap,Finset.mem_singleton] using ne,
    x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩,
    face_vertices_of_three D.normalizedCover kernel adj.1 ax bx ka kb xm⟩

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

structure Realization (C : MinimumCell M w) (j : Fin (2*C.pairs+1))
    (ear kernel : (original M).val.Face) : Prop where
  band_eq : C.band=.four
  middle : j.val=2
  single : C.inside=1
  faces : Faces (original M).val ((original M).val.boundary.next C.first) ear kernel
  terminal : owner (original M).val ((original M).val.boundary.next C.first) 2=rightOwner M C
  kernelSide : KernelSide M (C.points j) (leftOwner M C) (rightOwner M C) kernel
  reflected : let s:=scaled M
    let h:=owner (original M).val ((original M).val.boundary.next C.first) 1
    let a:=s.c (leftOwner M C)
    let b:=s.c (rightOwner M C)
    sqDist (s.c h) (a.1+b.1-(C.points j).1,a.2+b.2-(C.points j).2)≤1

theorem actual (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) (four : C.band=.four) :
    ∃ j ear kernel,Realization M C j ear kernel := by
  let D:=(original M).val
  let i:=D.boundary.next C.first
  have one : C.inside=1:=by
    have paid:=minimum_price M hb S C
    simp [Priced,four] at paid
    exact paid.1
  have right : owner D i 2=rightOwner M C:=by
    change D.boundary.owner (path D i 2)=D.boundary.owner (afterPin M C.first (C.inside+2))
    rw [one];exact congrArg D.boundary.owner (cap_length M C.first 1)
  obtain ⟨_,_,_,_,_,_,_,chord⟩:=four_root M hb S C four
  have adj : VoronoiAdjacent D.center (owner D i 0) (owner D i 2):=right.symm ▸ chord
  have dEq : D=M.diagram:=M.trace_initial
  obtain ⟨ear,kernel,F⟩:=original_faces D (dEq.symm ▸ hb) (dEq.symm ▸ hn) (dEq.symm ▸ M.root) adj
  have n : 4=2*C.pairs:=by simpa only [four,Classification.OwnerWindows.LengthBand.steps] using C.steps_eq
  let e (u : Fin 4):=u.cast n
  let j : Fin (2*C.pairs+1):=⟨2,by omega⟩
  have facing:=facing_sites M hb S C
  have A : C.points (e 1).castSucc=(scaled M).c (leftOwner M C):=facing.first (e 0) rfl
  have B : C.points (e 2).succ=(scaled M).c (rightOwner M C):=facing.last (e 3) n
  have l : LoadedStep (scaled M) w ((scaled M).c (leftOwner M C)) (C.points j):=by rw [←A];exact C.legs (e 1)
  have r : LoadedStep (scaled M) w ((scaled M).c (rightOwner M C)) (C.points j):=by rw [←B];exact loaded_symm (C.legs (e 2))
  have turn : 0≤orient ((scaled M).c (leftOwner M C)) ((scaled M).c (rightOwner M C)) (C.points j):=by
    rw [←A,←B]
    exact bend C.order (e 1) (e 2) rfl (by change (1:ℕ)≤2;decide)
  have K:=identified M S.pins.balanced l r turn (inner_point M hb S C j (by change 0<2; decide) (by change 2<2*C.pairs;omega))
    kernel (right ▸ F.forward)
  have hmem : owner D i 1∈ear.val:=by rw [F.labels];simp
  have diff (a b : Fin 3) (ne : a≠b) : owner D i a.val≠owner D i b.val:=fun eq=>ne (Fin.ext
    (path_injOn D i (k:=3) (by rw [dEq,hb];decide) (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt)
      (D.boundary.owner_injective eq)))
  refine ⟨j,ear,kernel,four,rfl,one,F,right,K,?_⟩
  exact K.mirror ear (owner D i 1) (right ▸ F.reverse) hmem
    (diff 1 0 (by decide)) (right ▸ diff 1 2 (by decide))

def Installed (w : Leg (original M).val→ℝ) := ∀ C : MinimumCell M w,C.band=.four →
    ∃ j ear kernel,Realization M C j ear kernel

theorem physical (hb : M.diagram.B=16) (hn : M.diagram.m≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Installed M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,actual M hb hn S⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open Classification.LocalBalance Classification.OwnerWindows B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

theorem size (C : MinimumCell M w) (eight : C.band=.eight) : 8=2*C.pairs := by
  simpa only [eight,Classification.OwnerWindows.LengthBand.steps] using C.steps_eq

def point (C : MinimumCell M w) (eight : C.band=.eight) (j : Fin 9) : Point :=
  C.points (j.cast (congrArg (·+1) (size M C eight)))

theorem step (C : MinimumCell M w) (eight : C.band=.eight) (e : Fin 8) :
    LoadedStep (scaled M) w (point M C eight e.castSucc) (point M C eight e.succ) :=
  C.legs (e.cast (size M C eight))

def station (j : Fin 4) : Fin 9 := ⟨2*j.val+1,by omega⟩
def between (j : Fin 3) : Fin 9 := ⟨2*j.val+2,by omega⟩

theorem point_injective (C : MinimumCell M w) (eight : C.band=.eight) : Function.Injective (point M C eight) := by
  intro a b eq
  exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (C.order.injective eq))

private theorem next_site (H : Balanced (scaled M) w) {a : Fin (original M).val.m} {x y : Point}
    (one : LoadedStep (scaled M) w ((scaled M).c a) x) (two : LoadedStep (scaled M) w x y) :
    ∃ b : Fin (original M).val.m,y=(scaled M).c b := by
  obtain ⟨l,hl,_,ex⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.at_site M H one
  obtain ⟨u,_,forward|backward⟩:=two
  · exact (loaded_tip_not_site M H l hl _ (ex.symm.trans forward.1)).elim
  · exact ⟨_,backward.1⟩

private theorem front_face {a b : Fin (original M).val.m} (ab : a≠b)
    (inner : a∈(original M).val.interiorSites ∨ b∈(original M).val.interiorSites)
    (f : (original M).val.Face) (af : a∈f.val) (bf : b∈f.val) :
    ∃ g : (original M).val.Face,(a,b)∈directedEdges (positiveTriangle g) := by
  let D:=(original M).val
  have sides (t : D.Face) (at' : a∈t.val) (bt : b∈t.val) :=
    (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover t) a b).mpr
      ⟨ab,by simpa only [positiveTriangle_vertices] using at',by simpa only [positiveTriangle_vertices] using bt⟩
  rcases sides f af bf with h|rev
  · exact ⟨f,h⟩
  · obtain ⟨g,neq,ag,bg⟩ : ∃ g : D.Face,g≠f ∧ a∈g.val ∧ b∈g.val:=by
      rcases inner with ia|ib
      · exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover (Finset.mem_sdiff.mp ia).2 f af bf ab
      · obtain ⟨g,ne,bg,ag⟩:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover
          (Finset.mem_sdiff.mp ib).2 f bf af ab.symm
        exact ⟨g,ne,ag,bg⟩
    exact ⟨g,(sides g ag bg).resolve_right (fun wrong=>neq (directed_edge_unique D.normalizedCover g f _ wrong rev))⟩

private theorem original_edge (H : Balanced (scaled M) w) {a b : Fin (original M).val.m} {x : Point}
    (left : LoadedStep (scaled M) w ((scaled M).c a) x) (right : LoadedStep (scaled M) w ((scaled M).c b) x)
    (ab : a≠b) (inside : a∈(original M).val.interiorSites ∨ b∈(original M).val.interiorSites)
    (turn : 0≤orient ((scaled M).c a) ((scaled M).c b) x) (power : sqNorm x<(scaled M).Q^2) :
    ∃ f : (original M).val.Face,KernelSide M x a b f := by
  obtain ⟨g,v,va,vw,atG⟩:=inside_leg M H left power
  have ga : a∈g.val:=va ▸ v.property
  have gb:=second_label M H g ⟨v,vw⟩ atG right power
  obtain ⟨f,forward⟩:=front_face M ab inside g ga gb
  exact ⟨f,identified M H left right turn power f forward⟩

/-- The four odd vertices are actual sites and the three intermediate even
vertices are the positive-side faces of their three successive original
Voronoi edges. Every face is read on the same minimum. -/
structure Original (C : MinimumCell M w) (eight : C.band=.eight) where
  site : Fin 4→Fin (original M).val.m
  face : Fin 3→(original M).val.Face
  site_injective : Function.Injective site
  face_injective : Function.Injective face
  first : site 0=leftOwner M C
  last : site 3=rightOwner M C
  middle : site 1∈(original M).val.interiorSites ∧ site 2∈(original M).val.interiorSites
  sits : ∀ i,point M C eight (station i)=(scaled M).c (site i)
  kernel : ∀ j,KernelSide M (point M C eight (between j)) (site j.castSucc) (site j.succ) (face j)
  edges : ∀ j : Fin 3,VoronoiAdjacent (original M).val.center (site j.castSucc) (site j.succ)

theorem actual (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) (eight : C.band=.eight) :
    Nonempty (Original M C eight) := by
  let p:=point M C eight
  let D:=(original M).val
  let s:=scaled M
  have n:=size M C eight
  let e (i : Fin 8):=i.cast n
  have H:=S.pins.balanced
  have facing:=facing_sites M hb S C
  have head : p 1=s.c (leftOwner M C):=facing.first (e 0) rfl
  have tail : p 7=s.c (rightOwner M C):=facing.last (e 7) n
  have left : LoadedStep s w (s.c (leftOwner M C)) (p 2):=by rw [←head];exact step M C eight 1
  obtain ⟨u,atU⟩:=next_site M H left (step M C eight 2)
  have middle : LoadedStep s w (s.c u) (p 4):=by rw [←atU];exact step M C eight 3
  obtain ⟨v,atV⟩:=next_site M H middle (step M C eight 4)
  let z (i : Fin 4) : Fin D.m:=match i.val with
    | 0=>leftOwner M C | 1=>u | 2=>v | _=>rightOwner M C
  have atZ (i : Fin 4) : p (station i)=s.c (z i):=by
    fin_cases i
    · exact head
    · exact atU
    · exact atV
    · exact tail
  have distinct : Function.Injective z:=by
    intro i j eq
    have hit:=point_injective M C eight ((atZ i).trans ((congrArg s.c eq).trans (atZ j).symm))
    have val:=congrArg Fin.val hit
    change 2*i.val+1=2*j.val+1 at val
    exact Fin.ext (by omega)
  have internal (i : Fin 4) (lo : 0 < i.val) (hi : i.val<3) : z i∈D.interiorSites:=by
    have bound:=DiskCovering.N30.Lower.B16.LongCells.SixPower.eight_interior M hb S C eight ((station i).cast (congrArg (·+1) n))
      (by change 2≤2*i.val+1;omega) (by change 2*i.val+1≤6;omega)
    change sqNorm (p (station i))<(s.Q-1)^2 at bound
    rw [atZ] at bound
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro owner
    obtain ⟨j,eq⟩:=(D.owner_iff _).mp owner
    exact (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.owner_wall M j).not_gt (eq.symm ▸ bound)
  have node (j : Fin 3) : ∃ f : D.Face,KernelSide M (p (between j)) (z j.castSucc) (z j.succ) f:=by
    let a : Fin 8:=⟨2*j.val+1,by omega⟩
    let b : Fin 8:=⟨2*j.val+2,by omega⟩
    have seq : (e a).succ=(e b).castSucc:=Fin.ext (by rfl)
    apply original_edge M H
    · rw [←atZ]
      exact step M C eight a
    · rw [←atZ]
      exact loaded_symm (step M C eight b)
    · exact distinct.ne (fun eq=>by have bad:=congrArg Fin.val eq;change j.val=j.val+1 at bad;omega)
    · fin_cases j
      · exact Or.inr (internal 1 (by decide) (by decide))
      · exact Or.inl (internal 1 (by decide) (by decide))
      · exact Or.inl (internal 2 (by decide) (by decide))
    · rw [←atZ,←atZ]
      exact bend C.order (e a) (e b) seq (by change 2*j.val+1≤2*j.val+2;omega)
    · apply inner_point M hb S C
      · change 0<2*j.val+2;omega
      · change 2*j.val+2<2*C.pairs;omega
  choose F row using node
  have diff : Function.Injective F:=by
    intro i j eq
    have hit:=point_injective M C eight ((row i).witness.trans ((congrArg s.w eq).trans (row j).witness.symm))
    have val:=congrArg Fin.val hit
    change 2*i.val+2=2*j.val+2 at val
    exact Fin.ext (by omega)
  refine ⟨⟨z,F,distinct,diff,rfl,rfl,⟨internal 1 (by decide) (by decide),internal 2 (by decide) (by decide)⟩,atZ,row,?_⟩⟩
  intro j
  obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners D.normalizedCover (F j) (row j).edge
  exact ⟨ab,D.witness (F j),D.witness_nearest _ af,D.witness_nearest _ bf⟩

def Installed (w : Leg (original M).val→ℝ) : Prop :=
  ∀ (C : MinimumCell M w) (eight : C.band=.eight), Nonempty (Original M C eight)

theorem physical (hb : M.diagram.B=16) : ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Installed M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,actual M hb S⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (cross dot sqNorm sqNorm_pos vadd vsmul vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells
open scoped Classical
noncomputable section

/-- Any three forward unit rods taken in order from the physical sweep
have resultant length strictly larger than one, including parallel rods. -/
theorem three_rods {n : ℕ} {p : Fin (n+1)→Point} (ord : SweepOrder p)
    (i j k : Fin n) (ij : i≤j) (jk : j≤k) (units : ∀e,sqNorm (rodDelta p e)=1) :
    1<sqNorm (vadd (vadd (rodDelta p i) (rodDelta p j)) (rodDelta p k)):=by
  obtain ⟨v,nonzero,strict,mono⟩:=ord
  let u:=rodDelta p i
  let z:=rodDelta p j
  let t:=rodDelta p k
  have rise (e : Fin n) : 0<cross v (rodDelta p e):=by
    have h:=strict (show e.castSucc<e.succ from Fin.lt_def.mpr (Nat.lt_succ_self _))
    have eq : cross v (rodDelta p e)=cross v (p e.succ)-cross v (p e.castSucc):=by
      dsimp [cross,rodDelta,vsub];ring
    rw [eq];exact sub_pos.mpr h
  obtain ⟨a,b,an,bn,rep⟩:=B15.PositiveCells.Sweep.world_cone nonzero (rise i) (rise k) (rise j) (mono ij) (mono jk)
  have rz : z=vadd (vsmul a u) (vsmul b t):=rep
  have up : 0<cross v (vadd u t):=by
    rw [show cross v (vadd u t)=cross v u+cross v t by dsimp [cross,vadd];ring]
    exact add_pos (rise i) (rise k)
  have good : 0<sqNorm (vadd u t):=sqNorm_pos _ (by intro eq;rw [eq] at up;simp [cross] at up)
  have uu : sqNorm u=1:=units i
  have tt : sqNorm t=1:=units k
  have middle : 2*dot z (vadd u t)=(a+b)*sqNorm (vadd u t):=by
    rw [rz]
    dsimp [dot,vadd,vsmul,sqNorm] at uu tt ⊢
    linear_combination (a-b)*(uu-tt)
  have eq : sqNorm (vadd (vadd u z) t)=sqNorm z+sqNorm (vadd u t)+2*dot z (vadd u t):=by
    dsimp [sqNorm,vadd,dot];ring
  change 1<sqNorm (vadd (vadd u z) t)
  rw [eq,middle,show sqNorm z=1 from units j]
  linarith only [good,mul_nonneg (add_nonneg an bn) good.le]

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
theorem ordered_six (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) (six : C.band=.six)
    (i j k : Fin 6) (ij : i≤j) (jk : j≤k) :
    let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
    1<sqNorm (vadd (vadd (rodDelta p i) (rodDelta p j)) (rodDelta p k)) := by
  let sz:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six
  have unit (e : Fin (2*C.pairs)) : sqNorm (rodDelta C.points e)=1:=by
    obtain ⟨r,hr,h|h⟩:=C.legs e
    · change sqDist (C.points e.succ) (C.points e.castSucc)=1
      rw [h.1,h.2];exact unit_of_positive S.pins.balanced r hr
    · change sqDist (C.points e.succ) (C.points e.castSucc)=1
      rw [h.1,h.2,sqDist_swap];exact unit_of_positive S.pins.balanced r hr
  exact three_rods C.order (i.cast sz) (j.cast sz) (k.cast sz) ij jk unit

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep.Chart
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.EighteenFan.OuterPairs Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices
open B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical

abbrev Word := Fin 9 → List ℕ
abbrev Mark := Fin 17 ⊕ Fin 9
abbrev Triple := Mark × Mark × Mark
def pos9 (i : ℕ) : Fin 9 := ⟨i%9,Nat.mod_lt _ (by decide)⟩
def pos17 (j : ℕ) : Fin 17 := ⟨j%17,Nat.mod_lt _ (by decide)⟩
def owner (j : ℕ) : Mark := .inl (pos17 j)
def shell (i : ℕ) : Mark := .inr (pos9 i)
def offset (w : Word) (i k : ℕ) := ∑ j∈Finset.range k,(w (pos9 i)).getD j 0
def extent (w : Word) (i : ℕ) := offset w i (w (pos9 i)).length
def start (w : Word) (i : ℕ) := ∑ j∈Finset.range i,extent w j

def tiles (w : Word) (i k : ℕ) : List Triple :=
  let j:=start w i+offset w i k
  if (w (pos9 i)).getD k 0=2 then
    [(owner j,owner (j+1),owner (j+2)),(owner j,owner (j+2),shell i)]
  else [(owner j,owner (j+1),shell i)]

def outer (w : Word) (i : ℕ) := (List.range (w (pos9 i)).length).flatMap (tiles w i)
def junction (w : Word) (i : ℕ) : Triple := (shell i,owner (start w (i+1)),shell (i+1))
def faces (w : Word) : List Triple := (List.range 9).flatMap (outer w) ++ (List.range 9).map (junction w)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

def raw : Word := fun i=>List.ofFn (jump M P full (shellAt M P i.val))
def idx (j : ℕ) := path M.diagram (B16.OriginalRuns.origin M P) j
def label : Mark → Fin M.diagram.m
  | .inl j => O M.diagram (idx M P j.val)
  | .inr i => P.vertex (shellAt M P i.val)

def original (t : Triple) : Prop := ∃ f : M.diagram.Face,
  f.val={label M P t.1,label M P t.2.1,label M P t.2.2}

theorem wrap (size : P.size=9) (i : ℕ) :
    shellAt M P (pos9 i).val=shellAt M P i:=by
  apply Fin.ext;simp [shellAt,pos9,size]

theorem raw_cost (size : P.size=9) (i j : ℕ) :
    (raw M P full (pos9 i)).getD j 0=B16.OriginalRuns.cost M P full (shellAt M P i) j:=by
  have hw : shellAt M P (pos9 i).val = shellAt M P i := wrap M P size i
  dsimp only [raw,B16.OriginalRuns.cost]
  rw [hw]
  by_cases h : j<width M P full (shellAt M P i) <;>
    simp [List.getD_eq_getElem?_getD,h]

theorem raw_offset (size : P.size=9) (i k : ℕ) :
    offset (raw M P full) i k=B16.OriginalRuns.offset M P full (shellAt M P i) k:=by
  simp only [offset,B16.OriginalRuns.offset,raw_cost M P full size]

theorem raw_extent (size : P.size=9) (i : ℕ) :
    extent (raw M P full) i=B16.OriginalRuns.steps M P full (shellAt M P i):=by
  simp only [extent,raw_offset M P full size,raw,List.length_ofFn,wrap M P size,B16.OriginalRuns.steps]

theorem raw_start (size : P.size=9) (i : ℕ) :
    start (raw M P full) i=B16.OriginalRuns.walked M P full i:=by
  simp only [start,B16.OriginalRuns.walked,raw_extent M P full size]

theorem owner_label (hb : M.diagram.B=17) (j : ℕ) :
    label M P (owner j)=O M.diagram (idx M P j):=by
  apply congrArg (O M.diagram)
  apply Fin.ext
  simp only [idx,pos17,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Nat.add_mod_mod]

theorem shell_label (size : P.size=9) (i : ℕ) :
    label M P (shell i)=P.vertex (shellAt M P i):=congrArg P.vertex (wrap M P size i)

private theorem tile_original (hb : M.diagram.B=17) (size : P.size=9)
    (span : MixedSpan M.diagram) (i k : ℕ) (hk : k<(raw M P full (pos9 i)).length)
    {t : Triple} (ht : t∈tiles (raw M P full) i k) : original M P t:=by
  let D:=M.diagram
  let s:=shellAt M P i
  let w:=raw M P full
  let p:=start w i+offset w i k
  have fit : k<width M P full s:=by simpa only [raw,List.length_ofFn,wrap M P size] using hk
  let j : Fin (width M P full s):=⟨k,fit⟩
  let f:=atom M P full s j
  have base : left M P full s j=idx M P p:=by
    dsimp only [idx,p,w]
    rw [raw_start M P full size,raw_offset M P full size,←B15.PositiveCells.ShellFan.path_add M,
      ←B16.OriginalRuns.base_at_of_span M P full span]
    exact B16.OriginalRuns.serial_at_of_span M P full span s k fit.le
  have amount : (w (pos9 i)).getD k 0=jump M P full s j:=
    (raw_cost M P full size i k).trans (dite_eq_left fit)
  have next₁ : idx M P (p+1)=N D (idx M P p):=path_step D _ _
  have next₂ : idx M P (p+2)=N D (N D (idx M P p)):=by
    change idx M P ((p+1)+1)=_
    rw [show idx M P ((p+1)+1)=N D (idx M P (p+1)) from path_step D _ _,next₁]
  have labels:=(atom_incidence M P full s j).1
  change f.val={P.vertex s,O D (left M P full s j),O D (right M P full s j)} at labels
  rcases jump_shape_of_span M P full span s j with ⟨one,right,_⟩|⟨two,right,ear⟩
  · have src : tiles w i k=[(owner p,owner (p+1),shell i)]:=by
      change (if (w (pos9 i)).getD k 0=2 then _ else _)=_
      simp only [amount,one,show ¬(1:ℕ)=2 by decide,ite_false]; rfl
    rw [src,List.mem_singleton] at ht
    subst t
    refine ⟨f,?_⟩
    rw [labels,right,base]
    simp only [owner_label M P hb,shell_label M P size,next₁]
    ext v;simp [D,s,or_assoc,or_comm]
  · have src : tiles w i k=[(owner p,owner (p+1),owner (p+2)),(owner p,owner (p+2),shell i)]:=by
      change (if (w (pos9 i)).getD k 0=2 then _ else _)=_
      rw [amount,two,ite_eq_left rfl]
    rw [src,List.mem_cons,List.mem_singleton] at ht
    rcases ht with rfl|rfl
    · refine ⟨face D (left M P full s j),?_⟩
      rw [triple D ear.same.symm,base]
      simp only [D,owner_label M P hb,next₁,next₂]
    · refine ⟨f,?_⟩
      rw [labels,right,base]
      simp only [owner_label M P hb,shell_label M P size,next₂]
      ext v;simp [D,s,or_assoc,or_comm]

private theorem junction_original (hb : M.diagram.B=17) (size : P.size=9)
    (span : MixedSpan M.diagram) (i : ℕ) : original M P (junction (raw M P full) i):=by
  let s:=shellAt M P i
  have endAt := B16.OriginalRuns.base_at_of_span M P full span (i+1)
  rw [B16.OriginalRuns.first,shell_step] at endAt
  change B15.PositiveCells.ShellFan.index M P ((finRotate P.size).symm (finRotate P.size s))=_ at endAt
  rw [Equiv.symm_apply_apply] at endAt
  refine ⟨P.outsideFace s,?_⟩
  rw [P.outside_vertices]
  change _={label M P (shell i),label M P (owner (start (raw M P full) (i+1))),label M P (shell (i+1))}
  rw [owner_label M P hb,shell_label M P size,shell_label M P size,raw_start M P full size,shell_step]
  change _={P.vertex s,O M.diagram (path M.diagram _ _),P.vertex (finRotate P.size s)}
  rw [←endAt]
  change _={P.vertex s,M.diagram.boundary.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex M.diagram.boundary P s),P.vertex (finRotate P.size s)}
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]
  ext v;simp [or_comm,or_left_comm]

/-- Every triangle in the computed decorated list has exactly its three original
labels. In particular both triangles at a marked jump have distinct roles. -/
theorem original_faces (hn : M.diagram.m≤30) (hb : M.diagram.B=17) (size : P.size=9) :
    ∀t∈faces (raw M P full),original M P t:=by
  have span:=Classification.ShortCaps.mixed_span_seventeen M.diagram hb hn (M.diagram.rho_lt.trans radius_lt_upperRadius)
  intro t ht
  rcases List.mem_append.mp ht with legs|junc
  · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp legs
    obtain ⟨k,hk,ht⟩:=List.mem_flatMap.mp hi
    exact tile_original M P full hb size span i k (List.mem_range.mp hk) ht
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp junc
    exact junction_original M P full hb size span i

end
end DiskCovering.N30.Lower.B17.Base16.FourDeep.Chart
end
