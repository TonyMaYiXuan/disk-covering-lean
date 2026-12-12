module

public import DiskCovering.N30.Lower.B17.Base16.Geometry000Base
public import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.Exact.Interval.UnitTurnCosineBounds
public import DiskCovering.Geometry.Circle.RationalArcSupport
public import DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
public import DiskCovering.N30.Lower.B16.Leaf.Area
public import DiskCovering.N30.Lower.B16.Leaf.ParentOrder
public import DiskCovering.N30.Lower.B16.Leaf.Sound
public import DiskCovering.N30.Lower.B16.StarFaceGeometry
public import DiskCovering.N30.Lower.B17.K11.Star.Polygon
public import DiskCovering.N30.Lower.B17.Separator.EarPayment
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Transport
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Rows
public import DiskCovering.N30.Lower.Classification.MarkedLeaf
public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Pins
public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Simplex
public import DiskCovering.N30.Root.Comparison

@[expose] public section

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf
open DiskCovering.N30.Lower.B16.Leaf (Cell Collar EdgeIn Origin frame frame_order off ownerAt parent_order ports rim_edges)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem successive (v : Fin D.B) (a b : ℕ) : path D (path D v a) b=path D v (a+b) := by
  simpa only [path,Nat.add_comm b a] using (Function.iterate_add_apply (finRotate D.B) b a v).symm

private theorem original_outer_cell (s : Fin D.m) (v : Fin D.B) (hs : s∈D.interiorSites)
    (hit : s∈(Classification.BoundaryFacePrices.face D v).val) :
    Cell D (D.boundary.owner v) (D.boundary.owner (D.boundary.next v)) s := by
  let f:=Classification.BoundaryFacePrices.face D v
  have e:=Classification.BoundaryFacePrices.directed D v
  obtain ⟨_,_,a,b,ne,_⟩:=directed_edge_owners D.normalizedCover f e
  have diff (j : Fin D.B) : D.boundary.owner j≠s:=fun h=>
    (mem_interiorSites.mp hs) (h ▸ D.boundary.owner_boundary j)
  exact ⟨f,e,f.eq_three_members ne (diff _) (diff _) a b hit⟩

private theorem letter_at {k : ℕ} (t : Fin k→ℕ) (m u : ℕ) (bound : m≤k)
    (h : u<B15.Annulus.countBefore (List.ofFn t) m) :
    ∃ (j : Fin k) (a : ℕ),j.val<m ∧ a<t j ∧ off t j+a=u := by
  induction m with
  | zero => simp [B15.Annulus.countBefore] at h
  | succ m ih =>
    have hm : m<k:=by omega
    let j : Fin k:=⟨m,hm⟩
    have next:=B15.PositiveCells.ShellFan.count_succ (List.ofFn t) (j:=m) (by simpa using hm)
    simp only [List.getElem_ofFn] at next
    by_cases early : u<B15.Annulus.countBefore (List.ofFn t) m
    · obtain ⟨v,a,lt,within,eq⟩:=ih (by omega) early
      exact ⟨v,a,by omega,within,eq⟩
    · refine ⟨j,u-off t j,by dsimp [j];omega,?_,?_⟩
      · change u-B15.Annulus.countBefore (List.ofFn t) m<t ⟨m,hm⟩
        omega
      · change B15.Annulus.countBefore (List.ofFn t) m+
            (u-B15.Annulus.countBefore (List.ofFn t) m)=u
        omega

variable {ρ : ℝ} (M : StrictModel ρ) {p x : Fin M.diagram.m} (A : Origin M p x)
variable (P : Data M.diagram.center (originalBlock M.root))

include A in
theorem original_collar {k : ℕ} (size : P.size=k+1) :
    ∃ t : Fin k→ℕ,Nonempty (Collar M.diagram p x k t) := by
  let D:=M.diagram
  let F:=A.frame
  obtain ⟨q,pq⟩:=A.parent_index P
  have ports:=parent_order M A P q pq
  let atRim (j : ℕ):=B15.PositiveCells.ShellFan.shifted M P q.val false j
  have ini : atRim 0=q:=by
    apply Fin.ext
    change (0+q.val)%P.size=q.val
    simp [Nat.mod_eq_of_lt q.isLt]
  have adv (j : ℕ) : atRim (j+1)=finRotate P.size (atRim j):=
    B15.PositiveCells.ShellFan.shifted_step M P q.val false j
  have prior (j : ℕ) : previous P (atRim (j+1))=atRim j:=by
    rw [adv,previous,Equiv.symm_apply_apply]
  have back : atRim (k+1)=q:=by
    rw [←size]
    simpa only [Nat.zero_add] using (B15.PositiveCells.ShellFan.shifted_period M P q.val false 0).trans ini
  have last : atRim k=previous P q:=by rw [←prior k,back]
  have inj {u v : ℕ} (hu : u<P.size) (hv : v<P.size) (eq : atRim u=atRim v) : u=v:=
    B15.PositiveCells.ShellFan.shifted_inj M P q.val false hu hv eq
  have fresh (j : ℕ) (hj : j<k) : P.vertex (atRim (j+1))≠p:=by
    intro same
    have eq:=P.vertex.injective (same.trans pq.symm)
    have z:=inj (u:=j+1) (v:=0) (by omega) (by omega) (eq.trans ini.symm)
    omega
  let S : Fin k ↪ Fin D.m:=⟨fun j=>P.vertex (atRim (j.val+1)),by
    intro j l e
    have a:=j.isLt;have b:=l.isLt
    have eq:=inj (u:=j.val+1) (v:=l.val+1) (by omega) (by omega) (P.vertex.injective e)
    apply Fin.ext;omega⟩
  let t (j : Fin k):=DiskCovering.N30.Lower.B16.Leaf.Walk.width M A P (atRim (j.val+1))
  let pre (j : ℕ):=B15.Annulus.countBefore (List.ofFn t) j
  have next (j : ℕ) (hj : j<k) : pre (j+1)=pre j+t ⟨j,hj⟩:=by
    have h:=B15.PositiveCells.ShellFan.count_succ (List.ofFn t) (j:=j) (by simpa using hj)
    simp only [List.getElem_ofFn] at h
    exact h
  have zero : pre 0=0:=by simp [pre,B15.Annulus.countBefore]
  have phase (j : ℕ) (bound : j≤k) : DiskCovering.N30.Lower.B16.Leaf.Walk.index M P (atRim j)=path D F.start (2+pre j):=by
    induction j with
    | zero => rw [ini,zero,Nat.add_zero];exact ports.next_index
    | succ j ih =>
      have hj : j<k:=by omega
      have r:=(DiskCovering.N30.Lower.B16.Leaf.Walk.run M A P (atRim (j+1)) (fresh j hj)).1
      rw [prior,ih (by omega),successive] at r
      rw [next j hj,←Nat.add_assoc]
      exact r.symm
  have shellIn (j : Fin k) : S j∈D.interiorSites:=originalBlock_subset M.root
    (Finset.mem_inter.mp (P.vertex_mem _)).1
  have shellX (j : Fin k) : S j≠x:=fun h=>
    A.outside_site (h ▸ (Finset.mem_inter.mp (P.vertex_mem (atRim (j.val+1)))).1)
  have shell_face (j : Fin k) (a : ℕ) (ha : a<t j) :
      S j∈(Classification.BoundaryFacePrices.face D (path D F.start (2+off t j+a))).val:=by
    have e:=(DiskCovering.N30.Lower.B16.Leaf.Walk.run M A P (atRim (j.val+1)) (fresh j.val j.isLt)).2 a ha
    rw [prior,phase j.val j.isLt.le,successive] at e
    exact e
  have small : pre k≤14:=by
    by_contra! h
    obtain ⟨j,a,_,ha,eq⟩:=letter_at t k 14 le_rfl h
    have hit:=shell_face j a ha
    have cycle : path D F.start 16=F.start:=by
      apply Fin.ext
      dsimp only [D]
      simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,A.sixteen,Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_eq F.start.isLt A.sixteen)
    have first : Classification.BoundaryFacePrices.face D F.start=F.faces 0:=by
      apply directed_edge_unique D.normalizedCover _ _ _ (Classification.BoundaryFacePrices.directed D F.start)
      have e:=(frame_order F).1
      rw [EdgeIn,ownerAt,ownerAt,path_step] at e
      simpa only [path,Function.iterate_zero,id_eq] using e
    rw [show 2+off t j+a=16 by omega,cycle,first,F.vertices.1] at hit
    have apart (n : ℕ) : S j≠ownerAt M.diagram F.start n:=fun e=>(mem_interiorSites.mp (shellIn j)) (e ▸ D.boundary.owner_boundary _)
    simp [shellX,apart] at hit
  have total : pre k=14:=by
    have h:=phase k le_rfl
    rw [last,ports.prev_index] at h
    have v:=congrArg Fin.val h
    have iv : F.start.val<16:=lt_of_lt_of_eq F.start.isLt A.sixteen
    dsimp only [D,F] at v
    simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,A.sixteen] at v
    omega
  refine ⟨t,⟨⟨F,S,shellIn,fun j=>⟨fresh _ j.isLt,shellX j⟩,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro j h
    change P.vertex (atRim (j.val+1))=F.wing 1
    rw [h,adv,ini];exact ports.next_site
  · intro j h
    change P.vertex (atRim (j.val+1))=F.wing 0
    rw [h,last];exact ports.prev_site
  · exact fun j=>DiskCovering.N30.Lower.B16.Leaf.Walk.width_cap M A P _ (fresh j.val j.isLt)
  · rw [show pre k=∑ j,t j by
      simp [pre,B15.Annulus.countBefore,List.take_of_length_le (show (List.ofFn t).length≤k by simp),List.sum_ofFn]] at total
    exact total
  · intro j a ha
    have e:=original_outer_cell D (S j) _ (shellIn j) (shell_face j a ha)
    simpa only [ownerAt,path_step] using e
  · intro j l step
    let i:=atRim (j.val+1)
    have e:=(rim_edges M P i).1
    have support : P.support i=ownerAt D F.start (2+off t j+t j):=by
      rw [←DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P i]
      apply congrArg D.boundary.owner
      change DiskCovering.N30.Lower.B16.Leaf.Walk.index M P (atRim (j.val+1))=path D F.start (2+pre j.val+t j)
      rw [phase _ (by have :=j.isLt;omega),next j.val j.isLt,Nat.add_assoc]
    have succ' : P.vertex (finRotate P.size i)=S l:=by
      change P.vertex (finRotate P.size (atRim (j.val+1)))=P.vertex (atRim (l.val+1))
      rw [step,adv (j.val+1)]
    refine ⟨P.outsideFace i,support ▸ e,?_⟩
    rw [P.outside_vertices,support,succ']
    change {S j,S l,_}={S j,_,S l}
    ext z
    dsimp only [D]
    simp [or_comm,or_left_comm]

/-- The entire residual shell band starts at the right flank of the actual cap,
ends at the left flank, and consumes each of the fourteen other boundary steps. -/
theorem collar (hb : M.diagram.B=16) (hn : M.diagram.m≤30)
    (P : Data M.diagram.center (originalBlock M.root)) (out : (annex M).Nonempty)
    {k : ℕ} (size : P.size=k+1) :
    ∃ (p x : Fin M.diagram.m) (t : Fin k→ℕ),Nonempty (Collar M.diagram p x k t) := by
  obtain ⟨x,hx⟩:=out
  have card:=(block_tree_sixteen M hb hn).1
  have single : annex M={x}:=by
    ext y
    exact ⟨fun hy=>Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp card hy hx),
      fun hy=>Finset.mem_singleton.mp hy ▸ hx⟩
  obtain ⟨p,A,_,_⟩:=marked_leaf M hb hn x single
  obtain ⟨t,C⟩:=original_collar M A P size
  exact ⟨p,x,t,C⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea
open DiskCovering.N30.Lower.B16.Leaf (Frame amount_max amount_nonnegative complement four_area total_cap)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Classification.OwnerAreaBudget
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def amount (f : D.Face) : ℝ := 8*D.rho^2*area f D.rho

private theorem owner_next (i : Fin 16) : DiskCovering.N30.Lower.B16.Leaf.Price.own (i.val+1)=DiskCovering.N30.Lower.B16.Leaf.Price.own (i+1).val := by
  change DiskCovering.N30.Lower.B16.Leaf.Price.node (16+(i.val+1)%16)=DiskCovering.N30.Lower.B16.Leaf.Price.node (16+((i.val+1)%16)%16)
  rw [Nat.mod_mod]

theorem cycle_value (z : DiskCovering.N30.Lower.B16.Leaf.Price.Site→Point) :
    DiskCovering.N30.Lower.B16.Leaf.Price.valuation z (DiskCovering.N30.Lower.B16.Leaf.Price.cycle DiskCovering.N30.Lower.B16.Leaf.Price.own)=4*∑ i : Fin 16,cross (z (DiskCovering.N30.Lower.B16.Leaf.Price.own i.val)) (z (DiskCovering.N30.Lower.B16.Leaf.Price.own (i+1).val)) := by
  let term (i : ℕ):=4*cross (z (DiskCovering.N30.Lower.B16.Leaf.Price.own i)) (z (DiskCovering.N30.Lower.B16.Leaf.Price.own (i+1)))
  have seq : (List.range 16).map term=List.ofFn (fun i : Fin 16=>term i.val):=by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  rw [DiskCovering.N30.Lower.B16.Leaf.Price.cycle,DiskCovering.N30.Lower.B16.Leaf.Price.sum_value]
  simp only [DiskCovering.N30.Lower.B16.Leaf.Price.side_value]
  change ((List.range 16).map term).sum=_
  rw [seq,List.sum_ofFn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [term,owner_next i]

/-- Reversing both the index order and the plane reflection preserves the same
signed sum on the actual outside owner polygon. -/
theorem owner_cycle (z : DiskCovering.N30.Lower.B16.Leaf.Price.Site→Point) (rev : Bool) (I : Fin 16≃Fin D.B)
    (step : ∀ i,if rev then D.boundary.next (I (i+1))=I i else I (i+1)=D.boundary.next (I i))
    (names : ∀ i : Fin 16,z (DiskCovering.N30.Lower.B16.Leaf.Price.own i.val)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror rev (D.center (D.boundary.owner (I i)))) :
    DiskCovering.N30.Lower.B16.Leaf.Price.valuation z (DiskCovering.N30.Lower.B16.Leaf.Price.cycle DiskCovering.N30.Lower.B16.Leaf.Price.own)=8*D.rho^2*∑ f : D.Face,area f D.rho := by
  let O (i : Fin D.B):=D.center (D.boundary.owner i)
  let cost (i : Fin D.B):=cross (O i) (O (D.boundary.next i))
  have total : (∑ i : Fin 16,cost (I i))=(2*D.rho^2)*∑ f : D.Face,area f D.rho:=
    (Equiv.sum_comp I cost).trans (flux_eq D)
  rw [cycle_value]
  cases rev with
  | false =>
    have term (i : Fin 16) : cross (z (DiskCovering.N30.Lower.B16.Leaf.Price.own i.val)) (z (DiskCovering.N30.Lower.B16.Leaf.Price.own (i+1).val))=cost (I i):=by
      rw [names i,names (i+1)]
      simp only [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror,Bool.false_eq_true,ite_false]
      rw [show I (i+1)=D.boundary.next (I i) from step i]
    simp_rw [term]
    rw [total];ring
  | true =>
    have term (i : Fin 16) : cross (z (DiskCovering.N30.Lower.B16.Leaf.Price.own i.val)) (z (DiskCovering.N30.Lower.B16.Leaf.Price.own (i+1).val))=cost (I (i+1)):=by
      rw [names i,names (i+1)]
      dsimp only [cost,O]
      rw [show D.boundary.next (I (i+1))=I i from step i]
      dsimp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror,cross];ring
    have shift : (∑ i : Fin 16,cost (I (i+1)))=∑ i : Fin 16,cost (I i):=
      Equiv.sum_comp (Equiv.addRight (1:Fin 16)) (fun i=>cost (I i))
    simp_rw [term]
    rw [shift,total];ring

theorem all_amount : (∑ f : D.Face,amount D f)=8*D.rho^2*∑ f : D.Face,area f D.rho:=by
  simp only [amount,Finset.mul_sum]

theorem selected_amount {d : ℕ} (S : Fin d ↪ D.Face) :
    (∑ i,amount D (S i))=8*D.rho^2*∑ i,area (S i) D.rho:=by simp only [amount,Finset.mul_sum]

theorem paid_areas {p x : Fin D.m} (F : Frame D p x) {d : ℕ} (S : Fin d ↪ D.Face)
    (hb : D.B=16) (hn : D.m≤30) {h : 4≤d}
    (h4 : Finset.univ.image (fun i : Fin 4=>S (i.castLE h))=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x) :
    (∑ i : Fin 4,amount D (S (i.castLE h)))≤8*D.rho^2*4 ∧
    (∑ f : D.Face,amount D f)≤8*D.rho^2*(4+38*(12990382/10000000)) ∧
    0≤(∑ f : D.Face,amount D f)-(∑ i,amount D (S i)) ∧
    (∑ f : D.Face,amount D f)-(∑ i,amount D (S i))≤8*D.rho^2*((42-(d:ℝ))*(12990382/10000000)) ∧
    ∀ i,0≤amount D (S i) ∧ amount D (S i)≤8*D.rho^2*(12990382/10000000) := by
  let B : Fin 4 ↪ D.Face:=⟨fun i=>S (i.castLE h),fun i j eq=>Fin.castLE_injective h (S.injective eq)⟩
  have scale : 0≤8*D.rho^2:=by positivity
  have fs: Finset.univ.image B=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x:=h4
  have first:=four_area D F
  rw [←fs,Finset.sum_image B.injective.injOn] at first
  have total:=total_cap D F hb hn
  have comp:=complement D S hb hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (∑ i,amount D (B i))≤_
    rw [selected_amount]
    exact mul_le_mul_of_nonneg_left first scale
  · rw [all_amount]
    exact mul_le_mul_of_nonneg_left total scale
  · rw [all_amount,selected_amount,←mul_sub]
    exact mul_nonneg scale comp.1
  · rw [all_amount,selected_amount,←mul_sub]
    exact mul_le_mul_of_nonneg_left comp.2 scale
  · exact fun i=>⟨mul_nonneg scale (amount_nonnegative D _),mul_le_mul_of_nonneg_left (amount_max D _) scale⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Classification.B17Profile.Outer.SeventeenProfile
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def sideSq (a b : Fin D.m):=(length (vsub (D.center a) (D.center b))/D.rho)^2

/-- All three sine-law rods and the determinant use the same physical circumradius. -/
theorem circle_data (g : D.Face) {s C B : Fin D.m}
    (sm : s∈g.val) (cm : C∈g.val) (bm : B∈g.val) (sc : s≠C) (sb : s≠B) (ne : C≠B) :
    let x:=angleAt s g;let y:=angleAt C g;let z:=angleAt B g
    ∃R : ℝ,0≤R ∧ R≤1 ∧ x+y+z=Real.pi ∧
      area g D.rho=2*R^2*Real.sin x*Real.sin y*Real.sin z ∧
      sideSq D B C=4*R^2*(Real.sin x)^2 ∧ sideSq D s B=4*R^2*(Real.sin y)^2 ∧
      sideSq D C s=4*R^2*(Real.sin z)^2:=by
  let p:=D.center s;let q:=D.center C;let d:=D.center B
  let o:=D.witness g;let rad:=length (vsub p o)
  let x:=vertexAngle p q d;let y:=vertexAngle q d p;let z:=vertexAngle d p q
  have ax : angleAt s g=x:=named_angle sm cm bm sc sb ne
  have ay : angleAt C g=y:=named_angle cm bm sm ne sc.symm sb.symm
  have az : angleAt B g=z:=named_angle bm sm cm sb.symm ne.symm sc
  have ar:=named_area (r:=D.rho) sm cm bm sc sb ne
  have pos : orient p q d≠0:=D.normalizedCover.no_three_collinear _ _ _ sc ne sb
  have cq : sqDist q o=rad^2:=by
    have hs:=D.witness_nearest g sm
    have hq:=D.witness_nearest g cm
    have eqd:=le_antisymm (hq.2 s) (hs.2 C)
    calc
      _=sqDist o q:=sqDist_swap _ _
      _=sqDist o p:=eqd
      _=rad^2:=by dsimp only [rad]; rw [length_sq];exact sqDist_swap _ _
  have cd : sqDist d o=rad^2:=by
    have hs:=D.witness_nearest g sm
    have hd:=D.witness_nearest g bm
    have eqd:=le_antisymm (hd.2 s) (hs.2 B)
    calc
      _=sqDist o d:=sqDist_swap _ _
      _=sqDist o p:=eqd
      _=rad^2:=by dsimp only [rad]; rw [length_sq];exact sqDist_swap _ _
  have cp : sqDist p o=rad^2:=by dsimp only [rad]; rw [length_sq]; rfl
  have rad0 : 0≤rad:=length_nonneg _
  have rad1 : rad≤D.rho:=by
    apply (sq_le_sq₀ rad0 D.radius_nonneg).mp
    rw [←cp,sqDist_swap]
    exact D.witness_rods g sm
  have bar:=DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine rad0 cp cq cd pos
  have first:=DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine rad0 cq cd cp (show orient q d p≠0 by rwa [orient_rotate p q d])
  have last:=DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine rad0 cd cp cq (show orient d p q≠0 by rwa [orient_rotate q d p,orient_rotate p q d])
  change length (vsub q d)=2*rad*Real.sin x at bar
  change length (vsub d p)=2*rad*Real.sin y at first
  change length (vsub p q)=2*rad*Real.sin z at last
  rw [length_vsub_swap p q] at last
  have tri : x+y+z=Real.pi:=DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum pos
  have ur : 0<D.rho:=Classification.OwnerAreaBudget.positive_radius D
  refine ⟨rad/D.rho,div_nonneg rad0 ur.le,(div_le_one ur).mpr rad1,?_,?_,?_,?_,?_⟩
  · simpa only [ax,ay,az] using tri
  · rw [ax,ay,az,ar]
    change |cross (vsub q p) (vsub d p)|/(2*D.rho^2)=_
    rw [abs_cross,last,first]
    change _*_*Real.sin x/(2*D.rho^2)=_
    ring
  · rw [ax];change (length (vsub d q)/D.rho)^2=_
    rw [length_vsub_swap d q,bar];ring
  · rw [ay];change (length (vsub p d)/D.rho)^2=_
    rw [length_vsub_swap p d,first];ring
  · rw [az];change (length (vsub q p)/D.rho)^2=_
    rw [last];ring

theorem face_price (f : D.Face) {x y z : Fin D.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (N : ℕ) (np : 0<N) (w u v k l m cap : ℝ)
    (base : max w (max u v)*Real.pi≤cap+error N k l m)
    (grid : ∀i j h : ℕ,i+j+h=N → part w k (node N i)+part u l (node N j)+part v m (node N h)≤cap) :
    area f D.rho+w*angleAt x f+u*angleAt y f+v*angleAt z f+
      (k*sideSq D z y+l*sideSq D x z+m*sideSq D y x)/4≤cap+error N k l m:=by
  obtain ⟨R,R0,R1,total,ar,rx,ry,rz⟩:=circle_data D f xf yf zf xy xz yz
  have X:=angle_domain xf;have Y:=angle_domain yf;have Z:=angle_domain zf
  have cap1:=simplex N np w u v k l m cap grid X.1 Y.1 Z.1 total
  dsimp only [part] at cap1
  simp only [Real.cos_two_mul_eq_one_sub] at cap1
  have det:=determinant total
  let K:=max w (max u v)
  have cap0 : w*angleAt x f+u*angleAt y f+v*angleAt z f≤cap+error N k l m:=by
    have pa:=mul_le_mul_of_nonneg_right (le_max_left w (max u v)) X.1
    have pb:=mul_le_mul_of_nonneg_right ((le_max_left u v).trans (le_max_right w (max u v))) Y.1
    have pc:=mul_le_mul_of_nonneg_right ((le_max_right u v).trans (le_max_right w (max u v))) Z.1
    have eq:=congrArg (fun h : ℝ=>K*h) total
    dsimp only [K] at eq;linarith only [pa,pb,pc,base,eq]
  have s : R^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ R0 R1 2
  have one:=mul_le_mul_of_nonneg_left cap1 (sq_nonneg R)
  have zero:=mul_le_mul_of_nonneg_left cap0 (sub_nonneg.mpr s)
  have mass:=congrArg (fun a : ℝ=>R^2*a) det
  rw [ar,rx,ry,rz]
  linarith only [one,zero,mass]

theorem paid (r : Row) (ok : check r=true)
    (f : D.Face) {x y z : Fin D.m} (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f D.rho+rate r.wx*angleAt x f+rate r.wy*angleAt y f+rate r.wz*angleAt z f+
      (rate r.kx*sideSq D z y+rate r.ky*sideSq D x z+rate r.kz*sideSq D y x)/4≤(r.fare:ℝ)/1000000:=by
  obtain ⟨a,g⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨base,est⟩:=of_decide_eq_true a
  have scale : money (20000*r.raw)=(r.raw:ℝ)/1000000:=by dsimp only [money];push_cast;ring
  have maxW : max (rate r.wx) (max (rate r.wy) (rate r.wz))=(r.maxRate:ℝ):=by
    dsimp only [rate,DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row.maxRate]
    push_cast
    rw [max_div_div_right (by norm_num : (0:ℝ)≤10000),max_div_div_right (by norm_num : (0:ℝ)≤10000)]
  have zero : max (rate r.wx) (max (rate r.wy) (rate r.wz))*Real.pi≤money (20000*r.raw):=by
    rw [maxW,scale];exact (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.pi_bound r.maxRate).trans (by exact_mod_cast base)
  have e : 0≤DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error 192 (rate r.kx) (rate r.ky) (rate r.kz):=by dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error];positivity
  have S:=face_price D f xf yf zf xy xz yz 192 (by decide) _ _ _ _ _ _ _ (zero.trans (le_add_of_nonneg_right e))
    (fun i j h eq=>grid_sound g eq)
  rw [scale] at S
  have T : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error 192 (rate r.kx) (rate r.ky) (rate r.kz)≤(r.error:ℝ):=by
    let K:=(3+|rate r.kx|+|rate r.ky|+|rate r.kz|)/4
    have p : 0≤K:=by dsimp only [K];positivity
    have pi:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
    have v:=mul_le_mul_of_nonneg_left pi p
    dsimp only [K,rate] at v
    dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error,DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row.error,rate]
    push_cast
    linarith only [v]
  have B : (r.raw:ℝ)/1000000+(r.error:ℝ)≤(r.fare:ℝ)/1000000:=by exact_mod_cast est
  linarith only [S,T,B]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle
end

section
namespace DiskCovering.N30.Lower.B17.Base16.ElevenLow.Star
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.Basic.VectorAngle Function DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {c : Fin n→Point} {r : ℝ} (h : NormalizedCover c r)
variable {z : Fin n} (hz : z∉unitBoundaryCells c)

structure Circuit (c : Fin n→Point) (z : Fin n) where
  size : ℕ
  vertex : Fin size→Neighbor c z
  faces : Fin size ≃ IncidentFace c z
  corners : ∀i,(faces i).val.val={z,(vertex i).val,(vertex (finRotate size i)).val}
  positive : ∀i,0<orient (c z) (c (vertex i).val) (c (vertex (finRotate size i)).val)

include h hz in
theorem full_cycle : Nonempty (Circuit c z):=by
  let N:=Neighbor c z
  obtain ⟨xs,_,len,_,_,_⟩:=exists_ordered_internal_link h hz
  have nonempty : xs≠[]:=by intro e;simp [e] at len
  let : Nonempty N:=⟨xs.head nonempty⟩
  let next : N→N:=fun v=>(step h hz v).next
  obtain ⟨x,hx⟩:=DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finite_successor_has_periodic_point next
  let m:=minimalPeriod next x
  have pos : 0<m:=minimalPeriod_pos_of_mem_periodicPts hx
  let v (i : Fin m) : N:=next^[i.val] x
  have distinct : Function.Injective v:=fun i j e=>Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt e)
  have successor (i : Fin m) : v (finRotate m i)=next (v i):=by
    change next^[(finRotate m i).val] x=_
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    calc next^[(i.val+1)%m] x=next^[i.val+1] x:=iterate_mod_minimalPeriod_eq
         _=next (v i):=iterate_succ_apply' _ _ _
  let f (i : Fin m):=(step h hz (v i)).face
  have inj : Function.Injective f:=(step_face_injective h hz).comp distinct
  let u (t : ℕ):=vsub (c (next^[t] x).val) (c z)
  have close : u m=u 0:=by
    have periodic : next^[m] x=x:=by simp [m]
    simp [u,periodic]
  have crossPos : ∀i,i<m→0<cross (u i) (u (i+1)):=by
    intro i _
    simpa only [u,iterate_succ_apply',next] using (step h hz (next^[i] x)).positive
  have total : (∑i : Fin m,faceAngle (f i))=DiskCovering.Geometry.Rod.PositiveCycle.total u m:=by
    calc _=∑i : Fin m,angle (u i.val) (u (i.val+1)):=by
           apply Finset.sum_congr rfl
           intro i _
           simpa only [f,v,u,iterate_succ_apply',next] using (step h hz (v i)).angle_eq
         _=DiskCovering.Geometry.Rod.PositiveCycle.total u m:=by
           unfold DiskCovering.Geometry.Rod.PositiveCycle.total
           exact Fin.sum_univ_eq_sum_range (fun i=>angle (u i) (u (i+1))) m
  have sum : 2*Real.pi≤∑i : Fin m,faceAngle (f i):=total.symm ▸ DiskCovering.Geometry.Rod.PositiveCycle.angle_sum_ge_two_pi pos u close crossPos
  have onto : Function.Surjective f:=by
    intro a
    by_contra miss
    have no : a∉Finset.univ.image f:=fun e=>by obtain ⟨j,_,eq⟩:=Finset.mem_image.mp e;exact miss ⟨j,eq⟩
    have positive (t : IncidentFace c z) : 0<faceAngle t:=(angle_pos_lt_pi_of_cross_ne (face_cross_ne h t)).1
    have lower:=Finset.sum_lt_sum_of_subset (f:=faceAngle) (Finset.subset_univ (Finset.univ.image f))
      (Finset.mem_univ a) no (positive a) (fun j _ _=>(positive j).le)
    rw [Finset.sum_image inj.injOn,angle_sum_eq_two_pi h hz] at lower
    exact (not_lt_of_ge sum) lower
  refine ⟨⟨m,v,Equiv.ofBijective f ⟨inj,onto⟩,?_,?_⟩⟩
  · intro i
    change (f i).val.val={z,(v i).val,(v (finRotate m i)).val}
    rw [successor];exact (step h hz (v i)).complete_faces
  · intro i
    rw [successor];exact (step h hz (v i)).positive

end
end DiskCovering.N30.Lower.B17.Base16.ElevenLow.Star
end

section
namespace DiskCovering.N30.Lower.B17.Base16.Separator
open DiskCovering.N30.Lower.B17.Separator (price_arc selected_injective side unit)
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open Classification.ShortSeparator (path point)
open Classification.BoundaryFacePrices
open Classification.ShortCaps hiding capFaces capChain coefficients cap_edge outsideFaces outside_flux remaining_turn
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {span : MixedSpan D} (A : Mothers.OneEar.Cut D span)

theorem allocated_budget (F : Fin D.B→D.Face) (inj : Function.Injective F) {a : Fin D.B} {k l : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k))
    (ht : k+l=D.B) (hk : 0<k) (less : k<D.B) (short : k≤9) (hU : D.rho<upperRadius)
    (loc : ∀ j,j∉steps D a k → F j∈Classification.ThreeEdge.outsideFaces D P)
    (paid : let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
      (∑j∈E,(unit*9.25*edgeTurn D j+faceFlux D (F j)-edgeCross D j))≤(E.card:ℝ)*(unit*1.83)) :
    unit*9.25*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D a 0) (point D a k))+
      cross (point D a 0) (D.center P.p)+cross (D.center P.p) (D.center P.s)+cross (D.center P.s) (point D a k)≤
    (l:ℝ)*(unit*1.83)+(((Classification.ThreeEdge.outsideFaces D P).card-l:ℕ):ℝ)*(Classification.AngleSupport.charge:ℝ):=by
  let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
  let V:=Classification.ThreeEdge.outsideFaces D P
  let I:=E.image F
  let ix:=fun j : Fin l=>path D a (k+j.val)
  have cnt : E.card=l:=by dsimp only [E]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), steps_card D a less.le, Finset.card_univ, Fintype.card_fin];omega
  have unique:=path_injOn D a (k:=D.B) le_rfl
  have ij : Function.Injective ix:=by
    intro i j eq
    have same:=unique (Finset.mem_range.mpr (by have :=i.isLt;omega : k+i.val<D.B)) (Finset.mem_range.mpr (by have :=j.isLt;omega : k+j.val<D.B)) eq
    exact Fin.ext (by omega)
  have allix : Finset.univ.image ix=E:=by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
      apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩
      intro hit;obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp hit
      have j0:=Finset.mem_range.mp hj
      have same:=unique (Finset.mem_range.mpr (by omega : j<D.B)) (Finset.mem_range.mpr (by have :=i.isLt;omega : k+i.val<D.B)) eq
      omega
    · rw [cnt,Finset.card_image_of_injective _ ij,Finset.card_univ,Fintype.card_fin]
  have sub : I⊆V:=by
    intro f hf;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hf
    exact loc j (Finset.mem_sdiff.mp hj).2
  have card : (V\I).card=V.card-l:=by rw [Finset.card_sdiff_of_subset sub]; dsimp only [I]; rw [Finset.card_image_of_injective _ inj, cnt]
  have turn : (∑ j∈E,edgeTurn D j)=arcTurn D a k l:=by
    rw [←allix,Finset.sum_image ij.injOn]
    dsimp only [ix];rw [Fin.sum_univ_eq_sum_range (fun j=>edgeTurn D (path D a (k+j))) l]
    simp only [arcTurn,edgeTurn,point,path_step]
  have area : (∑ j∈E,edgeCross D j)=arcCross D a k l:=by
    rw [←allix,Finset.sum_image ij.injOn]
    dsimp only [ix];rw [Fin.sum_univ_eq_sum_range (fun j=>edgeCross D (path D a (k+j))) l]
    simp only [arcCross,edgeCross,point,path_step]
  have pay:=paid
  change (∑j∈E,(unit*9.25*edgeTurn D j+faceFlux D (F j)-edgeCross D j))≤(E.card:ℝ)*(unit*1.83) at pay
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,turn,Classification.ThreeEdge.remaining_turn D ht short P.toChain hU,area,cnt] at pay
  have flow:=Classification.ThreeEdge.outside_flux D ht hk less P
  have partition:=Finset.sum_sdiff sub (f:=faceFlux D)
  change (∑f∈V\I,faceFlux D f)+(∑f∈E.image F,faceFlux D f)=∑f∈V,faceFlux D f at partition
  rw [Finset.sum_image inj.injOn] at partition
  have bound:=Finset.sum_le_sum (s:=V\I) (fun f _=>Classification.ShortCaps.face_charge_le D hU f)
  simp only [Finset.sum_const,nsmul_eq_mul,card] at bound
  change (∑ f∈V\I,faceFlux D f)≤((V.card-l:ℕ):ℝ)*(Classification.AngleSupport.charge:ℝ) at bound
  dsimp only [V] at partition bound
  linarith only [pay,flow,partition,bound]

include A in
theorem budget {a : Fin D.B} {k l : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k))
    (ht : k+l=D.B) (hk : 0<k) (less : k<D.B) (short : k≤9) (hU : D.rho<upperRadius) :
    unit*9.25*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D a 0) (point D a k))+
      cross (point D a 0) (D.center P.p)+cross (D.center P.p) (D.center P.s)+cross (D.center P.s) (point D a k)≤
    (l:ℝ)*(unit*1.83)+(((Classification.ThreeEdge.outsideFaces D P).card-l:ℕ):ℝ)*(Classification.AngleSupport.charge:ℝ) :=by
  apply allocated_budget D (DiskCovering.N30.Lower.B17.Separator.selected D A) (selected_injective D A) P ht hk less short hU _ (price_arc D A P less.le hU)
  intro j hj
  have h:=outside_edge_face D P less.le hj
  by_cases special : j=A.i
  · subst j
    rw [DiskCovering.N30.Lower.B17.Separator.selected,ite_eq_left rfl]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun c=>(Finset.mem_sdiff.mp h).2 ((side D A P).mp c)⟩
  · simpa only [DiskCovering.N30.Lower.B17.Separator.selected,ite_eq_right special] using h

include A in
theorem seventeen {a : Fin D.B} {k : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k)) (hb : D.B=17)
    (hU : D.rho<upperRadius) (pos : 1≤k) (hk : k≤7) : 34-k<(Classification.ThreeEdge.outsideFaces D P).card:=by
  let j : Fin 7:=⟨k-1,by omega⟩
  have eq : j.val+1=k:=by dsimp [j];omega
  have cert:=Classification.ThreeEdge.Price.shared_checked j;rw [eq] at cert
  have floor:=residual_of_boundary_bill D P 17 17 hb hU pos (by omega) (by omega) cert
    (budget D A P (l:=17-k) (by omega) pos (by omega) (by omega) hU)
  omega

include A in
theorem eighteen {a : Fin D.B} {k : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k)) (hb : D.B=18)
    (hU : D.rho<upperRadius) (pos : 1≤k) (hk : k≤8) : 33-k<(Classification.ThreeEdge.outsideFaces D P).card:=by
  let j : Fin 8:=⟨k-1,by omega⟩
  have eq : j.val+1=k:=by dsimp [j];omega
  have cert:=Classification.ThreeEdge.Price.eighteen_checked j;rw [eq] at cert
  have floor:=residual_of_boundary_bill D P 18 15 hb hU pos (by omega) (by omega) cert
    (budget D A P (l:=18-k) (by omega) pos (by omega) (by omega) hU)
  omega

end
end DiskCovering.N30.Lower.B17.Base16.Separator
end

section

namespace DiskCovering.N30.Lower.B17.Base16.B18.CappedArc
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross dot sqDist_eq sqNorm)

open Energy.Schur.Exact.HermitianSchur Energy.Schur.SharedSchurKernel DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Fin.NatCast

abbrev Node := Fin 40
def atNode (v : Nat) : Node := (v : Node)

structure Sector where
  lo : ℚ
  hi : ℚ
  x : ℚ
  y : ℚ
  offset : ℚ
  deriving Inhabited

def Sector.support (s : Sector) : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate :=
  ⟨(s.lo+s.hi)/2, (s.hi-s.lo)/2, s.x, s.y, s.offset, 3/(4*10^15)⟩

inductive Charge where
  | rod (i j : Nat) (weight : Nat)
  | tie (i j k : Nat) (weight : Int)
  | unit (i : Nat) (weight : Int)
  | sector (i j : Nat) (s : Sector) (weight : Nat)
  deriving Inhabited

def Charge.terms : Charge → Terms 40
  | .rod i j w => [(w,.rod (atNode i) (atNode j))]
  | .tie i j k w => [(w,.rod (atNode i) (atNode j)),(-w,.rod (atNode i) (atNode k))]
  | .unit i w => [(w,.norm (atNode i))]
  | .sector i j s w => scale w
      [(s.x,.rod (atNode i) (atNode j)),(1-s.x,.norm (atNode i)),
       (s.x^2+s.y^2-s.x,.norm (atNode j)),(-2*s.y,.cross (atNode i) (atNode j))]

def Charge.cost : Charge → ℚ
  | .rod _ _ w => w*upperRadiusQ^2
  | .tie _ _ _ _ => 0
  | .unit _ w => w
  | .sector _ _ s w => w*(1+s.x^2+s.y^2-2*s.offset)

structure Row where
  word : List Nat
  span : Nat
  lo : ℚ
  hi : ℚ
  cosMax : ℚ
  charges : List Charge
  deriving Inhabited

def Row.form (r : Row) : Terms 40 :=
  r.charges.flatMap Charge.terms ++ [(-1000000000, .rod (atNode 0) (atNode r.span))]

def Charge.arcCheck : Charge → Bool
  | .sector _ _ s _ => DiskCovering.Geometry.Circle.RationalArcSupport.check s.support
  | _ => true

def Row.check (r : Row) : Bool :=
  decide (r.span=r.word.sum+1 ∧ r.span<18 ∧ (r.charges.map Charge.cost).sum <
     1000000000*(2-2*r.cosMax)) &&
  Exact.Interval.UnitTurnCosine.check r.lo r.hi (-2) r.cosMax &&
  r.charges.all Charge.arcCheck && Energy.Schur.Exact.HermitianSchur.check r.form

noncomputable section

def Charge.Realized (z : Node → Point) (a : Nat → ℝ) : Charge → Prop
  | .rod i j _ => sqDist (z (atNode i)) (z (atNode j)) ≤ upperRadius^2
  | .tie i j k _ => sqDist (z (atNode i)) (z (atNode j)) = sqDist (z (atNode i)) (z (atNode k))
  | .unit i _ => sqNorm (z (atNode i)) = 1
  | .sector i j s _ => z (atNode i) = boundaryPoint (a i) ∧ z (atNode j) = boundaryPoint (a j) ∧
      (s.lo : ℝ) ≤ a j-a i ∧ a j-a i ≤ (s.hi : ℝ)

theorem phase (a b : ℝ) : boundaryPoint (b-a) =
    (dot (boundaryPoint a) (boundaryPoint b), cross (boundaryPoint a) (boundaryPoint b)) := by
  apply Prod.ext <;> simp only [boundaryPoint,dot,cross,mul_sub,Real.sin_sub,Real.cos_sub] <;> ring

theorem Charge.bill (z : Node → Point) (a : Nat → ℝ) (c : Charge) (ok : c.Realized z a)
    (tested : c.arcCheck = true) : eval z c.terms ≤ (c.cost : ℝ) := by
  cases c with
  | rod i j w =>
    simpa only [terms,cost,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,add_zero,Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow,
      upperRadius] using mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg w (α := ℝ))
  | tie i j k w =>
    change sqDist _ _ = sqDist _ _ at ok
    simp only [terms,cost,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_intCast,Rat.cast_neg,Rat.cast_zero,add_zero,ok]
    linarith
  | unit i w =>
    change sqNorm _ = 1 at ok
    simp [terms,cost,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,ok]
  | sector i j s w =>
    obtain ⟨one,two,lo,hi⟩ := ok
    have inside : |a j-a i-(s.support.midpoint : ℝ)|≤(s.support.halfwidth : ℝ) := by
      simp only [Sector.support,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
      apply abs_le.mpr
      constructor <;> linarith only [lo,hi]
    have h := DiskCovering.Geometry.Circle.RationalArcSupport.sound s.support tested (a j-a i) inside
    rw [phase] at h
    change (s.offset : ℝ) ≤ (s.x : ℝ)*dot (boundaryPoint (a i)) (boundaryPoint (a j)) +
      (s.y : ℝ)*cross (boundaryPoint (a i)) (boundaryPoint (a j)) at h
    simp only [terms,eval_scale,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,cost,one,two,sqDist_eq,boundaryPoint_sqNorm,
      Rat.cast_natCast,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_neg,
      Rat.cast_ofNat,Rat.cast_one,add_zero,mul_one]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg w (α := ℝ))
    linarith only [h]

theorem charge_sum (z : Node → Point) (cs : List Charge)
    (paid : ∀ c ∈ cs, eval z c.terms ≤ (c.cost : ℝ)) :
    eval z (cs.flatMap Charge.terms) ≤ ((cs.map Charge.cost).sum : ℝ) := by
  induction cs with
  | nil => simp [eval]
  | cons c cs ih =>
    simp only [List.flatMap_cons,eval_append,List.map_cons,List.sum_cons,Rat.cast_add]
    exact add_le_add (paid c List.mem_cons_self) (ih fun d hd => paid d (List.mem_cons_of_mem _ hd))

/-- The entire forbidden interval is excluded on one set of physical coordinates.
The two endpoint terms belong to the same Schur form as all rod and tie payments. -/
theorem Row.excludes (r : Row) (checked : r.check = true) (z : Node → Point) (a : Nat → ℝ)
    (realized : ∀ c ∈ r.charges, c.Realized z a) (start : z (atNode 0) = boundaryPoint (a 0))
    (stop : z (atNode r.span) = boundaryPoint (a r.span))
    (lo : (r.lo : ℝ) ≤ a r.span-a 0) (hi : a r.span-a 0 ≤ (r.hi : ℝ)) : False := by
  simp only [Row.check,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_,_,strict⟩,cosine⟩,arcs⟩,positive⟩ := checked
  have upper := (Exact.Interval.UnitTurnCosine.sound _ _ _ _ cosine _ ⟨lo,hi⟩).2
  have compare : ((r.charges.map Charge.cost).sum : ℝ) < 1000000000*(2-2*(r.cosMax : ℝ)) := by
    exact_mod_cast strict
  have bound := charge_sum z r.charges (fun c hc =>
    c.bill z a (realized c hc) (List.all_eq_true.mp arcs c hc))
  have nn := Energy.Schur.Exact.HermitianSchur.check_sound r.form positive z
  simp only [Row.form,eval_append,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_neg,Rat.cast_ofNat,add_zero,
    start,stop,sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_dot] at nn
  rw [show a 0-a r.span = -(a r.span-a 0) by ring, mul_neg, Real.cos_neg] at nn
  linarith only [upper, compare, bound, nn]

end
end DiskCovering.N30.Lower.B17.Base16.B18.CappedArc
end
