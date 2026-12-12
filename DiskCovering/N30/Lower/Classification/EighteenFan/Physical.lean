module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Prices
public import DiskCovering.N30.Lower.Classification.EighteenEar.ThreeDeep

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le sqNorm vsmul vsub)
open DiskCovering.Geometry.Radial (sqDist_vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanProjection DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry DiskCovering.N30.Lower.Classification.TwoFanRoleData DiskCovering.N30.Lower.Classification.PhysicalRim
open TwoFan.Prices.Radial TwoFan.Radial.Prices DiskCovering.Geometry.Wheel.PolarChordDistance Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators Classical
noncomputable section

def atIndex (j : Fin 6) : I := ⟨j.val,by omega⟩
def faceAt {n : ℕ} {c : Fin n→Point} {Q : Finset (Fin n)} (A : Data c Q)
    (size : A.size=9) (baseIndex : Fin A.size) (j : Fin 6) := A.insideFace (DiskCovering.N30.Lower.Classification.TwoFanTours.index size baseIndex (atIndex j))

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=9) (b : Fin P.size)

def readPoint (v : Fin M.diagram.m) (n : N) : Point :=
  if n.val<9 then raw P hk b ⟨n.val%9,Nat.mod_lt _ (by decide)⟩
  else if n.val<18 then M.diagram.center (vertex P hk b ⟨(n.val-9)%9,Nat.mod_lt _ (by decide)⟩)
  else if n.val=18 then M.diagram.center v
  else M.diagram.witness (faceAt P hk b ⟨(n.val-19)%6,Nat.mod_lt _ (by decide)⟩)

theorem anchor (v : Fin M.diagram.m) (i : I) :
    readPoint M P hk b v (node i.val)=raw P hk b i := by
  simp [readPoint,node,Nat.mod_eq_of_lt (show i.val<25 by omega),Nat.mod_eq_of_lt i.isLt,i.isLt]

theorem shell (v : Fin M.diagram.m) (i : I) :
    readPoint M P hk b v (node (9+i.val))=M.diagram.center (vertex P hk b i) := by
  simp [readPoint,node,Nat.mod_eq_of_lt (show 9+i.val<25 by omega),show ¬9+i.val<9 by omega,
    show 9+i.val<18 by omega,Nat.mod_eq_of_lt i.isLt]

theorem deep (v : Fin M.diagram.m) : readPoint M P hk b v (node 18)=M.diagram.center v:=by simp [readPoint,node]
theorem joint (v : Fin M.diagram.m) (j : Fin 6) :
    readPoint M P hk b v (node (19+j.val))=M.diagram.witness (faceAt P hk b j):=by
  simp [readPoint,node,Nat.mod_eq_of_lt (show 19+j.val<25 by omega),show ¬19+j.val<9 by omega,
    show ¬19+j.val<18 by omega,show 19+j.val≠18 by omega,Nat.mod_eq_of_lt j.isLt]

private theorem actual_rods {v : Fin M.diagram.m} (touch : ∀ j,v∈(faceAt P hk b j).val) (e : E) :
    sqDist (readPoint M P hk b v (edge e).1) (readPoint M P hk b v (edge e).2)≤M.diagram.rho^2 := by
  let D:=M.diagram
  have rim (i : I) : sqDist (raw P hk b i) (D.center (vertex P hk b i))≤D.rho^2 ∧
      sqDist (raw P hk b i) (D.center (vertex P hk b (finRotate 9 i)))≤D.rho^2:=by
    simp only [raw,vertex,index_next]
    exact ⟨(carrier_rods D P _).1,(carrier_rods D P _).2.1⟩
  have inner (j : Fin 6) : sqDist (D.witness (faceAt P hk b j)) (D.center (vertex P hk b (atIndex j)))≤D.rho^2 ∧
      sqDist (D.witness (faceAt P hk b j)) (D.center (vertex P hk b (finRotate 9 (atIndex j))))≤D.rho^2 ∧
      sqDist (D.witness (faceAt P hk b j)) (D.center v)≤D.rho^2:=by
    obtain ⟨_,_,a,c,_⟩:=directed_edge_owners D.normalizedCover _ (P.inside_edge (index hk b (atIndex j)))
    simp only [vertex,index_next]
    exact ⟨D.witness_rods _ a,D.witness_rods _ c,D.witness_rods _ (touch j)⟩
  have classification : ∀ e : E,
      (∃ i : I,edge e=(node i.val,node (9+i.val)) ∨ edge e=(node i.val,node (9+(finRotate 9 i).val))) ∨
      (∃ j : Fin 6,edge e=(node (19+j.val),node (9+(atIndex j).val)) ∨
        edge e=(node (19+j.val),node (9+(finRotate 9 (atIndex j)).val)) ∨ edge e=(node (19+j.val),node 18)):=by decide +kernel
  rcases classification e with ⟨i,h|h⟩|⟨j,h|h|h⟩
  · simpa only [h,anchor,shell] using (rim i).1
  · simpa only [h,anchor,shell] using (rim i).2
  · simpa only [h,joint,shell] using (inner j).1
  · simpa only [h,joint,shell] using (inner j).2.1
  · simpa only [h,joint,deep] using (inner j).2.2

private theorem supply (hb : M.diagram.B≤18) (whole : originalBlock M.root=interiorSites M.diagram.center) :
    0.943532≤∑ i : I,aperture M.diagram P (index hk b i) := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [whole];exact Finset.sdiff_subset
  have hw:=signed_carrier_winding D M.root hU sub P
  obtain ⟨r,C⟩:=encode (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.reindex P hk b (DiskCovering.N30.Lower.Classification.TwoFanMultiplicity.physical P hk hU (by omega) hw))
  let Z:=(active r).image (site D P hk b)
  have card : Z.card=(if r=0 then 9 else 8):=by
    dsimp only [Z,D]
    rw [Finset.card_image_of_injOn (show Set.InjOn (site M.diagram P hk b) (active r) from C.injective)]
    exact (show ∀ r : Fin 10,(active r).card=(if r=0 then 9 else 8) by decide +kernel) r
  have total : (∑ i,amount D P hk b r i)=∑ j∈Z,D.halfArc j:=by
    dsimp only [Z]
    rw [Finset.sum_image (show Set.InjOn (site D P hk b) (active r) from by dsimp only [D]; exact C.injective)]
    simp [amount,Finset.sum_ite_mem]
  have le (i : I) : amount D P hk b r i≤aperture D P (index hk b i):=by
    unfold amount
    split
    · exact le_rfl
    · exact (D.halfArc_pos _).le
  have actual:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>le i)
  rw [total] at actual
  have budget:=DiskCovering.N30.Lower.Classification.TwoFanFootprints.budget D hU Z
  have n : (D.B:ℝ)≤18:=by exact_mod_cast hb
  rw [card] at budget
  by_cases distinct : r=0 <;> simp [distinct] at budget <;> linarith only [budget,actual,n,Real.pi_gt_d6]

structure Frame where
  g : I→ℝ
  a : I→ℝ
  t : I→ℝ
  convert : Point→Point
  cap : ∀ i,g i≤0.794
  turn : ∑ i,g i=2*Real.pi
  aperture : ∀ i,0≤a i ∧ a i≤0.219806
  supply : 0.943532≤∑ i,a i
  radial : ∀ i,load (a i)≤t i
  limit : ∀ i,(L:ℝ)+t i≤6
  pin : ∀ i,convert (raw P hk b i)=vsmul ((L:ℝ)+t i) (boundaryPoint (base i+deviation g i))
  rods : ∀ p q : Point,sqDist p q≤M.diagram.rho^2 → length (vsub (convert p) (convert q))≤1
  g_eq : g=gap P hk b
  a_eq : a=fun i=>DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry.aperture M.diagram P (index hk b i)
  t_eq : t=fun i=>excess M.diagram P (index hk b i)

theorem frame (hb : M.diagram.B≤18) (whole : originalBlock M.root=interiorSites M.diagram.center) :
    Nonempty (Frame M P hk b) := by
  let D:=M.diagram
  let g:=gap P hk b
  let a:=fun i=>aperture D P (index hk b i)
  let t:=fun i=>excess D P (index hk b i)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [whole];exact Finset.sdiff_subset
  have hw:=signed_carrier_winding D M.root hU sub P
  obtain ⟨caps,turn,_⟩:=angular_data P hk b hU hw
  obtain ⟨φ,polar⟩:=raw_phases P hk b hU
  obtain ⟨c,fix⟩:=shift turn φ
  let convert:=fun p : Point=>rotatePoint (-c) (vsmul (Q:ℝ) p)
  refine ⟨⟨g,a,t,convert,(fun i=>by have h:=caps i; norm_num [TwoFan.Prices.cap] at h ⊢; exact h),turn,(fun i=>⟨(D.halfArc_pos _).le,half_cap D hU _⟩),
    supply M P hk b hb whole,(fun i=>excess_lower D P hU _),?_,?_,?_,rfl,rfl,rfl⟩⟩
  · intro i
    let f:=P.outsideFace (index hk b i)
    have clipped:=((f.witness_mem D.normalizedCover.no_three_collinear _ (f.labels_mem 0)).1)
    have lens : length f.witness≤1:=length_le_of_sq_le (by norm_num)
      (by simpa [sqNorm,inUnitDisk,sqDist] using clipped)
    have scale:=mul_le_mul_of_nonneg_left lens (by norm_num [Q] : (0:ℝ)≤Q)
    change (L:ℝ)+((Q:ℝ)*length f.witness-L)≤6
    have q : (Q:ℝ)≤6:=by norm_num [Q]
    linarith only [scale,q]
  · intro i
    have aeq : 2*Real.pi*((φ+anglePrefix g i)/(2*Real.pi))=φ+anglePrefix g i:=by field_simp [Real.pi_ne_zero]
    have radius : (L:ℝ)+t i=(Q:ℝ)*length (raw P hk b i):=by dsimp [t,excess,sizeAt,raw];ring
    have pos : vsmul (Q:ℝ) (raw P hk b i)=vsmul ((L:ℝ)+t i) (boundaryPoint ((φ+anglePrefix g i)/(2*Real.pi))):=by
      rw [radius];nth_rewrite 1 [polar i]
      ext <;> dsimp only [vsmul,polarPoint,boundaryPoint] <;> rw [aeq] <;> ring
    have linear (u : ℝ) (x : Point) : rotatePoint (-c) (vsmul u x)=vsmul u (rotatePoint (-c) x):=by
      ext <;> dsimp [rotatePoint,vsmul] <;> ring
    dsimp only [convert];rw [pos,linear,DiskCovering.Geometry.Radial.BoundaryPhase.rotate_to_origin,fix]
  · intro p q h
    apply length_le_of_sq_le (by norm_num)
    change sqDist (rotatePoint (-c) _) (rotatePoint (-c) _)≤(1:ℝ)^2
    rw [DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint,sqDist_vsmul]
    have scale:=mul_le_mul_of_nonneg_left (h.trans
      (pow_le_pow_left₀ D.radius_nonneg hU.le 2)) (sq_nonneg (Q:ℝ))
    simpa only [←mul_pow,scale_identity] using scale

/-- No physical site can occur in the six consecutive original inside faces
of an eighteen-owner nine-shell block, for any choice of the first rim edge. -/
theorem forbidden (hb : M.diagram.B≤18) (whole : originalBlock M.root=interiorSites M.diagram.center)
    (v : Fin M.diagram.m) : ¬∀ j,v∈(faceAt P hk b j).val := by
  intro hit
  obtain ⟨S⟩:=frame M P hk b hb whole
  let z:=fun i=>S.convert (readPoint M P hk b v i)
  refine paid S.g S.a S.t S.cap S.turn S.aperture S.supply S.radial S.limit z ?_
    (fun e=>S.rods _ _ (actual_rods M P hk b hit e))
  intro i
  dsimp only [z];rw [anchor,S.pin]

end
end DiskCovering.N30.Lower.Classification.EighteenFan
