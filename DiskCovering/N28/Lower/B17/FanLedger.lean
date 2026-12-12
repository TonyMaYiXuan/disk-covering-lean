module

public import DiskCovering.N28.Lower.B17.FiveStepPrice

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FanSpan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Rod.TwoLayerBoundaryCount
open B16.OwnerCaps.Radial (rad posrad pair_polar)
open scoped BigOperators Classical
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A hQ E)

def base (i : Fin A.rim.size) := A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
def node (a : Fin C.count) (j : Nat) := point (d (C.owner (visit a j)))
def triangles (a : Fin C.count) (s : Point) (j : Nat) := faceArea (node a j) (node a (j+1)) s
def middle (i : Fin A.rim.size) (j : Nat) := if h:j<A.advance i then value (A.middleFace i ⟨j,h⟩) else 0
def inside (i : Fin A.rim.size) := (Finset.univ : Finset (Fin (A.advance i))).image (A.middleFace i)
def selected (i : Fin A.rim.size) := if i=T.cut.1 then insert E.val (inside A i) else inside A i

include A in
theorem corner_known (f : VoronoiFace d) {a b c : Fin 28} (edge : (a,b)∈sides f)
    (hc : c∈f.val) (ha : c≠a) (hb : c≠b) : Corner f a b c := by
  obtain ⟨u,K⟩:=corner_of_edge A.diagram.normalized f edge
  rw [K.vertices] at hc
  simpa only [show c=u from Finset.mem_singleton.mp ((Finset.mem_insert.mp ((Finset.mem_insert.mp hc).resolve_left ha)).resolve_left hb)] using K

theorem middle_area (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    value (A.middleFace i j)=faceArea (node (base A i) (T.ownerPrefix i j.val))
      (node (base A i) (T.ownerPrefix i (j.val+1))) (point (d (A.rim.vertex i))) := by
  have inc : A.rim.vertex i∈(A.middleFace i j).val := by
    have k:=A.middle_one_shell hQ i j
    exact (Finset.mem_inter.mp (k.symm ▸ Finset.mem_singleton_self _)).1
  have off (a) : A.rim.vertex i≠C.owner a := by
    intro eq
    exact (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)) (eq.symm ▸ C.owner_boundary a)
  have K:=corner_known A _ (Classification.OuterEar.middle_directed A hQ ⟨i,j⟩) inc (off _) (off _)
  have v:=Minimality.TwoSideCapacity.scaled_area K
  simpa only [T.owner_at,node,visit,base,Fin.val_castSucc,Fin.val_succ] using v

theorem ear_area_original : value E.val=faceArea (node T.start 0) (node T.start 1) (node T.start 2) := by
  let a:=T.start
  let b:=C.next a
  let c:=C.next b
  have distinct : C.owner c≠C.owner a ∧ C.owner c≠C.owner b := by
    have sz:=E.val.card
    rw [T.ear] at sz
    change ({C.owner a,C.owner b,C.owner c}:Finset _).card=3 at sz
    have pair : ({C.owner a,C.owner b}:Finset _).card≤2 :=
      (Finset.card_insert_le ..).trans (by simp)
    constructor <;> intro eq
    all_goals
      have sub : ({C.owner a,C.owner b,C.owner c}:Finset _)⊆{C.owner a,C.owner b}:=by
        simp [Finset.insert_subset_iff,eq]
      have bad:=Finset.card_le_card sub
      omega
  have dir:=boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half a E.val
    (by rw [T.ear]; simp [a]) (by rw [T.ear]; simp [a])
  have K:=corner_known A _ dir (by rw [T.ear]; simp [c,b,a] : C.owner c∈E.val.val) distinct.1 distinct.2
  exact Minimality.TwoSideCapacity.scaled_area K

theorem ear_area (_h17 : C.count=17) : value E.val=faceArea (node T.start 0) (node T.start 1) (node T.start 2) := ear_area_original A T

include hQ in
private theorem separate {i : Fin A.rim.size} {j : Fin (A.advance i)} :
    A.middleFace i j≠E.val := fun h=>Classification.OuterEar.not_all A hQ ⟨i,j⟩ (h.symm ▸ E.property)

theorem selection (i : Fin A.rim.size) :
    (selected A T i).card=T.advances i ∧
    (∑ f∈selected A T i,value f)=(∑ j∈Finset.range (A.advance i),middle A i j)+if i=T.cut.1 then value E.val else 0 := by
  have inj : Function.Injective (A.middleFace i) := by
    intro j k hk
    have hh: (⟨i,j⟩:Classification.OuterEar.Steps A)=⟨i,k⟩:=A.middle_injective hQ hk
    exact Fin.ext ((Classification.OuterEar.Reading.step_eq _ _).1 hh).2
  have notmem : E.val∉inside A i := by
    intro h
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp h
    exact separate A (hQ:=hQ) eq
  have count:(inside A i).card=A.advance i := by simp [inside,Finset.card_image_of_injective _ inj]
  have sm : (∑ f∈inside A i,value f)=∑ j∈Finset.range (A.advance i),middle A i j := by
    rw [inside,Finset.sum_image (fun _ _ _ _ he=>inj he),←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _; simp [middle,j.isLt]
  by_cases h : i=T.cut.1
  · rw [selected,ite_eq_left h,Finset.card_insert_of_notMem notmem,Finset.sum_insert notmem,count,sm]
    simp only [Classification.OuterEar.Reading.advances,h,ite_true,add_comm,true_and]
  · simp only [selected,Classification.OuterEar.Reading.advances,ite_eq_right h,count,sm,add_zero,true_and]

/-- Prefix sums include the one removed owner face precisely when the prefix
has crossed its seam. This statement retains the original face witnesses. -/
theorem prefix_polygon (i : Fin A.rim.size) (n : Nat) (hn : n≤A.advance i) :
    (∑ j∈Finset.range (T.ownerPrefix i n),triangles (base A i) (point (d (A.rim.vertex i))) j)=
      (∑ j∈Finset.range n,middle A i j)+(if i=T.cut.1 ∧ T.cut.2.val<n then value E.val else 0) := by
  let a:=base A i
  let s:=point (d (A.rim.vertex i))
  let f:=triangles a s
  induction n with
  | zero => simp [Classification.OuterEar.Reading.ownerPrefix]
  | succ n ih =>
    have prev:=ih (by omega)
    let j:Fin (A.advance i):=⟨n,by omega⟩
    have mid:=middle_area A T i j
    change value (A.middleFace i j)=faceArea (node a (T.ownerPrefix i n)) (node a (T.ownerPrefix i (n+1))) s at mid
    have mj : middle A i n=value (A.middleFace i j) := by simp [middle,j,show n<A.advance i by omega]
    by_cases inside:i=T.cut.1 ∧ T.cut.2.val=n
    · have w0:T.ownerPrefix i n=n := by simp [Classification.OuterEar.Reading.ownerPrefix,inside.1,inside.2]
      have w1:T.ownerPrefix i (n+1)=n+2 := by simp [Classification.OuterEar.Reading.ownerPrefix,inside.1,inside.2]
      have mem : (⟨i,j⟩:Classification.OuterEar.Steps A)=T.cut := (Classification.OuterEar.Reading.step_eq _ _).2 ⟨inside.1,inside.2.symm⟩
      have first : visit a n=T.start := by
        have e : A.ownerAt hQ i j.castSucc=T.start := (congrArg (fun u : Classification.OuterEar.Steps A=>A.ownerAt hQ u.1 u.2.castSucc) mem).trans T.first
        rw [T.owner_at] at e
        change C.next^[T.ownerPrefix i n] a=T.start at e
        rw [w0] at e
        exact e
      have h0 : node a n=node T.start 0 := by unfold node; rw [first]; rfl
      have h1 : node a (n+1)=node T.start 1 := by
        unfold node
        rw [visit_succ,first,visit_succ]
        rfl
      have h2 : node a (n+2)=node T.start 2 := by
        unfold node
        rw [show n+2=n+1+1 by omega,visit_succ,visit_succ,first,show (2:Nat)=1+1 by decide,visit_succ,visit_succ]
        rfl
      have ear:=ear_area_original A T
      rw [←h0,←h1,←h2] at ear
      rw [w0,w1] at mid
      rw [w1,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ _ n,mj]
      rw [w0] at prev
      have before : ¬(i=T.cut.1 ∧ T.cut.2.val<n) := fun h => (Nat.lt_irrefl n) (inside.2 ▸ h.2)
      have crossed : i=T.cut.1 ∧ T.cut.2.val<n+1 := ⟨inside.1,inside.2.symm ▸ Nat.lt_succ_self n⟩
      simp only [ite_eq_right before,add_zero] at prev
      simp only [ite_eq_left crossed]
      rw [prev]
      change (∑ j∈Finset.range n,middle A i j) + triangles a s n + triangles a s (n+1) = _
      rw [mid,ear]
      dsimp only [triangles,faceArea,cross]
      ring
    · have eq : T.ownerPrefix i (n+1)=T.ownerPrefix i n+1 := by
        unfold Classification.OuterEar.Reading.ownerPrefix; split_ifs <;> omega
      have changed : (i=T.cut.1 ∧ T.cut.2.val<n+1) ↔ (i=T.cut.1 ∧ T.cut.2.val<n) := by omega
      rw [eq] at mid
      have localBound : triangles (base A i) (point (d (A.rim.vertex i))) (T.ownerPrefix i n)=value (A.middleFace i j) := mid.symm
      rw [eq,Finset.sum_range_succ,Finset.sum_range_succ _ n,prev,mj,localBound,if_congr changed rfl rfl]
      ring

theorem polygon_sum_original (i : Fin A.rim.size) :
    (∑ f∈selected A T i,value f)=
      ∑ j∈Finset.range (T.advances i),triangles (base A i) (point (d (A.rim.vertex i))) j := by
  let a:=base A i
  let s:=point (d (A.rim.vertex i))
  let f:=triangles a s
  have hn : T.ownerPrefix i (A.advance i)=T.advances i := by
    unfold Classification.OuterEar.Reading.ownerPrefix Classification.OuterEar.Reading.advances
    by_cases h:i=T.cut.1 <;> simp [h,T.cut.2.isLt]
  rw [(selection A T i).2]
  have H:=prefix_polygon A T i (A.advance i) le_rfl
  rw [hn] at H
  by_cases hi:i=T.cut.1 <;> simpa [f,a,s,hi,T.cut.2.isLt] using H.symm

theorem polygon_sum (_h17 : C.count=17) (i : Fin A.rim.size) :
    (∑ f∈selected A T i,value f)=
      ∑ j∈Finset.range (T.advances i),triangles (base A i) (point (d (A.rim.vertex i))) j := polygon_sum_original A T i

theorem area_total (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count) :
    (∑ j∈Finset.range 17,ownerCost C (visit a j))=∑ f : VoronoiFace d,value f := by
  rw [←Fin.sum_univ_eq_sum_range]
  simp_rw [visit_rotate h17 a]
  rw [(rotate h17 a).sum_comp,total C hn]

theorem cut_bound (hn : NormalizedCover d upperRadius) (h17 : C.count=17)
    (i : Fin A.rim.size) {m rem : Nat} (span : T.advances i=m) (len : m+rem=17) :
    let a:=base A i
    let s:=point (d (A.rim.vertex i))
    (∑ j∈Finset.range rem,ownerCost C (visit a (m+j)))+
      cross (node a 0) (node a m)/2-faceArea (node a 0) (node a m) s≤(37-(m:ℝ))*Minimality.OwnerEdgeTax.A := by
  let a:=base A i
  let s:=point (d (A.rim.vertex i))
  let F:=selected A T i
  have cardinal : Fintype.card (VoronoiFace d)=37 := by
    rw [Fintype.card_coe]; have h:=face_count C hn (by norm_num [upperRadius,upperRadiusQ]); omega
  have red := (selection A T i).1.trans span
  have nmax : m≤37 := by omega
  have rc : (Fᶜ).card=37-m := by rw [Finset.card_compl,cardinal,red]
  have cap : (∑ f∈Fᶜ,value f)≤(37-m:Nat)*(Minimality.OwnerEdgeTax.A:ℝ) :=
    (Finset.sum_le_sum (fun f _=>face_max hn f)).trans_eq (by simp [rc])
  have full:=area_total hn h17 a
  rw [←len,Finset.sum_range_add] at full
  have split := Finset.sum_add_sum_compl F value
  have faces:=polygon_sum A T h17 i
  rw [span] at faces
  have telescopes (n : Nat) : (∑ j∈Finset.range n,triangles a s j)=
      (∑ j∈Finset.range n,ownerCost C (visit a j))+
       (cross (node a n) s+cross s (node a 0))/2 := by
    induction n with
    | zero => simp only [Finset.range_zero,Finset.sum_empty,zero_add,cross]; ring
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ _ n,ih]
      simp only [triangles,faceArea,node,ownerCost,visit_succ]
      unfold cross; ring
  rw [telescopes m] at faces
  rw [Nat.cast_sub nmax] at cap
  change (∑ f∈F,value f) = _ at faces
  change (∑ j∈Finset.range rem,ownerCost C (visit a (m+j)))+
      cross (node a 0) (node a m)/2-faceArea (node a 0) (node a m) s ≤ _
  dsimp only [faceArea]
  norm_num only [Nat.cast_ofNat] at cap
  linarith only [cap,split,faces,full]

theorem five_cut (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count) (shell : Fin 28)
    (first : sqDist (node a 0) (point (d shell))≤4) (last : sqDist (node a 5) (point (d shell))≤4)
    (seg : (∑ j∈Finset.range 12,ownerCost C (visit a (5+j)))+cross (node a 0) (node a 5)/2-
      faceArea (node a 0) (node a 5) (point (d shell))≤32*Minimality.OwnerEdgeTax.A) : False := by
  let s:=point (d shell)
  let θ:=turn a 5
  have up:=short hn a (by decide:5≤6) shell first last
  have lo:0≤θ:=Finset.sum_nonneg (fun j _=>(gap hn (visit a j)).1)
  obtain ⟨u,pos⟩:=phase hn a
  have left:=pos 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at left
  obtain ⟨orient,dist⟩:=pair_polar left (pos 5)
  let M:=rad C a*rad C (visit a 5)
  have pm : (DiskCovering.N28.Lower.B17.FiveStepPrice.mass:ℝ)≤M := by
    have h:=mul_le_mul (posrad hn a) (posrad hn (visit a 5)) (by norm_num) (by linarith only [posrad hn a])
    norm_num [DiskCovering.N28.Lower.B17.FiveStepPrice.mass,pow_two,M] at h ⊢; exact h
  have ch : 4*M*(Real.sin (θ/2))^2≤sqDist (node a 0) (node a 5) := by
    have distance : sqDist (node a 0) (node a 5)=(rad C a-rad C (visit a 5))^2+4*M*(Real.sin (θ/2))^2 := by
      change sqDist (node a 0) (node a 5) = (rad C a-rad C (visit a 5))^2 +
        4*rad C a*rad C (visit a 5)*(Real.sin (θ/2))^2 at dist
      dsimp only [M]
      rw [←mul_assoc 4]
      exact dist
    linarith only [distance,sq_nonneg (rad C a-rad C (visit a 5))]
  obtain ⟨zl,sag⟩:=B16.OwnerCaps.Radial.lens first last
  have cut:=DiskCovering.N28.Lower.B17.FiveStepPrice.lens_price lo up pm ch zl sag
  have hpaid:=(Finset.sum_le_sum (s:=Finset.range 12) (fun j _=>DiskCovering.N28.Lower.B17.FiveStepPrice.edge hn (visit a (5+j))))
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hpaid
  have full:=turn_all hn h17 a
  change turn a (5+12)=_ at full
  rw [turn,Finset.sum_range_add] at full
  change θ+_=2*Real.pi at full
  change _+cross (node a 0) (node a 5)/2-faceArea (node a 0) (node a 5) s≤32*Minimality.OwnerEdgeTax.A at seg
  change cross (node a 0) (node a 5)=M*Real.sin θ at orient
  rw [orient] at seg
  norm_num only [Nat.cast_ofNat] at hpaid
  dsimp only [s] at seg
  linarith only [seg,cut,hpaid,full]

/-- A five-step sector from the one-ear diagram has twelve remaining original
edges. Their endpoint prices and the two genuine endpoint-to-shell rods pay
for the chord; the complement contains exactly 32 original triangles. -/
theorem no_five (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (i : Fin A.rim.size)
    (h5 : T.advances i=5) : False := by
  let a:=base A i
  let s:=point (d (A.rim.vertex i))
  let θ:=turn a 5
  have first:=close A hn hQ i 0
  have last:=close A hn hQ i (Fin.last _)
  have pref : T.ownerPrefix i (A.advance i)=5 := by
    rw [←h5]; unfold Classification.OuterEar.Reading.ownerPrefix Classification.OuterEar.Reading.advances
    by_cases h:i=T.cut.1 <;> simp [h,T.cut.2.isLt]
  rw [T.owner_at] at first
  simp only [Fin.val_zero,show T.ownerPrefix i 0=0 by simp [Classification.OuterEar.Reading.ownerPrefix]] at first
  rw [T.owner_at,Fin.val_last,pref] at last
  change sqDist (node a 0) s≤4 at first
  change sqDist (node a 5) s≤4 at last
  apply five_cut hn h17 a (A.rim.vertex i) first last
  have bound := cut_bound A T hn h17 i h5 (by decide : 5+12=17)
  change _ ≤ ((37:ℝ)-5)*Minimality.OwnerEdgeTax.A at bound
  norm_num only [show (37:ℝ)-5=32 by norm_num] at bound
  exact bound

end
end DiskCovering.N28.Lower.B17.FanSpan
