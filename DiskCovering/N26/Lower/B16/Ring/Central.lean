module

public import DiskCovering.N26.Lower.B16.Ring.Metric
public import DiskCovering.N26.Lower.B16.Ring.Profile
public import DiskCovering.N26.Lower.B16.K9.Physical

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_pos sqNorm sqNorm_scale vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral DiskCovering.N26.Lower.Candidate
open Uniform.Residual.B16Uniform.Census Minimality.FullRim DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock

def centerLabel (i : Label) : Center := ⟨16+i.val,by omega⟩
def coreFaces (c : Nat) : List (Finset Center) := ((List.finRange 120).filter
  (fun i => c.testBit i.val)).map fun f => (Uniform.Residual.B16Uniform.Census.triple f).image centerLabel
def centralNet (ps : List Anchor) (c : Nat) := ringFaces ps ++ coreFaces c

noncomputable section
open scoped Classical
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=16)

/-- The vertices of the central triples use the same labeling as the ring and
fan consumers. On a full eight-shell block both original deep sites occur. -/
def centralCode (cut : Fin A.rim.size) :=
  K9.Residual.B16Nine.code (realFaces (A:=A) (label D A hb cut ∘ centerLabel))

private theorem eight_label_eq (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) :
    label D A hb cut ∘ centerLabel =
      (labelsForRim A (cutIndex (D:=D) A cut s8) ten).choose := by
  let labels := labelsForRim A (cutIndex (D:=D) A cut s8) ten
  have shell (i : Fin 8) :
      labels.choose (innerIndex i)=A.rim.vertex (sector A cut i.val) :=
    labels.choose_spec.2.2 i
  funext v
  have outer : ¬16+v.val<16 := by omega
  have atIndex : 16+v.val-16=v.val := by omega
  by_cases small : v.val<8
  · have inRim : 16+v.val<16+A.rim.size := by omega
    simp only [Function.comp_apply,centerLabel,label,ite_eq_right outer,ite_eq_left inRim,atIndex]
    exact (shell ⟨v.val,small⟩).symm
  · have offRim : ¬16+v.val<16+A.rim.size := by omega
    have both : A.rim.size=8 ∧ (originalBlock A.root).card=10 := ⟨s8,ten⟩
    simp only [Function.comp_apply,centerLabel,label,ite_eq_right outer,ite_eq_right offRim,dite_eq_left both,atIndex]

/-- For each cut of a full eight-shell block the code recovers the entire
set of original central faces. In particular the last two labels are distinct
actual sites in the same cover. -/
theorem eight_faces_complete (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) :
    let l := label D A hb cut ∘ centerLabel
    Function.Injective l ∧ Finset.univ.image l=originalBlock A.root ∧
      ((Finset.univ : Finset Uniform.Residual.B16Uniform.Census.Face).filter (fun f => (centralCode D A hb cut).testBit f.val=true)).image
        (fun f => (Uniform.Residual.B16Uniform.Census.triple f).image l)=
          DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock A.root) := by
  let l := label D A hb cut ∘ centerLabel
  have eq : l=(labelsForRim A (cutIndex (D:=D) A cut s8) ten).choose :=
    eight_label_eq D A hb cut s8 ten
  have facts := (labelsForRim A (cutIndex (D:=D) A cut s8) ten).choose_spec
  have inj : Function.Injective l := eq.symm ▸ facts.1
  have onto : Finset.univ.image l=originalBlock A.root := eq.symm ▸ facts.2.1
  have bits : (Finset.univ : Finset Uniform.Residual.B16Uniform.Census.Face).filter (fun f =>
      (centralCode D A hb cut).testBit f.val=true)=realFaces (A:=A) l := by
    ext f
    constructor
    · intro hf
      exact (K9.Residual.B16Nine.bit_faces (realFaces (A:=A) l) f).mp (Finset.mem_filter.mp hf).2
    · intro hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (K9.Residual.B16Nine.bit_faces (realFaces (A:=A) l) f).mpr hf⟩
  refine ⟨inj,onto,?_⟩
  rw [bits]
  exact Uniform.Residual.B16Uniform.Census.allFaces l inj onto

open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

/-- The shell cycle, primary block, and deep sites of this cover. -/
def diagramCases : Prop :=
    let Q := originalBlock A.root
    let I := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center
    let Z := deepSites D.center
    (A.rim.size=8 ∧ Q.card=9 ∧ Z={A.root.val} ∧ ∃ x : Fin D.m, I\Q={x}) ∨
    (A.rim.size=8 ∧ Q=I ∧ Q.card=10 ∧ Z.card=2) ∨
    (A.rim.size=9 ∧ Q=I ∧ Q.card=10 ∧ Z={A.root.val})

include hb in
/-- Derive all three physical domains before any finite price is selected. -/
theorem actual_regimes (cap : R≤workingUpper) (hm : D.m=26) : diagramCases D A := by
  let Q := originalBlock A.root
  let I := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center
  let Z := deepSites D.center
  have sub : Q⊆I := originalBlock_subset A.root
  have total : D.B+I.card=D.m := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have iten : I.card=10 := by omega
  have qmax : Q.card≤10 := (Finset.card_le_card sub).trans_eq iten
  have qmin : 9≤Q.card := A.nine
  have hasRoot : A.rim.size<Q.card := A.root_off_rim
  obtain ⟨X⟩ := original_cycle D cap
  obtain ⟨e,_⟩ := rim_equiv D A hb cap hm X
  have eqSize : X.cycle.length=A.rim.size := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  obtain ⟨lo,hi⟩ := (shell_cases X hm).2.2.1 hb
  have diff : Q\(Q∩shellSites D.center)=Z := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,off⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨sub hx,fun hs => off (Finset.mem_inter.mpr ⟨hx,hs⟩)⟩
    · intro hz
      exact Finset.mem_sdiff.mpr ⟨A.deep hz,fun hx =>
        (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp hx).2⟩
  have zcount : Z.card=Q.card-A.rim.size := by
    rw [←diff,Finset.card_sdiff_of_subset Finset.inter_subset_left,A.rim.size_eq_shell_card]
  have root : A.root.val∈Z := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  have zOne (hz : Z.card=1) : Z={A.root.val} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr root)
      (by simpa only [Finset.card_singleton,hz] using (le_refl (1:ℕ)))).symm
  have full (ten : Q.card=10) : Q=I := Finset.eq_of_subset_of_card_le sub (by omega)
  rcases (show (A.rim.size=8 ∧ Q.card=9) ∨ (A.rim.size=8 ∧ Q.card=10) ∨
      (A.rim.size=9 ∧ Q.card=10) by omega) with ⟨eight,nine⟩|⟨eight,ten⟩|⟨nine,ten⟩
  · have one : (I\Q).card=1 := by rw [Finset.card_sdiff_of_subset sub,iten,nine]
    exact Or.inl ⟨eight,nine,zOne (by omega),Finset.card_eq_one.mp one⟩
  · have two : Z.card=2 := by omega
    exact Or.inr (Or.inl ⟨eight,full ten,ten,two⟩)
  · exact Or.inr (Or.inr ⟨nine,full ten,ten,zOne (by omega)⟩)

/-- The central test disk is covered by original deep sites. -/
private theorem deep_test_disk (cap : R≤workingUpper) {x : Point}
    (hx : sqNorm x≤(1-4*workingUpper)^2) :
    ∃ i∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center, sqDist x (D.center i)≤D.rho^2 := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  have hr := D.rho_lt.trans_le cap
  have hU : 0<workingUpper := by norm_num [workingUpper]
  have ht : 0<(1-4*workingUpper) := by norm_num [workingUpper]
  have lx := length_le_of_sq_le ht.le hx
  have region := DiskCovering.Geometry.CentralPatch.CentralBarrier.central_disk_subset D.covering (L:=1-4*workingUpper)
    (by linarith) (by linarith) lx
  obtain ⟨i,hi,cell⟩ := DiskCovering.Geometry.CentralPatch.CentralBarrier.mem_interiorRegion.mp region
  have rod := cell_distance_le D.covering cell
  refine ⟨i,Finset.mem_sdiff.mpr ⟨DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr hi,?_⟩,rod⟩
  intro shell
  have far := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering shell
  have near := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le D.radius_nonneg rod
  have tri := length_vsub_triangle (D.center i) x (0,0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,
    length_vsub_swap (D.center i) x] at tri
  linarith

/-- The eccentricity interval used in every attached eight-shell price starts
at zero and ends at 5 - 1/U in U-scaled coordinates. The singleton identifies
which actual center must cover the test point opposite that center. -/
theorem singleton_eccentricity (cap : R≤workingUpper) {i : Fin D.m}
    (single : deepSites D.center={i}) :
    0≤length (D.center i)/workingUpper ∧ length (D.center i)/workingUpper<5-1/workingUpper := by
  let p := D.center i
  let t := 1-4*workingUpper
  have hu : 0<workingUpper := by norm_num [workingUpper]
  have ht : 0<t := by norm_num [t,workingUpper]
  refine ⟨div_nonneg (length_nonneg _) hu.le,?_⟩
  by_cases zero : length p=0
  · change length p/workingUpper<5-1/workingUpper
    rw [zero]
    norm_num [workingUpper]
  have pos : 0<length p := lt_of_le_of_ne (length_nonneg p) (fun h => zero h.symm)
  let a := t/length p
  let x := vsmul (-a) p
  have atest : a*length p=t := div_mul_cancel₀ _ pos.ne'
  have hx : sqNorm x=t^2 := by
    rw [show sqNorm x=(-a)^2*sqNorm p from sqNorm_scale (-a) p,neg_sq,←length_sq p,←mul_pow,atest]
  obtain ⟨w,hw,hxw⟩ := deep_test_disk D cap hx.le
  rw [single,Finset.mem_singleton] at hw
  subst w
  have ip : sqDist x p=(t+length p)^2 := by
    calc
      sqDist x p = (a+1)^2*sqNorm p := by dsimp [x,sqDist,vsmul,sqNorm]; ring
      _ = ((a+1)*length p)^2 := by rw [mul_pow,length_sq]
      _ = (t+length p)^2 := by rw [add_mul,atest,one_mul]
  change sqDist x p≤D.rho^2 at hxw
  rw [ip] at hxw
  have bound : t+length p≤D.rho := by nlinarith only [hxw,D.radius_nonneg,ht,pos]
  apply (div_lt_iff₀ hu).mpr
  rw [sub_mul,div_mul_cancel₀ _ hu.ne']
  dsimp [t] at bound
  linarith only [bound,D.rho_lt.trans_le cap]

/-- The antipodal test points of the two adjacent deep disks in the original
cover give the two signed rows in the uncapped nonuniform eight-shell price. -/
theorem nearer_deep_rows (cap : R≤workingUpper) (i j : Fin D.m)
    (deep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={i,j})
    (edge : VoronoiAdjacent D.center i j) (near : sqNorm (D.center i)≤sqNorm (D.center j)) :
    let t := 1-4*workingUpper
    let p := D.center i
    let q := D.center j
    sqNorm p≤D.rho^2-t^2 ∧
      sqNorm p+(260756/1000000:ℝ)*cross p q≤D.rho^2-t^2 ∧
      sqNorm p-(260756/1000000:ℝ)*cross p q≤D.rho^2-t^2 := by
  let p := D.center i
  let q := D.center j
  let t := 1-4*workingUpper
  let v : Point := (p.2-q.2,q.1-p.1)
  let d := length (vsub p q)
  have d2 : d^2=sqDist p q := length_sq (vsub p q)
  have dp : 0<d := by
    have strict := sqDist_pos (D.normalizedCover.distinct.ne edge.1)
    change 0<sqDist p q at strict
    nlinarith only [d2,strict,length_nonneg (vsub p q)]
  have nor : sqNorm v=d^2 := by rw [d2]; dsimp [v,sqNorm,sqDist]; ring
  have ht : 0<t := by norm_num [t,workingUpper]
  have dmax : d≤2*workingUpper := by
    obtain ⟨_,x,hi,hj⟩ := edge
    have dist := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
      (cell_distance_le D.covering hi) (cell_distance_le D.covering hj)
    change d≤2*D.rho at dist
    linarith only [dist,D.rho_lt.trans_le cap]
  let k := t/d
  have kd : k*d=t := div_mul_cancel₀ _ dp.ne'
  have hk : 0<k := div_pos ht dp
  have test (u : ℝ) (size : u^2*d^2=t^2) : sqNorm p+t^2+2*u*cross p q≤D.rho^2 := by
    let x := vsmul u v
    have hx : sqNorm x=t^2 := by rw [show sqNorm x=u^2*sqNorm v from sqNorm_scale u v,nor,size]
    have ip : sqDist x p=sqNorm p+sqNorm x+2*u*cross p q := by
      dsimp [sqDist,x,v,vsmul,sqNorm,cross]; ring
    have iq : sqDist x q=sqNorm q+sqNorm x+2*u*cross p q := by
      dsimp [sqDist,x,v,vsmul,sqNorm,cross]; ring
    obtain ⟨w,hw,hit⟩ := deep_test_disk D cap hx.le
    rw [deep] at hw
    rcases Finset.mem_insert.mp hw with e|e
    · subst w
      change sqDist x p≤D.rho^2 at hit
      simpa only [ip,hx] using hit
    · have e' : w=j := Finset.mem_singleton.mp e
      subst w
      change sqDist x q≤D.rho^2 at hit
      rw [iq,hx] at hit
      change sqNorm p≤sqNorm q at near
      linarith only [hit,near]
  have size : k^2*d^2=t^2 := by rw [←mul_pow,kd]
  have plus := test k size
  have minus := test (-k) (by simpa only [neg_sq] using size)
  let c : ℝ := 260756/1000000
  have cpos : 0≤c := by norm_num [c]
  have ck : c≤2*k := by
    have cert : c*workingUpper≤t := by norm_num [c,t,workingUpper]
    apply (le_of_mul_le_mul_right (a:=d) ?_ dp)
    have bound := mul_le_mul_of_nonneg_left dmax cpos
    nlinarith only [bound,cert,kd]
  have first : sqNorm p≤D.rho^2-t^2 := by linarith only [plus,minus]
  refine ⟨first,?_,?_⟩
  · change sqNorm p+c*cross p q≤D.rho^2-t^2
    by_cases hs : 0≤cross p q
    · linarith only [plus,mul_le_mul_of_nonneg_right ck hs]
    · linarith only [first,mul_nonpos_of_nonneg_of_nonpos cpos (le_of_not_ge hs)]
  · change sqNorm p-c*cross p q≤D.rho^2-t^2
    by_cases hs : 0≤cross p q
    · linarith only [first,mul_nonneg cpos hs]
    · linarith only [minus,mul_le_mul_of_nonpos_right ck (le_of_not_ge hs)]

/-- Identify both complement labels with precisely the two original deep sites. -/
theorem eight_deep_labels (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) :
    let l := label D A hb cut ∘ centerLabel
    DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={l 8,l 9} := by
  let l := label D A hb cut ∘ centerLabel
  let e := cutIndex (D:=D) A cut s8
  have eq : l=(labelsForRim A e ten).choose := eight_label_eq D A hb cut s8 ten
  obtain ⟨inj,onto,_⟩ := eight_faces_complete D A hb cut s8 ten
  change Function.Injective l at inj
  change Finset.univ.image l=originalBlock A.root at onto
  have shell (u : Fin 8) : l (innerIndex u)=A.rim.vertex (e u) := by
    rw [eq]; exact (labelsForRim A e ten).choose_spec.2.2 u
  have isDeep (v : Label) (off : 8≤v.val) : l v∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center := by
    have inQ : l v∈originalBlock A.root := onto ▸ Finset.mem_image_of_mem l (Finset.mem_univ v)
    refine Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root inQ,?_⟩
    intro hs
    have onRim : l v∈Finset.univ.image A.rim.vertex := by
      rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨inQ,hs⟩
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp onRim
    have same : l (innerIndex (e.symm u))=l v := by rw [shell,e.apply_symm_apply,hu]
    have idx := congrArg Fin.val (inj same)
    change (e.symm u).val=v.val at idx
    have := (e.symm u).isLt
    omega
  change DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={l 8,l 9}
  ext x
  constructor
  · intro hx
    have hi := A.deep hx
    rw [←onto] at hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
    by_cases small : v.val<8
    · have onRim : l v=A.rim.vertex (e ⟨v.val,small⟩) := shell ⟨v.val,small⟩
      exact ((Finset.mem_sdiff.mp hx).2 (onRim.symm ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (e ⟨v.val,small⟩))).2)).elim
    · have opts : v.val=8 ∨ v.val=9 := by have := v.isLt; omega
      rcases opts with left|right
      · have same : v=8 := Fin.ext left
        simp [same]
      · have same : v=9 := Fin.ext right
        simp [same]
  · intro hx
    rcases Finset.mem_insert.mp hx with h|h
    · rw [h]; exact isDeep 8 (by decide)
    · rw [Finset.mem_singleton.mp h]; exact isDeep 9 (by decide)

/-- Classify the original ten core faces for this very cut of the eight-shell
word. The cyclic core census allows a rotation and an exchange of the deep
names. It preserves the orientation of the sixteen boundary switches. -/
theorem eight_shape_at (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) :
    let l := label D A hb cut ∘ centerLabel
    Shape (realFaces (A:=A) l) := by
  let l := label D A hb cut ∘ centerLabel
  let idx := cutIndex (D:=D) A cut s8
  have eq : l=(labelsForRim A idx ten).choose := eight_label_eq D A hb cut s8 ten
  obtain ⟨inj,onto,_⟩ := eight_faces_complete D A hb cut s8 ten
  change Function.Injective l at inj
  change Finset.univ.image l=originalBlock A.root at onto
  have shell (i : Fin 8) : l (innerIndex i)=A.rim.vertex (idx i) := by
    rw [eq]; exact (labelsForRim A idx ten).choose_spec.2.2 i
  have step (i : Fin 8) : idx (finRotate 8 i)=finRotate A.rim.size (idx i) := by
    change DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt cut (finCongr s8.symm (finRotate 8 i))=_
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt_next]
    rfl
  have sides (e : Uniform.Residual.B16Uniform.Census.Edge) :
      rim e=true ↔ (pair e).image l ∈ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs D.center (originalBlock A.root) := by
    rw [DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs,A.rim.rim_complete,Finset.image_image]
    simp only [rim,decide_eq_true_eq,rimList,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨idx i,?_⟩
      rw [←hi]
      change _ = ({innerIndex i,innerIndex (finRotate 8 i)}:Finset Label).image l
      rw [Finset.image_insert,Finset.image_singleton,shell,shell,step]
      rfl
    · rintro ⟨j,hj⟩
      refine ⟨idx.symm j,(Finset.image_injective inj) ?_⟩
      change ({innerIndex (idx.symm j),innerIndex (finRotate 8 (idx.symm j))}:Finset Label).image l=(pair e).image l
      rw [Finset.image_insert,Finset.image_singleton,shell,shell,step,idx.apply_symm_apply]
      exact hj
  have deep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={l 8,l 9} := eight_deep_labels D A hb cut s8 ten
  refine ⟨?_,fun e => incidence_for l inj onto rim e (sides e),complete_triangle l inj onto,
    degree_of_deep l inj onto full 8 (by rw [deep]; simp),
    degree_of_deep l inj onto full 9 (by rw [deep]; simp)⟩
  have card := congrArg Finset.card (Uniform.Residual.B16Uniform.Census.allFaces l inj onto)
  have faces_inj : Function.Injective (fun f => (Uniform.Residual.B16Uniform.Census.triple f).image l) :=
    (Finset.image_injective inj).comp finiteShape.2.2.2.1
  rw [Finset.card_image_of_injective _ faces_inj] at card
  have faces := A.faces
  change (realFaces (A:=A) l).card=10
  omega

theorem eight_census_orbit (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) :
    let l := label D A hb cut ∘ centerLabel
    ∃ g∈Uniform.Residual.B16Uniform.Census.actions, g.reverse=false ∧
      Uniform.Residual.B16Uniform.Census.encoded g (realFaces (A:=A) l)∈Uniform.Residual.B16Uniform.coreOptions :=
  orbit_of_shape (eight_shape_at D A hb cut s8 ten full)

/-- Three same-cover inequalities for one of the two named deep centers. -/
def deepPriceRows (cut : Fin A.rim.size) : Prop :=
    let l := label D A hb cut ∘ centerLabel
    ∃ i j : Fin D.m, ((i=l 8 ∧ j=l 9) ∨ (i=l 9 ∧ j=l 8)) ∧
      sqNorm (D.center i)≤sqNorm (D.center j) ∧
      sqNorm (D.center i)≤D.rho^2-(1-4*workingUpper)^2 ∧
      sqNorm (D.center i)+(260756/1000000:ℝ)*cross (D.center i) (D.center j)≤D.rho^2-(1-4*workingUpper)^2 ∧
      sqNorm (D.center i)-(260756/1000000:ℝ)*cross (D.center i) (D.center j)≤D.rho^2-(1-4*workingUpper)^2

/-- A face bit incident to both labeled deep sites provides the physical edge
and the two choices of nearest site used by the named eight-shell prices. -/
theorem eight_deep_price (cap : R≤workingUpper) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) (f : Uniform.Residual.B16Uniform.Census.Face)
    (bit : (centralCode D A hb cut).testBit f.val=true)
    (hi : (8 : Label)∈Uniform.Residual.B16Uniform.Census.triple f) (hj : (9 : Label)∈Uniform.Residual.B16Uniform.Census.triple f) :
    deepPriceRows D A hb cut := by
  let l := label D A hb cut ∘ centerLabel
  have inj : Function.Injective l := (eight_faces_complete D A hb cut s8 ten).1
  have present := (K9.Residual.B16Nine.bit_faces (realFaces (A:=A) l) f).mp bit
  have face := (Finset.mem_filter.mp present).2
  let g : D.Face := ⟨(Uniform.Residual.B16Uniform.Census.triple f).image l,(Finset.mem_filter.mp face).1⟩
  have edge := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover g (inj.ne (by decide : (8 : Label)≠9))
    (Finset.mem_image_of_mem l hi) (Finset.mem_image_of_mem l hj)
  have deep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center={l 8,l 9} := eight_deep_labels D A hb cut s8 ten
  rcases le_total (sqNorm (D.center (l 8))) (sqNorm (D.center (l 9))) with near|near
  · exact ⟨l 8,l 9,Or.inl ⟨rfl,rfl⟩,near,nearer_deep_rows D cap _ _ deep edge near⟩
  · rw [Finset.pair_comm] at deep
    exact ⟨l 9,l 8,Or.inr ⟨rfl,rfl⟩,near,nearer_deep_rows D cap _ _ deep edge.symm near⟩

theorem labelled_central (small : A.rim.size≤10) (cut : Fin A.rim.size) :
    ∃ T : RealizationOf D (centralNet (positions D A hb cut) (centralCode D A hb cut)),
      T.label=label D A hb cut := by
  obtain ⟨T,lab⟩ := labelled_ring D A hb small cut
  refine ⟨⟨T.arc,T.forward,T.label,T.outer,?_⟩,lab⟩
  intro s mem
  rcases List.mem_append.mp mem with ring|core
  · exact T.faces s ring
  obtain ⟨f,selected,rfl⟩ := List.mem_map.mp core
  have bit := (List.mem_filter.mp selected).2
  have ff := (K9.Residual.B16Nine.bit_faces _ f).mp bit
  have src := (Finset.mem_filter.mp ff).2
  let t : D.Face := ⟨(Uniform.Residual.B16Uniform.Census.triple f).image (label D A hb cut ∘ centerLabel),
    (Finset.mem_filter.mp src).1⟩
  refine ⟨t,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  rw [lab]
  exact Finset.mem_image_of_mem _ hi

theorem central_realized (small : A.rim.size≤10) (cut : Fin A.rim.size) :
    Nonempty (RealizationOf D (centralNet (positions D A hb cut) (centralCode D A hb cut))) :=
  ⟨(labelled_central D A hb small cut).choose⟩

theorem true_core_code (s9 : A.rim.size=9) :
    centralCode D A hb (Fin.cast s9.symm 0)=K9.Residual.B16Nine.code (K9.Residual.B16Nine.actualFaces A s9) := by
  have ls : label D A hb (Fin.cast s9.symm 0) ∘ centerLabel=K9.Residual.B16Nine.label A s9 := by
    funext v
    by_cases h : v.val<9
    · have lab := show sector A (Fin.cast s9.symm 0) v.val=
          Fin.cast s9.symm (⟨v.val,h⟩ : Fin 9) by
        apply Fin.ext
        simp [sector,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,s9,Nat.mod_eq_of_lt h]
      have inside : 16+v.val<25 := by omega
      simp [label,centerLabel,K9.Residual.B16Nine.label,s9,h,lab,inside]
    · have outside : ¬16+v.val<25 := by omega
      simp [label,centerLabel,K9.Residual.B16Nine.label,s9,h,outside]
  unfold centralCode
  rw [ls]

theorem actual_metric (cap : R≤workingUpper) (small : A.rim.size≤10) (cut : Fin A.rim.size) :
    Metric.consistent (centralNet (positions D A hb cut) (centralCode D A hb cut))=true := by
  obtain ⟨T⟩ := central_realized D A hb small cut
  exact Metric.actual_consistent T cap

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
