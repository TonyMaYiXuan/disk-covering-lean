module

public import DiskCovering.N24.Lower.B15.Circle.SixBlockGroups
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixBlock
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq sqDist_eq vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.GuardRuns DiskCovering.N24.Lower.B15.ZeroFans DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.UnitDiskVoronoi
open Radial.SevenGapData DiskCovering.N24.Lower.B15.Circle.SixBlockData DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Basic.SignedAngle
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (V : Cut D C)

private theorem quarter_budget :
    0≤(lineF 4).price ∧ (lineF 4).price*cap≤(lineF 4).intercept ∧
    (lineF 4).intercept≤(lineG 4).intercept ∧
    2*(lineF 4).intercept+2*(lineG 4).intercept-(lineF 4).price*(1-11*cap)<3/4 := by decide +kernel

/-- Any collection containing at most four whole physical support blocks occupies
less than three quarters of a turn. Signed increments are retained in the sum. -/
theorem quarters (hu : D.rho≤comparisonRadius) (U : Groups D C V) (T : Finset (Fin 8))
    (sub : T⊆groups D C V) (size : T.card≤4) : (∑ i∈T,mass D C V i)<3/4 := by
  let f : ℝ:=(lineF 4).intercept
  let g : ℝ:=(lineG 4).intercept
  let p : ℝ:=(lineF 4).price
  let B:=doubles D C V
  have bound (i) (hi : i∈T) : mass D C V i+p*arc D C V i≤ f+(if i∈B then g-f else 0) := by
    obtain ⟨a⟩:=U.anchors i (sub hi)
    have pay:=price D C hu (V.site i) (twice D C V i) a 4
    change mass D C V i + p * arc D C V i ≤ _ at pay
    by_cases b : i ∈ B <;> simpa [twice, show doubles D C V=B by rfl, b, f, g] using pay
  have amt:=Finset.sum_le_sum bound
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at amt
  have inclusion : (T.filter (·∈B)).card≤B.card := Finset.card_le_card (fun _ h=>(Finset.mem_filter.mp h).2)
  have two : ((T.filter (·∈B)).card:ℝ)≤2 := by exact_mod_cast inclusion.trans U.two.le
  have four : (T.card:ℝ)≤4 := by exact_mod_cast size
  have price0 : 0 ≤ p := by
    have h := (Rat.cast_le (K := ℝ)).mpr quarter_budget.1
    simpa only [Rat.cast_zero] using h
  have ordinary : p*(cap:ℝ) ≤ f := by
    have h := (Rat.cast_le (K := ℝ)).mpr quarter_budget.2.1
    simpa only [Rat.cast_mul] using h
  have inc : f ≤ g := (Rat.cast_le (K := ℝ)).mpr quarter_budget.2.2.1
  have limit : 2*f+2*g-p*(1-11*(cap:ℝ)) < 3/4 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr quarter_budget.2.2.2
    push_cast at h
    norm_num [cap, f, g, p] at h ⊢
    exact h
  have resource:=mul_le_mul_of_nonneg_left (U.resource T sub) price0
  let n : ℝ := T.card
  let b : ℝ := (T.filter (·∈B)).card
  change (∑ i∈T, mass D C V i) + p * (∑ i∈T, arc D C V i) ≤ n*f+b*(g-f) at amt
  change p * (1 - (15-n)*(cap:ℝ)) ≤ p * (∑ i∈T, arc D C V i) at resource
  have paid : (∑ i∈T, mass D C V i) ≤ n*f+b*(g-f)-p*(1-(15-n)*(cap:ℝ)) := by
    linarith only [amt, resource]
  have ordinaryBound := mul_le_mul_of_nonneg_right four (sub_nonneg.mpr ordinary)
  have doubleBound := mul_le_mul_of_nonneg_right two (sub_nonneg.mpr inc)
  calc
    (∑ i∈T, mass D C V i) ≤ n*(f-p*(cap:ℝ))+b*(g-f)-p*(1-15*(cap:ℝ)) := by
      convert paid using 1
      ring
    _ ≤ 4*(f-p*(cap:ℝ))+2*(g-f)-p*(1-15*(cap:ℝ)) :=
      sub_le_sub_right (add_le_add ordinaryBound doubleBound) _
    _ = 2*f+2*g-p*(1-11*(cap:ℝ)) := by ring
    _ < 3/4 := limit

private def along (i : Fin 8) (k : ℕ) : Fin 8 := ⟨(i.val+k)%8,by omega⟩
private def path (a b : Fin 8) := (Finset.range (forward a b)).image (along a)
private theorem step_along (a : Fin 8) (k : ℕ) : along a (k+1)=rot (along a k) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  dsimp [along];omega

private theorem circle_paths : ∀ a b : Fin 8,a≠b →
    path a b∪path b a=Finset.univ ∧ Disjoint (path a b) (path b a) ∧
    a∈path a b ∧ along a (forward a b)=b ∧ forward a b<8 ∧
    (∀ i : Fin 8,i≠a → i≠b → (i∈path a b ↔ rot.symm i∈path a b)) ∧
    (∀ two : Bool,let t:=if two then rot (rot a) else rot a
      t≠a ∧ (t≠b → (two=true → rot a≠b) → t∈path a b)) := by decide +kernel

private theorem near_groups (U : Groups D C V) (a b : Fin 8) (ab : a≠b)
    (ha : a∈groups D C V) (hb : b∈groups D C V) (non : finish D C V a≠b) :
    2≤(groups D C V∩path a b).card := by
  have cert:=(circle_paths a b ab).2.2
  let t:=finish D C V a
  have m:=cert.2.2.2.2 (twice D C V a)
  have inner : t∈path a b := m.2 non (by
    intro two eq
    have z : rot a∈zeros D C V := (Finset.mem_filter.mp (of_decide_eq_true two)).2
    exact Finset.mem_compl.mp hb (eq ▸ z))
  have sub : ({a,t}:Finset _)⊆groups D C V∩path a b := by
    intro v hv
    rcases (show v=a ∨ v=t by simpa only [Finset.mem_insert,Finset.mem_singleton] using hv) with rfl|rfl
    · exact Finset.mem_inter.mpr ⟨ha,cert.1⟩
    · exact Finset.mem_inter.mpr ⟨U.into a ha,inner⟩
  have le:=Finset.card_le_card sub
  have different : a ≠ t := m.1.symm
  rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using different),
    Finset.card_singleton] at le
  exact le

private theorem mass_path (H : ActualLayer D C) (hr : R≤comparisonRadius) (hb : D.B=15)
    (six : (B14.SupportCircle.used D C.rim).card=6) (a b : Fin 8) (ab : a≠b)
    (ha : a∈groups D C V) (hz : b∈groups D C V) :
    (∑ i∈groups D C V∩path a b,mass D C V i)=∑ i∈path a b,edge D C (V.site i) := by
  let S:=groups D C V
  let Z:=zeros D C V
  let B:=doubles D C V
  let P:=path a b
  let A:=S∩P
  let f:=fun i=>edge D C (V.site i)
  have mem {i} : i∈S ↔ i∉Z := Finset.mem_compl
  have stable (z) (m : z∈Z) : z∈P ↔ rot.symm z∈P :=
    (circle_paths a b ab).2.2.2.2.2.1 z (fun e=>mem.mp ha (e ▸ m)) (fun e=>mem.mp hz (e ▸ m))
  have convertSet : (A.filter (·∈B)).image rot=Z∩P := by
    ext i
    constructor
    · intro h
      obtain ⟨k,new,rfl⟩:=Finset.mem_image.mp h
      have bk:=(Finset.mem_filter.mp new).2
      have z:rot k∈Z := (Finset.mem_filter.mp bk).2
      exact Finset.mem_inter.mpr ⟨z,(stable _ z).mpr (by
        rw [Equiv.symm_apply_apply];exact (Finset.mem_inter.mp (Finset.mem_filter.mp new).1).2)⟩
    · intro h
      obtain ⟨z,p⟩:=Finset.mem_inter.mp h
      let k:=rot.symm i
      have rk : rot k=i := rot.apply_symm_apply i
      have sk : k∈S := mem.mpr (fun zz=>separated D C H hr hb six V k zz (rk.symm ▸ z))
      have bk : k∈B := Finset.mem_filter.mpr ⟨sk,rk.symm ▸ z⟩
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨sk,(stable i z).mp p⟩,bk⟩,rk⟩
  have add : (∑ i∈A.filter (·∈B),f (rot i))=∑ i∈Z∩P,f i := by
    rw [←convertSet,Finset.sum_image (fun _ _ _ _ e=>rot.injective e)]
  have each (i) : mass D C V i=f i+(if i∈B then f (rot i) else 0) := by
    unfold mass amount f
    rw [←V.next i]
    by_cases hit : i ∈ B
    · have test : twice D C V i = true := decide_eq_true hit
      rw [ite_eq_left test, ite_eq_left hit]
    · have test : twice D C V i ≠ true := fun h => hit (of_decide_eq_true h)
      rw [ite_eq_right test, ite_eq_right hit]
  have partition : A∪(Z∩P)=P := by
    ext j
    by_cases m : j∈Z <;> simp [A,S,groups,Z,show zeros D C V=Z by rfl,m]
  have dis : Disjoint A (Z∩P) := Finset.disjoint_left.mpr (fun _ x y=>
    mem.mp (Finset.mem_inter.mp x).1 (Finset.mem_inter.mp y).1)
  change (∑ i∈A,mass D C V i)=∑ i∈P,f i
  simp_rw [each]
  rw [Finset.sum_add_distrib,←Finset.sum_filter,add,←Finset.sum_union dis,partition]

private theorem phase (hu : D.rho≤comparisonRadius) (a b : Fin 8) (ab : a≠b) :
    let δ:=2*Real.pi*(∑ i∈path a b,edge D C (V.site i))
    dot (point D C V a) (point D C V b)=length (point D C V a)*length (point D C V b)*Real.cos δ := by
  let x:=point D C V
  let t:=(fun i=>edge D C (V.site i))
  let arc (k : ℕ) := ∑ j∈Finset.range k,t (along a j)
  have h0 (i) : 0<length (x i) := by
    have low:=(DiskCovering.N24.Lower.B15.Radial.lengths D C.rim (V.site i)).2
    change 1-3*D.rho≤length (x i) at low
    linarith only [hu,comparison_lt_quarter,low]
  have id0 : along a 0=a := Fin.ext (by simp [along])
  obtain ⟨θ,_,start⟩:=DiskCovering.Geometry.Radial.DiskRadialShadow.polar_turn (h0 a)
  let init:=2*Real.pi*θ
  have pts (k) : x (along a k)=polarPoint (length (x (along a k))) (init+2*Real.pi*arc k) := by
    induction k with
    | zero => simpa [arc,id0,init,polarPoint,vsmul,boundaryPoint] using start
    | succ k ih =>
      let i:=along a k
      have id : 2*Real.pi*t i=DiskCovering.Geometry.Basic.SignedAngle.value (x i) (x (rot i)) := by
        change 2*Real.pi*(DiskCovering.Geometry.Basic.SignedAngle.value _ _/(2*Real.pi))=_
        rw [mul_div_cancel₀ _ (by positivity : 2*Real.pi≠0)]
        change DiskCovering.Geometry.Basic.SignedAngle.value (x i) (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (finRotate C.rim.size (V.site i))) = _
        exact congrArg (fun j => DiskCovering.Geometry.Basic.SignedAngle.value (x i) (DiskCovering.N24.Lower.B15.Radial.shell D C.rim j)) (V.next i).symm
      have z:=second_endpoint_phase (q:=x (rot i)) (h0 i) ih
      rw [←id] at z
      rw [step_along]
      convert z using 2
      simp [arc,Finset.sum_range_succ,i,mul_add,add_assoc]
  have cert:=(circle_paths a b ab).2.2
  have arcSum : (∑ i∈path a b,t i)=arc (forward a b) := by
    apply Finset.sum_image
    intro u hu v hv eq
    have e:=congrArg Fin.val eq
    change (a.val+u)%8=(a.val+v)%8 at e
    have um:=Finset.mem_range.mp hu
    have vm:=Finset.mem_range.mp hv
    have al:=a.isLt
    have lt:=cert.2.2.1
    omega
  have first:=pts 0
  rw [id0] at first
  simp only [arc,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] at first
  have endpt:=pts (forward a b)
  rw [cert.2.1] at endpt
  change dot (x a) (x b)=length (x a)*length (x b)*Real.cos (2*Real.pi*(∑ i∈path a b,t i))
  conv_lhs => rw [first,endpt,dot_polarPoint]
  rw [arcSum]
  ring_nf

/-- Distinct positive fans that are not consecutive block endpoints cannot be joined by a central chord. -/
theorem nonlocal (H : ActualLayer D C) (hr : R≤comparisonRadius) (hb : D.B=15)
    (six : (B14.SupportCircle.used D C.rim).card=6) (a b : Fin 8) (ab : a≠b)
    (ha : a∈groups D C V) (hz : b∈groups D C V)
    (l : finish D C V a≠b) (r : finish D C V b≠a) :
    ¬VoronoiAdjacent D.center (C.rim.vertex (V.site a)) (C.rim.vertex (V.site b)) := by
  intro adj
  let U:=groups_actual D C V H hr hb six
  let T:=groups D C V∩path a b
  let T':=groups D C V∩path b a
  have cert:=circle_paths a b ab
  have dis : Disjoint T T' := cert.2.1.mono Finset.inter_subset_right Finset.inter_subset_right
  have join : T∪T'=groups D C V := by ext i;simp only [T,T',Finset.mem_union,Finset.mem_inter];have h:=Finset.mem_univ i;rw [←cert.1,Finset.mem_union] at h;tauto
  have count:=Finset.card_union_of_disjoint dis
  rw [join,U.six] at count
  have le:=near_groups D C V U a b ab ha hz l
  have rev:=near_groups D C V U b a ab.symm hz ha r
  change 2≤T.card at le
  change 2≤T'.card at rev
  let u:=D.rho_lt.le.trans hr
  have x:=quarters D C V u U T Finset.inter_subset_left (by omega)
  have y:=quarters D C V u U T' Finset.inter_subset_left (by omega)
  have all : (∑ k∈T,mass D C V k)+(∑ k∈T',mass D C V k)=1 := by
    rw [←Finset.sum_union dis,join,U.wind]
  have low : 1/4≤(∑ k∈T,mass D C V k) := by linarith
  have pos:=phase D C V u a b ab
  rw [←mass_path D C V H hr hb six a b ab ha hz] at pos
  have cs:=Real.cos_nonpos_of_pi_div_two_le_of_le
    (show Real.pi/2≤2*Real.pi*(∑ k∈T,mass D C V k) by nlinarith only [mul_le_mul_of_nonneg_left low Real.pi_pos.le])
    (show 2*Real.pi*(∑ k∈T,mass D C V k)≤Real.pi+Real.pi/2 by nlinarith only [mul_le_mul_of_nonneg_left x.le Real.pi_pos.le])
  have dot0 : dot (point D C V a) (point D C V b)≤0 := by rw [pos];exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (length_nonneg _) (length_nonneg _)) cs
  have loA:=positive_radius D C V u U a ha
  have loB:=positive_radius D C V u U b hz
  have h:=DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering adj
  have sqm:=pow_le_pow_left₀ (length_nonneg _) h 2
  rw [length_sq] at sqm
  change sqDist (point D C V a) (point D C V b) ≤ (2*D.rho)^2 at sqm
  rw [sqDist_eq, ←length_sq, ←length_sq] at sqm
  change length (point D C V a)^2+length (point D C V b)^2-2*dot (point D C V a) (point D C V b)≤(2*D.rho)^2 at sqm
  have n : 0≤(8/5)*comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have upper:=pow_le_pow_left₀ (by linarith [D.radius_nonneg] : 0≤2*D.rho) (by linarith only [u] : 2*D.rho≤2*comparisonRadius) 2
  nlinarith only [sqm,dot0,upper,pow_le_pow_left₀ n loA.le 2,pow_le_pow_left₀ n loB.le 2,
    show 0<comparisonRadius^2 by norm_num [comparisonRadius,comparisonQ]]

/-- A two-edge block has one physical outside owner adjacent to all three shell
vertices. A chord joining its endpoints would complete an original four-clique. -/
private theorem no_double_edge (a : Fin 8) (two : twice D C V a=true) :
    ¬VoronoiAdjacent D.center (C.rim.vertex (V.site a)) (C.rim.vertex (V.site (rot (rot a)))) := by
  intro chord
  let s:=V.site a
  let m:=V.site (rot a)
  let t:=V.site (rot (rot a))
  let A:=C.rim.vertex s
  let B:=C.rim.vertex m
  let E:=C.rim.vertex t
  let O:=C.rim.support s
  have zm : rot a∈zeros D C V := (Finset.mem_filter.mp (of_decide_eq_true two)).2
  have id : guard D C s=guard D C m := by
    simpa only [s,m,DiskCovering.N24.Lower.B15.GuardRuns.value,Equiv.symm_apply_apply] using (Finset.mem_filter.mp zm).2
  have common : C.rim.support m=O := by
    rw [←guard_label D C m,←id,guard_label]
  have v0 : (C.rim.outsideFace s).val={A,B,O} := by
    rw [C.rim.outside_vertices];simp only [A,B,O,s,m,V.next]
  have v1 : (C.rim.outsideFace m).val={B,E,O} := by
    rw [C.rim.outside_vertices,common];simp only [B,E,m,t,V.next]
  have distinct : a≠rot a ∧ a≠rot (rot a) ∧ rot a≠rot (rot a) := by
    fin_cases a <;> decide +kernel
  have ab : A≠B := C.rim.vertex.injective.ne (V.site.injective.ne distinct.1)
  have ae : A≠E := C.rim.vertex.injective.ne (V.site.injective.ne distinct.2.1)
  have be : B≠E := C.rim.vertex.injective.ne (V.site.injective.ne distinct.2.2)
  have no (i : Fin C.rim.size) : C.rim.vertex i≠O := fun e=>
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim i (e.symm ▸ C.rim.support_outer s)
  have na : A ≠ O := no s
  have nb : B ≠ O := no m
  have ne : E ≠ O := no t
  let v:Fin 4→Fin D.m:=![A,B,E,O]
  have inj : Function.Injective v := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [v, Ne.symm ab, Ne.symm ae, Ne.symm be, Ne.symm na, Ne.symm nb, Ne.symm ne]
  have pair (f : D.Face) {x y : Fin D.m} (neq : x≠y) (mx : x∈f.val) (my : y∈f.val) :
      VoronoiAdjacent D.center x y := ⟨neq,D.witness f,D.witness_nearest f mx,D.witness_nearest f my⟩
  have AB:=pair (C.rim.outsideFace s) ab (by rw [v0];simp) (by rw [v0];simp)
  have AO:=pair (C.rim.outsideFace s) na (by rw [v0];simp) (by rw [v0];simp)
  have BO:=pair (C.rim.outsideFace s) nb (by rw [v0];simp) (by rw [v0];simp)
  have BE:=pair (C.rim.outsideFace m) be (by rw [v1];simp) (by rw [v1];simp)
  have EO:=pair (C.rim.outsideFace m) ne (by rw [v1];simp) (by rw [v1];simp)
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.no_four_clique D.normalizedCover D.prepared.private_points ⟨v,inj⟩
  intro i j neq
  change VoronoiAdjacent D.center (v i) (v j)
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (neq rfl)
    | exact AB
    | exact AO
    | exact BO
    | exact BE
    | exact EO
    | exact chord
    | exact AB.symm
    | exact AO.symm
    | exact BO.symm
    | exact BE.symm
    | exact EO.symm
    | exact chord.symm

theorem chord (H : ActualLayer D C) (hr : R≤comparisonRadius) (hb : D.B=15)
    (six : (B14.SupportCircle.used D C.rim).card=6) (a b : Fin 8)
    (edge : VoronoiAdjacent D.center (C.rim.vertex (V.site a)) (C.rim.vertex (V.site b)))
    (ab : rot a≠b) (ba : rot b≠a) : a∈zeros D C V ∨ b∈zeros D C V := by
  by_contra absent
  obtain ⟨na,nb⟩:=not_or.mp absent
  have eq : a≠b := fun e=>edge.1 (congrArg (fun j=>C.rim.vertex (V.site j)) e)
  have no {i j : Fin 8} (next : rot i≠j) (contact : VoronoiAdjacent D.center
      (C.rim.vertex (V.site i)) (C.rim.vertex (V.site j))) : finish D C V i≠j := by
    intro e
    by_cases two : twice D C V i=true
    · have e' : rot (rot i)=j := by simpa only [finish,two,ite_true] using e
      exact no_double_edge D C V i two (e'.symm ▸ contact)
    · exact next (by simpa only [finish,ite_eq_right two] using e)
  exact nonlocal D C V H hr hb six a b eq (Finset.mem_compl.mpr na) (Finset.mem_compl.mpr nb)
    (no ab edge) (no ba edge.symm) edge

structure Placement : Prop where
  groups : Groups D C V
  radius : ∀ i∈SixBlock.groups D C V,(8/5)*comparisonRadius<length (point D C V i)
  chords : ∀ a b,VoronoiAdjacent D.center (C.rim.vertex (V.site a)) (C.rim.vertex (V.site b)) →
    rot a≠b → rot b≠a → a∈zeros D C V ∨ b∈zeros D C V

theorem placement (H : ActualLayer D C) (hr : R≤comparisonRadius) (hb : D.B=15)
    (six : (B14.SupportCircle.used D C.rim).card=6) : Placement D C V := by
  have u:=groups_actual D C V H hr hb six
  exact ⟨u,positive_radius D C V (D.rho_lt.le.trans hr) u,chord D C V H hr hb six⟩

end
end DiskCovering.N24.Lower.B15.Circle.SixBlock

