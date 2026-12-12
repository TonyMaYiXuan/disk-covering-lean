module

public import DiskCovering.N29.Lower.B17.MarkedBisector
public import DiskCovering.N29.Lower.B17.SecondFrontierGeometry
meta import DiskCovering.N29.Lower.B17.MarkedBisector
meta import DiskCovering.N29.Lower.B17.SecondFrontierGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.Bisector
open Geometry.Basic (Rotation length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open Geometry.Circle (mirror)
open Geometry.Radial (sqDist_vsmul)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
def commonFace (w : List Int) : Bool :=
  (List.finRange 2).all fun a => (List.finRange 2).all fun b =>
    (List.finRange _).all fun (j : Slot) =>
      !decide (a≠b ∧ 16≤j.val ∧ (sourceState w j).1∈markedSites a b ∧
        (targetState w j).1∈markedSites a b) ||
      (List.finRange 39).any fun k => decide ((sourceState w j).1.val∈fs w k.val ∧
        (targetState w j).1.val∈fs w k.val ∧ (deep a).val∈fs w k.val)

theorem commonFace_sound {w : List Int} (ok : commonFace w=true) (a b : Fin 2) (j : Slot)
    (different : a≠b) (last : 16≤j.val) (source : (sourceState w j).1∈markedSites a b)
    (target : (targetState w j).1∈markedSites a b) :
    ∃ k : Fin 39, (sourceState w j).1.val∈fs w k.val ∧
      (targetState w j).1.val∈fs w k.val ∧ (deep a).val∈fs w k.val := by
  have aa := List.all_eq_true.mp ok a (List.mem_finRange a)
  have bb := List.all_eq_true.mp aa b (List.mem_finRange b)
  have row := List.all_eq_true.mp bb j (List.mem_finRange j)
  have antecedent := decide_eq_true (And.intro different (And.intro last (And.intro source target)))
  rw [antecedent, Bool.not_true, Bool.false_or] at row
  obtain ⟨k,_,hit⟩ := List.any_eq_true.mp row
  exact ⟨k,of_decide_eq_true hit⟩
theorem original_faces : Fan.B17Unit22.FanFine.radialWords.all (fun row=>commonFace row.word)=true := by native_decide

noncomputable section
def shares (x y c : Point) := sqDist c x=sqDist c y ∧ sqDist c x≤1
def lenses (p : Coordinates) (k : Fin 3) (ma mb : Bool) : Prop :=
  let x := polar p.v p.α
  let y := polar p.y p.β
  (k=0 → ∃ c,shares x y c ∧ sqNorm c=Q^2) ∧
  (k=1 → ma=true → mb=true → ∃ c,shares x y c ∧ sqNorm c≤(1+E)^2)

theorem lift_witness {h x y c : Point} (f : Bool) (positive : 0<length h) (dis : shares x y c) :
    ∃ w, sqNorm w=sqNorm c ∧ shares
      (polar (length x) (if f then Geometry.Basic.SignedAngle.value x h else Geometry.Basic.SignedAngle.value h x))
      (polar (length y) (if f then Geometry.Basic.SignedAngle.value y h else Geometry.Basic.SignedAngle.value h y)) w := by
  have origin : 0<sqNorm h := by rw [←length_sq];exact sq_pos_of_pos positive
  let rot := Geometry.Basic.Rotation.align h origin
  have align : rot.apply h=(length h,0) := Geometry.Basic.Rotation.align_axis h origin
  let F := fun p=>DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.mirror f (rot.apply p)
  have eq (p) := DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.axis_point positive align p f
  have size : sqNorm (F c)=sqNorm c := by
    have mir (x : Point) : sqNorm (DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.mirror f x)=sqNorm x := by cases f <;> dsimp [DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.mirror,sqNorm]; ring
    exact (mir _).trans (rot.sqNorm_apply c)
  refine ⟨F c,size,?_⟩
  rw [←eq,←eq];simpa only [shares,F,DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.mirror_dist,Geometry.Basic.Rotation.sqDist_apply] using dis

theorem original_lenses {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (sp : Fan.B17Unit22.FanFine.isRadial T.word i=true) {a b : Fin 2} (ne : a≠b) (near : length (pairAt d T.label a)≤E)
    (j : Slot) (C : ChartDomain T.word (scaledSite d T.label) a b j) :
    let w := T.word
    lenses (coordinates w (scaledSite d T.label) j) (kind j)
      (decide ((sourceState w j).1∈markedSites a b)) (decide ((targetState w j).1∈markedSites a b)) := by
  let w := T.word
  let z := scaledSite d T.label
  let u := sourceState w j
  let v := targetState w j
  have short : (Q*r)^2≤1 := by
    have bound := (mul_le_mul_of_nonneg_left cap (by norm_num : 0≤Q)).trans (show Q*(Root.cap:ℝ)≤1 by norm_num [Root.cap])
    simpa using (sq_le_sq₀ (mul_nonneg (by norm_num) L.covering.1) (by norm_num : (0:ℝ)≤1)).mpr bound
  constructor
  · intro hk
    have facts : ∀ j : Slot,kind j=0 → j.val<16 ∧ j.val≠0 := by native_decide
    have range := facts j hk
    let q : Fin 17 := ⟨j.val+1,by omega⟩
    let c := vsmul Q (switchPoint T.turns q)
    have flags := T.arcs.closed_arcs.switch_incidence L.covering q
    have chord : chord (j.val+1)=(q.val,(q.val+1)%17) := ite_eq_right (by omega)
    have left : u.2=site q.val := by simp [u,sourceState,range.1,chord]
    have right : v.2=site ((q.val+1)%17) := by simp [v,targetState,range.1,chord]
    have meet : shares (z u.2) (z v.2) c := by
      rw [left,right]
      change sqDist (vsmul Q _) (vsmul Q _)=sqDist (vsmul Q _) (vsmul Q _) ∧ sqDist (vsmul Q _) (vsmul Q _)≤1
      simp only [sqDist_vsmul]
      refine ⟨congrArg (fun t:ℝ=>Q^2*t) flags.2.1,?_⟩
      exact ((mul_le_mul_of_nonneg_left flags.2.2 (sq_nonneg Q)).trans_eq (mul_pow Q r 2).symm).trans short
    have cQ : sqNorm c=Q^2 := by
      have eq : sqNorm c=Q^2*sqNorm (switchPoint T.turns q) := by dsimp [c,sqNorm,vsmul];ring
      rw [eq,flags.1,mul_one]
    have shellLower : A≤length (z u.1) := C.start.shell.1
    have nonzero : 0<length (z u.1) := lt_of_lt_of_le (by norm_num [A]) shellLower
    obtain ⟨c',size,real⟩ := lift_witness (h:=z u.1) false nonzero meet
    refine ⟨c',?_,size.trans cQ⟩
    simpa only [coordinates,range.1,ite_true,Bool.false_eq_true,ite_false,δ,←(C.ownerStep range.1).1] using real
  · intro kind' ma mb
    have facts : ∀ j : Slot,kind j=1 → 16≤j.val := by native_decide
    have shell := facts j kind'
    have source := of_decide_eq_true ma
    have target := of_decide_eq_true mb
    obtain ⟨row,mem,m⟩ := List.any_eq_true.mp sp
    obtain ⟨_,same,_⟩ := of_decide_eq_true m
    have rules : commonFace w=true := by
      have valid := List.all_eq_true.mp original_faces row mem
      rw [same] at valid
      exact valid
    obtain ⟨k,ls,rs,dk⟩ := commonFace_sound rules a b j ne shell source target
    obtain ⟨c,where_⟩ := physical_witnesses T L
    have id (s : Fin 29) : site s.val=s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
    have params (s : Fin 29) (e : s.val∈fs T.word k.val) : nearest d (T.label s) (c k) ∧ sqDist (c k) (z s)≤(Q*r)^2 := by
      simpa only [id,rho,z,scaledSite] using where_ k s.val e
    have l := params u.1 ls;have t := params v.1 rs;have x := params (deep a) dk
    have equal : shares (z u.1) (z v.1) (c k) := ⟨le_antisymm (l.1 _) (t.1 _),l.2.trans short⟩
    have leg1 : length (vsub (c k) (z (deep a)))≤1 :=
      length_le_of_sq_le (p:=vsub (c k) (z (deep a))) (by norm_num) (by
        rw [one_pow]
        exact x.2.trans short)
    have tri : length (c k)≤length (vsub (c k) (z (deep a)))+length (z (deep a)) := by
      simpa [vsub] using length_vsub_triangle (c k) (z (deep a)) (0,0)
    change length (z (deep a))≤E at near
    have upper := (sq_le_sq₀ (length_nonneg _) (by norm_num : (0:ℝ)≤1+E)).mpr
        (show length (c k)≤1+E by linarith only [near,leg1,tri])
    rw [length_sq] at upper
    have ownerLower : Q-1≤length (z u.2) := C.start.owner.1
    have nonzero : 0<length (z u.2) := lt_of_lt_of_le (by norm_num [Q]) ownerLower
    obtain ⟨c',len,en⟩ := lift_witness (h:=z u.2) true nonzero equal
    refine ⟨c',?_,len.trans_le upper⟩
    simpa only [coordinates,show ¬j.val<16 by omega,ite_false,ite_true,δ,←C.shellStep shell] using en
end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.Bisector
