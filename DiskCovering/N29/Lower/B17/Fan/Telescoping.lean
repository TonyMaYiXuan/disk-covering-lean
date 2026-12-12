module

public import DiskCovering.N29.Lower.B17.Fan.Faces
meta import DiskCovering.N29.Lower.B17.Fan.Faces

@[expose] public section

/-! Both endpoints now carry only quantities evaluated on the actual shell
and actual two owners of each of word 6516's nine consecutive SOO fans. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
open Geometry.Basic (Rotation cross dot length length_nonneg length_sq sqNorm vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger

theorem consecutive_cross {n : Nat} {d : Fin n→Point} {r : ℝ} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (D : Ring w (scaled d label)) (L : CappedMinimum 29 n r d)
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    {j : Nat} (m : j∈1::ordinary) :
    0<cross (scaled d label (chord j).1) (scaled d label (chord j).2) := by
  let p := scaled d label
  have pair (i : Fin 17) : 0<cross (p i.val) (p ((i.val+1)%17)) := by
    have distinct : rimOrder label i≠rimOrder label (cycleNext i) := by
      intro eq
      have bad := congrArg Fin.val (order.1 eq)
      change i.val=(i.val+1)%17 at bad
      omega
    have raw := Classification.B17Unit22.FanAdvance.actual_cross L H distinct
    have sc (a b : Point) : cross (vsmul (q:ℝ) a) (vsmul (q:ℝ) b)=(q:ℝ)^2*cross a b := by
      dsimp [cross,vsmul];ring
    dsimp only [p,scaled]
    rw [sc];exact mul_pos (by norm_num [q]) raw
  rcases List.mem_cons.mp m with rfl | mem
  · obtain ⟨z,common⟩ := D.common 0
    change ∀ u∈[0,1,2],sqDist (p u) z≤1 at common
    have ap (i : Fin 17) (hi : i.val∈[0,1,2]) : 0<dot z (p i.val) :=
      Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) (by linarith only [(D.radial i).1])
        (by rw [show sqDist z (p i.val)=sqDist (p i.val) z by dsimp [sqDist];ring];simpa using common _ hi)
    have a01 : 0<cross (p 0) (p 1) := pair 0
    have a12 : 0<cross (p 1) (p 2) := pair 1
    have eq : dot z (p 1)*cross (p 0) (p 2)=dot z (p 0)*cross (p 1) (p 2)+dot z (p 2)*cross (p 0) (p 1) := by dsimp [dot,cross];ring
    have ok : 0<dot z (p 1)*cross (p 0) (p 2) := by
      rw [eq]; exact add_pos (mul_pos (ap 0 (by decide)) a12) (mul_pos (ap 2 (by decide)) a01)
    exact (mul_pos_iff_of_pos_left (ap 1 (by decide))).mp ok
  · have good : ∀ h∈ordinary, h<17 ∧ chord h=(h,(h+1)%17) := by native_decide
    obtain ⟨lt,eq⟩ := good j mem
    rw [eq];exact pair ⟨j,lt⟩

def endpointFor (w : List Int) (s : Step) := decide (s.shell<10 ∧ 17+s.shell∈fs w (17+s.shell) ∧
    (owner s.last).val∈fs w (17+s.shell) ∧
    (s.first::(slots s).map (fun j=>(chord j).2)).Perm (s.last::(slots s).map (fun j=>(chord j).1)) ∧
    ∀ j∈slots s,j∈1::ordinary ∧ j<39 ∧ (chord j).1<17 ∧ (chord j).2<17)

def endpointCheck := endpointFor word
def portSites (w : List Int) (s : Step) := decide (∀ i∈[s.first,s.last],i<17 ∧
    ∃ j : Fin 39,i∈fs w j.val ∧ 17+s.shell∈fs w j.val)
def portTrace (w : List Int) (s : Step) := (physical w s && endpointFor w s) && portSites w s
theorem ports_shapes : ∀ s∈steps,portTrace word s=true := by native_decide

theorem endpoint_checked : steps.all endpointCheck=true := by native_decide

noncomputable def frameValue (rot : Rotation) (s : ℝ) (p : Nat→Point) (j : Nat) := potential s (rot.apply (p j))

noncomputable def frameFor (e : ℝ) (rot : Rotation) (s : ℝ) (p : Nat→Point) (j : Nat) := potentialFor e s (rot.apply (p j))
noncomputable def netFor (e : ℝ) (w : List Int) (p : Nat→Point) (j : Nat) :=
  sector p j-face w p j-((price:ℝ)-(eta:ℝ))*angle p j-e*shellAngle w p j
noncomputable def segmentFor (e : ℝ) (w : List Int) (p : Nat→Point) (s : Step) :=
  ((slots s).map (netFor e w p)).sum

theorem endpoints_for_price (e : ℝ) {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (s : Step) (mem : portTrace w s=true) : let p := scaled d label
    ∃ rot : Rotation,rot.apply (p (17+s.shell))=(length (p (17+s.shell)),0) ∧
      segmentFor e w p s=frameFor e rot (length (p (17+s.shell))) p s.last-
        frameFor e rot (length (p (17+s.shell))) p s.first := by
  let p := scaled d label
  let S := p (17+s.shell)
  obtain ⟨lt,sh,endpt,perm,idx⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mem).1).2
  have vf := (Bool.and_eq_true_iff.mp good).1
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mem).1).1
  have D := from_original w freq L.covering cap H vf real
  have low : (3609/800-3:ℝ)≤length S := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.shell_min D ⟨s.shell,lt⟩ (owner s.last) ⟨sh,endpt⟩
  have positive : 0<sqNorm S := by rw [←length_sq];exact sq_pos_of_pos (by linarith only [low])
  let rot := Geometry.Basic.Rotation.align S positive
  have axis : rot.apply S=(length S,0) := Geometry.Basic.Rotation.align_axis S positive
  refine ⟨rot,axis,?_⟩
  let G := frameFor e rot (length S) p
  have sub (a b : Point) : rot.apply (vsub a b)=vsub (rot.apply a) (rot.apply b) := by
    ext <;> dsimp only [Geometry.Basic.Rotation.apply,vsub] <;> ring
  have run (j : Nat) (jm : j∈slots s) : netFor e w p j=G (chord j).2-G (chord j).1 := by
    obtain ⟨member,jl,al,bl⟩ := idx j jm
    obtain ⟨_,_,_,shape⟩ := of_decide_eq_true valid
    have actual := shape j jm
    let a := p (chord j).1
    let b := p (chord j).2
    have hull (v : Nat) (vm : v∈[(17+s.shell),(chord j).1,(chord j).2]) (vi : v<17) :
        0<(rot.apply (p v)).1 := by
      obtain ⟨o,h⟩ := D.common ⟨j,jl⟩
      rw [actual] at h
      have cost : sqDist (p v) S≤4 := by
        have h' := same_ball (r:=1) (by simpa using h v vm) (by simpa using h (17+s.shell) (by simp))
        norm_num at h'
        exact h'
      apply endpoint_right (s:=length S) (length_nonneg _)
      · have eq : length (rot.apply (p v))=length (p v) := by simp only [length,Geometry.Basic.Rotation.sqNorm_apply]
        rw [eq];linarith only [(D.radial ⟨v,vi⟩).1]
      · rw [←axis,Geometry.Basic.Rotation.sqDist_apply];exact cost
    have fw := consecutive_cross D L order H member
    have so := orientation_of_word good L freq order real member
    have prov : (rowFor w j).a=17+s.shell := by simp [rowFor,actual]
    change 0<cross (vsub a (p (rowFor w j).a)) (vsub b (p (rowFor w j).a)) at so
    rw [prov] at so
    have loc : 0<cross (vsub (rot.apply a) (length S,0)) (vsub (rot.apply b) (length S,0)) := by
      rw [←axis,←sub,←sub,Geometry.Basic.SignedAngle.rotation_cross];exact so
    have before := endpoint_step_for e (length S) (rot.apply a) (rot.apply b) (hull _ (by simp) al) (hull _ (by simp) bl)
      (by rw [Geometry.Basic.SignedAngle.rotation_cross];exact fw) loc
    have shell : Geometry.Basic.VectorAngle.angle (vsub (rot.apply a) (length S,0)) (vsub (rot.apply b) (length S,0))=shellAngle w p j := by
      have eq := congrArg abs (Geometry.Basic.SignedAngle.rotation_value rot (vsub a S) (vsub b S))
      rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.SignedAngle.abs_value,sub,sub,axis] at eq
      simpa [shellAngle,actual,S] using eq
    rw [Geometry.Basic.SignedAngle.rotation_value,shell] at before
    have det (v : Point) : cross S v=length S*(rot.apply v).2 := by
      rw [←Geometry.Basic.SignedAngle.rotation_cross rot S v,axis];simp [cross]
    unfold netFor
    rw [sector_minus_face p valid jm,det,det]
    change _=potentialFor e (length S) (rot.apply b)-potentialFor e (length S) (rot.apply a)
    change _=potentialFor e (length S) (rot.apply b)-potentialFor e (length S) (rot.apply a) at before
    change (length S*(rot.apply b).2-length S*(rot.apply a).2)/2-
      ((price:ℝ)-(eta:ℝ))*Geometry.Basic.SignedAngle.value a b-e*shellAngle w p j=_
    linarith only [before]
  have sum (ls : List Nat) (m : ∀ j∈ls,j∈slots s) : (ls.map (netFor e w p)).sum =
      ((ls.map (fun j=>(chord j).2)).map G).sum-((ls.map (fun j=>(chord j).1)).map G).sum := by
    induction ls with
    | nil => simp
    | cons a xs ih =>
      have h := run a (m a (by simp))
      have t := ih (fun j hj => m j (by simp [hj]))
      simp only [List.map_cons,List.sum_cons,h,t];ring
  have tel := (perm.map G).sum_eq
  simp only [List.map_cons,List.sum_cons] at tel
  change ((slots s).map (netFor e w p)).sum=G s.last-G s.first
  rw [sum _ (fun _ h => h)];linarith only [tel]

theorem endpoints_of_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (s : Step) (mem : portTrace w s=true) : let p := scaled d label
    ∃ rot : Rotation,rot.apply (p (17+s.shell))=(length (p (17+s.shell)),0) ∧
      charge w p s=frameValue rot (length (p (17+s.shell))) p s.last-
        frameValue rot (length (p (17+s.shell))) p s.first :=
  endpoints_for_price (eta:ℝ) good L freq cap order H real s mem

theorem actual_endpoints {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (s : Step) (mem : s∈steps) : let p := scaled d label
    ∃ rot : Rotation,rot.apply (p (17+s.shell))=(length (p (17+s.shell)),0) ∧
      charge word p s=frameValue rot (length (p (17+s.shell))) p s.last-
        frameValue rot (length (p (17+s.shell))) p s.first :=
  endpoints_of_word outerRows_checked L freq cap order H real s (ports_shapes s mem)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
