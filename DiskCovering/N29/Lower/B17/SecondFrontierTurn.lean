module

public import DiskCovering.N29.Lower.B17.SecondShellTurn
meta import DiskCovering.N29.Lower.B17.SecondShellTurn

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
open Geometry.Basic (blend length)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile Geometry.Basic.CyclicCarrierWinding
open scoped BigOperators
def halfStep : ℚ := 65184/1000000
def gap : ℚ := 130368/1000000
theorem trigonometry : Exact.Interval.RationalTrig.checkSinTurn halfStep (800/2009) 2=true := by native_decide
noncomputable section
private theorem endpoint_turn {x s : Point} (len : length x=boundary) (near : sqDist x s≤1) :
    |Geometry.Basic.SignedAngle.turn x s|≤(halfStep:ℝ) ∧ |Geometry.Basic.SignedAngle.turn s x|≤(halfStep:ℝ) := by
  have sq : sqDist s x≤(1:ℝ)^2 := by simpa [sqDist_swap] using near
  have rod := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (r:=1) (by norm_num) (by rw [len];norm_num [boundary]) sq
  rw [len] at rod
  have phase : 0≤(2*Real.pi)*(halfStep:ℝ) ∧ (2*Real.pi)*(halfStep:ℝ)≤Real.pi/2 := by
    constructor
    · exact mul_nonneg (by positivity) (by norm_num [halfStep])
    · have cap : (halfStep:ℝ)≤1/4 := by norm_num [halfStep]
      linarith only [mul_le_mul_of_nonneg_left cap (show 0≤2*Real.pi by positivity)]
  have sn := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ trigonometry).1
  have asin := (Real.arcsin_le_iff_le_sin (show (800/2009:ℝ)∈Set.Icc (-1) 1 by norm_num)
    (show (2*Real.pi)*(halfStep:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith only [phase.1,phase.2,Real.pi_pos])).mpr (by simpa [mul_assoc] using sn)
  have v : Geometry.Basic.VectorAngle.angle x s≤(2*Real.pi)*(halfStep:ℝ) := rod.trans (by convert asin using 1; norm_num [boundary])
  have last : Geometry.Basic.VectorAngle.angle x s/(2*Real.pi)≤(halfStep:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using v)
  exact ⟨by rwa [Geometry.Basic.SignedAngle.abs_turn],by rwa [Geometry.Basic.SignedAngle.abs_turn,Geometry.Basic.VectorAngle.angle_symm]⟩

def angular {n : Nat} (w : List Int) (d : Fin n→Point) (lab : Fin 29 ↪ Fin n) (r : ℝ) :=
  ∃ c : Fin 39→Point,witness w d lab r c ∧ ∃ a b : Bool,
    a=decide (length (c 27)<boundary) ∧ b=decide (length (c 31)<boundary) ∧
    ∃ X : Fin (walk a b).length→Point,let σ := finRotate (walk a b).length
      (∀ j,let s := (walk a b).get j
        ∃ t∈Set.Icc (0:ℝ) 1,X j=blend t (c s.outside) (c s.inside) ∧ length (X j)=boundary ∧
          sqDist (X j) (rho d (lab (site s.left)))=sqDist (X j) (rho d (lab (site s.right))) ∧
          ∀ z∈[lab (site s.left),lab (site s.right)],nearest d z (X j) ∧ sqDist (X j) (rho d z)≤(Q*r)^2) ∧
      (∑ j,Geometry.Basic.SignedAngle.turn (X j) (X (σ j)))=1 ∧ (∀ j, |Geometry.Basic.SignedAngle.turn (X j) (X (σ j))|≤(gap:ℝ)) ∧
      ((walk a b).length=8 → ∀ j, (87424/1000000:ℝ)≤Geometry.Basic.SignedAngle.turn (X j) (X (σ j)))

theorem transport {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (ring : Ring T.word (scaled d T.label))
    (route : states T.word=true) (actual : crossed T.word d T.label r) : angular T.word d T.label r := by
  classical
  obtain ⟨c,wit,a,b,A,B,_,_,_,_,meet⟩ := actual
  let v := walk a b
  let σ := finRotate v.length
  let e := fun j : Fin v.length=>v.get j
  let p := scaled d T.label
  let S := fun j : Fin v.length=>p (e j).left
  have h (j : Fin v.length) := meet (e j) (List.get_mem ..)
  choose t tmem data using h
  let X := fun j : Fin v.length=>blend (t j) (c (e j).outside) (c (e j).inside)
  have lengthX (j) : length (X j)=boundary := (data j).1
  have QR : (Q*r)^2≤1 := by
    have upper := (mul_le_mul_of_nonneg_left cap (show 0≤Q by norm_num)).trans (show Q*(Root.cap:ℝ)≤1 by norm_num [Root.cap])
    simpa using (sq_le_sq₀ (mul_nonneg (by norm_num) L.covering.1) (show (0:ℝ)≤1 by norm_num)).mpr upper
  have scale (i : ℕ) : rho d (T.label (site i))=p i := by
    norm_num [rho,p,DiskCovering.N29.Lower.B17.B17Unit22.TipChain.scaled,Classification.B17Unit22.OrdinaryFoot.q,Q]
  have aa (j) : sqDist (X j) (S j)≤1 := by
    change sqDist (X j) (p (e j).left)≤1
    rw [←scale]
    exact ((data j).2.2 (T.label (site (e j).left)) (by simp)).2.trans QR
  have bb (j) : sqDist (X j) (S (σ j))≤1 := by
    change sqDist (X j) (p (e (σ j)).left)≤1
    rw [←adjacent a b j,←scale]
    exact ((data j).2.2 (T.label (site (e j).right)) (by simp)).2.trans QR
  have far (j) : (1:ℝ)<length (X j) := by rw [lengthX];norm_num [boundary]
  have rods := Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks σ S X (fun _=>1) (by simp) far (by simpa using aa) (by simpa using bb)
  have shell := shell_walk ring route a b
  have step (j : Fin v.length) : S (σ j)=p (e j).right := by dsimp only [S];rw [adjacent a b j]
  have cyclic : (∑ j,Geometry.Basic.SignedAngle.turn (X j) (X (σ j)))=1 := by
    rw [rods];unfold Geometry.Basic.SignedAngle.turn;rw [←Finset.sum_div]
    have sum : (∑ j,Geometry.Basic.SignedAngle.value (S j) (S (σ j)))=2*Real.pi := by
      simp_rw [step];exact shell
    rw [sum,div_self (ne_of_gt (by positivity : 0<2*Real.pi))]
  have angle (j) : |Geometry.Basic.SignedAngle.turn (X j) (X (σ j))|≤(gap:ℝ) := by
    have xx := endpoint_turn (lengthX j) (bb j)
    have yy := endpoint_turn (lengthX (σ j)) (aa (σ j))
    have old (i) := Geometry.Basic.CyclicCarrierWinding.endpoint_dot_positive (r:=1) (by norm_num) (far i) (by simpa using aa i)
    have new' (i) := Geometry.Basic.CyclicCarrierWinding.endpoint_dot_positive (r:=1) (by norm_num) (far i) (by simpa using bb i)
    rw [←Geometry.Basic.CyclicCarrierWinding.carrier_edge_insert (σ:=σ) (p:=S) (c:=X) old new' j]
    exact (abs_add_le ..).trans ((add_le_add xx.1 yy.2).trans (by norm_num [halfStep,gap]))
  refine ⟨c,wit,a,b,A,B,X,fun j=>⟨t j,tmem j,rfl,data j⟩,cyclic,angle,?_⟩
  intro eight j
  let G := fun i : Fin v.length=>Geometry.Basic.SignedAngle.turn (X i) (X (σ i))
  have lim := Finset.sum_le_sum (s:=Finset.univ.erase j) (fun i _=>(le_abs_self (G i)).trans (angle i))
  have card : (Finset.univ.erase j).card=7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    change v.length-1=7;rw [show v.length=8 from eight]
  have fee : (∑ i∈Finset.univ.erase j,(gap:ℝ))=7*(gap:ℝ) := by simp [card,nsmul_eq_mul]
  rw [fee] at lim
  have eq := Finset.sum_erase_add Finset.univ G (Finset.mem_univ j)
  change (∑ j,G j)=1 at cyclic;rw [cyclic] at eq
  change (∑ i∈Finset.univ.erase j,G i)≤7*(gap:ℝ) at lim
  change (87424/1000000:ℝ)≤G j
  have gapValue : (gap:ℝ)=130368/1000000 := by norm_num [gap]
  rw [gapValue] at lim
  linarith only [lim,eq]

def frontierOrOutlier {n : Nat} (w : List Int) (d : Fin n→Point) (lab : Fin 29 ↪ Fin n) (r : ℝ) (i : Nat) :=
  selectedGate i=true → outlier d lab ∨ angular w d lab r

theorem original_turns {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hn : n≤29) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (rem : DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile.remaining T.word i=true) : frontierOrOutlier T.word d T.label r i := by
  intro gate
  rcases original T L hn cap hit rem gate with deep | real
  · exact Or.inl deep
  have check := of_decide_eq_true (List.all_eq_true.mp original_inputs.2.2.2.1 (T.word,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit))
  have row := List.all_eq_true.mp original_states i (check.mpr (by simp [rem,gate]))
  simp only [hit] at row
  have initial := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rem).1).1).1).1
  have valid := (Bool.and_eq_true_iff.mp (Fan.B17Unit22.FanFine.outer_rows_of_original hit (show Fan.B17Unit22.FanFine.needsFan T.word i=true by simp [Fan.B17Unit22.FanFine.needsFan,initial]))).1
  exact Or.inr (transport T L cap (from_original T.word D.incidences.recurs L.covering cap T.arcs valid T.faces_mem) row real)
end
end DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
