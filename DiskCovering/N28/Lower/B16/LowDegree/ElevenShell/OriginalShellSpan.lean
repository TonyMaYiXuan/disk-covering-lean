module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Rod.AngularWitness
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle

@[expose] public section

/-! The actual shell edges have the original SSO witnesses. Replacing a shell
arc by their two-leg paths bounds the winding of any arc of at most six steps
closed through a single witness. This constrains whole faces as well as chords. -/
namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalShellSpan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Geometry.Basic.VectorAngle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi
open Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Rod.TwoLayerBoundaryCount
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing (shellStep)
open scoped BigOperators Classical
noncomputable section

private theorem small_cone {x w : Point} {r L a : ℝ} (h0 : 0≤r) (hr : r<L) (hf : L≤length w)
    (hd : sqDist x w≤r^2) (ha : 0≤a) (ha' : a≤Real.pi/2) (hc : r≤L*Real.sin a) :
    |signedIncrement x w|≤a ∧ |signedIncrement w x|≤a := by
  have hfar := hr.trans_le hf
  have hw := h0.trans_lt hfar
  have hx := Geometry.Rod.AngularWitness.endpoint_length_pos h0 hfar hd
  have hz : 0≤r/length w := div_nonneg h0 hw.le
  have h1 : r/length w≤1 := (div_le_one hw).mpr hfar.le
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
  have hfa : Real.arcsin (r/length w)≤a := by
    apply (Real.arcsin_le_iff_le_sin ⟨by linarith,h1⟩ ⟨by linarith [Real.pi_pos],ha'⟩).mpr
    apply (div_le_iff₀ hw).mpr
    exact hc.trans ((mul_le_mul_of_nonneg_right hf hsin).trans_eq (mul_comm _ _))
  have hproj := Geometry.Rod.AngularWitness.rod_projection h0 hfar hd
  rw [gram x w] at hproj
  have hc' := le_of_mul_le_mul_left hproj (mul_pos hx hw)
  have ht : angle x w ≤ Real.arcsin (r/length w) := by
    have h := Real.arccos_le_arccos hc'
    rw [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2,
      Real.arccos_cos (Real.arcsin_nonneg.mpr hz) (by linarith [Real.arcsin_le_pi_div_two (r/length w),Real.pi_pos])] at h
    exact h
  rw [abs_signedIncrement hx hw,abs_signedIncrement hw hx,angle_symm w x]
  exact ⟨ht.trans hfa,ht.trans hfa⟩

private theorem chord_angle {x y : Point} {L a : ℝ} (hL : 0<L) (hx : L≤length x) (hy : L≤length y)
    (hd : sqDist x y≤4*upperRadius^2) (ha : 0≤a) (ha' : 2*a≤Real.pi)
    (hc : upperRadius<L*Real.sin a) : |signedIncrement x y|≤2*a := by
  rw [abs_signedIncrement (hL.trans_le hx) (hL.trans_le hy)]
  by_contra! h
  obtain ⟨t,_,ht⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (hL.trans_le hx)
  have hy' := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=y) (hL.trans_le hx) ht
  have hcos : Real.cos (angle x y)=Real.cos ((t+Geometry.Basic.SignedAngle.value x y)-t) := by
    rw [←Geometry.Basic.SignedAngle.abs_value,Real.cos_abs]; ring_nf
  apply (not_lt_of_ge hd)
  apply Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum ht hy' hcos
    (by norm_num [upperRadius,upperRadiusQ]) hL.le (by linarith)
    (by linarith) ha' ⟨h.le,by linarith [(angle_mem_Icc x y).2]⟩
  rw [show 2*a/2=a by ring]
  linarith

private theorem chord_margin : upperRadius < (1-2*upperRadius)*Real.sin (43/100) := by
  have h := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (by norm_num : 0≤(43/100:ℝ)))
    (show 0≤1-2*upperRadius by norm_num [upperRadius,upperRadiusQ])
  norm_num [upperRadius,upperRadiusQ] at h ⊢
  linarith only [h]

private theorem endpoint_margin : 2*upperRadius ≤ (1-2*upperRadius)*Real.sin (99/100) := by
  have h := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (by norm_num : 0≤(99/100:ℝ)))
    (show 0≤1-2*upperRadius by norm_num [upperRadius,upperRadiusQ])
  norm_num [upperRadius,upperRadiusQ] at h ⊢
  linarith only [h]

private theorem add_in_disk {x y z b : Point} {r : ℝ} (hb : r^2<sqNorm b)
    (hx : sqDist x b≤r^2) (hy : sqDist y b≤r^2) (hz : sqDist z b≤r^2) :
    signedIncrement x y+signedIncrement y z=signedIncrement x z := by
  rw [signedIncrement_common_disk hb hx hy,signedIncrement_common_disk hb hy hz,signedIncrement_common_disk hb hx hz]
  ring

private def phase (p : Point) : Real.Angle := (Complex.arg (pointComplex p):Real.Angle)
private theorem coe_inc {p q : Point} (hp : 0<length p) (hq : 0<length q) :
    (signedIncrement p q : Real.Angle) = phase q-phase p :=
  Complex.arg_div_coe_angle (pointComplex_ne_zero_of_length_pos hq) (pointComplex_ne_zero_of_length_pos hp)

private theorem outside {x : Point} (hx : upperRadius<length x) : upperRadius^2<sqNorm x := by
  rw [←length_sq]
  exact (sq_lt_sq₀ (by norm_num [upperRadius,upperRadiusQ]) (length_nonneg _)).mpr hx

structure Chain where
  shell : Nat → Point
  witness : Nat → Point
  shell_far : ∀ i, 1-3*upperRadius≤length (shell i)
  witness_far : ∀ i, 1-2*upperRadius≤length (witness i)
  left : ∀ i,sqDist (shell i) (witness i)≤upperRadius^2
  right : ∀ i,sqDist (shell (i+1)) (witness i)≤upperRadius^2

namespace Chain
variable (T : Chain)

def arc (a k : ℕ) := ∑ j ∈ Finset.range k,signedIncrement (T.shell (a+j)) (T.shell (a+j+1))
def path (a k : ℕ) := ∑ j ∈ Finset.range k,signedIncrement (T.witness (a+j)) (T.witness (a+j+1))

private theorem missed (j : ℕ) : upperRadius^2<sqNorm (T.shell j) :=
  outside (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (T.shell_far j))
private theorem positive (j : ℕ) : 0<length (T.witness j) :=
  lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (T.witness_far j)
private theorem split (j : ℕ) : signedIncrement (T.shell j) (T.witness j)+
    signedIncrement (T.witness j) (T.shell (j+1))=signedIncrement (T.shell j) (T.shell (j+1)) :=
  add_in_disk (b:=T.witness j) (outside (lt_of_lt_of_le
    (by norm_num [upperRadius,upperRadiusQ]) (T.witness_far j))) (T.left j)
    (by simp [sqDist]; positivity) (T.right j)
private theorem join (j : ℕ) : signedIncrement (T.witness j) (T.shell (j+1))+
    signedIncrement (T.shell (j+1)) (T.witness (j+1))=signedIncrement (T.witness j) (T.witness (j+1)) :=
  add_in_disk (b:=T.shell (j+1)) (T.missed _) (by rw [sqDist_swap]; exact T.right j)
    (by simp [sqDist]; positivity) (by rw [sqDist_swap]; exact T.left _)

private theorem unfolded (a t : ℕ) : T.arc a (t+1)=signedIncrement (T.shell a) (T.witness a)+
    T.path a t+signedIncrement (T.witness (a+t)) (T.shell (a+t+1)) := by
  induction t with
  | zero => simpa [arc,path] using (T.split a).symm
  | succ t ih =>
    have ha : T.arc a (t+1+1)=T.arc a (t+1)+signedIncrement (T.shell (a+t+1)) (T.shell (a+t+1+1)) := by
      simp only [arc,Finset.sum_range_succ,←Nat.add_assoc]
    have hp : T.path a (t+1)=T.path a t+signedIncrement (T.witness (a+t)) (T.witness (a+t+1)) :=
      Finset.sum_range_succ _ _
    simp only [← Nat.add_assoc] at ih ⊢
    rw [ha,ih,hp]
    linarith only [T.split (a+t+1),T.join (a+t)]

private theorem adjacent (j : ℕ) :
    |signedIncrement (T.witness j) (T.witness (j+1))|≤86/100 := by
  have bd := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (show sqDist (T.witness j) (T.shell (j+1))≤upperRadius^2 by rw [sqDist_swap]; exact T.right _)
    (show sqDist (T.witness (j+1)) (T.shell (j+1))≤upperRadius^2 by rw [sqDist_swap]; exact T.left _)
  exact (chord_angle (by norm_num [upperRadius,upperRadiusQ]) (T.witness_far _) (T.witness_far _) bd
    (by norm_num) (by linarith [Real.pi_gt_three]) chord_margin).trans (by norm_num)

private theorem endpoint {i : ℕ} {m : Point} (h : sqDist m (T.witness i)≤(2*upperRadius)^2) :
    |signedIncrement m (T.witness i)|≤99/100 ∧ |signedIncrement (T.witness i) m|≤99/100 :=
  small_cone (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ])
    (T.witness_far i) h (by norm_num) (by linarith [Real.pi_gt_three]) endpoint_margin

private theorem path_abs (a t : ℕ) : |T.path a t|≤(t:ℝ)*(86/100) := by
  calc
    _ ≤ ∑ j ∈ Finset.range t,|signedIncrement (T.witness (a+j)) (T.witness (a+j+1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range t,(86/100:ℝ) := Finset.sum_le_sum (fun j _ => T.adjacent (a+j))
    _ = _ := by simp [nsmul_eq_mul]

private theorem path_phase (a t : ℕ) :
    (T.path a t : Real.Angle)=phase (T.witness (a+t))-phase (T.witness a) := by
  induction t with
  | zero => simp [path]
  | succ t ih =>
    have hp : T.path a (t+1)=T.path a t+signedIncrement (T.witness (a+t)) (T.witness (a+t+1)) :=
      Finset.sum_range_succ _ _
    rw [hp,Real.Angle.coe_add,ih,coe_inc (T.positive _) (T.positive _)]
    rw [←Nat.add_assoc]
    abel

private theorem midpoint_pos {m : Point} {j : ℕ} (hm : sqDist m (T.shell j)≤upperRadius^2) :
    0<length m := Geometry.Rod.AngularWitness.endpoint_length_pos (by norm_num [upperRadius,upperRadiusQ])
      (lt_of_lt_of_le (by norm_num [upperRadius,upperRadiusQ]) (T.shell_far j)) hm

theorem back {m : Point} {j : ℕ} (hm : sqDist m (T.shell j)≤upperRadius^2) :
    signedIncrement m (T.shell j)+signedIncrement (T.shell j) m=0 := by
  have h:=add_in_disk (x:=m) (y:=T.shell j) (z:=m) (b:=T.shell j) (T.missed j)
    hm (by simp [sqDist]; positivity) hm
  simpa [signedIncrement,div_self (pointComplex_ne_zero_of_length_pos (T.midpoint_pos hm))] using h

theorem closed (a t : ℕ) (ht : t≤5) {m : Point} (h0 : sqDist m (T.shell a)≤upperRadius^2)
    (h1 : sqDist m (T.shell (a+t+1))≤upperRadius^2) :
    signedIncrement m (T.shell a)+T.arc a (t+1)+signedIncrement (T.shell (a+t+1)) m=0 := by
  have pos := T.midpoint_pos h0
  have hl:=Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le h0
    (show sqDist (T.witness a) (T.shell a)≤upperRadius^2 by rw [sqDist_swap]; exact T.left _)
  have hr:=Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le h1
    (show sqDist (T.witness (a+t)) (T.shell (a+t+1))≤upperRadius^2 by rw [sqDist_swap]; exact T.right _)
  have l:=abs_le.mp ((T.endpoint (i:=a) (m:=m) (by nlinarith only [hl])).1)
  have r:=abs_le.mp ((T.endpoint (i:=a+t) (m:=m) (by nlinarith only [hr])).2)
  have mid:=abs_le.mp (T.path_abs a t)
  have h5 : (t:ℝ)≤5 := by exact_mod_cast ht
  have zero : signedIncrement m (T.witness a)+T.path a t+signedIncrement (T.witness (a+t)) m=0 := by
    apply angle_zero_of_abs_lt_two_pi
    · rw [Real.Angle.coe_add,Real.Angle.coe_add,coe_inc pos (T.positive _),T.path_phase,
        coe_inc (T.positive _) pos]
      abel
    · rw [abs_lt]
      constructor <;> linarith only [l.1,l.2,r.1,r.2,mid.1,mid.2,h5,Real.pi_gt_d2]
  have l' := add_in_disk (x:=m) (y:=T.shell a) (z:=T.witness a) (b:=T.shell a)
    (T.missed _) h0 (by simp [sqDist]; positivity) (by rw [sqDist_swap]; exact T.left _)
  have r' := add_in_disk (x:=T.witness (a+t)) (y:=T.shell (a+t+1)) (z:=m) (b:=T.shell (a+t+1))
    (T.missed _) (by rw [sqDist_swap]; exact T.right _) (by simp [sqDist]; positivity) h1
  linarith only [T.unfolded a t,l',r',zero]

theorem closed_between (a b : ℕ) (hlt : a < b) (hshort : b-a ≤ 6)
    {m : Point} (ha : sqDist m (T.shell a) ≤ upperRadius^2)
    (hb : sqDist m (T.shell b) ≤ upperRadius^2) :
    signedIncrement m (T.shell a) + T.arc a (b-a) + signedIncrement (T.shell b) m = 0 := by
  have he : a + (b-a-1) + 1 = b := by omega
  have hs : b-a-1+1 = b-a := by omega
  simpa only [he, hs] using T.closed a (b-a-1) (by omega) ha (by rwa [he])

theorem arc_append (a b : ℕ) (h : a ≤ b) : T.arc 0 b = T.arc 0 a + T.arc a (b-a) := by
  simpa only [arc, zero_add, Nat.add_sub_of_le h] using
    Finset.sum_range_add (fun j => signedIncrement (T.shell j) (T.shell (j+1))) a (b-a)
end Chain

section Actual

variable {c : Fin 28 → Point} {r : ℝ} {root : InteriorVertex c}
variable (D : Data c (originalBlock root))

private def index (b : Fin D.size) (t : ℕ) : Fin D.size :=
  ⟨(b.val + t) % D.size, Nat.mod_lt _ (by have := D.size_ge_three; omega)⟩

private theorem index_next (b : Fin D.size) (t : ℕ) :
    index D b (t+1) = finRotate D.size (index D b t) := by
  apply Fin.ext
  simp only [index, Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_add_mod, Nat.add_assoc]

@[simp] private theorem index_zero (b : Fin D.size) : index D b 0 = b := by
  apply Fin.ext
  simp [index, Nat.mod_eq_of_lt b.isLt]

@[simp] private theorem index_size (b : Fin D.size) : index D b D.size = b := by
  apply Fin.ext
  simp [index, Nat.mod_eq_of_lt b.isLt]

variable (h : NormalizedCover c r) (hr : r ≤ upperRadius)

include h hr in
private theorem face_leg (f : VoronoiFace c) {i : Fin 28} (hi : i ∈ f.val) :
    sqDist (f.witness) (c i) ≤ upperRadius^2 :=
  cell_distance_le (covers_mono_radius h.covering hr) (f.witness_mem h.no_three_collinear i hi)

private def actual (b : Fin D.size) : Chain where
  shell t := c (D.vertex (index D b t))
  witness t := (D.outsideFace (index D b t)).witness
  shell_far t := shell_far (covers_mono_radius h.covering hr) (Finset.mem_inter.mp (D.vertex_mem _)).2
  witness_far t := by
    let i := index D b t
    let f := D.outsideFace i
    have owner := boundary_center_far (covers_mono_radius h.covering hr) (D.support_outer i)
    have mem : D.support i ∈ f.val := by change _ ∈ (D.outsideFace i).val; rw [D.outside_vertices]; simp
    have leg := length_le_radius_of_sqDist_le (h.covering.1.trans hr) (face_leg h hr f mem)
    have tri := length_vsub_triangle (c (D.support i)) f.witness (0, 0)
    rw [length_vsub_zero, length_vsub_zero, length_vsub_swap (c (D.support i))] at tri
    exact show 1-2*upperRadius ≤ length f.witness by linarith only [owner, leg, tri]
  left t := by
    rw [sqDist_swap]
    exact face_leg h hr _ (by rw [D.outside_vertices]; simp)
  right t := by
    rw [sqDist_swap]
    exact face_leg h hr _ (by rw [index_next, D.outside_vertices]; simp)

include h hr in
private theorem shell_pos (i : Fin D.size) : 0 < length (c (D.vertex i)) :=
  lt_of_lt_of_le (by norm_num [upperRadius, upperRadiusQ])
    (shell_far (covers_mono_radius h.covering hr) (Finset.mem_inter.mp (D.vertex_mem i)).2)

private theorem winding (C : BoundaryCycle c)
    (hdeep : deepSites c ⊆ originalBlock root) (b : Fin D.size) :
    (actual D h hr b).arc 0 D.size = 2*Real.pi := by
  let T := actual D h hr b
  let _ : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
  let turn (i : Fin D.size) :=
    Geometry.Basic.SignedAngle.turn (c (D.vertex i)) (c (D.vertex (finRotate D.size i)))
  have exterior_far (f : VoronoiFace c)
      (hf : f ∈ Geometry.UnitDiskVoronoi.VoronoiPatchWinding.exteriorFaces c (originalBlock root)) (i : Fin 28)
      (hi : i ∈ f.val) : r < length (c i) := by
    have notDeep : i ∉ deepSites c := by
      intro hd
      exact (Finset.mem_filter.mp hf).2
        (Geometry.CentralPatch.CentralPatchLink.deep_face_subset h root (hdeep hd) (Finset.mem_sdiff.mp hd).2 f hi)
    by_cases hiB : i ∈ unitBoundaryCells c
    · have hb := boundary_center_far (covers_mono_radius h.covering hr) hiB
      have hU : upperRadius < 1-upperRadius := by norm_num [upperRadius, upperRadiusQ]
      exact hr.trans_lt (hU.trans_le hb)
    · have hiS : i ∈ shellSites c := by
        have hiI : i ∈ interiorSites c := mem_interiorSites.mpr hiB
        by_contra hs
        exact notDeep (Finset.mem_sdiff.mpr ⟨hiI, hs⟩)
      have hs := shell_far (covers_mono_radius h.covering hr) hiS
      have hU : upperRadius < 1-3*upperRadius := by norm_num [upperRadius, upperRadiusQ]
      exact hr.trans_lt (hU.trans_le hs)
  have hhalf : r < 1/2 := hr.trans_lt (by norm_num [upperRadius, upperRadiusQ])
  have wind : (∑ i, turn i) = 1 := Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one
    h hhalf C (originalBlock_subset root) D exterior_far
  have atFin (i : Fin D.size) : index D b i.val = Equiv.addLeft b i := rfl
  change (∑ j ∈ Finset.range D.size, signedIncrement (T.shell (0+j)) (T.shell (0+j+1))) = _
  simp only [zero_add]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin D.size, (2*Real.pi) * turn (Equiv.addLeft b i) := by
      apply Finset.sum_congr rfl
      intro i _
      change signedIncrement (c (D.vertex (index D b i.val)))
        (c (D.vertex (index D b (i.val+1)))) = _
      rw [index_next, atFin, ← signed_value_eq_increment (shell_pos D h hr _) (shell_pos D h hr _)]
      dsimp [turn, Geometry.Basic.SignedAngle.turn]
      field_simp [Real.pi_ne_zero]
    _ = _ := by rw [← Finset.mul_sum, Equiv.sum_comp (Equiv.addLeft b) turn, wind, mul_one]

include h hr in
private theorem no_two_short_arcs (C : BoundaryCycle c)
    (hdeep : deepSites c ⊆ originalBlock root) (b : Fin D.size) (k : ℕ)
    (hk : 0 < k) (ht : k < D.size) (hs : k ≤ 6) (hl : D.size-k ≤ 6) :
    ¬ VoronoiAdjacent c (D.vertex b) (D.vertex (index D b k)) := by
  rintro ⟨_, w, ha, hb⟩
  let T := actual D h hr b
  have period : T.shell D.size = T.shell 0 := by simp [T, actual]
  have hw0 : sqDist w (T.shell 0) ≤ upperRadius^2 := by
    simpa only [T, actual, index_zero] using cell_distance_le (covers_mono_radius h.covering hr) ha
  have hw1 : sqDist w (T.shell k) ≤ upperRadius^2 :=
    cell_distance_le (covers_mono_radius h.covering hr) hb
  have turn₁ := T.closed_between 0 k hk (by simpa using hs) hw0 hw1
  have turn₂ := T.closed_between k D.size ht hl hw1 (by rwa [period])
  simp only [Nat.sub_zero] at turn₁
  rw [period] at turn₂
  linarith only [turn₁, turn₂, T.back hw0, T.back hw1, T.arc_append k D.size ht.le,
    winding D h hr C hdeep b, Real.pi_pos]

include h hr in
private theorem no_three_short_arcs (C : BoundaryCycle c)
    (hdeep : deepSites c ⊆ originalBlock root) (b : Fin D.size) (k l : ℕ)
    (hk : 0 < k) (hkl : k < l) (hl : l < D.size)
    (hks : k ≤ 6) (hkls : l-k ≤ 6) (hls : D.size-l ≤ 6)
    (f : VoronoiFace c) (hb : D.vertex b ∈ f.val) (hbk : D.vertex (index D b k) ∈ f.val)
    (hbl : D.vertex (index D b l) ∈ f.val) : False := by
  let T := actual D h hr b
  have period : T.shell D.size = T.shell 0 := by simp [T, actual]
  have leg₁ : sqDist f.witness (T.shell 0) ≤ upperRadius^2 := by
    simpa only [T, actual, index_zero] using face_leg h hr f hb
  have leg₂ : sqDist f.witness (T.shell k) ≤ upperRadius^2 := face_leg h hr f hbk
  have leg₃ : sqDist f.witness (T.shell l) ≤ upperRadius^2 := face_leg h hr f hbl
  have turn₁ := T.closed_between 0 k hk (by simpa using hks) leg₁ leg₂
  have turn₂ := T.closed_between k l hkl hkls leg₂ leg₃
  have turn₃ := T.closed_between l D.size hl hls leg₃ (by rwa [period])
  simp only [Nat.sub_zero] at turn₁
  rw [period] at turn₃
  linarith only [turn₁, turn₂, turn₃, T.back leg₁, T.back leg₂, T.back leg₃,
    T.arc_append k l hkl.le, T.arc_append l D.size hl.le,
    winding D h hr C hdeep b, Real.pi_pos]

private theorem deep_subset (hd : deepSites c = {root.val}) : deepSites c ⊆ originalBlock root := by
  rw [hd,Finset.singleton_subset_iff]
  exact origin_mem root

variable {rimPos : Fin 11 ≃ Fin D.size}

private theorem read_index
    (rim_next : ∀ i, rimPos (i+1) = finRotate D.size (rimPos i))
    (b : Fin 11) (k : ℕ) :
    index D (rimPos b) k = rimPos (shellStep b k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [index_next, ih, ← rim_next, ← DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.shellStep_add]
    rfl

private theorem step_sub (i j : Fin 11) : shellStep i (j-i).val = j := by
  change i + (j-i) = j
  rw [add_comm, sub_add_cancel]

include h hr in
/-- Every true adjacency within the original eleven-shell ring has a short
side. The adjacency witness supplies the two closing legs. -/
theorem side_gap (C : BoundaryCycle c) (_hroot : root.val ∉ shellSites c)
    (hdeep : deepSites c = {root.val})
    (rim_next : ∀ i, rimPos (i+1) = finRotate D.size (rimPos i))
    (i j : Fin 11) (adj : VoronoiAdjacent c (D.vertex (rimPos i)) (D.vertex (rimPos j))) :
    (j-i).val ≤ 4 ∨ (i-j).val ≤ 4 := by
  by_contra! gaps
  have hsize : D.size = 11 := by simpa using (Fintype.card_congr rimPos).symm
  have split : (j-i).val + (i-j).val = 11 := by
    have hi := i.isLt
    have hj := j.isLt
    have hpos := gaps.1
    simp only [Fin.val_sub] at hpos ⊢
    omega
  have hadj := no_two_short_arcs D h hr C (deep_subset hdeep) (rimPos i) (j-i).val
    (by omega) (by omega) (by omega) (by omega)
  rw [read_index D rim_next, step_sub] at hadj
  exact hadj adj

private theorem index_add_linear {m : ℕ} [NeZero m] (i j : Fin m) (hij : i.val ≤ j.val) :
    i + Fin.ofNat m (j.val-i.val) = j := by
  apply Fin.ext
  simp [Fin.val_add, Fin.ofNat, Nat.add_mod_mod, Nat.add_sub_of_le hij, Nat.mod_eq_of_lt j.isLt]

private theorem index_add_wrap {m : ℕ} [NeZero m] (i j : Fin m) :
    i + Fin.ofNat m (m+j.val-i.val) = j := by
  apply Fin.ext
  have hi := i.isLt
  simp only [Fin.val_add, Fin.ofNat, Nat.add_mod_mod]
  rw [show i.val + (m+j.val-i.val) = m+j.val by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt j.isLt]

private theorem short_arc_of_gap {m : ℕ} [NeZero m] (a b d : Fin m)
    (hab : a.val < b.val) (hbd : b.val < d.val)
    (gap : 7 ≤ b.val-a.val ∨ 7 ≤ d.val-b.val ∨ 7 ≤ m+a.val-d.val) :
    ∃ start : Fin m, ∀ j ∈ ({a,b,d} : Finset (Fin m)),
      ∃ k ≤ m-7, j = start + Fin.ofNat m k := by
  have ha := a.isLt
  have hb := b.isLt
  have hd := d.isLt
  rcases gap with gap | gap | gap
  · refine ⟨b, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro j (hj | hj | hj) <;> subst j
    · exact ⟨m+a.val-b.val,by omega,(index_add_wrap b a).symm⟩
    · exact ⟨0,by omega,by simp [Fin.ofNat]⟩
    · exact ⟨d.val-b.val,by omega,(index_add_linear b d hbd.le).symm⟩
  · refine ⟨d, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro j (hj | hj | hj) <;> subst j
    · exact ⟨m+a.val-d.val,by omega,(index_add_wrap d a).symm⟩
    · exact ⟨m+b.val-d.val,by omega,(index_add_wrap d b).symm⟩
    · exact ⟨0,by omega,by simp [Fin.ofNat]⟩
  · refine ⟨a, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro j (hj | hj | hj) <;> subst j
    · exact ⟨0,by omega,by simp [Fin.ofNat]⟩
    · exact ⟨b.val-a.val,by omega,(index_add_linear a b hab.le).symm⟩
    · exact ⟨d.val-a.val,by omega,(index_add_linear a d (hab.trans hbd).le).symm⟩

include h hr in
/-- A central face with three shell vertices omits at least seven
consecutive rim steps. The same closing witness works for each side. -/
theorem face_in_short_arc_of_size {m : ℕ} [NeZero m]
    {orderPos : Fin m ≃ Fin D.size} (C : BoundaryCycle c) (_hroot : root.val ∉ shellSites c)
    (hdeep : deepSites c = {root.val})
    (rim_next : ∀ i, orderPos (i+1) = finRotate D.size (orderPos i))
    (f : VoronoiFace c) (hf : f.val ⊆ originalBlock root) (hnot : root.val ∉ f.val) :
    ∃ start : Fin m, ∀ x ∈ f.val, ∃ k ≤ m-7, x = D.vertex (orderPos (start + Fin.ofNat m k)) := by
  have order_index (i : Fin m) (k : ℕ) :
      index D (orderPos i) k = orderPos (i + Fin.ofNat m k) := by
    induction k with
    | zero => simp [Fin.ofNat]
    | succ k ih =>
      rw [index_next, ih, ← rim_next]
      congr 1
      apply Fin.ext
      simp [Fin.val_add, Fin.ofNat, Nat.add_mod_mod, Nat.add_assoc, Nat.mod_eq_of_lt
        (show 1 < m by
          have hsize : D.size = m := by simpa using (Fintype.card_congr orderPos).symm
          have := D.size_ge_three
          omega)]
  let label := orderPos.toEmbedding.trans D.vertex
  have index_of (x : Fin 28) (hx : x ∈ f.val) : ∃ i, x = label i := by
    have hi : x ∈ interiorSites c := originalBlock_subset root (hf hx)
    have hs : x ∈ shellSites c := by
      by_contra hn
      have hd : x ∈ deepSites c := Finset.mem_sdiff.mpr ⟨hi, hn⟩
      rw [hdeep, Finset.mem_singleton] at hd
      exact hnot (hd ▸ hx)
    have hm : x ∈ originalBlock root ∩ shellSites c := Finset.mem_inter.mpr ⟨hf hx, hs⟩
    rw [← D.vertex_image] at hm
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨orderPos.symm j, by simp [label]⟩
  let s : Finset (Fin m) := Finset.univ.filter fun i => label i ∈ f.val
  have hmap : s.map label = f.val := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, s]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := index_of x hx
      exact ⟨i, hx, rfl⟩
  have hcard : s.card = 3 := by rw [← Finset.card_map (f := label), hmap, f.card]
  let order := s.orderEmbOfFin hcard
  let a := order 0
  let b := order 1
  let d := order 2
  have hab : a.val < b.val := order.strictMono (by decide : (0 : Fin 3) < 1)
  have hbd : b.val < d.val := order.strictMono (by decide : (1 : Fin 3) < 2)
  have member (j : Fin 3) : label (order j) ∈ f.val :=
    (Finset.mem_filter.mp (s.orderEmbOfFin_mem hcard j)).2
  have hsize : D.size = m := by simpa using (Fintype.card_congr orderPos).symm
  have ha := a.isLt
  have hd := d.isLt
  have gap : 7 ≤ b.val-a.val ∨ 7 ≤ d.val-b.val ∨ 7 ≤ m+a.val-d.val := by
    by_contra! ng
    apply no_three_short_arcs D h hr C (deep_subset hdeep) (orderPos a) (b.val-a.val) (d.val-a.val)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f (member 0)
    · rw [order_index, index_add_linear a b hab.le]
      exact member 1
    · rw [order_index, index_add_linear a d (hab.trans hbd).le]
      exact member 2
  obtain ⟨start, inArc⟩ := short_arc_of_gap a b d hab hbd gap
  refine ⟨start, fun x hx => ?_⟩
  rw [← hmap] at hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
  have hj' : j ∈ Finset.univ.image order := by rwa [Finset.image_orderEmbOfFin_univ]
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj'
  have hmem : order i ∈ ({a,b,d} : Finset (Fin m)) := by fin_cases i <;> simp [a, b, d]
  obtain ⟨k, hk, e⟩ := inArc _ hmem
  exact ⟨k, hk, congrArg label e⟩

include h hr in
/-- With eight shell vertices, only neighboring shell labels can be
Voronoi adjacent. This works for any number of actual deep sites already
contained in the original block. -/
theorem adjacent_of_eight (C : BoundaryCycle c) (h8 : D.size = 8)
    (hdeep : deepSites c ⊆ originalBlock root) {i j : Fin D.size}
    (edge : VoronoiAdjacent c (D.vertex i) (D.vertex j)) :
    j = finRotate D.size i ∨ i = finRotate D.size j := by
  have : NeZero D.size := ⟨by omega⟩
  let k := (j-i).val
  have read : index D i k = j := by
    apply Fin.ext
    change (i.val+k)%D.size = j.val
    have e : i+(j-i) = j := by rw [add_comm,sub_add_cancel]
    exact congrArg Fin.val e
  have hk : k < D.size := (j-i).isLt
  have h0 : k ≠ 0 := fun e => edge.1 (by simpa [e] using congrArg D.vertex read)
  have h12 : k = 1 ∨ k = 7 := by
    by_contra! gap
    have blocked := no_two_short_arcs D h hr C hdeep i k (by omega) hk (by omega) (by omega)
    rw [read] at blocked
    exact blocked edge
  rcases h12 with h1 | h7
  · exact Or.inl (read.symm.trans (by rw [h1]; simpa using (index_next D i 0)))
  · refine Or.inr ?_
    rw [← read, ← index_next]
    rw [show k+1 = D.size by omega, index_size]

include h hr in
/-- The three original shell vertices of an eleven-shell central face lie
on one shell arc of at most four steps. -/
theorem face_in_short_arc (C : BoundaryCycle c) (hroot : root.val ∉ shellSites c)
    (hdeep : deepSites c = {root.val})
    (rim_next : ∀ i, rimPos (i+1) = finRotate D.size (rimPos i))
    (f : VoronoiFace c) (hf : f.val ⊆ originalBlock root) (hnot : root.val ∉ f.val) :
    ∃ start : Fin 11, ∀ x ∈ f.val, ∃ k ≤ 4, x = D.vertex (rimPos (shellStep start k)) := by
  simpa only [show ∀ (i : Fin 11) k, i + Fin.ofNat 11 k = shellStep i k from
    fun i k => Fin.ext (by simp [shellStep, Fin.ofNat, Fin.val_add, Nat.add_mod_mod])] using
    face_in_short_arc_of_size D h hr C hroot hdeep rim_next f hf hnot

end Actual

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalShellSpan

