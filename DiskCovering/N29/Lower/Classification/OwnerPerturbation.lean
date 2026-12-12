module

public import DiskCovering.N29.Lower.Classification.BoundaryOwners
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Radial (length_vsmul_nonneg)
open Geometry.Basic (covers_stable_under_center_moves exists_finite_general_position_perturbation length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle private_witnesses_have_uniform_margin private_witnesses_stable_under_center_moves sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Set Filter
open scoped Topology

def StrictAt {n : ℕ} (d : Fin n → Point) (i : Fin n) (p : Rim) : Prop :=
  ∀ j, j ≠ i → sqDist p.val (d i) < sqDist p.val (d j)

private theorem strictAt_open {n : ℕ} (i : Fin n) (p : Rim) :
    IsOpen {e : Fin n → Point | StrictAt e i p} := by
  have h : IsOpen (⋂ j : {j : Fin n // j ≠ i},
      {e : Fin n → Point | sqDist p.val (e i) < sqDist p.val (e j.val)}) := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt <;> fun_prop [sqDist]
  convert h using 1
  ext e
  simp [StrictAt]

theorem dist_le_length_sub (a b : Point) : dist a b ≤ length (Geometry.Basic.vsub a b) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (length_nonneg _)).mp
    rw [sq_abs,length_sq]
    dsimp [sqNorm,Geometry.Basic.vsub]
    linarith [sq_nonneg (a.2-b.2)]
  · apply (sq_le_sq₀ (abs_nonneg _) (length_nonneg _)).mp
    rw [sq_abs,length_sq]
    dsimp [sqNorm,Geometry.Basic.vsub]
    linarith [sq_nonneg (a.1-b.1)]

/-- At every scale the GP perturbation retains the original positive labels and
the original witness point of each marked strict arc. Its cover has a strict
radius margin at the working radius, and all original physical labels survive. -/
structure Approximation {n : ℕ} (d e : Fin n → Point) (mark : Fin n → Rim) (r ε : ℝ) : Prop where
  moved : ∀ i, length (Geometry.Basic.vsub (d i) (e i)) ≤ 3*ε/2
  covering : covers n e (r+3*ε/2)
  normalized : Geometry.Radial.RadialNormalization.NormalizedCover e (r+2*ε)
  privatePoints : PrivateWitnesses e (r+2*ε)
  owners : ∀ i, (WeakOwner e i ↔ StrictOwner d i) ∧ (StrictOwner e i ↔ StrictOwner d i)
  marks : ∀ i, StrictAt d i (mark i) → StrictAt e i (mark i)

theorem approximate_same_labels {M n : ℕ} {d : Fin n → Point} {r : ℝ}
    (hm : CappedMinimum M n r d) (hr : r < 1/4) (mark : Fin n → Rim)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε, 0 < ε ∧ ε < η ∧ ∃ e : Fin n → Point, Approximation d e mark r ε := by
  classical
  obtain ⟨w,hw,μ,hμ,hmargin⟩ := private_witnesses_have_uniform_margin d r hm.privatePoints hm.covering.1
  let b := min η (min (1/16) (μ/4))
  have hb : 0 < b := lt_min hη (lt_min (by norm_num) (by positivity))
  have hsh : Continuous (fun s : ℝ => shrink s d) := by fun_prop [shrink,vsmul]
  have one : shrink 1 d = d := by funext i; simp [shrink,vsmul]
  have marksNear : ∀ᶠ s : ℝ in 𝓝 1, ∀ i, StrictAt d i (mark i) → StrictAt (shrink s d) i (mark i) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : StrictAt d i (mark i)
    · have atOne : shrink 1 d ∈ {e | StrictAt e i (mark i)} := by
        simpa only [one, Set.mem_ofPred_eq] using hi
      have ev : ∀ᶠ s : ℝ in 𝓝 1, StrictAt (shrink s d) i (mark i) :=
        hsh.continuousAt (x := 1) ((strictAt_open i (mark i)).mem_nhds atOne)
      exact ev.mono (fun _ hs _ => hs)
    · exact Eventually.of_forall (fun _ h => False.elim (hi h))
  have near := ((stable_of_capped hm).and marksNear).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
  obtain ⟨s, ⟨hsOwner, hsMark⟩, hs⟩ := (near.and
    (Ioo_mem_nhdsLT (show 1-b < 1 by linarith))).exists
  let ε := 1-s
  have he0 : 0 < ε := sub_pos.mpr hs.2
  have heb : ε < b := by dsimp [ε]; linarith [hs.1]
  have heη : ε < η := heb.trans_le (min_le_left _ _)
  have he16 : ε < 1/16 := heb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heμ : ε < μ/4 := heb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs0 : 0 < s := by dsimp [ε] at he16; linarith
  have hr2 : r^2 ≤ (1/4 : ℝ)^2 := (sq_le_sq₀ hm.covering.1 (by norm_num)).mpr hr.le
  have bracket : 0 < 2*(1-r^2)-4*r-ε*(5-r^2) := by
    nlinarith [mul_nonneg he0.le (sq_nonneg r)]
  have budget : s^2*(1-r^2) < 1-(r+2*ε)^2 := by
    have pos := mul_pos he0 bracket
    have eq : 1-(r+2*ε)^2-s^2*(1-r^2) = ε*(2*(1-r^2)-4*r-ε*(5-r^2)) := by dsimp [ε]; ring
    linarith only [eq,pos]
  let old := shrink s d
  have wall (i : Fin n) : sqNorm (old i) < 1-(r+2*ε)^2 := by
    exact (show sqNorm (old i) = s^2*sqNorm (d i) from sqNorm_scale _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (hm.radial_wall i) (sq_nonneg s)).trans_lt budget)
  have unit (i : Fin n) : inUnitDisk (old i) := (unitDisk_iff _).mpr (by linarith [wall i,sq_nonneg (r+2*ε)])
  have wallNear : ∀ᶠ e in 𝓝 old, ∀ i, sqNorm (e i) < 1-(r+2*ε)^2 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (isOpen_lt (show Continuous (fun e : Fin n → Point => sqNorm (e i)) by fun_prop [sqNorm])
      continuous_const).eventually_mem (wall i)
  have keep : ∀ᶠ e in 𝓝 old, ∀ i, StrictAt d i (mark i) → StrictAt e i (mark i) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : StrictAt d i (mark i)
    · have ev : ∀ᶠ e in 𝓝 old, StrictAt e i (mark i) :=
        (strictAt_open i (mark i)).eventually_mem (hsMark i hi)
      exact ev.mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => False.elim (hi h))
  have neighborhood := ((hsOwner hs0 hs.2).and wallNear).and keep
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp neighborhood
  let δ' := min δ (ε/2)
  obtain ⟨e, _, hnear, hinj, htri, hquad, hseam⟩ :=
    exists_finite_general_position_perturbation old unit δ' (lt_min hδ (by positivity))
  have hballe : e ∈ Metric.ball old δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    rw [dist_comm]
    exact (dist_le_length_sub _ _).trans_lt ((hnear i).trans_le (min_le_left _ _))
  obtain ⟨⟨howners, hwalls⟩,hmarks⟩ := hball hballe
  have hmove (i : Fin n) : length (Geometry.Basic.vsub (d i) (e i)) ≤ 3*ε/2 := by
    have identity : Geometry.Basic.vsub (d i) (old i) = vsmul ε (d i) := by
      ext <;> dsimp [old,shrink,ε,Geometry.Basic.vsub,vsmul] <;> ring
    have hlen : length (d i) ≤ 1 :=
      length_le_of_sq_le (by norm_num) (by simpa using (unitDisk_iff _).mp (hm.inside i))
    have hle : length (Geometry.Basic.vsub (d i) (old i)) ≤ ε := by
      rw [identity,length_vsmul_nonneg _ _ he0.le]
      simpa using mul_le_mul_of_nonneg_left hlen he0.le
    linarith [length_vsub_triangle (d i) (old i) (e i), (hnear i).trans_le (min_le_right _ _)]
  have cover := covers_stable_under_center_moves hm.covering (by positivity : 0 ≤ 3*ε/2) hmove (le_refl _)
  have cover' := covers_stable_under_center_moves hm.covering (by positivity : 0 ≤ 3*ε/2) hmove
    (show r+3*ε/2 ≤ r+2*ε by linarith)
  have priv := private_witnesses_stable_under_center_moves hw hm.covering.1
    (by positivity : 0 ≤ 3*ε/2) hmove (show r+3*ε/2 ≤ r+2*ε by linarith)
    (fun i j hji => by linarith [(hmargin i j hji).1])
  exact ⟨ε,he0,heη,e,hmove,cover,⟨cover',hwalls,hinj,htri,hquad,hseam⟩,priv,howners,hmarks⟩

end DiskCovering.N29.Lower.Classification
