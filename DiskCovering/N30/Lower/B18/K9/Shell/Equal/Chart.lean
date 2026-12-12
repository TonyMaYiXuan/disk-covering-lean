module

public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.FacePrices
public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Arms
meta import DiskCovering.N30.Lower.B18.K9.Shell.Equal.FacePrices
meta import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Arms

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualChart
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualFacePrices
open scoped BigOperators

abbrev Pose := Fin 3×Bool
def raw (r : Fin 22) (j : Fin 3) : Fin 21 :=
  if h:r.val<13 then Fin.ofNat 21 (Classification.EighteenFan.Dominant.Triangle.face 3 3 ⟨r.val,h⟩ j).val else
    let i:=Fin.ofNat 9 (r.val-13)
    if j=0 then Fin.ofNat 21 i.val else if j=1 then Fin.ofNat 21 (finRotate 9 i).val else Fin.ofNat 21 (12+i.val)

def sh (u : Pose) (i : Fin 9) : Fin 9:=
  let s:=Fin.ofNat 9 (3*u.1.val)
  if u.2 then s-i else s+i
def mapped (u : Pose) (i : Fin 21) : Fin 21 :=
  if i.val<9 then Fin.ofNat 21 (sh u (Fin.ofNat 9 i.val)).val
  else if i.val<12 then
    let d:=Fin.ofNat 3 (i.val-9)
    Fin.ofNat 21 (9+(if u.2 then u.1-1-d else u.1+d).val)
  else
    let s:=sh u (Fin.ofNat 9 (i.val-12))
    Fin.ofNat 21 (12+(if u.2 then s-1 else s).val)

def tagged (p : Fin 4) (u : Pose) (i : Fin 9) :=
  (mask p).any (fun k=>sh u (Fin.ofNat 9 k)==i)
def merged (p : Fin 4) (u : Pose) (v : Fin 21) : Fin 21 :=
  if v.val<12 then v else
    let i:=Fin.ofNat 9 (v.val-12)
    if tagged p u (finRotate 9 i) then Fin.ofNat 21 (12+(finRotate 9 i).val) else v

def invDeep (u : Pose) (i : Fin 3) : Fin 3:=if u.2 then u.1-1-i else i-u.1
def invEdge (u : Pose) (i : Fin 9) : Fin 9:=if u.2 then sh u (i+1) else i-sh u 0
def faceAt (u : Pose) (r : Fin 22) : Fin 22 :=
  if r.val<9 then Fin.ofNat 22 (invEdge u (Fin.ofNat 9 r.val)).val
  else if r.val<12 then
    let d:=Fin.ofNat 3 (r.val-9)
    Fin.ofNat 22 (9+(invDeep u (if u.2 then d+1 else d)).val)
  else if r.val=12 then 12 else Fin.ofNat 22 (13+(invEdge u (Fin.ofNat 9 (r.val-13))).val)
def cornerAt (u : Pose) (r : Fin 22) (j : Fin 3) : Fin 3 :=
  if r.val=12 then invDeep u j else if u.2 then ![1,0,2] j else j
def angle (r : Ears.NinePath.Ring.Faces.Row) (j : Fin 3) : Int:=![r.wx,r.wy,r.wz] j
def edge (r : Ears.NinePath.Ring.Faces.Row) (j : Fin 3) : Int:=![r.kx,r.ky,r.kz] j
def localRow (p : Fin 4) (u : Pose) (r : Fin 22) := rows p (faceAt u r)
def cangle (p : Fin 4) (u : Pose) (r : Fin 22) (j : Fin 3) := angle (localRow p u r) (cornerAt u r j)
def cedge (p : Fin 4) (u : Pose) (r : Fin 22) (j : Fin 3) := edge (localRow p u r) (cornerAt u r j)
def reindex (q : Ears.NinePath.Ring.Faces.Row) (σ : Fin 3 → Fin 3) : Ears.NinePath.Ring.Faces.Row :=
  ⟨angle q (σ 0), edge q (σ 0), angle q (σ 1), edge q (σ 1),
    angle q (σ 2), edge q (σ 2), q.raw, q.fare⟩

private theorem reindex_angle (q : Ears.NinePath.Ring.Faces.Row) (σ : Fin 3 → Fin 3) (i : Fin 3) :
    angle (reindex q σ) i = angle q (σ i) := by
  fin_cases i <;> rfl

private theorem reindex_edge (q : Ears.NinePath.Ring.Faces.Row) (σ : Fin 3 → Fin 3) (i : Fin 3) :
    edge (reindex q σ) i = edge q (σ i) := by
  fin_cases i <;> rfl

private theorem maxWeight_le (q : Ears.NinePath.Ring.Faces.Row) (x : ℤ) :
    max q.wx (max q.wy q.wz) ≤ x ↔ ∀ i, angle q i ≤ x := by
  simp [Fin.forall_fin_succ, angle, max_le_iff]

private theorem third_tick (a b c : Nat) (total : a + b + c = 192) :
    192 - a - b = c := by omega

private theorem first_two_ticks (a b c : Nat) (total : a + b + c = 192) :
    a + b ≤ 192 := by omega

set_option maxRecDepth 4096 in
private theorem grid_iff (q : Ears.NinePath.Ring.Faces.Row) :
    grid q.wx q.wy q.wz q.kx q.ky q.kz (20000 * q.raw) = true ↔
      ∀ t : Fin 3 → Fin 193, (∑ i, (t i).val) = 192 →
        (∑ i, charge (angle q i) (edge q i) (ticks (t i).val)) ≤ 20000 * q.raw := by
  constructor
  · intro h t total
    simp only [Fin.sum_univ_three] at total ⊢
    unfold grid at h
    have bound := (of_decide_eq_true h) (t 0) (t 1) (first_two_ticks _ _ _ total)
    clear h
    simpa [angle, edge, third_tick _ _ _ total] using bound
  · intro h
    unfold grid
    apply decide_eq_true
    intro i j le
    let k : Fin 193 := ⟨192 - i.val - j.val, by omega⟩
    have total : (∑ a, (![i, j, k] a).val) = 192 := by
      simp [Fin.sum_univ_three, k]
      omega
    simpa [Fin.sum_univ_three, k, angle, edge] using h ![i, j, k] total

/-- Relabeling a face preserves the grid bound and both scalar checks. -/
theorem check_reindex (q : Ears.NinePath.Ring.Faces.Row) (σ : Fin 3 ≃ Fin 3) (ok : Ears.NinePath.Ring.Faces.check q = true) :
    Ears.NinePath.Ring.Faces.check (reindex q σ) = true := by
  have max_eq : (reindex q σ).maxRate = q.maxRate := by
    unfold Ears.NinePath.Ring.Faces.Row.maxRate
    congr 2
    apply le_antisymm
    · rw [maxWeight_le]
      intro i
      rw [reindex_angle]
      exact (maxWeight_le q _).mp le_rfl _
    · rw [maxWeight_le]
      intro i
      have h := (maxWeight_le (reindex q σ) _).mp le_rfl (σ.symm i)
      simpa only [reindex_angle, Equiv.apply_symm_apply] using h
  have error_eq : (reindex q σ).error = q.error := by
    have equiv := σ.sum_comp (fun i => |(edge q i : ℚ) / 10000|)
    simp only [Fin.sum_univ_three] at equiv
    change (3 + |(edge q (σ 0) : ℚ) / 10000| + |(edge q (σ 1) : ℚ) / 10000| +
        |(edge q (σ 2) : ℚ) / 10000|) * _ / _ =
      (3 + |(edge q 0 : ℚ) / 10000| + |(edge q 1 : ℚ) / 10000| +
        |(edge q 2 : ℚ) / 10000|) * _ / _
    rw [show (3 : ℚ) + _ + _ + _ = 3 + |(edge q 0 : ℚ) / 10000| +
      |(edge q 1 : ℚ) / 10000| + |(edge q 2 : ℚ) / 10000| by linarith only [equiv]]
  obtain ⟨scalar, mesh⟩ := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, (grid_iff (reindex q σ)).mpr ?_⟩
  · have raw_eq : (reindex q σ).raw = q.raw := rfl
    have fare_eq : (reindex q σ).fare = q.fare := rfl
    simpa only [max_eq, error_eq, raw_eq, fare_eq] using scalar
  · intro t total
    let v : Fin 3 → Fin 193 := fun i => t (σ.symm i)
    have total' : (∑ i, (v i).val) = 192 :=
      (σ.symm.sum_comp (fun i => (t i).val)).trans total
    have bound := (grid_iff q).mp mesh v total'
    rw [← σ.sum_comp (fun i => charge (angle q i) (edge q i) (ticks (v i).val))] at bound
    have raw_eq : (reindex q σ).raw = q.raw := rfl
    simpa only [reindex_angle, reindex_edge, v, Equiv.symm_apply_apply, raw_eq] using bound

def faced (p : Fin 4) (u : Pose) (r : Fin 22) : Ears.NinePath.Ring.Faces.Row :=
  reindex (localRow p u r) (cornerAt u r)

def iffRate (p : Fin 4) (u : Pose) (i : Fin 12) : Int :=
  ∑j : Fin 12,if mapped u (Fin.ofNat 21 j.val)=Fin.ofNat 21 i.val then inner p j else 0
def sideKey (p : Fin 4) (u : Pose) (r : Fin 22) (j : Fin 3) : Fin 21×Fin 21 :=
  let v:=merged p u (raw r (j+1))
  let w:=merged p u (raw r (j+2))
  (min v w,max v w)
def mass (p : Fin 4) (u : Pose) := ∑r : Fin 22,(localRow p u r).fare
def threshold : Fin 4→Nat:=![17870,13889,7106,9105]
def net (p : Fin 4) (u : Pose) (e : Fin 21×Fin 21) :=
  ∑r : Fin 22,∑j : Fin 3,if sideKey p u r j=e then cedge p u r j else 0

/-- Every cost on a shared side, including the seam at a zero receiver,
has total coefficient zero in the actual orientation. -/
theorem cancel (p : Fin 4) (u : Pose) (e : Fin 21×Fin 21) : net p u e=0:=by
  have check : ∀(p : Fin 4) (u : Pose) (e : Fin 21×Fin 21),net p u e=0:=by native_decide
  exact check p u e

theorem incidence : ∀(u : Pose) (r : Fin 22) (j : Fin 3),mapped u (raw (faceAt u r) (cornerAt u r j))=raw r j:=by native_decide
theorem corner_bijective : ∀(u : Pose) (r : Fin 22), Function.Bijective (cornerAt u r):=by native_decide
theorem charged (p : Fin 4) (u : Pose) (r : Fin 22) : Ears.NinePath.Ring.Faces.check (faced p u r) = true :=
  check_reindex (localRow p u r) (Equiv.ofBijective _ (corner_bijective u r))
    (DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualFacePrices.checked p (faceAt u r))

theorem distinct : ∀(r : Fin 22),Function.Injective (raw r):=by native_decide
theorem angle_ok : ∀(p : Fin 4) (u : Pose) (r : Fin 22) (j : Fin 3),
    cangle p u r j=if (raw r j).val<12 then iffRate p u (Fin.ofNat 12 (raw r j).val) else -5000:=by native_decide
theorem shell_ok : ∀(p : Fin 4) (u : Pose) (i : Fin 9),iffRate p u (Fin.ofNat 12 i.val)≠0 → tagged p u i=true:=by native_decide
theorem slack : ∀(p : Fin 4) (u : Pose),
    let c : ℚ:=((∑i,iffRate p u i:ℤ):ℚ)/10000
    0<8.09+c ∧ (mass p u:ℚ)/1000000<(8.09+c)*(2*3.141592)-18*1.5968+(threshold p:ℚ)/10000:=by native_decide

end DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualChart
