module

public import DiskCovering.N29.Lower.B16.ShiftEdge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured)
open DiskCovering.N29.Lower.Classification (CappedMinimum PairLabels PhysicalDiagram Rim cycleNext positiveOwners)
open Geometry.Basic (cross vsub)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open scoped Classical BigOperators
noncomputable section
def outerArea (z : Node→Point) := ∑ i,cross (z (centerO i)) (z (centerO (i+1)))/2
def sooMass (z : Node→Point) := ∑ i,Geometry.Rod.orient (z (centerO i)) (z (centerO (i+1))) (z (apexN i))/2
def net (z : Node→Point) := outerArea z-sooMass z

variable {n m : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {A : Full D Q v o} {p : Pose} {z : Node→Point}

theorem outer_id (E : Edges A p z) : outerArea z=∑ t∈D.labels.2,cross (d t.1) (d t.2)/2 := by
  have row (i : O) : cross (z (centerO i)) (z (centerO (i+1)))=
      cross (d (D.owner (E.addr i))) (d (D.owner (cycleNext (E.addr i)))) := by
    rw [E.first,E.last]
    cases b : p.reverse <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross]; ring
  rw [outerArea,←D.listed.2.2,PairLabels,
    Finset.sum_image (fun _ _ _ _ eq => D.listed.1 (congrArg Prod.fst eq))]
  simp_rw [row]
  exact E.addr.sum_comp (fun j => cross (d (D.owner j)) (d (D.owner (cycleNext j)))/2)

theorem soo_id (E : Edges A p z) : sooMass z=∑ i,Geometry.Rod.orient (d (D.owner i))
    (d (D.owner (cycleNext i))) (d (A.third i))/2 := by
  have row (i : O) : Geometry.Rod.orient (z (centerO i)) (z (centerO (i+1))) (z (apexN i))=
      Geometry.Rod.orient (d (D.owner (E.addr i))) (d (D.owner (cycleNext (E.addr i)))) (d (A.third (E.addr i))) := by
    rw [E.first,E.last,E.third]
    cases b : p.reverse <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Geometry.Rod.orient,cross,vsub]; ring
  unfold sooMass
  simp_rw [row]
  exact E.addr.sum_comp (fun j => Geometry.Rod.orient (d (D.owner j)) (d (D.owner (cycleNext j))) (d (A.third j))/2)

def rawNet (A : Full D Q v o) := (∑ t∈D.labels.2,cross (d t.1) (d t.2)/2)-
    ∑ i,Geometry.Rod.orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2
theorem net_id (E : Edges A p z) : net z=rawNet A := by rw [net,rawNet,outer_id E,soo_id E]

theorem outer_caps (E : Edges A p z) (Y : Measured A) (M : CappedMinimum 29 n r d)
    (hb : (positiveOwners d).card=16) : outerArea z≤40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 ∧
      net z≤24*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  have fc := D.incidences.face_count
  have nn := M.count_le
  have nr : D.labels.1.card≤40 := by omega
  have left : (D.labels.1.card:ℝ)≤40 := by exact_mod_cast nr
  have right : ((D.labels.1.card-(positiveOwners d).card:ℕ):ℝ)≤24 := by exact_mod_cast (by omega : D.labels.1.card-(positiveOwners d).card≤24)
  have non : 0≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := mul_nonneg (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]) (sq_nonneg _)
  obtain ⟨T,_⟩ := D.incidences.recurs.original_orientation M
  have full := Finset.sum_le_sum (s:=D.labels.1) (fun f hf => DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering hf)
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw_stokes] at full
  rw [outer_id E,net_id E]
  constructor
  · calc
      _ ≤ (D.labels.1.card:ℝ)*((DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) := by
        simpa only [Finset.sum_const,nsmul_eq_mul] using full
      _ ≤ 40*((DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) := mul_le_mul_of_nonneg_right left non
      _ = _ := by ring
  · exact Y.ownerNet.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right right non)

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
