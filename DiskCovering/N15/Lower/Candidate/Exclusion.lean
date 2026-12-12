module

public import DiskCovering.N15.Lower.Candidate.KKTIsolation
public import DiskCovering.N15.Lower.Residual.Replay
meta import DiskCovering.N15.Lower.Candidate.KKTIsolation
meta import DiskCovering.N15.Lower.Residual.Replay

@[expose] public section

namespace DiskCovering.N15.Lower.Candidate
open Geometry.Basic (sqNorm)

open scoped BigOperators
open Residual.Forest Residual.ActualData.Forest Geometry.UnitDiskVoronoi

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def referenceRootCheck : Bool :=
  (List.finRange 10).all (fun a =>
    let ref := referenceAt actualReference a.val
    let ix : Fin 148 := ⟨2*a.val,by omega⟩
    let iy : Fin 148 := ⟨2*a.val+1,by omega⟩
    decide (ref.x.lo ≤ rootMidpointQ ix-1/(10 : ℚ)^80 ∧
      rootMidpointQ ix+1/(10 : ℚ)^80 ≤ ref.x.hi ∧
      ref.y.lo ≤ rootMidpointQ iy-1/(10 : ℚ)^80 ∧
      rootMidpointQ iy+1/(10 : ℚ)^80 ≤ ref.y.hi))

theorem actual_reference_check : referenceRootCheck = true := by native_decide

theorem actual_reference_contains (z : Root.Vector) (hz : Root.RootSpec z)
    (a : Fin 10) : (referenceAt actualReference a.val).Contains
      (Root.node z (a.val+1)) := by
  have h := of_decide_eq_true
    (List.all_eq_true.mp actual_reference_check a (by simp))
  let ix : Fin 148 := ⟨2*a.val,by omega⟩
  let iy : Fin 148 := ⟨2*a.val+1,by omega⟩
  have hx := hz.2 ix
  have hy := hz.2 iy
  have hxl : ((referenceAt actualReference a.val).x.lo : ℝ) ≤
      Root.midpoint ix-1/(10 : ℝ)^80 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr h.1
    simpa only [rootMidpointQ,Root.midpoint,Rat.cast_sub,Rat.cast_div,
      Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_natCast] using hh
  have hxh : Root.midpoint ix+1/(10 : ℝ)^80 ≤
      ((referenceAt actualReference a.val).x.hi : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr h.2.1
    simpa only [rootMidpointQ,Root.midpoint,Rat.cast_add,Rat.cast_div,
      Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_natCast] using hh
  have hyl : ((referenceAt actualReference a.val).y.lo : ℝ) ≤
      Root.midpoint iy-1/(10 : ℝ)^80 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr h.2.2.1
    simpa only [rootMidpointQ,Root.midpoint,Rat.cast_sub,Rat.cast_div,
      Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_natCast] using hh
  have hyh : Root.midpoint iy+1/(10 : ℝ)^80 ≤
      ((referenceAt actualReference a.val).y.hi : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr h.2.2.2
    simpa only [rootMidpointQ,Root.midpoint,Rat.cast_add,Rat.cast_div,
      Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_natCast] using hh
  have hiX : 2*a.val < 148 := by omega
  have hiY : 2*a.val+1 < 148 := by omega
  have hnode : Root.node z (a.val+1) = (z ix,z iy) := by
    simp [Root.node,Root.extend,hiX,hiY,ix,iy]
  rw [hnode]
  exact ⟨⟨hxl.trans hx.1,hx.2.trans hxh⟩,⟨hyl.trans hy.1,hy.2.trans hyh⟩⟩

/-- Source 39-node active model to the original 43-node full face model.
The four inactive faces receive no source node, and no uniqueness claim is
made about their witnesses. -/
def activeNodeMap (v : Nat) : Nat :=
  if v < 26 then v else
    26 + Root.allFaces.idxOf (Root.activeFaces.getD (v-26) (0,0,0))

def activeEmbeddingCheck : Bool :=
  decide (candidateCase.model.B = 11 ∧ candidateCase.model.faces = Root.allFaces) &&
  (List.finRange 61).all (fun e => decide
    ((activeNodeMap (rod e).1,activeNodeMap (rod e).2) ∈ candidateCase.model.rods))

theorem actual_active_embedding_check : activeEmbeddingCheck = true := by native_decide

theorem active_rod_mem (e : Fin 61) :
    (activeNodeMap (rod e).1,activeNodeMap (rod e).2) ∈ candidateCase.model.rods := by
  have h := actual_active_embedding_check
  simp only [activeEmbeddingCheck,Bool.and_eq_true_iff] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.2 e (by simp))

theorem activeNodeMap_anchor (a : Fin 10) : activeNodeMap (a.val+1) = a.val+1 := by
  simp [activeNodeMap,show a.val+1<26 by omega]

theorem activeNodeMap_zero : activeNodeMap 0 = 0 := by decide +kernel
theorem activeNodeMap_eleven : activeNodeMap 11 = 11 := by decide +kernel
theorem first_rod : rod (0 : Fin 61) = (0,11) := by decide +kernel

/-- Complete candidate lower bound, with no locality or matrix-positivity
premise. The only root premise is that z is the specified actual 148-root.
Existence of that root is a separate upstream obligation. -/
theorem candidate_excludes (z : Root.Vector) (hz : Root.RootSpec z)
    {u : Nat → ℝ} {p : Nat → Point} {r : ℝ}
    (hreal : Residual.Forest.Realizes candidateCase u p r)
    (hr : r < Real.sqrt (z 76)) : False := by
  have hreal' := hreal
  obtain ⟨hzero,hM,hanchors,hrods,hr0,hrU⟩ := hreal
  have htpos := Root.squaredRadius_pos z hz.2
  have hsqrt : 0 < Real.sqrt (z 76) := Real.sqrt_pos.2 htpos
  have hsqsqrt : (Real.sqrt (z 76))^2 = z 76 := Real.sq_sqrt htpos.le
  have hr2 : r^2 < z 76 := by
    have hp := mul_pos (sub_pos.mpr hr) (add_pos_of_pos_of_nonneg hsqrt hr0)
    nlinarith
  have hp0 : p 0 = (1,0) := by
    rw [hanchors 0 (by rw [candidate_dimensions.1]; norm_num),hzero]
    simp [boundaryPoint]
  let active : Nat → Point := fun v => p (activeNodeMap v)
  have hbase : active 0 = (1,0) := by simpa [active,activeNodeMap_zero] using hp0
  have hunit : ∀ a : Fin 10,sqNorm (active (a.val+1)) = 1 := by
    intro a
    dsimp [active]
    rw [activeNodeMap_anchor,hanchors (a.val+1) (by rw [candidate_dimensions.1]; omega)]
    exact boundaryPoint_sqNorm _
  have hactiveRods : ∀ e : Fin 61,
      sqDist (active (rod e).1) (active (rod e).2) ≤ z 76 := by
    intro e
    exact (hrods _ (active_rod_mem e)).trans hr2.le
  have hreference (a : Fin 10) : sqNorm (Root.node z (a.val+1)) = 1 := by
    have h := Root.anchors_unit z hz ⟨a.val+1,by omega⟩
    simpa [Root.anchor,sqDist,sqNorm] using h
  have hball := Residual.Forest.candidate_localizes hreal'
    (fun a : Fin 10 => Root.node z (a.val+1))
    (actual_reference_contains z hz) hreference
  have hballActive :
      (∑ a : Fin 10,sqDist (active (a.val+1)) (Root.node z (a.val+1))) ≤
        (13/100 : ℝ)^2 := by
    have heq (a : Fin 10) : active (a.val+1) = p (a.val+1) := by
      simp [active,activeNodeMap_anchor]
    simp only [heq]
    norm_num
    exact hball.le
  have hiso := actual_anchor_isolation z hz active hbase hunit hactiveRods hballActive
  have hp11 : p 11 = Root.node z 11 := by
    have h := hiso (11 : Fin 39)
    simpa [active,activeNodeMap_eleven,Root.point] using h
  have hmem := active_rod_mem (0 : Fin 61)
  rw [first_rod] at hmem
  simp only [activeNodeMap_zero,activeNodeMap_eleven] at hmem
  have hb := hrods (0,11) hmem
  have he := Root.bars_eq z hz (0 : Fin 61)
  change sqDist (Root.node z 0) (Root.node z 11) = z 76 at he
  rw [hp0,hp11] at hb
  have hnode0 : Root.node z 0 = (1,0) := rfl
  rw [hnode0] at he
  rw [he] at hb
  exact (not_lt_of_ge hb) hr2

end DiskCovering.N15.Lower.Candidate
