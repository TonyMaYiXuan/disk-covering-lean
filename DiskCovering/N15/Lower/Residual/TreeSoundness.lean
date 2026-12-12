module

public import DiskCovering.N15.Lower.Residual.AngleTree

@[expose] public section

namespace DiskCovering.N15.Lower.Residual.Forest
open Classification (Model RodBounds)
open Geometry.Basic (dot length length_le_of_sq_le vsub)

open Geometry.UnitDiskVoronoi

theorem forceLeafCheck_sound {m : Model} {b : AngleBox} {c : ForceCertificate}
    (hcheck : forceLeafCheck m b c = true)
    {u : Nat → ℝ} {p : Nat → Point} {r : ℝ}
    (hbox : b.Contains m.B u) (hzero : u 0 = 0)
    (hanchors : ∀ i, i < m.B → p i = boundaryPoint (u i))
    (hrods : RodBounds m p r) (hr0 : 0 ≤ r)
    (hrU : r ≤ (318142930859264 : ℝ)/10^15) : False := by
  simp only [forceLeafCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hvalid,hboundary⟩,hedges⟩,harcs⟩ := hcheck
  have hv := ForceCertificate.valid_of_check c hvalid
  have hc : c.caps.length+1 = c.boundary := hv.2.2.2.1
  have hBpos : 0 < m.B := by have hB := hv.1; omega
  have hbase : p 0 = (1,0) := by
    rw [hanchors 0 hBpos,hzero]
    simp [boundaryPoint]
  have hunit : ∀ i : Fin c.caps.length, length (p (i.val+1)) = 1 := by
    intro i
    rw [hanchors (i.val+1) (by omega)]
    exact boundaryPoint_length _
  have hcap : ∀ i : Fin c.caps.length,
      ((c.caps.get i).offset : ℝ) ≤
        1000*dot (c.caps.get i).normal.real (p (i.val+1)) := by
    intro i
    let a : ArcCap := ⟨b.lower (i.val+1), b.upper (i.val+1),
      (c.caps.get i).normal, (c.caps.get i).offset⟩
    have hmem : a ∈ leafArcs b c := by
      exact List.mem_map.mpr ⟨i,by simp, rfl⟩
    have ha := List.all_eq_true.mp harcs a hmem
    have hi : i.val+1 < m.B := by omega
    have hs := ArcCap.sound a ha (hbox (i.val+1) hi).1 (hbox (i.val+1) hi).2
    simpa only [a, hanchors (i.val+1) hi] using hs
  apply ForceCertificate.excludes c hv p hbase hunit hcap
  intro e he
  have hem : (e.source,e.target) ∈ m.rods := by
    rw [← hedges]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have hsq := hrods (e.source,e.target) hem
  have hlen : length (vsub (p e.source) (p e.target)) ≤ r := by
    apply length_le_of_sq_le hr0
    exact hsq
  exact hlen.trans hrU

/-- Exhaustive semantic induction over a forward-indexed flat tree.
The local conclusion is explicit: a candidate tree yields only the theorem
that has actually been supplied for its checked local boxes. -/
theorem ForestCase.sound {f : ForestCase} {localCheck : AngleBox → Bool}
    (hcheck : f.check localCheck = true)
    {u : Nat → ℝ} {p : Nat → Point} {r : ℝ}
    (hreal : Realizes f u p r) {P : Prop}
    (hlocal : ∀ b, localCheck b = true → b.Contains f.matrix.n u → P) : P := by
  simp only [ForestCase.check, Bool.and_eq_true_iff, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hmodel,hdim⟩,hroot⟩,hnodes⟩,_hparents⟩ := hcheck
  obtain ⟨hzero,hM,hanchors,hrods,hr0,hrU⟩ := hreal
  have hvalid := DiskCovering.N15.Lower.Classification.Model.valid_of_check hmodel
  have hn : 0 < f.matrix.n := by rcases hvalid.1 with h | h <;> omega
  have H : ∀ fuel i node, f.nodes.size-i ≤ fuel →
      f.nodeAt i = some node → node.incoming.Contains f.matrix.n u → P := by
    intro fuel
    induction fuel with
    | zero =>
      intro i node hf hi _
      have hil := ForestCase.nodeAt_lt hi
      omega
    | succ fuel ih =>
      intro i node hf hi hbox
      have hil := ForestCase.nodeAt_lt hi
      have hnode := List.all_eq_true.mp hnodes i (List.mem_range.mpr hil)
      have htight : tightenCheck f.matrix node.incoming node.box = true := by
        have hh := hnode
        simp only [ForestCase.nodeCheck, hi, Bool.and_eq_true_iff] at hh
        exact hh.1
      have hnew := tighten_sound htight hM hbox
      cases hkind : node.kind with
      | dual c =>
        have hleaf : forceLeafCheck f.model node.box c = true := by
          simpa only [ForestCase.nodeCheck,hi,hkind,Bool.and_eq_true_iff,htight,true_and]
            using hnode
        have hnewB : node.box.Contains f.model.B u := by
          simpa only [hdim.1] using hnew
        exact (forceLeafCheck_sound hleaf hnewB hzero hanchors hrods hr0 hrU).elim
      | «local» =>
        have hleaf : localCheck node.box = true := by
          simpa only [ForestCase.nodeCheck,hi,hkind,Bool.and_eq_true_iff,htight,true_and]
            using hnode
        exact hlocal node.box hleaf hnew
      | split axis cut left right =>
        have hbranch := hnode
        simp only [ForestCase.nodeCheck,hi,hkind,htight,Bool.true_and,
          Bool.and_eq_true_iff,decide_eq_true_eq] at hbranch
        have hindices := hbranch.1
        cases hl : f.nodeAt left with
        | none => simp [hl] at hbranch
        | some l =>
          cases hr : f.nodeAt right with
          | none => simp [hl,hr] at hbranch
          | some rr =>
            have hchildren :
                leftCheck f.matrix.n axis cut node.box l.incoming = true ∧
                rightCheck f.matrix.n axis cut node.box rr.incoming = true := by
              simpa [hl,hr] using hbranch.2
            rcases split_sound hchildren.1 hchildren.2 hnew with hx | hx
            · have hleft := ForestCase.nodeAt_lt hl
              apply ih left l (by omega) hl hx
            · have hright := ForestCase.nodeAt_lt hr
              apply ih right rr (by omega) hr hx
  cases hget : f.nodeAt 0 with
  | none => simp [hget] at hroot
  | some root =>
    have hrootCheck : f.matrix.rootCheck root.incoming = true := by
      simpa only [hget] using hroot
    have hb := DifferenceMatrix.root_sound hrootCheck hM hn hzero
    exact H f.nodes.size 0 root (by omega) hget hb

/-- A tree with no permitted local leaves is an unconditional exclusion of
every realization satisfying its literal graph and difference bounds. -/
theorem ForestCase.excludes {f : ForestCase}
    (hcheck : f.check (fun _ => false) = true)
    {u : Nat → ℝ} {p : Nat → Point} {r : ℝ}
    (hreal : Realizes f u p r) : False := by
  apply ForestCase.sound hcheck hreal
  intro b hfalse _
  simp at hfalse

end DiskCovering.N15.Lower.Residual.Forest
