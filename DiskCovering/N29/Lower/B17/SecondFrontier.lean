module

public import DiskCovering.N29.Lower.B17.SecondFrontierGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
open Geometry.Basic (blend length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile
noncomputable section

def crossed {n : Nat} (w : List Int) (d : Fin n→Point) (lab : Fin 29 ↪ Fin n) (r : ℝ) : Prop :=
  ∃ c : Fin 39→Point,witness w d lab r c ∧ ∃ a b : Bool,
  a=decide (length (c 27)<boundary) ∧ b=decide (length (c 31)<boundary) ∧
  (walk a b).length≥8 ∧ (walk a b).length≤10 ∧ (walk a b).map Step.right=((walk a b).map Step.left).rotate 1 ∧
  ((walk a b).map Step.left).Nodup ∧
  ∀ s∈walk a b, ∃ t∈Set.Icc (0:ℝ) 1,let p := blend t (c s.outside) (c s.inside)
    length p=boundary ∧ sqDist p (rho d (lab (site s.left)))=sqDist p (rho d (lab (site s.right))) ∧
    ∀ z∈[lab (site s.left),lab (site s.right)],nearest d z p ∧ sqDist p (rho d z)≤(Q*r)^2

theorem frontier {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (ring : Ring T.word (scaled d T.label)) (eligible : edges T.word=true)
    (inside : ∀ i : Fin 2,length (pairAt d T.label i)≤A) : crossed T.word d T.label r := by
  classical
  obtain ⟨c,ck⟩ := physical_witnesses T L
  let a := decide (length (c 27)<boundary)
  let b := decide (length (c 31)<boundary)
  have qr := (mul_le_mul_of_nonneg_left cap (show 0≤Q by norm_num)).trans_lt (show Q*(Root.cap:ℝ)<1 by norm_num [Root.cap])
  have q0 := mul_nonneg (show 0≤Q by norm_num) L.covering.1
  obtain ⟨n,m,join,disjoint⟩ := joins a b
  refine ⟨c,ck,a,b,rfl,rfl,n,m,join,disjoint,?_⟩
  intro s sm
  obtain ⟨li,ri,lo,ro,h0,h1⟩ := of_decide_eq_true eligible a b s sm
  have inlow : length (c s.inside)≤boundary := by
    rcases h0 with ⟨p,d0⟩|⟨p,d1⟩|⟨i,p⟩
    · rw [p];exact (of_decide_eq_true d0).le
    · rw [p];exact (of_decide_eq_true d1).le
    · have short := close qr q0 (ck s.inside _ p).2
      change length _-length (pairAt d T.label i)<1 at short
      change length (c s.inside)≤2009/800
      have fee : length (pairAt d T.label i)≤1209/800 := inside i
      linarith only [short,fee]
  have outhigh : boundary≤length (c s.outside) := by
    rcases h1 with ⟨p,d0⟩|⟨p,d1⟩|⟨i,p⟩
    · rw [p];exact le_of_not_gt (of_decide_eq_false d0)
    · rw [p];exact le_of_not_gt (of_decide_eq_false d1)
    · have dis := (ck s.outside _ p).2
      have swap (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist];ring
      rw [swap] at dis
      have short := close qr q0 dis
      have high := (physical_radius ring i).1
      have same : rho d (T.label (site i.val))=DiskCovering.N29.Lower.B17.B17Unit22.TipChain.scaled d T.label i.val := by
        norm_num [rho,DiskCovering.N29.Lower.B17.B17Unit22.TipChain.scaled,Q,Classification.B17Unit22.OrdinaryFoot.q]
      rw [same] at short
      norm_num [boundary]
      linarith only [high,short]
  apply segment (by norm_num : 0≤boundary) inlow outhigh
  · intro z zr;rcases List.mem_cons.mp zr with rfl|r
    · exact ck _ _ li
    · obtain rfl := List.mem_singleton.mp r;exact ck _ _ ri
  · intro z zr;rcases List.mem_cons.mp zr with rfl|r
    · exact ck _ _ lo
    · obtain rfl := List.mem_singleton.mp r;exact ck _ _ ro

def alternatives {n : Nat} (w : List Int) (d : Fin n→Point) (lab : Fin 29 ↪ Fin n) (r : ℝ) (i : Nat) :=
  selectedGate i=true → outlier d lab ∨ crossed w d lab r

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hn : n≤29) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (rem : DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile.remaining T.word i=true) : alternatives T.word d T.label r i := by
  intro which
  have input := of_decide_eq_true (List.all_eq_true.mp original_inputs.2.2.2.1 (T.word,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hit))
  have marked : i∈selected := input.mpr (by simp [rem,which])
  have checks := List.all_eq_true.mp original_inputs.2.2.2.2 i marked
  simp only [hit] at checks
  obtain ⟨ready,reach⟩ := Bool.and_eq_true_iff.mp checks
  have initial := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rem).1).1).1).1
  have suitable : Fan.B17Unit22.FanFine.needsFan T.word i=true := by simp [Fan.B17Unit22.FanFine.needsFan,initial]
  have valid := (Bool.and_eq_true_iff.mp (Fan.B17Unit22.FanFine.outer_rows_of_original hit suitable)).1
  let x := pairAt d T.label
  by_cases both : ∀ z : Fin 2,length (x z)≤A
  · right;exact frontier T L cap (from_original T.word D.incidences.recurs L.covering cap T.arcs valid T.faces_mem) ready both
  · left
    have breach : A<max (length (x 0)) (length (x 1)) := by
      by_contra! h
      apply both;intro z;fin_cases z <;> first | exact (max_le_iff.mp h).1 | exact (max_le_iff.mp h).2
    refine ⟨?_,breach⟩
    by_contra! h
    have pairs := lt_min_iff.mp h
    have above : ∀ z : Fin 2,E<length (x z) := by intro z;fin_cases z <;> first | exact pairs.1 | exact pairs.2
    have circle := circle_from_graph D.incidences.recurs hn L.covering cap valid reach T.arcs T.faces_mem
    exact (not_lt_of_ge (radii_from_coverage x circle above).1) breach
end
end DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
