module

public import DiskCovering.N16.Lower.Classification.FanOuterEarData
public import DiskCovering.N16.Lower.Classification.FanFourLift
public import DiskCovering.N16.Lower.Classification.TwoCoreOuterEarPrice
public import DiskCovering.N16.Lower.Classification.TwoCorePrices
public import DiskCovering.N16.Lower.Classification.TwoCoreQEar
public import DiskCovering.N16.Lower.Classification.TwoCoreQAnchor

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

private theorem chart_owner_mod {ρ : ℝ} (s : TwoCoreInput ρ) (hB : s.B = 12)
    (rotation : Fin s.B) (k : ℕ) :
    fanChartOwner s rotation (k%12) = fanChartOwner s rotation k := by
  apply Fin.ext
  change (rotation.val+(k%12))%s.B = (rotation.val+k)%s.B
  simpa only [hB] using Nat.add_mod_mod rotation.val k 12

private theorem normalized_price {δ p : ℝ}
    (h : |δ| < 2*Real.pi*p) : δ/(2*Real.pi) < p := by
  apply (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).2
  rw [mul_comm p]
  exact (le_abs_self δ).trans_lt h

/-- The same three consecutive actual arcs enter the Q price, regardless of
which endpoint of the actual ear face supports the selected core edge. -/
private theorem chart_q_price (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (rotation : Fin s.B) (e : Fin 12) (u v : Fin 16) (edge ear : Fin s.faces.length)
    (hleft : (fanChartOwner s rotation e.val).val ∈ faceVertices (s.faces.get ear))
    (hright : (fanChartOwner s rotation (e+2 : Fin 12).val).val ∈ faceVertices (s.faces.get ear))
    (hguard : (fanChartOwner s rotation e.val).val ∈ faceVertices (s.faces.get edge) ∨
      (fanChartOwner s rotation (e+2 : Fin 12).val).val ∈ faceVertices (s.faces.get edge))
    (hu : u.val ∈ faceVertices (s.faces.get edge))
    (hv : v.val ∈ faceVertices (s.faces.get edge)) :
    let arc (i : Fin 12) := twoCoreArc ρ s (fanChartOwner s rotation i.val)
    signedIncrement (s.centers u) (s.centers v)/(2*Real.pi) +
      3*(arc e+arc (e+1)+arc (e+2)) < 865/1000 := by
  let owner := fanChartOwner s rotation
  let arc (i : Fin 12) := twoCoreArc ρ s (owner i.val)
  let θ := fanChartTurn ρ s rotation
  let width := arc e + arc (e+1) + arc (e+2)
  have hmid : owner (e+1 : Fin 12).val = owner (e.val+1) :=
    chart_owner_mod s hB rotation (e.val+1)
  have hrightOwner : owner (e+2 : Fin 12).val = owner (e.val+2) :=
    chart_owner_mod s hB rotation (e.val+2)
  have hspan : θ (e.val+2+1) - θ e.val = width := by
    have h₀ := fanChart_gap ρ s rotation e.val
    have h₁ := fanChart_gap ρ s rotation (e.val+1)
    have h₂ := fanChart_gap ρ s rotation (e.val+2)
    change θ (e.val+1) - θ e.val = arc e at h₀
    change θ (e.val+1+1) - θ (e.val+1) = twoCoreArc ρ s (owner (e.val+1)) at h₁
    change θ (e.val+2+1) - θ (e.val+2) = twoCoreArc ρ s (owner (e.val+2)) at h₂
    rw [← hmid] at h₁
    rw [← hrightOwner] at h₂
    change θ (e.val+1+1) - θ (e.val+1) = arc (e+1) at h₁
    change θ (e.val+2+1) - θ (e.val+2) = arc (e+2) at h₂
    rw [show e.val+1+1 = e.val+2 by omega] at h₁
    dsimp [width]
    linarith
  have hb (i : Fin 12) : 0 ≤ arc i ∧ arc i ≤ 9974/100000 :=
    twoCoreArc_bounds ρ s (owner i.val)
  have h0 : 0 ≤ width := by
    dsimp [width]
    linarith [(hb e).1, (hb (e+1)).1, (hb (e+2)).1]
  have hsmall : width ≤ 3*(9974/100000 : ℝ) := by
    dsimp [width]
    linarith [(hb e).2, (hb (e+1)).2, (hb (e+2)).2]
  have hcos := fanChart_span_cos ρ s rotation e.val (e.val+2)
  change Real.cos (s.boundary.angle ⟨(owner (e.val+2)).val+1, by omega⟩ -
    s.boundary.angle ⟨(owner e.val).val, by omega⟩) =
    Real.cos (2*Real.pi*(θ (e.val+2+1)-θ e.val)) at hcos
  have hidx : (⟨(owner (e.val+2)).val+1, by omega⟩ : Fin (s.B+1)) =
      ⟨(owner (e+2 : Fin 12).val).val+1, by omega⟩ :=
    Fin.ext (congrArg (fun i : Fin s.B => i.val+1) hrightOwner.symm)
  rw [hspan, hidx] at hcos
  have hQ : |signedIncrement (s.centers u) (s.centers v)| <
      2*Real.pi*(865/1000-3*width) := by
    rcases hguard with hguard | hguard
    · exact twoCore_price_Q_outer_anchors ρ s (owner e.val) (owner (e+2 : Fin 12).val)
        u v edge ear hguard hu hv hleft hright width h0 (by linarith) (by linarith) hcos
    · exact twoCore_price_Q_outer_anchors_right ρ s (owner e.val) (owner (e+2 : Fin 12).val)
        u v edge ear hguard hu hv hleft hright width h0 (by linarith) (by linarith) hcos
  change signedIncrement (s.centers u) (s.centers v)/(2*Real.pi) + 3*width < _
  linarith [normalized_price hQ]

/-- The original B12 model rows for 132 and 133 require an impossible pair
of actual anchor windows and four prices on their actual supporting faces. -/
theorem fan_outer_ear_excluded (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (key : FanKey) (rotation : Fin s.B) (site : ℕ → Fin 16)
    (houter : ∀ i < s.B, (site i).val = (rotation.val+i)%s.B)
    (hfaces : ∀ f ∈ fanFaces key, ∃ h : Fin s.faces.length,
      ∀ v ∈ faceVertices f, (site v).val ∈ faceVertices (s.faces.get h))
    (row : FanRow) (hrow : row ∈ fanCertificateRows) (hkey : row.key = key)
    (model : FanMap) (hmodel : row.witness = .model model)
    (hcase : model.caseIndex ∈ ([132,133] : List ℕ)) : False := by
  obtain ⟨w, hwkey, hw⟩ := OuterEar.layout_of_row row hrow model hmodel hcase
  have hkey' := hwkey.trans hkey
  rcases hw with ⟨hg0,hg4,hspan,hfan,hear,hqGuard,hminusFace,hplusFace,
    hminusOwner,hminusInner,hplusOwner,hplusInner,hminusLo,hminusHi,hplusLo,hplusHi,
    hwindow,hnodup⟩
  have site_mem {f : Face} {v : ℕ} (hv : v ∈ f.sites) : v ∈ faceVertices f := by
    simpa [Face.sites, faceVertices] using hv
  let owner := fanChartOwner s rotation
  let θ := fanChartTurn ρ s rotation
  let u (j : Fin 4) := site (12+j.val)
  let d := fanInnerIncrement ρ s u
  let arc (i : Fin 12) := twoCoreArc ρ s (owner i.val)
  let width := arc w.earLeft + arc w.earMiddle + arc w.earRight
  have hsite (k : ℕ) : (site (k%12)).val = (owner k).val := by
    have hk : k%12 < s.B := by rw [hB]; exact Nat.mod_lt _ (by decide)
    rw [houter _ hk]
    change (rotation.val+k%12)%s.B = (rotation.val+k)%s.B
    simpa only [hB] using Nat.add_mod_mod rotation.val k 12
  have hsiteFin (i : Fin 12) : (site i.val).val = (owner i.val).val := by
    simpa only [Nat.mod_eq_of_lt i.isLt] using hsite i.val
  have hface (f : Face) (hf : f ∈ fanFaces w.key) :
      ∃ h : Fin s.faces.length, ∀ v ∈ faceVertices f, (site v).val ∈
        faceVertices (s.faces.get h) := hfaces f (hkey' ▸ hf)
  have support (j : Fin 4) (k : ℕ) (f : Face) (hf : f ∈ fanFaces w.key)
      (ho : k%12 ∈ faceVertices f) (hj : 12+j.val ∈ faceVertices f) :
      FanAnchorSupport s (owner k) (u j) := by
    obtain ⟨h, hmap⟩ := hface f hf
    exact ⟨h, hsite k ▸ hmap _ ho, hmap _ hj⟩
  have hedge (j : Fin 4) : ∃ h : Fin s.faces.length,
      (owner (w.guard j).val).val ∈ faceVertices (s.faces.get h) ∧
      (u j).val ∈ faceVertices (s.faces.get h) ∧ (u (j+1)).val ∈ faceVertices (s.faces.get h) := by
    obtain ⟨h, hmap⟩ := hface (w.edgeFace j) (hfan j).1
    refine ⟨h, hsiteFin (w.guard j) ▸ hmap _ (by simp [OuterEar.Layout.edgeFace, faceVertices]),
      hmap _ (by simp [OuterEar.Layout.edgeFace, faceVertices]),
      hmap _ (by simp [OuterEar.Layout.edgeFace, faceVertices])⟩
  have hleft (j : Fin 4) : FanAnchorSupport s (owner (w.cut j.castSucc)) (u j) :=
    support j _ _ (hfan j).2 (by simp [OuterEar.Layout.startFace, faceVertices])
      (by simp [OuterEar.Layout.startFace, faceVertices])
  have hright (j : Fin 4) : FanAnchorSupport s (owner (w.cut j.succ)) (u j) := by
    obtain ⟨h, hg, hu, _⟩ := hedge j
    have he : owner (w.guard j).val = owner (w.cut j.succ) :=
      chart_owner_mod s hB rotation _
    exact ⟨h, he ▸ hg, hu⟩
  obtain ⟨x, hx, hnear⟩ := fan_four_lift ρ s hB rotation u w.cut hg0 hg4 hspan hleft hright
  have hminus : θ w.minusAnchor - x w.minus ≤ 37566/200000 := by
    have h := hnear w.minus w.minusAnchor hminusLo hminusHi (Or.inr
      (by rw [chart_owner_mod s hB rotation]
          exact support w.minus _ _ hminusFace (site_mem hminusOwner) (site_mem hminusInner)))
    linarith [(abs_lt.mp h).1]
  have hplus : x w.plus - θ w.plusAnchor ≤ 37566/200000 := by
    have h := hnear w.plus w.plusAnchor hplusLo hplusHi
      (Or.inl (support w.plus _ _ hplusFace (site_mem hplusOwner) (site_mem hplusInner)))
    exact le_of_lt (abs_lt.mp h).2
  have hgap := fanChart_gap ρ s rotation w.minusAnchor
  change θ (w.minusAnchor+1) - θ w.minusAnchor = twoCoreArc ρ s (owner w.minusAnchor) at hgap
  have hgapArc : arc w.windowOwner = twoCoreArc ρ s (owner w.minusAnchor) :=
    congrArg (twoCoreArc ρ s) (chart_owner_mod s hB rotation _)
  rw [←hgapArc, hwindow] at hgap
  have hanchor : θ w.plusAnchor - θ w.minusAnchor =
      arc w.windowOwner - (if w.plus.val < w.minus.val then 1 else 0) := by
    by_cases hwrap : w.plus.val < w.minus.val
    · simp only [ite_eq_left hwrap] at hgap ⊢
      have hp : θ (w.plusAnchor+12) = θ w.plusAnchor+1 := by
        simpa only [hB] using fanChart_period ρ s rotation w.plusAnchor
      linarith
    · simp only [ite_eq_right hwrap, Nat.add_zero, sub_zero] at hgap ⊢
      exact hgap
  have hturn : d w.qEdge + d w.plus + d (w.plus+1) + d w.threeEdge = 1 ∧
      1 - arc w.windowOwner - (d w.plus + d (w.plus+1)) ≤ 37566/100000 :=
    outer_ear_turn_window d x w.minus w.qSecond hx (arc w.windowOwner)
      (θ w.minusAnchor) (θ w.plusAnchor) hanchor hminus hplus
  have hF (j : Fin 4) : d j + (6/5)*arc (w.guard j) < 328/1000 := by
    obtain ⟨h,hg,h₁,h₂⟩ := hedge j
    have hf := twoCore_price_six_fifths ρ s (owner (w.guard j).val) (u j) (u (j+1)) h hg h₁ h₂
    have hp := normalized_price hf
    change d j < 41/125-(6/5)*arc (w.guard j) at hp
    linarith
  have hFthree : d w.threeEdge + 3*arc (w.guard w.threeEdge) < 475/1000 := by
    obtain ⟨h,hg,h₁,h₂⟩ := hedge w.threeEdge
    have hf := twoCore_price_three ρ s (owner (w.guard w.threeEdge).val)
      (u w.threeEdge) (u (w.threeEdge+1)) h hg h₁ h₂
    have hp := normalized_price hf
    change d w.threeEdge < 19/40-3*arc (w.guard w.threeEdge) at hp
    linarith
  have hQ : d w.qEdge + 3*width < 865/1000 := by
    obtain ⟨edge,hg,h₁,h₂⟩ := hedge w.qEdge
    obtain ⟨ear,hm⟩ := hface w.earFace hear
    have hl : (owner w.earLeft.val).val ∈ faceVertices (s.faces.get ear) :=
      hsiteFin w.earLeft ▸ hm w.earLeft.val (by simp [OuterEar.Layout.earFace, faceVertices])
    have hr : (owner w.earRight.val).val ∈ faceVertices (s.faces.get ear) :=
      hsiteFin w.earRight ▸ hm w.earRight.val (by simp [OuterEar.Layout.earFace, faceVertices])
    have hq : (owner w.earLeft.val).val ∈ faceVertices (s.faces.get edge) ∨
        (owner w.earRight.val).val ∈ faceVertices (s.faces.get edge) := by
      rcases hqGuard with hq | hq
      · exact Or.inl (by simpa only [hq] using hg)
      · exact Or.inr (by simpa only [hq] using hg)
    exact chart_q_price ρ s hB rotation w.earLeft (u w.qEdge) (u (w.qEdge+1)) edge ear hl hr hq h₁ h₂
  have hsum : (∑ i : Fin 12, arc i) = 1 := by
    calc
      _ = ∑ i : Fin 12, (θ (i.val+1)-θ i.val) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (fanChart_gap ρ s rotation i.val).symm
      _ = θ 12 - θ 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => θ (k+1)-θ k), Finset.sum_range_sub]
      _ = 1 := by
        have hperiod : θ 12 = θ 0+1 := by
          simpa only [hB, Nat.zero_add] using fanChart_period ρ s rotation 0
        linarith
  have hcap (i : Fin 12) : arc i ≤ 9974/100000 :=
    (twoCoreArc_bounds ρ s (owner i.val)).2
  obtain ⟨rest, hpart, hrest⟩ := outer_ear_arc_remainder arc w.arcs hnodup rfl hsum hcap
  have hpart' : width + arc (w.guard w.plus) + arc (w.guard (w.plus+1)) +
      arc (w.guard w.threeEdge) + arc w.windowOwner + rest = 1 := by
    simp only [OuterEar.Layout.arcs, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at hpart
    dsimp [width]
    linarith
  exact outer_ear_price_false _ _ _ _ _ _ _ _ _ _ hturn.1 hturn.2 hQ (hF w.plus)
    (hF (w.plus+1)) hFthree hpart' (hcap w.windowOwner) hrest

end
end DiskCovering.N16.Lower.Classification
