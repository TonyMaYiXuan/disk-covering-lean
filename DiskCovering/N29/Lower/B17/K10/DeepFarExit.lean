module

public import DiskCovering.N29.Lower.B17.K10.DeepMoment
meta import DiskCovering.N29.Lower.B17.K10.DeepMoment
public import DiskCovering.N29.Lower.B17.K10.DeepExtra
meta import DiskCovering.N29.Lower.B17.K10.DeepExtra
public import DiskCovering.N29.Lower.B17.K11.ManyExit
meta import DiskCovering.N29.Lower.B17.K11.ManyExit
public import DiskCovering.N29.Lower.B17.ThreeEarsExit
meta import DiskCovering.N29.Lower.B17.ThreeEarsExit
public import DiskCovering.N29.Lower.B17.ThreeChord
meta import DiskCovering.N29.Lower.B17.ThreeChord

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- The ten real SSO rows and their marked endpoints come from the
stabilized disk shell; the second deep centre is absent from these rows. -/
theorem marked_ring (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hb : (positiveOwners d).card=17)
    (qsize : Q.card=12) (size : (shell Q (positiveOwners d) D.labels.1).card=10)
    {x : Fin n} (near : length (scaled d x)≤(eccentricity:ℝ)) : ∃ T : MarkedRing D Q 10,T.x=x := by
  obtain ⟨v,o,a,P,H,area,thirds,inc,sign⟩ := original_with_oriented_incidence D A cap (by omega) size
  let S := shell Q (positiveOwners d) D.labels.1
  let F := D.labels.1
  let B := Finset.univ.filter (fun i => v i∈neighbors F x)
  have q0 : 0<(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B18.Classification.Eighteen.Chord.q]
  have hr := cover_radius_pos M.covering
  have qr := (lt_div_iff₀ hr).mp (scaled_target hr cap)
  refine ⟨⟨x,v,o,P,sign,B,rfl,?_,by decide,by decide,near,?_,?_,?_,?_⟩,rfl⟩
  · intro i b c
    have nev := (by decide : ∀ j : Fin 10,j≠finRotate 10 j) i
    exact original_three D (Finset.mem_filter.mp b).2 (adjacent_of_face (P.2.2.2 i) (P.1.ne nev) (by simp) (by simp))
      (neighbor_symm (Finset.mem_filter.mp c).2)
  · intro i
    rw [radial]
    have wall := mul_le_mul_of_nonneg_left (M.radial_wall i) (sq_nonneg (B18.Classification.Eighteen.Chord.q:ℝ))
    rw [←length_sq] at wall
    have minr := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10/49) coarse 2
    norm_num [B18.Classification.Eighteen.Chord.q] at wall ⊢
    nlinarith only [wall,minr,length_nonneg (d i)]
  · intro i mem
    simpa [shellR] using far D M W cap rfl i (Finset.mem_union_left _ mem)
  · intro i mem
    have g := mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i (W.positive_touch mem)) q0.le
    rw [radial];nlinarith only [qr,g]
  · intro i mem
    rw [length_vsub_swap]
    exact edge_legs D M.covering cap mem

/-- The discarded deep centre pays at most its exact original fixed-circle
cap even when the annulus has two clipped ears. -/
theorem nonedge_budgets : ∀ e : Fin 3,K11.Classification.SeventeenEleven.Ear.Many.ringTotal 10 e.val (508143/500000)<0 := by native_decide

theorem exclude_nonedge {fuel : K11.Classification.SeventeenEleven.Domain.Fuel} (gate : K11.Classification.SeventeenEleven.Domain.Certified fuel)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10) (qsize : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) {x y : Fin n} (h : Unmarked D Q x y) : False := by
  obtain ⟨near,far,sub,supply,price⟩ := h
  obtain ⟨T,id⟩ := marked_ring A M W coarse cap n29 hb qsize (P.size_eq.symm.trans hs) near
  have few := DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.at_most_two D hb M coarse cap n29.le
  have short : BridgeEars.short D hb := fun i j edge => DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap n29.le edge
  apply K11.Classification.SeventeenEleven.Ear.Many.ring_exclude gate T P M coarse cap n29 hs qsize full (enumerate D hb P A short).1 (508143/500000)
  · rw [id,Finset.inter_eq_left.mpr sub];simpa using price.le
  · exact nonedge_budgets ⟨(origins D hb).card,by omega⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length length_vsub_swap sqNorm vsub)
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount K11.Classification.SeventeenEleven.Ear Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Actual cover and actual Voronoi marks when the second deep site lies
on or outside the shell floor. Its two fixed terms and its moving term
are debited together at the same radius, deep edge and near eccentricity. -/
theorem far_debits (M : CappedMinimum 29 n r d) (W : CountWindow d r) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    {x y : Fin n} (ne : x≠y) (full : Q=Finset.univ \ positiveOwners d)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (adj : y∈neighbors D.labels.1 x)
    (ecc : length (scaled d x)≤(eccentricity:ℝ)) (farY : (shellR:ℝ)≤length (scaled d y)) :
    let S := shell Q (positiveOwners d) D.labels.1
    let N := neighbors D.labels.1 x
    Real.pi*(demand:ℝ)≤totalPay d S (positiveOwners d) (N∩S) x+(FarMoment.limit:ℝ) := by
  let O := positiveOwners d
  let S := shell Q O D.labels.1
  let N := neighbors D.labels.1 x
  let Z := scaled d
  have core : x∈Q\S ∧ y∈Q\S := ⟨deep.symm ▸ (by simp),deep.symm ▸ (by simp)⟩
  have xc := Finset.mem_sdiff.mp core.1
  have yc := Finset.mem_sdiff.mp core.2
  have xn := (Finset.mem_sdiff.mp (full ▸ xc.1)).2
  have yn := (Finset.mem_sdiff.mp (full ▸ yc.1)).2
  have sep {i : Fin n} (ix : i≠x) (iy : i≠y) : i∈S∪O := by
    by_cases own : i∈O
    · exact Finset.mem_union_right _ own
    apply Finset.mem_union_left
    by_contra miss
    have iq : i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,own⟩
    have tag : i∈({x,y}:Finset (Fin n)) := deep ▸ Finset.mem_sdiff.mpr ⟨iq,miss⟩
    have same : i=y := by simpa [ix] using tag
    exact iy same
  have part (i : Fin n) (ix : i≠x) : i∈insert y S∪O := by
    by_cases same : i=y
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl same))
    rcases Finset.mem_union.mp (sep ix same) with s|o
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem s)
    · exact Finset.mem_union_right _ o
  have mark : N⊆insert y S := by
    intro i mem
    by_cases iy : i=y
    · exact Finset.mem_insert.mpr (Or.inl iy)
    rcases Finset.mem_union.mp (sep (fun e => not_self _ x (e ▸ mem)) iy) with s|o
    · exact Finset.mem_insert_of_mem s
    · exact (xc.2 (Finset.mem_filter.mpr ⟨xc.1,i,o,mem_neighbors.mp mem⟩)).elim
  have low (i : Fin n) (mem : i∈insert y S∪O) : (B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (Z i) := by
    rcases Finset.mem_union.mp mem with s|o
    · rcases Finset.mem_insert.mp s with rfl|m
      · simpa [shellR] using farY
      · simpa [shellR] using far D M W cap (Q:=Q) (S:=S) rfl i (Finset.mem_union_left O m)
    · simpa [shellR] using far D M W cap (Q:=Q) (S:=S) rfl i (Finset.mem_union_right S o)
  have H := supply_of_partition D M W coarse cap (S:=insert y S) xn ecc part mark low
  have disj : Disjoint (insert y S) O := by
    apply Finset.disjoint_left.mpr
    intro i mem hi
    rcases Finset.mem_insert.mp mem with rfl|s
    · exact yn hi
    · exact (Finset.mem_sdiff.mp (full ▸ (Finset.mem_filter.mp s).1)).2 hi
  have paid := needed H disj
  have set : N=insert y (N∩S) := by
    ext i
    constructor
    · intro im
      rcases Finset.mem_insert.mp (mark im) with rfl|s
      · simp
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨im,s⟩)
    · intro m;rcases Finset.mem_insert.mp m with rfl|h
      · exact adj
      · exact (Finset.mem_inter.mp h).1
  have ynm : y∉N∩S := fun m => yc.2 (Finset.mem_inter.mp m).2
  have edge : length (vsub (Z y) (Z x))≤2 := by rw [length_vsub_swap];exact edge_legs D M.covering cap adj
  have price := FarMoment.physical ecc ((by norm_num [FarMoment.cut,shellR,B18.Classification.Eighteen.Chord.q] : (FarMoment.cut:ℝ)≤(shellR:ℝ)).trans farY) edge
  let tax (i : Fin n) := markPay (length (Z i)) (length (vsub (Z i) (Z x))) (sqNorm (Z x))
  change Real.pi*(demand:ℝ)≤(∑ i∈insert y S,shellPay (length (Z i)))+(∑ i∈O,ownerPay (length (Z i)))+∑ i∈N,tax i at paid
  rw [Finset.sum_insert yc.2,set,Finset.sum_insert ynm] at paid
  change Real.pi*(demand:ℝ)≤(∑ i∈S,shellPay (length (Z i)))+(∑ i∈O,ownerPay (length (Z i)))+(∑ i∈N∩S,tax i)+(FarMoment.limit:ℝ)
  change shellPay (length (Z y))+tax y≤(FarMoment.limit:ℝ) at price
  linarith only [paid,price]

theorem far_budgets : ∀ e : Fin 3,K11.Classification.SeventeenEleven.Ear.Many.ringTotal 10 e.val FarMoment.limit<0 := by native_decide

/-- Relative only to the same eight common marked-face chart totals used
for the eleven shell, every true ten-shell inner block has a deep edge
and both its endpoints lie strictly inside every true shell radius. -/
theorem compact_pair {fuel : K11.Classification.SeventeenEleven.Domain.Fuel} (gate : K11.Classification.SeventeenEleven.Domain.Certified fuel)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10) (qsize : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) {x y : Fin n} (ne : x≠y)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (observed : Pair d D.labels.1 x y) :
    y∈neighbors D.labels.1 x ∧ length (scaled d y)<(shellR:ℝ) := by
  have adj : y∈neighbors D.labels.1 x := by
    by_contra n
    exact exclude_nonedge gate A M W coarse cap n29 hb P hs qsize full (unmarked M W coarse cap ne full deep observed n)
  refine ⟨adj,?_⟩
  by_contra! large
  have near : length (scaled d x)≤(eccentricity:ℝ) := by
    apply le_of_not_gt;intro h
    exact (not_lt_of_ge large) (observed.2.2.2 h).2
  obtain ⟨T,id⟩ := marked_ring A M W coarse cap n29 hb qsize (P.size_eq.symm.trans hs) near
  have few := DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.at_most_two D hb M coarse cap n29.le
  have short : BridgeEars.short D hb := fun i j edge => DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap n29.le edge
  apply K11.Classification.SeventeenEleven.Ear.Many.ring_exclude gate T P M coarse cap n29 hs qsize full (enumerate D hb P A short).1 FarMoment.limit
  · rw [id];exact far_debits M W coarse cap ne full deep adj near large
  · exact far_budgets ⟨(origins D hb).card,by omega⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
