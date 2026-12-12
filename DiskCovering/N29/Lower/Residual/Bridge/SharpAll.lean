module

public import DiskCovering.N29.Lower.Residual.Bridge.SharpPhysical
public import DiskCovering.N29.Lower.Residual.Bridge.SharpTotal
public import DiskCovering.N29.Lower.Residual.Bridge.SharpSingle
public import DiskCovering.N29.Lower.Classification.OriginalSevenStar
meta import DiskCovering.N29.Lower.Residual.Bridge.SharpPhysical
meta import DiskCovering.N29.Lower.Residual.Bridge.SharpTotal
meta import DiskCovering.N29.Lower.Residual.Bridge.SharpSingle
meta import DiskCovering.N29.Lower.Classification.OriginalSevenStar

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeSharp
open DiskCovering.N29.Lower.Classification.SharpShell Twelve.Classification.SharpShell DiskCovering.N29.Lower.Classification.TenInnerRadial

/- The per-band target is available separately. This compact 64-band obligation
uses the same owner and one dual for both edges in each actual band. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_double : ∀ j : Fin 64,run (dual j) (band j) dDomain 47=true := by native_decide

end DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeSharp

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone
open DiskCovering.N29.Lower.Residual.Receiver (deep)
open Geometry.Basic (cross)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.SharpShell Twelve.Classification.SharpShell DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}

theorem sharp_central (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (Y : Orientation D.labels) (positive : ∀ f,0<tripleArea d (Y.val f)) :
    13934/1000*r^2<∑ f∈onBlock D.labels.1 Q,raw Y d f := by
  obtain ⟨v,o,a,L,G,forward,many,disk,paid⟩ := original T A M hu hn P hs
  have low : (13934/1000:ℝ)<DiskCovering.N29.Lower.Classification.SharpShell.total d v := by
    rcases Classification.BridgeFour.roles o rfl many with inj|⟨z,mem,pair,seven,single⟩
    · exact Classification.BridgeSharp.nine_mono (D:=D) M W hu hb L G forward inj
    · obtain ⟨j,_,oz⟩ := Finset.mem_image.mp mem
      have own : z∈positiveOwners d := oz ▸ L.2.2.1 j
      have unit : (scale:ℝ)*r≤1 := by norm_num [Root.cap] at hu;norm_num [scale];linarith
      have dom : Exact.Interval.Contains vDomain (DiskCovering.N29.Lower.Classification.EightPrice.radialAt scale d z) := by
        simpa [vDomain,Exact.Interval.Contains] using DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at (show (0:ℝ)≤scale by norm_num [scale]) M unit own
      obtain ⟨j,inBand⟩ := Classification.BridgeSharp.bandCover dom
      exact Classification.BridgeSharp.area (D:=D) M W hu hb L G forward paid z mem pair seven single
        ⟨j,inBand,Classification.BridgeSharp.all_double j⟩
  have same : (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))/2=∑ f∈onBlock D.labels.1 Q,raw Y d f := by
    have st := disk Y
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at st
    rw [st,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f hf
    have fm := (Finset.mem_filter.mp hf).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left fm,abs_of_pos (positive ⟨f,fm⟩),raw,dite_eq_left fm]
  by_contra! un
  apply (not_le.mpr low) (to_physical (K:=(13934/1000:ℝ)) (by norm_num) M.covering.1 hu ?_)
  linarith only [un,same]

theorem deep_at_most_seven (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    {z : Fin n} (deep : z∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) :
    (neighbors D.labels.1 z).card≤7 := by
  obtain ⟨Y,pos⟩ := D.incidences.recurs.original_orientation M
  let F := onBlock D.labels.1 Q
  let U := D.labels.1.filter (fun t => z∈t)
  have no : z∉positiveOwners d := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  have count := (deep_degree T A deep).2
  have actual : F.filter (fun t => z∈t)=U := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1,(Finset.mem_filter.mp ht).2⟩
    · rw [count];exact (original_degree D no).2.le
  have sub : U⊆F := by rw [←actual];exact Finset.filter_subset _ _
  have fs : F.card=11 := by have h := P.face_count;have := T.eleven;dsimp only [F];omega
  have upper := DiskCovering.N29.Lower.Classification.SevenStar.contained M Y pos no (show F⊆D.labels.1 from Finset.filter_subset _ _) sub
  have lower := sharp_central T A M W hu hn P hs Y pos
  by_contra! high
  have k : (8:ℝ)≤(neighbors D.labels.1 z).card := by exact_mod_cast (show 8≤(neighbors D.labels.1 z).card by omega)
  have max : (11:ℝ)*(faceCap:ℝ)-((neighbors D.labels.1 z).card:ℝ)*((faceCap-DiskCovering.N29.Lower.Classification.SevenStar.ceiling:ℚ):ℝ)+
      4*Real.pi/5≤13934/1000 := by
    norm_num [faceCap,DiskCovering.N29.Lower.Classification.SevenStar.ceiling];linarith only [k,Real.pi_lt_d4]
  rw [fs] at upper
  exact (not_le.mpr lower) (upper.trans (by simpa using mul_le_mul_of_nonneg_right max (sq_nonneg r)))

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone
