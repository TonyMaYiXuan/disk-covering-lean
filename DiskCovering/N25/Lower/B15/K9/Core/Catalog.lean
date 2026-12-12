module

public import DiskCovering.N25.Lower.B15.K9.Core.Block000
public import DiskCovering.N25.Lower.B15.K9.Core.Block001
public import DiskCovering.N25.Lower.B15.K9.Core.Block002
public import DiskCovering.N25.Lower.B15.K9.Core.Block003
public import DiskCovering.N25.Lower.B15.K9.Core.Block004
public import DiskCovering.N25.Lower.B15.K9.Core.Block005
public import DiskCovering.N25.Lower.B15.K9.Core.Block006
public import DiskCovering.N25.Lower.B15.K9.Core.Block007
public import DiskCovering.N25.Lower.B15.K9.Core.Block008
public import DiskCovering.N25.Lower.B15.K9.Core.Block009
public import DiskCovering.N25.Lower.B15.K9.Core.Block010
public import DiskCovering.N25.Lower.B15.K9.Core.Block011
public import DiskCovering.N25.Lower.B15.K9.Core.Block012
public import DiskCovering.N25.Lower.B15.K9.Core.Block013
public import DiskCovering.N25.Lower.B15.K9.Core.Block014
public import DiskCovering.N25.Lower.B15.K9.Core.Block015
public import DiskCovering.N25.Lower.B15.K9.Core.Block016
public import DiskCovering.N25.Lower.B15.K9.Core.Block017
public import DiskCovering.N25.Lower.B15.K9.Core.Block018
public import DiskCovering.N25.Lower.B15.K9.Core.Block019
public import DiskCovering.N25.Lower.B15.K9.Core.Block020
public import DiskCovering.N25.Lower.B15.K9.Core.Block021
public import DiskCovering.N25.Lower.B15.K9.Core.Block022
public import DiskCovering.N25.Lower.B15.K9.Core.Block023
public import DiskCovering.N25.Lower.B15.K9.Core.Block024
public import DiskCovering.N25.Lower.B15.K9.Core.Block025
public import DiskCovering.N25.Lower.B15.K9.Core.Block026
public import DiskCovering.N25.Lower.B15.K9.Core.Block027
public import DiskCovering.N25.Lower.B15.K9.Core.Block028
public import DiskCovering.N25.Lower.B15.K9.Core.Block029
public import DiskCovering.N25.Lower.B15.K9.Core.Block030
public import DiskCovering.N25.Lower.B15.K9.Core.Block031
public import DiskCovering.N25.Lower.B15.K9.Core.Block032
meta import DiskCovering.N25.Lower.B15.K9.Core.Block000
meta import DiskCovering.N25.Lower.B15.K9.Core.Block001
meta import DiskCovering.N25.Lower.B15.K9.Core.Block002
meta import DiskCovering.N25.Lower.B15.K9.Core.Block003
meta import DiskCovering.N25.Lower.B15.K9.Core.Block004
meta import DiskCovering.N25.Lower.B15.K9.Core.Block005
meta import DiskCovering.N25.Lower.B15.K9.Core.Block006
meta import DiskCovering.N25.Lower.B15.K9.Core.Block007
meta import DiskCovering.N25.Lower.B15.K9.Core.Block008
meta import DiskCovering.N25.Lower.B15.K9.Core.Block009
meta import DiskCovering.N25.Lower.B15.K9.Core.Block010
meta import DiskCovering.N25.Lower.B15.K9.Core.Block011
meta import DiskCovering.N25.Lower.B15.K9.Core.Block012
meta import DiskCovering.N25.Lower.B15.K9.Core.Block013
meta import DiskCovering.N25.Lower.B15.K9.Core.Block014
meta import DiskCovering.N25.Lower.B15.K9.Core.Block015
meta import DiskCovering.N25.Lower.B15.K9.Core.Block016
meta import DiskCovering.N25.Lower.B15.K9.Core.Block017
meta import DiskCovering.N25.Lower.B15.K9.Core.Block018
meta import DiskCovering.N25.Lower.B15.K9.Core.Block019
meta import DiskCovering.N25.Lower.B15.K9.Core.Block020
meta import DiskCovering.N25.Lower.B15.K9.Core.Block021
meta import DiskCovering.N25.Lower.B15.K9.Core.Block022
meta import DiskCovering.N25.Lower.B15.K9.Core.Block023
meta import DiskCovering.N25.Lower.B15.K9.Core.Block024
meta import DiskCovering.N25.Lower.B15.K9.Core.Block025
meta import DiskCovering.N25.Lower.B15.K9.Core.Block026
meta import DiskCovering.N25.Lower.B15.K9.Core.Block027
meta import DiskCovering.N25.Lower.B15.K9.Core.Block028
meta import DiskCovering.N25.Lower.B15.K9.Core.Block029
meta import DiskCovering.N25.Lower.B15.K9.Core.Block030
meta import DiskCovering.N25.Lower.B15.K9.Core.Block031
meta import DiskCovering.N25.Lower.B15.K9.Core.Block032

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Core.NineCore

private theorem everyHub (k : Fin 33) : checkHub (hub k) (name k) = true := by
  fin_cases k
  · exact Block000.actual_check
  · exact Block001.actual_check
  · exact Block002.actual_check
  · exact Block003.actual_check
  · exact Block004.actual_check
  · exact Block005.actual_check
  · exact Block006.actual_check
  · exact Block007.actual_check
  · exact Block008.actual_check
  · exact Block009.actual_check
  · exact Block010.actual_check
  · exact Block011.actual_check
  · exact Block012.actual_check
  · exact Block013.actual_check
  · exact Block014.actual_check
  · exact Block015.actual_check
  · exact Block016.actual_check
  · exact Block017.actual_check
  · exact Block018.actual_check
  · exact Block019.actual_check
  · exact Block020.actual_check
  · exact Block021.actual_check
  · exact Block022.actual_check
  · exact Block023.actual_check
  · exact Block024.actual_check
  · exact Block025.actual_check
  · exact Block026.actual_check
  · exact Block027.actual_check
  · exact Block028.actual_check
  · exact Block029.actual_check
  · exact Block030.actual_check
  · exact Block031.actual_check
  · exact Block032.actual_check

private theorem normalization_checked : normalizationCheck = true := by native_decide

/-- Two chosen shell frames identify the original graph with one of the 97 rows.
Each hub has exactly one expensive canonical check and each input neighbor set
has a single proposed transporter. -/
theorem catalog {M : Finset Edge} {N : Finset Nat} (hm : M ⊆ chordPool)
    (hn : N ⊆ Finset.range 9) (ht : M.card + N.card = 9) (h4 : 4 ≤ N.card)
    (hd : ShellDegree M) (hg : GraphIncidences M N) :
    ∃ (k : Fin 97) (p q : Frame), M.image (Frame.edge p) = (graph k).1.image (Frame.edge q) ∧
      N.image (Frame.turn p) = (graph k).2.image (Frame.turn q) := by
  let c := (normalization N).1
  let p := (normalization N).2
  have hh := (Finset.checkAll_eq_true _ _).mp normalization_checked N (Finset.mem_powerset.mpr hn)
  have hHub : N.image (Frame.turn p) = hub c := of_decide_eq_true (by
    simpa only [ite_eq_left h4,c,p] using hh)
  have h := everyHub c
  rw [← hHub] at h
  have hit := checkHub_sound h (Frame.chords_subset p hm) (Frame.neighbors_subset p hn)
    (Frame.count p hm ht) (Frame.shell_degree p hm hd) (Frame.incidence p hm hn hg)
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp hit
  have hr' : r.chords = M.image (Frame.edge p) ∧
      (graph r.source).1.image (Frame.edge r.relative) = r.chords ∧
      (graph r.source).2.image (Frame.turn r.relative) = hub c := of_decide_eq_true hr
  exact ⟨r.source,p,r.relative,hr'.1.symm.trans hr'.2.1.symm,hHub.trans hr'.2.2.symm⟩

end DiskCovering.N25.Lower.B15.K9.Core.NineCore
