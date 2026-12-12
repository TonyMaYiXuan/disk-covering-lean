module

public import DiskCovering.N28.Lower.B18.K9.Shell
public import DiskCovering.N28.Lower.B18.PortShape
meta import DiskCovering.N28.Lower.B18.K9.Shell
meta import DiskCovering.N28.Lower.B18.PortShape

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K9.Shell.NineShell.PortRows
open DiskCovering.N28.Lower.B18.K9.NineShell (at_key blocks keyGroups)

open DiskCovering.N28.Lower.Energy.Area.Network

private theorem ok0 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block000.certified = true := by native_decide
private theorem ok1 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block001.certified = true := by native_decide
private theorem ok2 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block002.certified = true := by native_decide
private theorem ok3 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block003.certified = true := by native_decide
private theorem ok4 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block004.certified = true := by native_decide
private theorem ok5 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block005.certified = true := by native_decide
private theorem ok6 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block006.certified = true := by native_decide
private theorem ok7 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block007.certified = true := by native_decide
private theorem ok8 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block008.certified = true := by native_decide
private theorem ok9 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block009.certified = true := by native_decide
private theorem ok10 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block010.certified = true := by native_decide
private theorem ok11 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block011.certified = true := by native_decide
private theorem ok12 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block012.certified = true := by native_decide
private theorem ok13 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block013.certified = true := by native_decide
private theorem ok14 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block014.certified = true := by native_decide
private theorem ok15 : DiskCovering.N28.Lower.B18.PortShape.checkBlock false DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block015.certified = true := by native_decide

theorem all_rows : blocks.Forall (fun b => DiskCovering.N28.Lower.B18.PortShape.checkBlock false b.2=true) := by
  simp only [blocks, List.forall_cons]
  exact ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, True.intro⟩

theorem excludes_deployment (k : Nat) (hk : k ∈ keyGroups.flatten)
    {s : DiskCovering.N28.Lower.B18.PortShape.Shape} (hs : DiskCovering.N28.Lower.B18.PortShape.read false k=some s)
    {z : Site → Point} (D : DiskCovering.N28.Lower.B18.PortShape.Deployment s z) : False := by
  obtain ⟨b,hb,r,hr,he,_⟩ := at_key k hk
  exact DiskCovering.N28.Lower.B18.PortShape.excludes ((List.forall_iff_forall_mem.mp all_rows) b hb)
    hr (by simpa only [he] using hs) D

theorem marks_at (k : Nat) (hk : k ∈ keyGroups.flatten)
    {s : DiskCovering.N28.Lower.B18.PortShape.Shape} (hs : DiskCovering.N28.Lower.B18.PortShape.read false k = some s) : DiskCovering.N28.Lower.B18.PortShape.marksOK s := by
  obtain ⟨b,hb,r,hr,he,_⟩ := at_key k hk
  have good := List.all_eq_true.mp ((List.forall_iff_forall_mem.mp all_rows) b hb) r hr
  have eq : DiskCovering.N28.Lower.B18.PortShape.read false r.key=some s := by simpa only [he] using hs
  rw [DiskCovering.N28.Lower.B18.PortShape.checkRow,eq] at good
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp good).1

theorem shape_at (k : Nat) (hk : k ∈ keyGroups.flatten) :
    ∃ s, DiskCovering.N28.Lower.B18.PortShape.read false k = some s ∧ ∀ z, ¬ DiskCovering.N28.Lower.B18.PortShape.Deployment s z := by
  obtain ⟨b,hb,r,hr,he,_⟩ := at_key k hk
  have good : DiskCovering.N28.Lower.B18.PortShape.checkRow false r=true :=
    List.all_eq_true.mp ((List.forall_iff_forall_mem.mp all_rows) b hb) r hr
  cases hs : DiskCovering.N28.Lower.B18.PortShape.read false k with
  | none =>
    have bad : DiskCovering.N28.Lower.B18.PortShape.read false r.key = none := by simpa only [he] using hs
    simp [DiskCovering.N28.Lower.B18.PortShape.checkRow,bad] at good
  | some s =>
    exact ⟨s,rfl,fun z D => excludes_deployment k hk hs D⟩

end DiskCovering.N28.Lower.B18.K9.Shell.NineShell.PortRows
