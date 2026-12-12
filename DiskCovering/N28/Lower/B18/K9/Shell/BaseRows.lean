module

public import DiskCovering.N28.Lower.B18.K9.Shell
public import DiskCovering.N28.Lower.Classification.AnnularCheck
meta import DiskCovering.N28.Lower.B18.K9.Shell
meta import DiskCovering.N28.Lower.Classification.AnnularCheck

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K9.Shell.NineShell.BaseRows
open DiskCovering.N28.Lower.B18.K9.NineShell (blocks)

open Classification.AnnularCheck

private theorem shape000 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block000.certified = true := by
  native_decide

private theorem shape001 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block001.certified = true := by
  native_decide

private theorem shape002 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block002.certified = true := by
  native_decide

private theorem shape003 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block003.certified = true := by
  native_decide

private theorem shape004 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block004.certified = true := by
  native_decide

private theorem shape005 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block005.certified = true := by
  native_decide

private theorem shape006 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block006.certified = true := by
  native_decide

private theorem shape007 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block007.certified = true := by
  native_decide

private theorem shape008 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block008.certified = true := by
  native_decide

private theorem shape009 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block009.certified = true := by
  native_decide

private theorem shape010 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block010.certified = true := by
  native_decide

private theorem shape011 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block011.certified = true := by
  native_decide

private theorem shape012 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block012.certified = true := by
  native_decide

private theorem shape013 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block013.certified = true := by
  native_decide

private theorem shape014 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block014.certified = true := by
  native_decide

private theorem shape015 : blockCheck 18 9 .b18 DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Block015.certified = true := by
  native_decide

theorem checked : blocks.Forall (fun b => blockCheck 18 9 .b18 b.2 = true) := by
  simp only [blocks, List.forall_cons]
  exact ⟨shape000, shape001, shape002, shape003, shape004, shape005, shape006, shape007,
    shape008, shape009, shape010, shape011, shape012, shape013, shape014, shape015, True.intro⟩

end DiskCovering.N28.Lower.B18.K9.Shell.NineShell.BaseRows
