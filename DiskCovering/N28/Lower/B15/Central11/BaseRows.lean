module

public import DiskCovering.N28.Lower.B15.Central11
public import DiskCovering.N28.Lower.Classification.AnnularCheck
meta import DiskCovering.N28.Lower.B15.Central11
meta import DiskCovering.N28.Lower.Classification.AnnularCheck

@[expose] public section

namespace DiskCovering.N28.Lower.B15.Central11.BaseRows

open Classification.AnnularCheck

private theorem shape000 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block000.certified = true := by
  native_decide

private theorem shape001 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block001.certified = true := by
  native_decide

private theorem shape002 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block002.certified = true := by
  native_decide

private theorem shape003 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block003.certified = true := by
  native_decide

private theorem shape004 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block004.certified = true := by
  native_decide

private theorem shape005 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block005.certified = true := by
  native_decide

private theorem shape006 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block006.certified = true := by
  native_decide

private theorem shape007 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block007.certified = true := by
  native_decide

private theorem shape008 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block008.certified = true := by
  native_decide

private theorem shape009 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block009.certified = true := by
  native_decide

private theorem shape010 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block010.certified = true := by
  native_decide

private theorem shape011 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block011.certified = true := by
  native_decide

private theorem shape012 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block012.certified = true := by
  native_decide

private theorem shape013 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block013.certified = true := by
  native_decide

private theorem shape014 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block014.certified = true := by
  native_decide

private theorem shape015 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block015.certified = true := by
  native_decide

private theorem shape016 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block016.certified = true := by
  native_decide

private theorem shape017 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block017.certified = true := by
  native_decide

private theorem shape018 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block018.certified = true := by
  native_decide

private theorem shape019 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block019.certified = true := by
  native_decide

private theorem shape020 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block020.certified = true := by
  native_decide

private theorem shape021 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block021.certified = true := by
  native_decide

private theorem shape022 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block022.certified = true := by
  native_decide

private theorem shape023 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block023.certified = true := by
  native_decide

private theorem shape024 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block024.certified = true := by
  native_decide

private theorem shape025 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block025.certified = true := by
  native_decide

private theorem shape026 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block026.certified = true := by
  native_decide

private theorem shape027 : blockCheck 15 11 .b15 DiskCovering.N28.Lower.B15.Central11.Block027.certified = true := by
  native_decide

theorem checked : blocks.Forall (fun b => blockCheck 15 11 .b15 b.2 = true) := by
  simp only [blocks, List.forall_cons]
  exact ⟨shape000, shape001, shape002, shape003, shape004, shape005, shape006, shape007,
    shape008, shape009, shape010, shape011, shape012, shape013, shape014, shape015,
    shape016, shape017, shape018, shape019, shape020, shape021, shape022, shape023,
    shape024, shape025, shape026, shape027, True.intro⟩

end DiskCovering.N28.Lower.B15.Central11.BaseRows
