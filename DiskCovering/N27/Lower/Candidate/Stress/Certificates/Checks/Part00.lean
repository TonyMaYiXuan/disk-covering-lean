module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Part00
meta import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Part00
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC000
open Rows.Upper.StressChart.Circuit.SC000 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC000

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC001
open Rows.Upper.StressChart.Circuit.SC001 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC001

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC002
open Rows.Upper.StressChart.Circuit.SC002 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC002

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC003
open Rows.Upper.StressChart.Circuit.SC003 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC003

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC004
open Rows.Upper.StressChart.Circuit.SC004 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC004

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC005
open Rows.Upper.StressChart.Circuit.SC005 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC005

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC006
open Rows.Upper.StressChart.Circuit.SC006 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC006

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC007
open Rows.Upper.StressChart.Circuit.SC007 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC007

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC008
open Rows.Upper.StressChart.Circuit.SC008 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC008

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC009
open Rows.Upper.StressChart.Circuit.SC009 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC009

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC010
open Rows.Upper.StressChart.Circuit.SC010 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC010

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC011
open Rows.Upper.StressChart.Circuit.SC011 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC011

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC012
open Rows.Upper.StressChart.Circuit.SC012 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC012

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC013
open Rows.Upper.StressChart.Circuit.SC013 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC013

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC014
open Rows.Upper.StressChart.Circuit.SC014 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC014

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC015
open Rows.Upper.StressChart.Circuit.SC015 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC015

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC016
open Rows.Upper.StressChart.Circuit.SC016 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC016

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC017
open Rows.Upper.StressChart.Circuit.SC017 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC017

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC018
open Rows.Upper.StressChart.Circuit.SC018 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC018

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC019
open Rows.Upper.StressChart.Circuit.SC019 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC019

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC020
open Rows.Upper.StressChart.Circuit.SC020 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 23 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC020

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC021
open Rows.Upper.StressChart.Circuit.SC021 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC021

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end
