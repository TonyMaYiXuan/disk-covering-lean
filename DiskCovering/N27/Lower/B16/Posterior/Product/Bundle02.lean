module

public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.Part01
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.Part02
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.Part03
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreFirst.Part04
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreSecond.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.CoreSecond.Part01
public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstArea.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.FirstArea.Part01
public import DiskCovering.N27.Lower.B16.Posterior.Product.SecondArea.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.SecondArea.Part01
public import DiskCovering.N27.Lower.B16.Posterior.Product.SparseRings.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.SparseRings.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) 0 6435 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append CoreFirst.CoreB16First.Group000.valid (Residual.Posterior.Product.Ranges.append CoreFirst.CoreB16First.Group001.valid CoreFirst.CoreB16First.Group002.valid)) (Residual.Posterior.Product.Ranges.append CoreFirst.CoreB16First.Group003.valid (Residual.Posterior.Product.Ranges.append CoreFirst.CoreB16First.Group004.valid CoreFirst.CoreB16First.Group005.valid))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append CoreFirst.CoreB16First.Group006.valid (Residual.Posterior.Product.Ranges.append CoreFirst.CoreB16First.Group007.valid CoreFirst.CoreB16First.Group008.valid)) (Residual.Posterior.Product.Ranges.append CoreFirst.CoreB16First.Group009.valid (Residual.Posterior.Product.Ranges.append CoreFirst.CoreB16First.Group010.valid CoreFirst.CoreB16First.Group011.valid))))

theorem each (i : Fin 6435) : (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.first) i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16First
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second

theorem valid : Residual.Posterior.Product.Ranges.Valid (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second) 0 8008 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append CoreSecond.CoreB16Second.Group000.valid (Residual.Posterior.Product.Ranges.append CoreSecond.CoreB16Second.Group001.valid CoreSecond.CoreB16Second.Group002.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append CoreSecond.CoreB16Second.Group003.valid CoreSecond.CoreB16Second.Group004.valid) (Residual.Posterior.Product.Ranges.append CoreSecond.CoreB16Second.Group005.valid CoreSecond.CoreB16Second.Group006.valid))) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append CoreSecond.CoreB16Second.Group007.valid (Residual.Posterior.Product.Ranges.append CoreSecond.CoreB16Second.Group008.valid CoreSecond.CoreB16Second.Group009.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append CoreSecond.CoreB16Second.Group010.valid CoreSecond.CoreB16Second.Group011.valid) (Residual.Posterior.Product.Ranges.append CoreSecond.CoreB16Second.Group012.valid CoreSecond.CoreB16Second.Group013.valid))))

theorem each (i : Fin 8008) : (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.coreAt DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.second) i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B16.Posterior.Product.CoreB16Second
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea

open PhaseClosure.B16HighArea

def paid : Rows := PhaseClosure.B16HighArea.join [
  FirstArea.B16FirstArea.Block000.paid,
  FirstArea.B16FirstArea.Block001.paid,
  FirstArea.B16FirstArea.Block002.paid,
  FirstArea.B16FirstArea.Block003.paid,
  FirstArea.B16FirstArea.Block004.paid
]

end DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea

open PhaseClosure.B16HighArea

def paid : Rows := PhaseClosure.B16HighArea.join [
  SecondArea.B16SecondArea.Block000.paid,
  SecondArea.B16SecondArea.Block001.paid,
  SecondArea.B16SecondArea.Block002.paid,
  SecondArea.B16SecondArea.Block003.paid,
  SecondArea.B16SecondArea.Block004.paid,
  SecondArea.B16SecondArea.Block005.paid,
  SecondArea.B16SecondArea.Block006.paid,
  SecondArea.B16SecondArea.Block007.paid,
  SecondArea.B16SecondArea.Block008.paid
]

end DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea
end

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.B16SparseRings
open Residual.Posterior (Entry)

def entries : List (Residual.PhaseClosure.FiniteExitBank.Entry 15) :=
  SparseRings.B16SparseRings.Block006.entries ++
  SparseRings.B16SparseRings.Block007.entries ++
  SparseRings.B16SparseRings.Block008.entries ++
  SparseRings.B16SparseRings.Block009.entries ++
  SparseRings.B16SparseRings.Block010.entries ++
  SparseRings.B16SparseRings.Block011.entries ++
  SparseRings.B16SparseRings.Block012.entries ++
  SparseRings.B16SparseRings.Block013.entries ++
  SparseRings.B16SparseRings.Block014.entries ++
  SparseRings.B16SparseRings.Block015.entries

end DiskCovering.N27.Lower.B16.Posterior.Product.B16SparseRings
end
