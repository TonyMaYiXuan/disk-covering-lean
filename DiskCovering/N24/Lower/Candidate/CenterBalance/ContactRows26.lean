module

public import DiskCovering.N24.Lower.Candidate.CenterBalance.WorkTable

/-! Exact contact work for rows 26 through 34. -/

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.CenterBalance
open Geometry.Basic (dot vsmul vsub)
open DiskCovering.N24.Lower.Candidate.VirtualWork
open scoped BigOperators
noncomputable section

theorem work_row_26 (j : Fin 23) :
    contactWork (contacts 26) (Fin.castSucc j)=workTable 26 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_27 (j : Fin 23) :
    contactWork (contacts 27) (Fin.castSucc j)=workTable 27 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_28 (j : Fin 23) :
    contactWork (contacts 28) (Fin.castSucc j)=workTable 28 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_29 (j : Fin 23) :
    contactWork (contacts 29) (Fin.castSucc j)=workTable 29 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_30 (j : Fin 23) :
    contactWork (contacts 30) (Fin.castSucc j)=workTable 30 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_31 (j : Fin 23) :
    contactWork (contacts 31) (Fin.castSucc j)=workTable 31 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_32 (j : Fin 23) :
    contactWork (contacts 32) (Fin.castSucc j)=workTable 32 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_33 (j : Fin 23) :
    contactWork (contacts 33) (Fin.castSucc j)=workTable 33 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  ring

theorem work_row_34 (j : Fin 23) :
    contactWork (contacts 34) (Fin.castSucc j)=workTable 34 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
