module

public import DiskCovering.N24.Lower.Candidate.CenterBalance.WorkTable

/-! Exact contact work for rows 8 through 16. -/

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.CenterBalance
open Geometry.Basic (dot vsmul vsub)
open DiskCovering.N24.Lower.Candidate.VirtualWork
open scoped BigOperators
noncomputable section

theorem work_row_8 (j : Fin 23) :
    contactWork (contacts 8) (Fin.castSucc j)=workTable 8 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_9 (j : Fin 23) :
    contactWork (contacts 9) (Fin.castSucc j)=workTable 9 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_10 (j : Fin 23) :
    contactWork (contacts 10) (Fin.castSucc j)=workTable 10 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_11 (j : Fin 23) :
    contactWork (contacts 11) (Fin.castSucc j)=workTable 11 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_12 (j : Fin 23) :
    contactWork (contacts 12) (Fin.castSucc j)=workTable 12 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_13 (j : Fin 23) :
    contactWork (contacts 13) (Fin.castSucc j)=workTable 13 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_14 (j : Fin 23) :
    contactWork (contacts 14) (Fin.castSucc j)=workTable 14 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_15 (j : Fin 23) :
    contactWork (contacts 15) (Fin.castSucc j)=workTable 15 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_16 (j : Fin 23) :
    contactWork (contacts 16) (Fin.castSucc j)=workTable 16 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
