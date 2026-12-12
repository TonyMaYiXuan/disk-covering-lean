module

public import DiskCovering.N24.Lower.Candidate.CenterBalance.WorkTable

/-! Exact contact work for rows 0 through 7. -/

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.CenterBalance
open Geometry.Basic (dot vsmul vsub)
open DiskCovering.N24.Lower.Candidate.VirtualWork
open scoped BigOperators
noncomputable section

theorem work_row_0 (j : Fin 23) :
    contactWork (contacts 0) (Fin.castSucc j)=workTable 0 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_1 (j : Fin 23) :
    contactWork (contacts 1) (Fin.castSucc j)=workTable 1 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_2 (j : Fin 23) :
    contactWork (contacts 2) (Fin.castSucc j)=workTable 2 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_3 (j : Fin 23) :
    contactWork (contacts 3) (Fin.castSucc j)=workTable 3 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  ring

theorem work_row_4 (j : Fin 23) :
    contactWork (contacts 4) (Fin.castSucc j)=workTable 4 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  ring

theorem work_row_5 (j : Fin 23) :
    contactWork (contacts 5) (Fin.castSucc j)=workTable 5 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_6 (j : Fin 23) :
    contactWork (contacts 6) (Fin.castSucc j)=workTable 6 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_7 (j : Fin 23) :
    contactWork (contacts 7) (Fin.castSucc j)=workTable 7 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
