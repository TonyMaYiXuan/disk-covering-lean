module

public import DiskCovering.N24.Lower.Candidate.CenterBalance.WorkTable

/-! Exact contact work for rows 17 through 25. -/

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.CenterBalance
open Geometry.Basic (dot vsmul vsub)
open DiskCovering.N24.Lower.Candidate.VirtualWork
open scoped BigOperators
noncomputable section

theorem work_row_17 (j : Fin 23) :
    contactWork (contacts 17) (Fin.castSucc j)=workTable 17 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  ring

theorem work_row_18 (j : Fin 23) :
    contactWork (contacts 18) (Fin.castSucc j)=workTable 18 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_19 (j : Fin 23) :
    contactWork (contacts 19) (Fin.castSucc j)=workTable 19 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_20 (j : Fin 23) :
    contactWork (contacts 20) (Fin.castSucc j)=workTable 20 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_21 (j : Fin 23) :
    contactWork (contacts 21) (Fin.castSucc j)=workTable 21 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_22 (j : Fin 23) :
    contactWork (contacts 22) (Fin.castSucc j)=workTable 22 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

theorem work_row_23 (j : Fin 23) :
    contactWork (contacts 23) (Fin.castSucc j)=workTable 23 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_24 (j : Fin 23) :
    contactWork (contacts 24) (Fin.castSucc j)=workTable 24 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]

theorem work_row_25 (j : Fin 23) :
    contactWork (contacts 25) (Fin.castSucc j)=workTable 25 j := by
  fin_cases j <;>
    norm_num [workTable] <;>
    norm_num [contactWork,port,velocity,DiskCovering.N24.Lower.Candidate.VirtualWork.differential,Root.centerExpr,
      Root.Expr.partialDerivative,Root.chartIndex,Root.Expr.eval,contacts,rodAddress,activeCenter,dot,vsub,vsmul]
  all_goals ring

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
