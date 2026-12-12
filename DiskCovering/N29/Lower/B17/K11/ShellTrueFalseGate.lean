module

public import DiskCovering.N29.Lower.B17.K11.Actual
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block000
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block001
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block002
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block003
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block004
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block005
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block006
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block007
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block008
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block009
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block010
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block011
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block012
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block013
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block014
public import DiskCovering.N29.Lower.B17.K11.ShellTrueFalseBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain

private theorem br_0 : chartBranch scheduled .shell true false [false, false, false, false, true, false] = true :=
  (chartBranch_split (path := [false, false, false, false, true, false])
  (chartBranch_split (path := [false, false, false, false, true, false, false])
  (chartBranch_split (path := [false, false, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t14
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t4
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false])
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t1
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, false])
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t18
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t30)
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t33
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t32))
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, true])
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, true, false])
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, true, false, false])
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t31
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t19)
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t24
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t24))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t24)
  (chartBranch_split (path := [false, false, false, false, true, false, false, false, true, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t25
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t25))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t11)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t3)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t6)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t18)

private theorem br_1 : chartBranch scheduled .shell true false [false, false, false, true, true, false] = true :=
  (chartBranch_split (path := [false, false, false, true, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t124)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t127
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t139))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t142
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t141)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t140
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t128)))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t136
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t139)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t138
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t137))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t125
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t11)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t11
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t11))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t21)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t12)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t81)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t79))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t67
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t72)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t72
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t72)))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t32
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t33)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t33
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t34))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t37)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t49
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t52))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t39
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t39)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t42
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t54))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t56)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t43))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t29
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t32)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t31
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t18)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t23
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t23))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t23
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t24)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t24
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, true, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t24
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t25)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t25
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t26)))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t19
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t19)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t19
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t20)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t20
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t21))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t21))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t24
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t36)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t39
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t38))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t14)))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t6
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t6)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t6
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t7))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t7
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t7)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t8
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t8)))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t95)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t100))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t101)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t101
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t101))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t112)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t115
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t127))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t130
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t129)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t128
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t116))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t4)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t26
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t26
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t27)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t27
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t28)))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t28
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t31))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t43
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t46)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t45
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t44)))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t113
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t114)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t117))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t129
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t132)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t131
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t130))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t104
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t105)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t105
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t108))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t120
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t123)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t122
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t121)))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t118
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t123)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t123
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t123))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t124)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t125)))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t17
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t18)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t18
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t21))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t33
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t36)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t35
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t22)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t27
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t27)))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, false])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t19
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t20)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t20
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t20
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t21)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t21
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t22))))
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, true])
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t22
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t25)
  (chartBranch_split (path := [false, false, false, true, true, false, false, false, true, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t37
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t40))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t7))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t5)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t2)

private theorem br_2 : chartBranch scheduled .shell true false [false, true, false, false, false, false] = true :=
  (chartBranch_split (path := [false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t2
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t3)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t113)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t113
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t116))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t128
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t131)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t130
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t129)))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t105
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t105)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t106
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t106))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t121)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t123))))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t107)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t112))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t113)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t113
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t113))))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t118
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t118)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t119))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t120
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t120)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t123
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t135)))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t49
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t37)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t42
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t42))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t42
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t43)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t43
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t43))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t3))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t27
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t15)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t20
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t20))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t20)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t21
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t21))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t21
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t22)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t22
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t23))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t23)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t26
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t38)))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t52)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t52
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t67)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t70
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t69))))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t68
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t56)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t61
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t61))))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t93
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t93)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t94
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t94))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t109)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t111)))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t64)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t69
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t69))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t69
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t70)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t70
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t70)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t71
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t71))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t72))))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t60)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t72
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t75))
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t74
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t73)
  (chartBranch_split (path := [false, true, false, false, false, false, false, false, true, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t61
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t66)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t4)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t5)
  (chartBranch_split (path := [false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t15
  (chartBranch_split (path := [false, true, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t9
  (chartBranch_split (path := [false, true, false, false, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t4
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t0)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t23))

private theorem br_3 : chartBranch scheduled .shell true false [false, true, false, false, false, true] = true :=
  (chartBranch_split (path := [false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t5
  (chartBranch_split (path := [false, true, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, false, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t37
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t25)
  (chartBranch_split (path := [false, true, false, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t30))
  (chartBranch_split (path := [false, true, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t31)
  (chartBranch_split (path := [false, true, false, false, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t31
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t31))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t5)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t8)

private theorem br_4 : chartBranch scheduled .shell true false [false, true, false, false, true, false] = true :=
  (chartBranch_split (path := [false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t3
  (chartBranch_split (path := [false, true, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t1
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t2
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t58)
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t46
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t51))
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t51)
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t52
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t52)))
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t103)
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t101))
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t89
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t94)
  (chartBranch_split (path := [false, true, false, false, true, false, false, true, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t94
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t94)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t11))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t22))
  (chartBranch_split (path := [false, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t4
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t113)
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t100))
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t105
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t105)
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t105
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t106)))
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t0
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t26
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t29)
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t44))
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t43
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t42)
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t35))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t1)
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t99
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t102)
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t117))
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t116
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t115)
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t103
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t108)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t2)))
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t7
  (chartBranch_split (path := [false, true, false, false, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t1
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t2))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t5))

private theorem br_5 : chartBranch scheduled .shell true false [false, true, false, false, true, true] = true :=
  (chartBranch_split (path := [false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t6
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t1)
  (chartBranch_split (path := [false, true, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t1
  (chartBranch_split (path := [false, true, false, false, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, false, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, false, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t2
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t0)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t24)
  (chartBranch_split (path := [false, true, false, false, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, false, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t8
  (chartBranch_split (path := [false, true, false, false, true, true, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t0
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t5))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t17)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t13))

private theorem br_6 : chartBranch scheduled .shell true false [false, true, false, true, false, false] = true :=
  (chartBranch_split (path := [false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t39
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t38)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t26
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t31))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t31
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t31)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t32
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t32)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t75
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t75)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t76
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t76)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t77
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t77))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t78)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t93)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t96
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t95))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t94))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t47
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t47)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t48
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t48))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t48
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t49)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t49
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t50)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t42
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t42)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t43
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t43))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t44
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t44)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t47
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t59))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t64
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t52)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t57))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t58)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t58
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t58)))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t120)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t108
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t113))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t113
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t113)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t114)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t45
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t45)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t46
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t46))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t47
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t47)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t50
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t62)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t65
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t64))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t63))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t117
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t117)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t118
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t118))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t133)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t136
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t135)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t50
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t65)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t68
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t67)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t66
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t54))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t59)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t60)))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t143
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t131)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t17
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t17))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t17
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t18)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t18
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t18)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t52
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t53)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t54))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t54
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t69)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t72
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t71)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t70
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t58))))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t42)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t42
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t43))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t43
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t46)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t58
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t61)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t66
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t66)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t67
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t67
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t67)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t68
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t68))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t69
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t69)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t72
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t84)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t87
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t86))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t85)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t3))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t95
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t95)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t95
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t96))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t96
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t97)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t100)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t46
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t47)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t47
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t47))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t48
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t48)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t49
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t49))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t136
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t135)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t123
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t9))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t9
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t9)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t10
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t10)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t62
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t61)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t60
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t48))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t53)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t54))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t56)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t56
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t56))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t57)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t58)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t60
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t60)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t61
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t61))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t62
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t62)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, false, true, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t65
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t77))))))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t31
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t30)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t29
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t17)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t22
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t22))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t22))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t23
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t23)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t23
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t24)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t24
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t25))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t25)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t72
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t75
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t87)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t90
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t89)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t88
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t76))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t81)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t82))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t54
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t54)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t55))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t56
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t56)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t71)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t74
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t73))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t72)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t58
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t59)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t62))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t74
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t77)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t75))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t27
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t28)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t28
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t28
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t29)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t29
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t30))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t33)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t45
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t48)))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t79)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t66))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t71
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t71)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t71
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t72)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t60
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t65)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t65
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t65))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t66
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t66)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t66
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t67))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t68)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t68
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t68))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t69
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t69
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t69)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t70
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t70)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t71
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t71)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t72
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t72)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t73
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t73))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t74)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t74
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t77
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t89)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t92
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t91))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t90
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t78)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t83)))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t138
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t137)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t136
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t124))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t10
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t10)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t10
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t11)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t60
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t59)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t47
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t52))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t52
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t52)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t53))))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t114)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t115
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t115))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t118
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t130)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t133
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t132)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t73
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t73
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t73)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t74
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t74)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t75
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t75))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t90)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t93
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t92))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t91)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t79
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t84)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t3))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t32
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t37)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t37
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t37))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t38)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t39)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t125
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t126)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t126
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t129))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t141
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t144)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t143
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t142))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t67
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t68)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t68
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t71))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t86)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t84)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t74
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t86)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t89
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t88))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t87)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t75
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t80))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t80)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t81))))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t84)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t84
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t84))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t85)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t86
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t86)))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t131
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t119)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t124))
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t125)
  (chartBranch_split (path := [false, true, false, true, false, false, false, false, true, true, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t125
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t125)))))))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t19)
  (chartBranch_split (path := [false, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t92
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t93)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t93
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t96))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t108
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t111)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t110
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t109)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t74
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t74)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t75
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t75
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t75)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t76))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t77
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t77)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t92)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t95
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t94))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t93)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t72
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t77)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t77
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t77))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t78
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t78)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t79
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t79)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t80))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t82
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t87)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t87
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t87))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t88
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t88)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t88
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t89))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t7)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t7
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t7))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t8
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t8)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t8
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t9)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t82
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t82)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t83))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t84
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t84)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t87
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t99)))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t35
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t35)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t36
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t36))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t36
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t37)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t37
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t38)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t108
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t108)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t109))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t110)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t110
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t111))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t48
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t48)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t48
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t49))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t49
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t49)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t50
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t50))))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t61
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t62)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t62
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t62))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t63)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t64
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t64)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t39
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t40)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t40
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t43))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t58)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t56))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t3)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t0)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t51)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t54
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t66)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t69
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t68))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t67))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t60)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t60
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t60)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t119)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t120))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t120
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t121)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t124))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t82)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t82
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t83))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t86)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t98
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t101)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t12
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t12)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t12
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t13))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t13
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t14)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t14
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t17))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t129
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t15)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t15
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t15))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t16
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t16)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t16
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t17)))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t59)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t60
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t60))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t75)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t77)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t115)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t115
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t116))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t116
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t119)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t131
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t134)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t14
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t14)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t14
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t15))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t15
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t15)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t16
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t16)))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t122
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t110)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t115
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t115))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t115
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t116)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t116
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t116)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t97)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t98))
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t98
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t98)
  (chartBranch_split (path := [false, true, false, true, false, false, true, false, true, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t99
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t99))))))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t12
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t7
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t4
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t9
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t10)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t10
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t13))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t25
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t28)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t27
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t26
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t14)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, false, true, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t19
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t19))))))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t4
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t0)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t1
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t3
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t117
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t122)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t122
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t122))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t123
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t123)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t123
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t124))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t89
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t101)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t104
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t103))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t90)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t95
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t95)))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t95)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t98
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t97))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t96)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t84
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t89))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t89
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t89)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t90
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t90))))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t11
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t11)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t12
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t12))
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t13
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t13)
  (chartBranch_split (path := [false, true, false, true, false, false, true, true, true, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t16
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t28))))))))))

private theorem br_7 : chartBranch scheduled .shell true false [false, true, false, true, false, true] = true :=
  (chartBranch_split (path := [false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t5
  (chartBranch_split (path := [false, true, false, true, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t0
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t1)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t4))
  (chartBranch_split (path := [false, true, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t3
  (chartBranch_split (path := [false, true, false, true, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t2
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t0)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t22)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t9)
  (chartBranch_split (path := [false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t6
  (chartBranch_split (path := [false, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t4
  (chartBranch_split (path := [false, true, false, true, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, false, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t47
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t46)
  (chartBranch_split (path := [false, true, false, true, false, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t39))
  (chartBranch_split (path := [false, true, false, true, false, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t39
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t39)
  (chartBranch_split (path := [false, true, false, true, false, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t40
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t40))))))

private theorem br_8 : chartBranch scheduled .shell true false [false, true, false, true, true, false] = true :=
  (chartBranch_split (path := [false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t106
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t106)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t107))
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t108
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t108)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t111
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t123)))
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t95
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t83)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t88
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t88))
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t88
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t89)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t89
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t89)))
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t52
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t64)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t67
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t66))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t65)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t58))
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t58
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t58)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t59)))
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t130
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t16)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t16
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t16))
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t17
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t17)
  (chartBranch_split (path := [false, true, false, true, true, false, false, false, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t17
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t18)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t6))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t15)
  (chartBranch_split (path := [false, true, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t3
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t50
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t49)
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t48
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t36))
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t41)
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t42)))
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t115)
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t113))
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t101
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t106)
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t106
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t106)))
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t125)
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t125
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t128))
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t140
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t143)
  (chartBranch_split (path := [false, true, false, true, true, false, false, true, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t142
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t141)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t17))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t6))
  (chartBranch_split (path := [false, true, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t28
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t40)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t43
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t42))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t29)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t34)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t46
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t46)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t46
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t47))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t47
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t48)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t48
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t63)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t66
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t65))))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t99)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t87
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t92))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t92
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t92)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t93
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t93)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t95
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t96)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t96
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t96))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t97)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t98
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t98))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t44
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t49)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t49
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t49))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t50
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t50)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t50
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t51))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t123)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t111
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t116))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t116
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t116)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t117
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t117)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t93
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t94)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t94
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t95))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t95
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t98)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t110
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t113))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t101
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t113)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t116
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t115))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t102)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t107)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t27
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t27)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t27
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t28)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t28
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t29))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t29))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t32
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t44)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, false, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t47
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t46)))))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t20
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t10
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t11)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t11
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t12))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t12
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t15)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t27
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t30)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t101)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t88))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t93
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t93)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t93
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t94))))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t50)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t43))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t43
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t43)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t44
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t44)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t108)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t108
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t108))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t109)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t110
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t110)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t86)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t86
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t86))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t87
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t87)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t87
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t88))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t67
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t67)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t67
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t68))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t68
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t68)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t69
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t69))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t70)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t70
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t73
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t85)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t88
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t87))))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t45
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t33)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t38))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t39)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t39
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t39)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t65
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t68)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t83))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t82
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t81)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t69
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t74))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t44
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t44)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t45
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t45))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t48
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t60)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t62))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t61)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t49
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t54))))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t121)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t122))
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t122
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t122)
  (chartBranch_split (path := [false, true, false, true, true, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t123
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t123)))))
  (chartBranch_split (path := [false, true, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t29
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t28
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t16)
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t21
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t21)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t21
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t22))
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t22
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t22
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t23)
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t23
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t24)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t24
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t27)))
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t123
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t126)
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t138
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t141))
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t140
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t139)
  (chartBranch_split (path := [false, true, false, true, true, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t127
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t13))))))

private theorem br_9 : chartBranch scheduled .shell true false [false, true, false, true, true, true] = true :=
  (chartBranch_split (path := [false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t18
  (chartBranch_split (path := [false, true, false, true, true, true, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t7
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t1))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t6)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t22)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t11)
  (chartBranch_split (path := [false, true, false, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t4
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t9
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t9)
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t12
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t24))
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t27
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t26)
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t25
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t13)
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t18
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t18))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t18)))
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t40
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t52)
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t54))
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t41)
  (chartBranch_split (path := [false, true, false, true, true, true, false, true, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t46
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t46)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t8)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t21)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t12))
  (chartBranch_split (path := [false, true, false, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t93
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t98)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t98
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t98))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t99
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t99)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t99
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t100)))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t2
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t67
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t79)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t82
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t81))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t68)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t73
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t73)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t14)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t5
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t73
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t78)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t78))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t79
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t79)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t79
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t80)))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t40
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t41)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t42))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t42
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t45)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t60)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t8))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t10
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t10)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t11
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t11))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t14
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t26)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t29
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t28)))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t89
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t90)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t90
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t93))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t105
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t108)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t106))))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t90
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t90)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t91))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t94
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t106)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t108)))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t60)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t60
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t61))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t61
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t64)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t79)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t8)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t2
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t84
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t84)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t85))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t86)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t86
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t87)))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t44
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t45)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t45
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t46))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t46
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t49
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t61)
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t64
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t63)))
  (chartBranch_split (path := [false, true, false, true, true, true, true, false, true, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t62
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t50)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t17)))
  (chartBranch_split (path := [false, true, false, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t94
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t94)
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t95
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t95))
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t96
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t96)
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t99
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t111)))
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t23
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false, true, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false, true, false, false])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t109)
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t110))
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t110
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t110)
  (chartBranch_split (path := [false, true, false, true, true, true, true, true, true, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t111
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t111)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t13))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t25)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t5))))

private theorem br_10 : chartBranch scheduled .shell true false [true, false, false, false, true, false] = true :=
  (chartBranch_split (path := [true, false, false, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t34)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t35))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t35
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t36)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t36
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t39)))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t32
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t32)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t33
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t33))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t36
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t48)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t50))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t0)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t35)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t35
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t35))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t36
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t36)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t37
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t37)))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t25
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t26)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t26
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t27))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t27)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t42))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t45
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t44)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t43
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t31))))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t103)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t103
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t104))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t104
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t107)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t122)))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t40
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t40)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t41))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t44
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t56)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t59
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t58))))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t18
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t19)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t19
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t22))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t37)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t36
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, true, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t35
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t23)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, false, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t28
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t28)))))))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t77)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t65
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t70))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t70
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t70)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t71
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, true, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t71
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t71)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t72
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t72)))))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t114)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t114
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t114))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t115
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t115)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t115
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t116))))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t58
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t58)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t61
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t73))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t75)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t74
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t62))))))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t2
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t3
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t7))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t2)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t2
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t54)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t54
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t55))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t55
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t58
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t70)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t73
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t72)))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t71
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t59)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t5))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, false, false, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t81)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t84))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, false, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t96
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t99)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t98
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t97)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t4)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t87
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t90)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t105))
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t104
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t103)
  (chartBranch_split (path := [true, false, false, false, true, false, false, false, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t96)))))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t7)
  (chartBranch_split (path := [true, false, false, false, true, false, true])
  (chartBranch_split (path := [true, false, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t5
  (chartBranch_split (path := [true, false, false, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t21
  (chartBranch_split (path := [true, false, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [true, false, false, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [true, false, false, false, true, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t7
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t4)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t10)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t14)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t1))

private theorem br_11 : chartBranch scheduled .shell true false [true, false, false, true, true, false] = true :=
  (chartBranch_split (path := [true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t0
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t4)

private theorem br_12 : chartBranch scheduled .shell true false [true, true, false, false, false, false] = true :=
  (chartBranch_split (path := [true, true, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t28
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t29)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t29
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t29
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t30)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t31))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t31
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t34)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t46
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t49)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t61
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t61)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t61
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t62))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t62
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t63)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t66)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t134
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t122)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t8
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t8))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t8
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t9)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t9
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t9)))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t111)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t99
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t104))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t104
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t104)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t105
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t105)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t113
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t125)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t128
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t127))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t126
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t114)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t119))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t45)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t50
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t50))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t50
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t51)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t51)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t117
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t118)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t118
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t119))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t122)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t134
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t137)))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t73
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t73)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t88)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t90))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t89))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t77
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t82)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t82
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t82)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t13
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t13)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t14
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t14))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t14
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t15)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t15
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t16))))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t110
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t98)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t103
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t103))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t103
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t104)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t104
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t104)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t101
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t102)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t105))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t117
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t120)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t118)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t76)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t76
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t77))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t77
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t77)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t78
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t78))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t79)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t79
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t82
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t94)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t96))))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t90
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t91)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t92))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t92
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t95)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t110)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t105
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t106)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t106
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t107))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t110)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t122
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t125))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t48
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t47)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t35
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t40))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t40
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t40)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, false, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t41)))))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t12
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t13)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t13
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t13))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t14
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t14)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t15
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t15)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t73
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t74)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t74
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t74)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t75
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t75))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t76))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t76
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t79
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t91)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t94
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t93)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t92
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t80)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t63)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t64))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t64
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t64)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t65
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t65)))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t94
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t99)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t99
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t99))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t100)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t101))))))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t36
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t24)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t29
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t29))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t29)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t30))
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t30
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t31)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t31
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t32))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t32)
  (chartBranch_split (path := [true, true, false, false, false, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t35
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t47)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t23)
  (chartBranch_split (path := [true, true, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t54
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t54)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t55))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t56)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t56
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t57)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t111
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t114)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t126
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t129))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t128
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t127)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t115
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t120))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t0
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t90)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t90
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t90))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t91)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t92)))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t81)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t82
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t82))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t97)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t99))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t101)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t101
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t104))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t116
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t119)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t118
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t117)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t17
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t17)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t20
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t32))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t35
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t34)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t33
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t21)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t26
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t26))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t26)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t119
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t120)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t120
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t120))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t121)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t122
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t122)))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t100
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t100)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t103
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t115))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t118
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t117)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t116
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t104)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t52
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t52)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t53))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t56
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t68)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t71
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t70))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t69)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t62)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t108)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t96
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t101))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t101
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t101)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t102)))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t19
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t19)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t20
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t20))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t23
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t35)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t37)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t96
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t96)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t97))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t98)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, false, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t98
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t99)))))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t1
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t2)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t88
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t89)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t89
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t92))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t104
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t107)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t106
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t105))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t15
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t55)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t56))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t56
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t56)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t57
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t57)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t88
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t88)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t103))
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t106
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t105)
  (chartBranch_split (path := [true, true, false, false, false, false, true, false, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t104
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t92)))))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t3
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t66
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t20))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t0
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t39
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t42)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t40))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t28
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t33)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t33
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t33)))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t1
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t97
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t102)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t102))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t103
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t103)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t103
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t104)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t67
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t67)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t70
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t82))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t84)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t71))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t125
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t137)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t140
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t139))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t138
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t126)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t12
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t12)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t62
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t62)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t63))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t63
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t64)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t64
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t65))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t107)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t107
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t108))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t108
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t109)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, false, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t109
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t112)))))))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t10
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t5
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t19))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t4
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t1
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t2)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t16
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t1
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t116
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t117)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t117
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t120))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t132
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t135)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t134
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t133)))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t98
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t86)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t91))
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t91
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t92)
  (chartBranch_split (path := [true, true, false, false, false, false, true, true, true, true, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t92
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t92))))))))))

private theorem br_13 : chartBranch scheduled .shell true false [true, true, false, false, false, true] = true :=
  (chartBranch_split (path := [true, true, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t0
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t9)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t16)
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t16
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t19)
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t31
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t34))
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t33
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t32
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t20)
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t25
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t25)))
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t25
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t26)))
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t54)
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t52))
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t40
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t45)
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t45
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t45))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t15))
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t0
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t7
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t2)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t10)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t10)
  (chartBranch_split (path := [true, true, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t105
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t110)
  (chartBranch_split (path := [true, true, false, false, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t110
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t110))
  (chartBranch_split (path := [true, true, false, false, false, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t111
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t111)
  (chartBranch_split (path := [true, true, false, false, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t111
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t112)))
  (chartBranch_split (path := [true, true, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t7
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t6
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t86
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t74)
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t79
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t79))
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t79
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t80)
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t80
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t80))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t22))
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t12
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t8
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t41
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t40)
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t39
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t27))
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t32
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t32)
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t32
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t33)))
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t102
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t102)
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t103
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t103))
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t106
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t118)
  (chartBranch_split (path := [true, true, false, false, false, true, true, true, true, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t120)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t19)))))

private theorem br_14 : chartBranch scheduled .shell true false [true, true, false, false, true, false] = true :=
  (chartBranch_split (path := [true, true, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t85)
  (chartBranch_split (path := [true, true, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t86))
  (chartBranch_split (path := [true, true, false, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t86
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t86)
  (chartBranch_split (path := [true, true, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t87
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t87)))
  (chartBranch_split (path := [true, true, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t12
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t126
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t126)
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t127
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t127))
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t130
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t142)
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t145
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t144)))
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t133
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t132)
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t120
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t125))
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t125
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t125)
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t126
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t126))))
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t41)
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t56))
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t55
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t54)
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t42
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t47)))
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t36
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t36)
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t36
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t37))
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t37
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t37)
  (chartBranch_split (path := [true, true, false, false, true, false, true, false, false, false, true, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t38))))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t23)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t10)
  (chartBranch_split (path := [true, true, false, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t33
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t33)
  (chartBranch_split (path := [true, true, false, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t34
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t34))
  (chartBranch_split (path := [true, true, false, false, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t35
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t35)
  (chartBranch_split (path := [true, true, false, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t38
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t50)))))

private theorem br_15 : chartBranch scheduled .shell true false [true, true, false, false, true, true] = true :=
  (chartBranch_split (path := [true, true, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t10
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t66
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t69)
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t81
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t84))
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t82)
  (chartBranch_split (path := [true, true, false, false, true, true, false, false, false, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t70
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t75)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t2))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t8)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t20)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t7)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t6)
  (chartBranch_split (path := [true, true, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t0
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t83)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t83
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t84))
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t84
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t85)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t85
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t88))))
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t1
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t120
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t120)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t121))
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, true, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t121
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t122)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, false, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t122
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block013.t123)))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t21)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t11
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t126
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t125)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t112))
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t117
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t117)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, false, true, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t117
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t118))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t16))
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t0
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t64
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t64)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t64
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t65))
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false, false, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false, false, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t65
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t65)
  (chartBranch_split (path := [true, true, false, false, true, true, true, false, true, false, false, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t66
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t66))))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t11)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t20))
  (chartBranch_split (path := [true, true, false, false, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t11
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t106
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t111)
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t111
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t111))
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t112)
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, false, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block010.t112
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block011.t113)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t18))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t18)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t6)
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t9
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false, true, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false, true, false, false])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false, true, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t124
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t127)
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t126
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t125))
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false, true, false, true])
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false, true, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t113
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t118)
  (chartBranch_split (path := [true, true, false, false, true, true, true, true, true, false, false, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t118
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t118)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t17))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t26)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t5))))

private theorem br_16 : chartBranch scheduled .shell true false [true, true, false, true, false, false] = true :=
  (chartBranch_split (path := [true, true, false, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t5
  (chartBranch_split (path := [true, true, false, true, false, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t6
  (chartBranch_split (path := [true, true, false, true, false, false, true, true])
  (chartBranch_split (path := [true, true, false, true, false, false, true, true, false])
  (chartBranch_split (path := [true, true, false, true, false, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t19
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block009.t1)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t9)
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t24)))

private theorem br_17 : chartBranch scheduled .shell true false [true, true, false, true, false, true] = true :=
  (chartBranch_split (path := [true, true, false, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t16
  (chartBranch_split (path := [true, true, false, true, false, true, true])
  (chartBranch_split (path := [true, true, false, true, false, true, true, false])
  (chartBranch_split (path := [true, true, false, true, false, true, true, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t53
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t52)
  (chartBranch_split (path := [true, true, false, true, false, true, true, false, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t51
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block004.t39))
  (chartBranch_split (path := [true, true, false, true, false, true, true, true])
  (chartBranch_split (path := [true, true, false, true, false, true, true, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block005.t44
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block006.t44)
  (chartBranch_split (path := [true, true, false, true, false, true, true, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t44
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t45))))

theorem shell_true_false : chartRun scheduled .shell true false = true :=
  chartRun_of_chartBranch (chartBranch_split (path := [])
  (chartBranch_split (path := [false])
  (chartBranch_split (path := [false, false])
  (chartBranch_split (path := [false, false, false])
  (chartBranch_split (path := [false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t13
  (chartBranch_split (path := [false, false, false, false, true])
  br_0
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t9))
  (chartBranch_split (path := [false, false, false, true])
  (chartBranch_split (path := [false, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t4
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t8)
  (chartBranch_split (path := [false, false, false, true, true])
  br_1
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block012.t6)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block002.t6)
  (chartBranch_split (path := [false, true])
  (chartBranch_split (path := [false, true, false])
  (chartBranch_split (path := [false, true, false, false])
  (chartBranch_split (path := [false, true, false, false, false])
  br_2
  br_3)
  (chartBranch_split (path := [false, true, false, false, true])
  br_4
  br_5))
  (chartBranch_split (path := [false, true, false, true])
  (chartBranch_split (path := [false, true, false, true, false])
  br_6
  br_7)
  (chartBranch_split (path := [false, true, false, true, true])
  br_8
  br_9)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block007.t3))
  (chartBranch_split (path := [true])
  (chartBranch_split (path := [true, false])
  (chartBranch_split (path := [true, false, false])
  (chartBranch_split (path := [true, false, false, false])
  (chartBranch_split (path := [true, false, false, false, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block000.t3
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t6)
  (chartBranch_split (path := [true, false, false, false, true])
  br_10
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t3))
  (chartBranch_split (path := [true, false, false, true])
  (chartBranch_split (path := [true, false, false, true, false])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block008.t5
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block003.t13)
  (chartBranch_split (path := [true, false, false, true, true])
  br_11
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t24)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t25)
  (chartBranch_split (path := [true, true])
  (chartBranch_split (path := [true, true, false])
  (chartBranch_split (path := [true, true, false, false])
  (chartBranch_split (path := [true, true, false, false, false])
  br_12
  br_13)
  (chartBranch_split (path := [true, true, false, false, true])
  br_14
  br_15))
  (chartBranch_split (path := [true, true, false, true])
  (chartBranch_split (path := [true, true, false, true, false])
  br_16
  br_17)
  (chartBranch_split (path := [true, true, false, true, true])
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block001.t5
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block015.t3)))
  ShellTrueFalseBlocks.Classification.SeventeenEleven.Domain.Block014.t4)))

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
