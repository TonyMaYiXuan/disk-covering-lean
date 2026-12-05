module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Pool.Blocks00
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Pool.Blocks01
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Pool.Blocks02
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Pool.Blocks03
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Pool.Blocks04
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Pool.Blocks05

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.Physical

def pool : Array Route := (PoolGroup00.packed000.val.rows ++ PoolGroup00.packed001.val.rows ++ PoolGroup00.packed002.val.rows ++ PoolGroup00.packed003.val.rows ++ PoolGroup00.packed004.val.rows ++ PoolGroup00.packed005.val.rows ++ PoolGroup00.packed006.val.rows ++ PoolGroup00.packed007.val.rows ++ PoolGroup00.packed008.val.rows ++ PoolGroup00.packed009.val.rows ++ PoolGroup00.packed010.val.rows ++ PoolGroup00.packed011.val.rows ++ PoolGroup01.packed012.val.rows ++ PoolGroup01.packed013.val.rows ++ PoolGroup01.packed014.val.rows ++ PoolGroup01.packed015.val.rows ++ PoolGroup01.packed016.val.rows ++ PoolGroup01.packed017.val.rows ++ PoolGroup01.packed018.val.rows ++ PoolGroup01.packed019.val.rows ++ PoolGroup01.packed020.val.rows ++ PoolGroup01.packed021.val.rows ++ PoolGroup01.packed022.val.rows ++ PoolGroup01.packed023.val.rows ++ PoolGroup02.packed024.val.rows ++ PoolGroup02.packed025.val.rows ++ PoolGroup02.packed026.val.rows ++ PoolGroup02.packed027.val.rows ++ PoolGroup02.packed028.val.rows ++ PoolGroup02.packed029.val.rows ++ PoolGroup02.packed030.val.rows ++ PoolGroup02.packed031.val.rows ++ PoolGroup02.packed032.val.rows ++ PoolGroup02.packed033.val.rows ++ PoolGroup02.packed034.val.rows ++ PoolGroup02.packed035.val.rows ++ PoolGroup03.packed036.val.rows ++ PoolGroup03.packed037.val.rows ++ PoolGroup03.packed038.val.rows ++ PoolGroup03.packed039.val.rows ++ PoolGroup03.packed040.val.rows ++ PoolGroup03.packed041.val.rows ++ PoolGroup03.packed042.val.rows ++ PoolGroup03.packed043.val.rows ++ PoolGroup03.packed044.val.rows ++ PoolGroup03.packed045.val.rows ++ PoolGroup03.packed046.val.rows ++ PoolGroup04.packed047.val.rows ++ PoolGroup04.packed048.val.rows ++ PoolGroup04.packed049.val.rows ++ PoolGroup04.packed050.val.rows ++ PoolGroup04.packed051.val.rows ++ PoolGroup04.packed052.val.rows ++ PoolGroup04.packed053.val.rows ++ PoolGroup04.packed054.val.rows ++ PoolGroup04.packed055.val.rows ++ PoolGroup04.packed056.val.rows ++ PoolGroup04.packed057.val.rows ++ PoolGroup05.packed058.val.rows ++ PoolGroup05.packed059.val.rows ++ PoolGroup05.packed060.val.rows ++ PoolGroup05.packed061.val.rows ++ PoolGroup05.packed062.val.rows ++ PoolGroup05.packed063.val.rows ++ PoolGroup05.packed064.val.rows ++ PoolGroup05.packed065.val.rows ++ PoolGroup05.packed066.val.rows ++ PoolGroup05.packed067.val.rows ++ PoolGroup05.packed068.val.rows).toArray

end DiskCovering.N27.Posterior.PathCycle.Physical
