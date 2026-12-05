module

public import DiskCovering.N27.Lower.B17.Area17.BalancedPart05Check
public import DiskCovering.N27.Lower.B17.Area17.BalancedWheel

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.BalancedPart05

open BalancedPart05Data BalancedPart05Check

def cases := Balanced.collectCases [
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block0 checked0,
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block1 checked1,
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block2 checked2,
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block3 checked3,
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block4 checked4,
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block5 checked5,
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block6 checked6,
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block7 checked7,
  Balanced.casesChecked BalancedRoute.rules BalancedWheel.paid block8 checked8]

end DiskCovering.N27.Classification.Area17.BalancedPart05
