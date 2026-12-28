import FiniteLists

/-! Reproducible calculations using the verified functions. This file is
a test driver and supplies no premises to the proofs. -/

open First.Sizes

#eval schedule (fun _ => [0,0])
#eval schedule (fun _ => [3,2,2,0])
#eval schedule mixed
#eval DP.count mixed 18
#eval DP.count wide 60
