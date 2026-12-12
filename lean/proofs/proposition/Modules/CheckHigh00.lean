import Compose

open SunNegEleven

theorem SunNegEleven.High_1 : checkRange (fun i => 3349673 / i) 1 1 = true := by
  decide +kernel

theorem SunNegEleven.High_2 : checkRange (fun i => 3349673 / i) 2 2 = true := by
  decide +kernel

theorem SunNegEleven.High_4 : checkRange (fun i => 3349673 / i) 4 2 = true := by
  decide +kernel

theorem SunNegEleven.High_6 : checkRange (fun i => 3349673 / i) 6 3 = true := by
  decide +kernel

theorem SunNegEleven.High_9 : checkRange (fun i => 3349673 / i) 9 4 = true := by
  decide +kernel

theorem SunNegEleven.High_13 : checkRange (fun i => 3349673 / i) 13 5 = true := by
  decide +kernel

theorem SunNegEleven.High_18 : checkRange (fun i => 3349673 / i) 18 5 = true := by
  decide +kernel

theorem SunNegEleven.High_23 : checkRange (fun i => 3349673 / i) 23 6 = true := by
  decide +kernel
