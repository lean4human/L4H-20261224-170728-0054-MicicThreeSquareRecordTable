import FastRange
namespace Micic.Center
theorem ok119846400p0 : check 119846400 400 800 8704 18782 216 5 1596160 = true := by decide +kernel
theorem ok119846400p1 : check 119846401 400 800 8704 18781 216 8 1596160 = true := by decide +kernel
theorem win119846400 : region 119846400 123038720 :=
  spanOK (base:=116654080) (k:=119846400) (len:=1596160)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok119846400p0 ok119846400p1
end Micic.Center
