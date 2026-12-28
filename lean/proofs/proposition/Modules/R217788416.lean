import FastRange
namespace Micic.Center
theorem ok217788416p0 : check 217788416 448 896 12288 25394 192 5 1841152 = true := by decide +kernel
theorem ok217788416p1 : check 217788417 448 896 12288 25393 192 8 1841152 = true := by decide +kernel
theorem win217788416 : region 217788416 221470720 :=
  spanOK (base:=155189248) (k:=217788416) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok217788416p0 ok217788416p1
end Micic.Center
