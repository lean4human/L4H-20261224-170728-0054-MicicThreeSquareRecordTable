import FastRange
namespace Micic.Center
theorem ok214106112p0 : check 214106112 448 896 12288 25176 193 5 1841152 = true := by decide +kernel
theorem ok214106112p1 : check 214106113 448 896 12288 25175 194 8 1841152 = true := by decide +kernel
theorem win214106112 : region 214106112 217788416 :=
  spanOK (base:=155189248) (k:=214106112) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok214106112p0 ok214106112p1
end Micic.Center
