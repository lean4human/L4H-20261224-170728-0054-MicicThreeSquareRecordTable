import FastRange
namespace Micic.Center
theorem ok169918464p0 : check 169918464 448 896 12288 22388 217 5 1841152 = true := by decide +kernel
theorem ok169918464p1 : check 169918465 448 896 12288 22389 217 8 1841152 = true := by decide +kernel
theorem win169918464 : region 169918464 173600768 :=
  spanOK (base:=155189248) (k:=169918464) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok169918464p0 ok169918464p1
end Micic.Center
