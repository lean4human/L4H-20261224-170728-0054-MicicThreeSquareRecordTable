import FastRange
namespace Micic.Center
theorem ok166236160p0 : check 166236160 448 896 12288 22140 219 5 1841152 = true := by decide +kernel
theorem ok166236160p1 : check 166236161 448 896 12288 22141 219 8 1841152 = true := by decide +kernel
theorem win166236160 : region 166236160 169918464 :=
  spanOK (base:=155189248) (k:=166236160) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok166236160p0 ok166236160p1
end Micic.Center
