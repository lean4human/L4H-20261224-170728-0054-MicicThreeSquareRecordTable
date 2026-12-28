import FastRange
namespace Micic.Center
theorem ok81636352p0 : check 81636352 384 768 8192 15448 216 5 1210624 = true := by decide +kernel
theorem ok81636352p1 : check 81636353 384 768 8192 15449 216 8 1210624 = true := by decide +kernel
theorem win81636352 : region 81636352 84057600 :=
  spanOK (base:=67108864) (k:=81636352) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok81636352p0 ok81636352p1
end Micic.Center
