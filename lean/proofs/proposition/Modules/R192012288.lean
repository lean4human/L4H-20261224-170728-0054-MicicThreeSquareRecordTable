import FastRange
namespace Micic.Center
theorem ok192012288p0 : check 192012288 448 896 12288 23822 204 5 1841152 = true := by decide +kernel
theorem ok192012288p1 : check 192012289 448 896 12288 23823 204 8 1841152 = true := by decide +kernel
theorem win192012288 : region 192012288 195694592 :=
  spanOK (base:=155189248) (k:=192012288) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok192012288p0 ok192012288p1
end Micic.Center
