import FastRange
namespace Micic.Center
theorem ok63122432p0 : check 63122432 336 672 7168 13586 213 5 1152512 = true := by decide +kernel
theorem ok63122432p1 : check 63122433 336 672 7168 13585 213 8 1152512 = true := by decide +kernel
theorem win63122432 : region 63122432 65427456 :=
  spanOK (base:=60817408) (k:=63122432) (len:=1152512)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok63122432p0 ok63122432p1
end Micic.Center
