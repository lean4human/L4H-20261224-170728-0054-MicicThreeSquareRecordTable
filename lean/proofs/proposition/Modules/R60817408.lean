import FastRange
namespace Micic.Center
theorem ok60817408p0 : check 60817408 336 672 7168 13328 217 5 1152512 = true := by decide +kernel
theorem ok60817408p1 : check 60817409 336 672 7168 13329 217 8 1152512 = true := by decide +kernel
theorem win60817408 : region 60817408 63122432 :=
  spanOK (base:=60817408) (k:=60817408) (len:=1152512)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok60817408p0 ok60817408p1
end Micic.Center
