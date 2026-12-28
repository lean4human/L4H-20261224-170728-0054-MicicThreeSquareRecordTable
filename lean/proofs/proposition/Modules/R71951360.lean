import FastRange
namespace Micic.Center
theorem ok71951360p0 : check 71951360 384 768 8192 14478 230 5 1210624 = true := by decide +kernel
theorem ok71951360p1 : check 71951361 384 768 8192 14477 231 8 1210624 = true := by decide +kernel
theorem win71951360 : region 71951360 74372608 :=
  spanOK (base:=67108864) (k:=71951360) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok71951360p0 ok71951360p1
end Micic.Center
