import FastRange
namespace Micic.Center
theorem ok88900096p0 : check 88900096 384 768 8192 16138 207 5 1210624 = true := by decide +kernel
theorem ok88900096p1 : check 88900097 384 768 8192 16139 207 8 1210624 = true := by decide +kernel
theorem win88900096 : region 88900096 91321344 :=
  spanOK (base:=67108864) (k:=88900096) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok88900096p0 ok88900096p1
end Micic.Center
