import FastRange
namespace Micic.Center
theorem ok74372608p0 : check 74372608 384 768 8192 14726 227 5 1210624 = true := by decide +kernel
theorem ok74372608p1 : check 74372609 384 768 8192 14727 226 8 1210624 = true := by decide +kernel
theorem win74372608 : region 74372608 76793856 :=
  spanOK (base:=67108864) (k:=74372608) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok74372608p0 ok74372608p1
end Micic.Center
