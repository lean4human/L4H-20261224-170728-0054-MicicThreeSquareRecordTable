import FastRange
namespace Micic.Center
theorem ok84057600p0 : check 84057600 384 768 8192 15682 213 5 1210624 = true := by decide +kernel
theorem ok84057600p1 : check 84057601 384 768 8192 15681 214 8 1210624 = true := by decide +kernel
theorem win84057600 : region 84057600 86478848 :=
  spanOK (base:=67108864) (k:=84057600) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok84057600p0 ok84057600p1
end Micic.Center
