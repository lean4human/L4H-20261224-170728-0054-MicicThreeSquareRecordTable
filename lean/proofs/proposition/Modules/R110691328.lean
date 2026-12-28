import FastRange
namespace Micic.Center
theorem ok110691328p0 : check 110691328 384 768 8192 18050 186 5 1210624 = true := by decide +kernel
theorem ok110691328p1 : check 110691329 384 768 8192 18051 186 8 1210624 = true := by decide +kernel
theorem win110691328 : region 110691328 113112576 :=
  spanOK (base:=67108864) (k:=110691328) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok110691328p0 ok110691328p1
end Micic.Center
