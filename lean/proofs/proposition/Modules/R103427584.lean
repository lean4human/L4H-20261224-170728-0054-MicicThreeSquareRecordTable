import FastRange
namespace Micic.Center
theorem ok103427584p0 : check 103427584 384 768 8192 17436 192 5 1210624 = true := by decide +kernel
theorem ok103427584p1 : check 103427585 384 768 8192 17437 192 8 1210624 = true := by decide +kernel
theorem win103427584 : region 103427584 105848832 :=
  spanOK (base:=67108864) (k:=103427584) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok103427584p0 ok103427584p1
end Micic.Center
