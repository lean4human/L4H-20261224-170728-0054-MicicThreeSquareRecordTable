import FastRange
namespace Micic.Center
theorem ok108270080p0 : check 108270080 384 768 8192 17848 188 5 1210624 = true := by decide +kernel
theorem ok108270080p1 : check 108270081 384 768 8192 17847 188 8 1210624 = true := by decide +kernel
theorem win108270080 : region 108270080 110691328 :=
  spanOK (base:=67108864) (k:=108270080) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok108270080p0 ok108270080p1
end Micic.Center
