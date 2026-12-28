import FastRange
namespace Micic.Center
theorem ok184647680p0 : check 184647680 448 896 12288 23354 208 5 1841152 = true := by decide +kernel
theorem ok184647680p1 : check 184647681 448 896 12288 23355 208 8 1841152 = true := by decide +kernel
theorem win184647680 : region 184647680 188329984 :=
  spanOK (base:=155189248) (k:=184647680) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok184647680p0 ok184647680p1
end Micic.Center
