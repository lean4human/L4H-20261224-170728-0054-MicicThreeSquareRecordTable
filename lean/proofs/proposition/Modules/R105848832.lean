import FastRange
namespace Micic.Center
theorem ok105848832p0 : check 105848832 384 768 8192 17644 190 5 1210624 = true := by decide +kernel
theorem ok105848832p1 : check 105848833 384 768 8192 17643 190 8 1210624 = true := by decide +kernel
theorem win105848832 : region 105848832 108270080 :=
  spanOK (base:=67108864) (k:=105848832) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok105848832p0 ok105848832p1
end Micic.Center
