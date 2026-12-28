import FastRange
namespace Micic.Center
theorem ok153569280p0 : check 153569280 400 800 9216 21304 137 5 809984 = true := by decide +kernel
theorem ok153569280p1 : check 153569281 400 800 9216 21305 137 8 809984 = true := by decide +kernel
theorem win153569280 : region 153569280 155189248 :=
  spanOK (base:=136314880) (k:=153569280) (len:=809984)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok153569280p0 ok153569280p1
end Micic.Center
