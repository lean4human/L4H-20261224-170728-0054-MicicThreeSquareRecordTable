import FastRange
namespace Micic.Center
theorem ok150118400p0 : check 150118400 400 800 9216 21060 203 5 1725440 = true := by decide +kernel
theorem ok150118400p1 : check 150118401 400 800 9216 21061 202 8 1725440 = true := by decide +kernel
theorem win150118400 : region 150118400 153569280 :=
  spanOK (base:=136314880) (k:=150118400) (len:=1725440)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok150118400p0 ok150118400p1
end Micic.Center
