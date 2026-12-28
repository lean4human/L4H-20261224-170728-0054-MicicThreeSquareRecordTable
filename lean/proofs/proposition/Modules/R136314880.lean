import FastRange
namespace Micic.Center
theorem ok136314880p0 : check 136314880 400 800 9216 20054 212 5 1725440 = true := by decide +kernel
theorem ok136314880p1 : check 136314881 400 800 9216 20053 212 8 1725440 = true := by decide +kernel
theorem win136314880 : region 136314880 139765760 :=
  spanOK (base:=136314880) (k:=136314880) (len:=1725440)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok136314880p0 ok136314880p1
end Micic.Center
