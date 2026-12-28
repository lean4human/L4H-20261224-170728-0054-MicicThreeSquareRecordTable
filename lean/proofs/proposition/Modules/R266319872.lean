import FastRange
namespace Micic.Center
theorem ok266319872p0 : check 266319872 464 928 14336 28104 137 5 1057792 = true := by decide +kernel
theorem ok266319872p1 : check 266319873 464 928 14336 28103 138 8 1057792 = true := by decide +kernel
theorem win266319872 : region 266319872 268435456 :=
  spanOK (base:=243269632) (k:=266319872) (len:=1057792)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok266319872p0 ok266319872p1
end Micic.Center
