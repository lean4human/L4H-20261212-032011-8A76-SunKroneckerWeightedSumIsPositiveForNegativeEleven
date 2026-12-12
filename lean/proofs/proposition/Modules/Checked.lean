import CheckLow00
import CheckLow01
import CheckLow02
import CheckHigh00
import CheckHigh01
import CheckHigh02
import CheckHigh03
import CheckHigh04
import CheckHigh05
import CheckHigh06
import CheckHigh07
import CheckHigh08

open SunNegEleven

theorem SunNegEleven.allSmall : checkRange (fun i => i) 1 1830 = true :=
  (checkRange_append (checkRange_append (checkRange_append (checkRange_append Low_1 Low_242) (checkRange_append Low_382 (checkRange_append Low_499 Low_603))) (checkRange_append (checkRange_append Low_698 (checkRange_append Low_787 Low_871)) (checkRange_append Low_951 (checkRange_append Low_1028 Low_1102)))) (checkRange_append (checkRange_append (checkRange_append Low_1174 Low_1244) (checkRange_append Low_1312 (checkRange_append Low_1378 Low_1442))) (checkRange_append (checkRange_append Low_1505 (checkRange_append Low_1566 Low_1626)) (checkRange_append Low_1685 (checkRange_append Low_1743 Low_1800)))))

theorem SunNegEleven.allQuotients : checkRange (fun i => 3349673 / i) 1 1830 = true :=
  (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_1 High_2) (checkRange_append High_4 High_6)) (checkRange_append (checkRange_append High_9 High_13) (checkRange_append High_18 High_23))) (checkRange_append (checkRange_append (checkRange_append High_29 High_36) (checkRange_append High_44 High_53)) (checkRange_append (checkRange_append High_62 High_72) (checkRange_append High_83 High_95)))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_108 High_122) (checkRange_append High_136 High_151)) (checkRange_append (checkRange_append High_167 High_184) (checkRange_append High_202 High_221))) (checkRange_append (checkRange_append (checkRange_append High_240 High_260) (checkRange_append High_281 High_303)) (checkRange_append (checkRange_append High_326 High_350) (checkRange_append High_375 (checkRange_append High_400 High_426)))))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_453 High_481) (checkRange_append High_510 High_540)) (checkRange_append (checkRange_append High_571 High_602) (checkRange_append High_634 High_667))) (checkRange_append (checkRange_append (checkRange_append High_701 High_736) (checkRange_append High_772 High_809)) (checkRange_append (checkRange_append High_847 High_885) (checkRange_append High_924 High_964)))) (checkRange_append (checkRange_append (checkRange_append (checkRange_append High_1005 High_1047) (checkRange_append High_1090 High_1134)) (checkRange_append (checkRange_append High_1179 High_1224) (checkRange_append High_1270 High_1317))) (checkRange_append (checkRange_append (checkRange_append High_1365 High_1414) (checkRange_append High_1464 High_1515)) (checkRange_append (checkRange_append High_1567 High_1619) (checkRange_append High_1672 (checkRange_append High_1726 High_1781)))))))

theorem SunNegEleven.checked (n : ℕ) (hp : 0 < n) (h : inCertificate n) :
    certificate n = certificateStep certificate n := by
  obtain h | ⟨j, hj⟩ := h
  · exact checkRange_at allSmall hp (by omega)
  · rw [hj]
    exact checkRange_at allQuotients (by omega) (by omega)
