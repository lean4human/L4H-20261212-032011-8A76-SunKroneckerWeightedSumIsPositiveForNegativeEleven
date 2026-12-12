import Correctness
open SunNegEleven Finset

def SunNegEleven.checkRange (f : ℕ → ℕ) (a len : ℕ) : Bool :=
  (List.range' a len).all fun i => certificate (f i) == certificateStep certificate (f i)

theorem SunNegEleven.checkRange_at {f : ℕ → ℕ} {a len i : ℕ} (h : checkRange f a len = true)
    (hi : a ≤ i) (hil : i < a + len) :
    certificate (f i) = certificateStep certificate (f i) := by
  apply eq_of_beq
  apply List.all_eq_true.mp h
  exact List.mem_range'_1.mpr ⟨hi, hil⟩

theorem SunNegEleven.witness
    (checked : ∀ n, 0 < n → inCertificate n → certificate n = certificateStep certificate n) :
    (∑ n ∈ Icc 1 3349673, (-1 : ℤ) ^ (n + ArithmeticFunction.cardFactors n) * character n) = 0 := by
  rw [weighted_sum_eq]
  change 2 * weightSum (3349673 / 2) - weightSum 3349673 = 0
  have hd : inCertificate 3349673 := by
    convert quotient_inCertificate 1 (by decide) using 1
  rw [weightSum_eq_certificate checked _ (inCertificate_div hd (by decide : 0 < 2)),
    weightSum_eq_certificate checked _ hd]
  decide +kernel

theorem SunNegEleven.checkRange_append {f : ℕ → ℕ} {a m n : ℕ}
    (hm : checkRange f a m = true) (hn : checkRange f (a + m) n = true) :
    checkRange f a (m + n) = true := by
  unfold checkRange at hm hn ⊢
  rw [← List.range'_append_1, List.all_append, hm, hn]
  rfl
