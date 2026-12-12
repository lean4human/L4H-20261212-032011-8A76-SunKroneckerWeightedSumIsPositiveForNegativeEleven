import CertificateStep

open Finset SunNegEleven

def SunNegEleven.inCertificate (n : ℕ) : Prop :=
  n ≤ 1830 ∨ ∃ j : Fin 1830, n = 3349673 / (j.val + 1)

theorem SunNegEleven.quotient_inCertificate (d : ℕ) (hd : 0 < d) :
    inCertificate (3349673 / d) := by
  by_cases h : d ≤ 1830
  · right
    exact ⟨⟨d - 1, by omega⟩, by rw [show d - 1 + 1 = d by omega]⟩
  · left
    exact (Nat.div_le_div_left (by omega : 1831 ≤ d) (by decide : 0 < 1831)).trans
      (by decide : 3349673 / 1831 ≤ 1830)

theorem SunNegEleven.inCertificate_div {n k : ℕ} (hn : inCertificate n) (hk : 0 < k) :
    inCertificate (n/k) := by
  obtain h | ⟨j, hj⟩ := hn
  · exact Or.inl ((Nat.div_le_self _ _).trans h)
  · rw [hj, Nat.div_div_eq_div_mul]
    exact quotient_inCertificate _ (Nat.mul_pos (by omega) hk)

theorem SunNegEleven.certificateStep_congr {u v : ℕ → ℤ} {n : ℕ}
    (hn : 0 < n) (hd : inCertificate n)
    (h : ∀ m < n, inCertificate m → u m = v m) :
    certificateStep u n = certificateStep v n := by
  have h₁ (w : ℕ → ℤ) := sumFrom_eq (fun k => character k * w (n / k)) 1 n.sqrt
  have h₂ (w : ℕ → ℤ) := sumFrom_eq
    (fun q => (characterPrefix (n/q) - characterPrefix (max n.sqrt (n/(q+1)))) * w q)
    0 (n/(n.sqrt+1))
  simp only [Nat.sub_zero] at h₂
  simp only [certificateStep, h₁, h₂]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Ioc.mp hk).1
    rw [h _ (Nat.div_lt_self hn hk') (inCertificate_div hd (by omega))]
  · apply sum_congr rfl
    intro q hq
    have hq' := (mem_Ioc.mp hq).2
    have hsmall : n / (n.sqrt + 1) ≤ n.sqrt :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_succ_sqrt n))
    have hqpos := (mem_Ioc.mp hq).1
    have hroot : n.sqrt ≤ 1830 := by
      have hbound : n ≤ 3349673 := by
        obtain h | ⟨j, hj⟩ := hd
        · omega
        · exact hj.le.trans (Nat.div_le_self _ _)
      exact (Nat.sqrt_le_sqrt hbound).trans (by decide +kernel : Nat.sqrt 3349673 ≤ 1830)
    rw [h q (hq'.trans_lt (Nat.div_lt_self hn (by omega)))
      (Or.inl (hq'.trans (hsmall.trans hroot)))]

theorem SunNegEleven.weightSum_eq_certificate
    (checked : ∀ n, 0 < n → inCertificate n → certificate n = certificateStep certificate n)
    (n : ℕ) (hn : inCertificate n) : weightSum n = certificate n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · decide
    · rw [weightSum_step n hp, checked n hp hn]
      exact certificateStep_congr hp hn ih
