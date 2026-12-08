import Mathlib
open NumberField Ideal
namespace GoldenDedekind
variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

section helpers
variable {K}
open UniqueFactorizationMonoid

omit [NumberField K] in
private lemma sup_eq_top_of_natCast_mem {I J : Ideal (𝓞 K)} {m n : ℕ} (h : m.Coprime n)
    (hm : (m : 𝓞 K) ∈ I) (hn : (n : 𝓞 K) ∈ J) : I ⊔ J = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * (m : 𝓞 K) + (v : 𝓞 K) * (n : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) huv
    push_cast at this
    exact this.symm
  rw [h1]
  exact Submodule.add_mem_sup (I.mul_mem_left _ hm) (J.mul_mem_left _ hn)

private lemma absNorm_dvd_pow_of_natCast_mem {I : Ideal (𝓞 K)} {m : ℕ} (hm : (m : 𝓞 K) ∈ I) :
    absNorm I ∣ m ^ Module.finrank ℤ (𝓞 K) := by
  have h1 : span {(m : 𝓞 K)} ≤ I := (span_singleton_le_iff_mem I).mpr hm
  have h2 := absNorm_dvd_absNorm_of_le h1
  have h3 : (m : 𝓞 K) = algebraMap ℤ (𝓞 K) (m : ℤ) := by simp
  rw [absNorm_span_singleton, h3, Algebra.norm_algebraMap, Int.natAbs_pow] at h2
  simpa using h2

private lemma nat_aux {a b m n d : ℕ} (h : m.Coprime n) (hm : 0 < m) (hn : 0 < n)
    (ha : a ∣ m ^ d) (hb : b ∣ n ^ d) (hab : a * b = m * n) : a = m ∧ b = n := by
  have ha' : a ∣ m := by
    have hc : a.Coprime n := Nat.Coprime.coprime_dvd_left ha (h.pow_left d)
    exact hc.dvd_of_dvd_mul_right (hab ▸ Dvd.intro _ rfl)
  have hb' : b ∣ n := by
    have hc : b.Coprime m := Nat.Coprime.coprime_dvd_left hb (h.symm.pow_left d)
    exact hc.dvd_of_dvd_mul_left (hab ▸ Dvd.intro_left _ rfl)
  have h1 := Nat.le_of_dvd hm ha'
  have h2 := Nat.le_of_dvd hn hb'
  have e1 : a = m := by
    rcases h1.lt_or_eq with hlt | he
    · exfalso
      have := Nat.mul_le_mul_left a h2
      have := Nat.mul_lt_mul_of_pos_right hlt hn
      omega
    · exact he
  subst e1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hm hab⟩

private lemma exists_factor {I : Ideal (𝓞 K)} {m n : ℕ} (h : m.Coprime n) (hm : 0 < m)
    (hn : 0 < n) (hI : absNorm I = m * n) :
    ∃ I₁ I₂ : Ideal (𝓞 K), absNorm I₁ = m ∧ absNorm I₂ = n ∧ I₁ * I₂ = I := by
  have hmn : (m : 𝓞 K) * (n : 𝓞 K) ∈ I := by
    have := absNorm_mem I
    rw [hI] at this
    simpa using this
  have m1 : (m : 𝓞 K) ∈ I ⊔ span {(m : 𝓞 K)} :=
    Ideal.mem_sup_right (mem_span_singleton_self _)
  have n2 : (n : 𝓞 K) ∈ I ⊔ span {(n : 𝓞 K)} :=
    Ideal.mem_sup_right (mem_span_singleton_self _)
  have hcop := sup_eq_top_of_natCast_mem h m1 n2
  have hprod : (I ⊔ span {(m : 𝓞 K)}) * (I ⊔ span {(n : 𝓞 K)}) = I := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro r hr s hs
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.mp hs
      obtain ⟨x, rfl⟩ := mem_span_singleton'.mp hb
      obtain ⟨y, rfl⟩ := mem_span_singleton'.mp he
      have e1 : (a + x * (m : 𝓞 K)) * (c + y * (n : 𝓞 K)) =
          a * (c + y * n) + x * m * c + x * y * ((m : 𝓞 K) * n) := by ring
      rw [e1]
      exact I.add_mem (I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hc))
        (I.mul_mem_left _ hmn)
    · rw [Ideal.mul_eq_inf_of_coprime hcop]
      exact le_inf le_sup_left le_sup_left
  have := nat_aux h hm hn (absNorm_dvd_pow_of_natCast_mem m1)
    (absNorm_dvd_pow_of_natCast_mem n2) (by rw [← map_mul, hprod, hI])
  exact ⟨_, _, this.1, this.2, hprod⟩

private lemma mem_primesOver_of_mem_normalizedFactors {p : ℕ} (hp : p.Prime)
    {I Q : Ideal (𝓞 K)} {k : ℕ} (hI : absNorm I = p ^ k) (hQ : Q ∈ normalizedFactors I) :
    Q ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := by
  have hQp : Q.IsPrime := isPrime_of_prime (prime_of_normalized_factor Q hQ)
  have hle : I ≤ Q := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hQ)
  have hpk : (p : 𝓞 K) ^ k ∈ Q := by
    have := hle (absNorm_mem I)
    rw [hI] at this
    simpa using this
  have hpQ : (p : 𝓞 K) ∈ Q := hQp.mem_of_pow_mem k hpk
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hQp, ⟨?_⟩⟩
  refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p) IsPrime.ne_top' ?_
  rw [span_le, Set.singleton_subset_iff]
  simpa [Ideal.under_def] using hpQ

private lemma pow_mul_pow_ne {P₁ P₂ : Ideal (𝓞 K)} (pr₁ : Prime P₁) (pr₂ : Prime P₂)
    (hne : P₁ ≠ P₂) {a a' : ℕ} (b b' : ℕ) (h : a < a') :
    P₁ ^ a * P₂ ^ b ≠ P₁ ^ a' * P₂ ^ b' := by
  intro e
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
  have e2 : P₁ ^ (a + c + 1) * P₂ ^ b' = P₁ ^ a * (P₁ ^ c * (P₁ * P₂ ^ b')) := by ring
  rw [e2] at e
  have e' := mul_left_cancel₀ (pow_ne_zero a pr₁.ne_zero) e
  have hd : P₁ ∣ P₂ := by
    apply pr₁.dvd_of_dvd_pow (n := b)
    rw [e']
    exact (dvd_mul_right _ _).mul_left _
  exact hne (associated_iff_eq.mp (pr₁.associated_of_dvd pr₂ hd))

end helpers

theorem idealCount_one : idealCount K 1 = 1 := by
  rw [idealCount, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext
    ((absNorm_eq_one_iff.mp a.2).trans (absNorm_eq_one_iff.mp b.2).symm)⟩,
    ⟨⟨⊤, absNorm_top⟩⟩⟩

theorem idealCount_mul {m n : ℕ} (h : m.Coprime n) :
    idealCount K (m * n) = idealCount K m * idealCount K n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h
    subst h
    simp [idealCount_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h
    subst h
    simp [idealCount_one]
  unfold idealCount
  rw [← Nat.card_prod]
  symm
  let f : {I : Ideal (𝓞 K) // absNorm I = m} × {I : Ideal (𝓞 K) // absNorm I = n} →
      {I : Ideal (𝓞 K) // absNorm I = m * n} :=
    fun x => ⟨x.1.1 * x.2.1, by rw [map_mul, x.1.2, x.2.2]⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨⟨J₁, h₁⟩, ⟨J₂, h₂⟩⟩ ⟨⟨J₁', h₁'⟩, ⟨J₂', h₂'⟩⟩ hf
    have hf' : J₁ * J₂ = J₁' * J₂' := congrArg Subtype.val hf
    have m1 : (m : 𝓞 K) ∈ J₁ := h₁ ▸ absNorm_mem J₁
    have n2 : (n : 𝓞 K) ∈ J₂ := h₂ ▸ absNorm_mem J₂
    have m1' : (m : 𝓞 K) ∈ J₁' := h₁' ▸ absNorm_mem J₁'
    have n2' : (n : 𝓞 K) ∈ J₂' := h₂' ▸ absNorm_mem J₂'
    have e1 : J₁ = J₁' := by
      apply le_antisymm
      · rw [← Ideal.dvd_iff_le]
        refine (isCoprime_iff_sup_eq.mpr
          (sup_eq_top_of_natCast_mem h m1' n2)).dvd_of_dvd_mul_right ?_
        rw [hf']
        exact dvd_mul_right _ _
      · rw [← Ideal.dvd_iff_le]
        refine (isCoprime_iff_sup_eq.mpr
          (sup_eq_top_of_natCast_mem h m1 n2')).dvd_of_dvd_mul_right ?_
        rw [← hf']
        exact dvd_mul_right _ _
    have e2 : J₂ = J₂' := by
      apply le_antisymm
      · rw [← Ideal.dvd_iff_le]
        refine (isCoprime_iff_sup_eq.mpr
          (sup_eq_top_of_natCast_mem h.symm n2' m1)).dvd_of_dvd_mul_left ?_
        rw [hf']
        exact dvd_mul_left _ _
      · rw [← Ideal.dvd_iff_le]
        refine (isCoprime_iff_sup_eq.mpr
          (sup_eq_top_of_natCast_mem h.symm n2 m1')).dvd_of_dvd_mul_left ?_
        rw [← hf']
        exact dvd_mul_left _ _
    subst e1 e2
    rfl
  · rintro ⟨I, hI⟩
    obtain ⟨I₁, I₂, hn₁, hn₂, hprod⟩ := exists_factor h hm hn hI
    exact ⟨(⟨I₁, hn₁⟩, ⟨I₂, hn₂⟩), Subtype.ext hprod⟩

open UniqueFactorizationMonoid in
theorem idealCount_prime_pow_of_unique {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} {d : ℕ}
    (hd : 0 < d) (hS : primesOver (span {(p : ℤ)}) (𝓞 K) = {P}) (hN : absNorm P = p ^ d) (k : ℕ) :
    idealCount K (p ^ k) = if d ∣ k then 1 else 0 := by
  classical
  have key : ∀ (k : ℕ) (I : Ideal (𝓞 K)), absNorm I = p ^ k → ∃ i, I = P ^ i ∧ d * i = k := by
    intro k I hI
    have hI0 : I ≠ ⊥ := by
      rintro rfl
      rw [absNorm_bot] at hI
      exact (pow_pos hp.pos k).ne hI
    have hall : ∀ Q ∈ normalizedFactors I, Q = P := fun Q hQ => by
      have := mem_primesOver_of_mem_normalizedFactors hp hI hQ
      rw [hS] at this
      exact this
    obtain ⟨i, hi⟩ : ∃ i, normalizedFactors I = Multiset.replicate i P :=
      ⟨_, Multiset.eq_replicate.mpr ⟨rfl, hall⟩⟩
    have hprod := Ideal.prod_normalizedFactors_eq_self hI0
    rw [hi, Multiset.prod_replicate] at hprod
    subst hprod
    refine ⟨i, rfl, ?_⟩
    rw [map_pow, hN, ← pow_mul] at hI
    exact Nat.pow_right_injective hp.two_le hI
  unfold idealCount
  split_ifs with hdk
  · obtain ⟨i, rfl⟩ := hdk
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨P ^ i, by rw [map_pow, hN, ← pow_mul]⟩⟩⟩
    obtain ⟨i₁, e₁, h₁⟩ := key _ a.1 a.2
    obtain ⟨i₂, e₂, h₂⟩ := key _ b.1 b.2
    rw [e₁, e₂, Nat.eq_of_mul_eq_mul_left hd (h₁.trans h₂.symm)]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun a => hdk ?_⟩
    obtain ⟨i, _, h⟩ := key _ a.1 a.2
    exact ⟨i, h.symm⟩

open UniqueFactorizationMonoid in
theorem idealCount_prime_pow_of_two {p : ℕ} (hp : p.Prime) {P₁ P₂ : Ideal (𝓞 K)} (hne : P₁ ≠ P₂)
    (hS : primesOver (span {(p : ℤ)}) (𝓞 K) = {P₁, P₂}) (h₁ : absNorm P₁ = p) (h₂ : absNorm P₂ = p)
    (k : ℕ) : idealCount K (p ^ k) = k + 1 := by
  classical
  have hP₁ : P₁ ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := by rw [hS]; simp
  have hP₂ : P₂ ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := by rw [hS]; simp
  have h₁0 : P₁ ≠ ⊥ := by
    rintro rfl
    rw [absNorm_bot] at h₁
    exact hp.ne_zero h₁.symm
  have h₂0 : P₂ ≠ ⊥ := by
    rintro rfl
    rw [absNorm_bot] at h₂
    exact hp.ne_zero h₂.symm
  have pr₁ : Prime P₁ := prime_of_isPrime h₁0 hP₁.1
  have pr₂ : Prime P₂ := prime_of_isPrime h₂0 hP₂.1
  have key : ∀ I : Ideal (𝓞 K), absNorm I = p ^ k →
      ∃ a, a ≤ k ∧ I = P₁ ^ a * P₂ ^ (k - a) := by
    intro I hI
    have hI0 : I ≠ ⊥ := by
      rintro rfl
      rw [absNorm_bot] at hI
      exact (pow_pos hp.pos k).ne hI
    have hall : ∀ Q ∈ normalizedFactors I, Q = P₁ ∨ Q = P₂ := fun Q hQ => by
      have := mem_primesOver_of_mem_normalizedFactors hp hI hQ
      rw [hS] at this
      simpa using this
    have hprod := Ideal.prod_normalizedFactors_eq_self hI0
    have h2 : (normalizedFactors I).filter (fun Q => ¬ Q = P₁) =
        Multiset.replicate (Multiset.card ((normalizedFactors I).filter (fun Q => ¬ Q = P₁))) P₂ :=
      Multiset.eq_replicate.mpr ⟨rfl, fun Q hQ => by
        rw [Multiset.mem_filter] at hQ
        exact (hall Q hQ.1).resolve_left hQ.2⟩
    rw [← Multiset.filter_add_not (· = P₁) (normalizedFactors I), Multiset.prod_add,
      Multiset.filter_eq', h2, Multiset.prod_replicate, Multiset.prod_replicate] at hprod
    obtain ⟨a, b, hab⟩ : ∃ a b, P₁ ^ a * P₂ ^ b = I := ⟨_, _, hprod⟩
    have hI' := hI
    rw [← hab, map_mul, map_pow, map_pow, h₁, h₂, ← pow_add] at hI'
    have hk : a + b = k := Nat.pow_right_injective hp.two_le hI'
    exact ⟨a, by omega, by rw [← hab, ← hk, Nat.add_sub_cancel_left]⟩
  unfold idealCount
  let f : Fin (k + 1) → {I : Ideal (𝓞 K) // absNorm I = p ^ k} :=
    fun i => ⟨P₁ ^ (i : ℕ) * P₂ ^ (k - (i : ℕ)), by
      rw [map_mul, map_pow, map_pow, h₁, h₂, ← pow_add]
      congr 1
      omega⟩
  have hcard : Nat.card (Fin (k + 1)) = k + 1 := by simp
  rw [← hcard]
  symm
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro i j hij
    have e : P₁ ^ (i : ℕ) * P₂ ^ (k - (i : ℕ)) = P₁ ^ (j : ℕ) * P₂ ^ (k - (j : ℕ)) :=
      congrArg Subtype.val hij
    by_contra hne'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
    · exact pow_mul_pow_ne pr₁ pr₂ hne _ _ hlt e
    · exact pow_mul_pow_ne pr₁ pr₂ hne _ _ hlt e.symm
  · rintro ⟨I, hI⟩
    obtain ⟨a, ha, rfl⟩ := key I hI
    exact ⟨⟨a, by omega⟩, rfl⟩

end GoldenDedekind

#print axioms GoldenDedekind.idealCount_mul
#print axioms GoldenDedekind.idealCount_prime_pow_of_unique
#print axioms GoldenDedekind.idealCount_prime_pow_of_two
