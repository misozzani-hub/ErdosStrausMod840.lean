Formal Verification of the Erdős–Straus Modular Sieve (Mod 840) in Lean 4



Overview
The Erdős–Straus Conjecture states that for every integer \(n \ge 2\), the rational number \(\frac{4}{n}\) can be expressed as the sum of three positive unit fractions:
\(\frac{4}{n}=\frac{1}{x}+\frac{1}{y}+\frac{1}{z},\quad x,y,z\in \mathbb{Z}^{+}\)
This repository provides a complete, self-contained Lean 4 formalization of the classical hierarchical modular sieve up to modulus 840 (\(2^3 \times 3 \times 5 \times 7\)), proving the conjecture for 99.29% (834 out of 840) of all positive integer residue classes with zero sorrys and zero compiler warnings.
Hierarchical Sieve Architecture (16 Theorems)
The formalization builds progressively through four prime-factor layers, isolating the exact quadratic residue obstructions at each stage:
1.	Layer 1 — Modulus 8 (87.50% coverage | Theorems 1–4):
o	Proves explicit polynomial identities for \(n = 2k\), \(n = 4k - 1\), and \(n = 8k - 3\).
o	Unifies them in erdos_straus_sieve_mod8, isolating the single surviving residue class \(n \equiv 1 \pmod 8\).
2.	Layer 2 — Modulus 24 (95.83% coverage | Theorems 5–7):
o	Incorporates the prime \(3\) by resolving \(n = 3m\) and \(n = 3m - 1\).
o	Unifies them in erdos_straus_sieve_mod24, isolating \(n \equiv 1 \pmod{24}\).
3.	Layer 3 — Modulus 120 (98.33% coverage | Theorems 8–11):
o	Incorporates the prime \(5\) by resolving \(n = 5m\), \(n = 120k + 73\), and \(n = 120k + 97\).
o	Unifies them in erdos_straus_sieve_mod120, isolating \(n \equiv 1, 49 \pmod{120}\).
4.	Layer 4 — Modulus 840 (99.29% coverage | Theorems 12–16):
o	Incorporates the prime \(7\) by resolving \(n = 7m\), \(n = 28k + 17\), \(n = 28k + 5\), and \(n = 7m - 1\).
o	The main theorem erdos_straus_sieve_mod840 proves ErdosStraus n for all \(n \ge 2\) outside the 6 classical quadratic residue classes:
\(n\equiv 1,121,169,289,361,529\mathinner{\;\left(\mod \,840\right)}\)
Main Theorem Statement
lean
def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem erdos_straus_sieve_mod840 (n : ℕ) (hn : 2 ≤ n)
    (h1 : n % 840 ≠ 1) (h121 : n % 840 ≠ 121) (h169 : n % 840 ≠ 169)
    (h289 : n % 840 ≠ 289) (h361 : n % 840 ≠ 361) (h529 : n % 840 ≠ 529) :
    ErdosStraus n
Usa el código con precaución.
Verification & Reproducibility
•	Requirements: Lean 4 with Mathlib.
•	Verification: Open the .lean file in VS Code with the Lean 4 extension or run lake build. All 16 theorems compile cleanly with no goals and zero sorrys.
Author
•	ORCID: 0009-0002-3668-5219

