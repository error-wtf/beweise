# V27 – CanonicalDiophantineBudget

**Lean-Modul:** [`CanonicalDiophantineBudget.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/CanonicalDiophantineBudget.lean)  
**Namensraum:** `SSZ.V27.CanonicalBudget`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Kanonische minimale ganzzahlige diophantische Repräsentation für jedes teilerfremde
positive Verhältnis `(a, b)` mit `Nat.Coprime a b`:

- `coprime_add_mul`: `Nat.Coprime (a + b) (a * b)`.
- `gcd_add_two_mul`: `Nat.gcd (a + b) (2 * a * b) = Nat.gcd (a + b) 2`.
- `canonical_diophantine_holds`: Für
  `k_min = (a + b) / gcd(a + b, 2)`,
  `m_min = (2ab) / gcd(a + b, 2)`,
  `N_min = (a + b)² / gcd(a + b, 2)`
  löst `(k_min · a, k_min · b)` exakt `2 n₊ n₋ = m_min (n₊ + n₋)` mit Gesamtbudget `N_min`.
- `diophantine_scale_iff_dvd_kMin`: Genau dann existiert ein ganzzahliges `m` für `(ka, kb)`,
  wenn `k_min ∣ k`. Damit ist `(k_min · a, k_min · b)` eindeutig und minimal.
- `posRat_eq_one_of_isOfFinOrder`, `posRat_finite_subgroup_trivial`: Jede endliche
  Untergruppe der positiven rationalen Multiplikationsgruppe `PosRat` ist trivial.

## Methodische Trennung

Mathematische Minimalität von `k_min, m_min, N_min` ist keine physikalische
Fundamentalisierung einer Zeiteinheit `τ`. Die unabhängige Selektion von
`D_in = sech η` und die gemeinsame dynamische 3D-Metrik bleiben **offen**.
