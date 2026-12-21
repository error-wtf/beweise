# V27 – SagnacDiophantineClosure

**Lean-Modul:** [`SagnacDiophantineClosure.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/SagnacDiophantineClosure.lean)  
**Namensraum:** `SSZ.V27.Diophantine`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Für eine positive ganze Referenzskala `m : ℕ` (`0 < m`) wird die diophantische
Gleichung `2 · a · b = m · (a + b)` (`0 < a, b`) untersucht, die dem harmonischen
Mittel `T_H = 2ab/(a+b) = m` entspricht.

| Theorem | Aussage |
| :--- | :--- |
| `diophantine_iff_factorized` | Über `ℤ` gilt `2ab = m(a + b) ↔ (2a - m)(2b - m) = m²`. |
| `diophantine_factors_pos` | Für `m, a, b > 0` sind beide Faktoren `2a - m` und `2b - m` strikt positiv. |
| `mem_diophantineSolutions_iff` | Jede positive Lösung liegt in der endlichen Box `[1, m² + m]²`. |
| `card_diophantine_eq_card_exactDivisors` | Exakte Bijektion zwischen positiven Lösungen und Teilern `d ∣ m²` mit `d % 2 = m % 2` **und** `(m² / d) % 2 = m % 2`. |
| `exactDivisors_odd`, `card_diophantine_odd` | Für ungerades `m > 0` gilt `C(m) = ∏_{p ∣ m} (2 · v_p(m) + 1)`. |
| `card_exactDivisors_two_pow_mul_odd`, `card_diophantine_even` | Für gerades `m = 2^s · k` (`s ≥ 1`, `k` ungerade) gilt `C(m) = (2s - 1) · ∏_{p ∣ m, p ≠ 2} (2 · v_p(m) + 1)`. |

### Hinweis zur Paritätsbedingung

Bei geradem `m = 2^s · k` genügt die einseitige Bedingung `d ≡ 0 (mod 2)` allein nicht,
da bei `d = 2^(2s) · d_k` der komplementäre Teiler `m² / d = k² / d_k` ungerade wäre und
damit `b = (m² / d + m) / 2` keine ganze Zahl ergäbe. Die formale Filtermenge
`exactDivisors m` fordert deshalb explizit beide Paritäten und reproduziert exakt den
Faktor `(2s - 1)` in `card_diophantine_even`.

## Methodische Einordnung

Der Satz klassifiziert exakt alle ganzzahligen Lösungen der homogenen harmonischen
Sagnac-Gleichung. Eine physikalische Auszeichnung einer bestimmten Skala `m` folgt
daraus nicht.
