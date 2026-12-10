# SchurHminus.lean

- Quelle: [eigen/riemann/math-verify/Mathverify/SchurHminus.lean](../../eigen/riemann/math-verify/Mathverify/SchurHminus.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/SchurHminus.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `849ad429bcd29e877bac988add05644e8b7a074a68f18bcdc92c24121bf96407`; Arbeitsstand (mtime, UTC): `2026-11-23T18:07:49+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`Mathverify.SchurHminus`](../../projekte/mathverify/Mathverify/SchurHminus.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_SchurHminus.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_SchurHminus.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 8 Theorem-Einträge | [`Mathverify.SchurHminus`](../../projekte/mathverify/Mathverify/SchurHminus.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SchurHminus.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SchurHminus.json) |

## Fachliche Einordnung

Historischer Ausdruck für das Schur-Komplement unter lokalen Normierungen. Nicht mit dem T−4β-Ausdruck der späteren vollständigen komplexen Rechnung gleichsetzen, bevor Definitionen abgeglichen sind.

## Einzelaussagen

### `schur_Hminus` · theorem

[Original, Zeile 23](../../eigen/riemann/math-verify/Mathverify/SchurHminus.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem schur_Hminus {q β P T kk kk' H11 H12 H21 H22 : ℝ}
    (hβ : 0 < β) (hP : 0 < P) (hq : q ≠ 0)
    (h11 : H11 = 2 * β * q)
    (hprod : H12 * H21 = q * q * kk * kk)
    (h22 : H22 = q * ((T - 2 * β) * (1 + kk) + kk') / P) :
    H22 - H12 * H21 / H11
      = q * ((T - 2 * β) * (1 + kk) + kk' - P * kk ^ 2 / (2 * β)) / P
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
