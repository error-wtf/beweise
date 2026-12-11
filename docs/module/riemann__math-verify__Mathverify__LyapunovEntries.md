# LyapunovEntries.lean

- Quelle: [eigen/riemann/math-verify/Mathverify/LyapunovEntries.lean](../../eigen/riemann/math-verify/Mathverify/LyapunovEntries.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/LyapunovEntries.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `ea9373918c1a26d896ffe4cad3abc83c4c1d1256499d28cd997de4c42d4f5497`; Arbeitsstand (mtime, UTC): `2026-11-23T14:22:49+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.LyapunovEntries`](../../eigen/riemann/math-verify/Mathverify/LyapunovEntries.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.LyapunovEntries`](../../projekte/mathverify/Mathverify/LyapunovEntries.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`LyapunovEntries`](../../eigen/riemann/lean-bridge/LyapunovEntries.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 10 Theorem-Einträge | [`Mathverify.LyapunovEntries`](../../projekte/mathverify/Mathverify/LyapunovEntries.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.LyapunovEntries.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.LyapunovEntries.json) |

## Fachliche Einordnung

Historische Eintragslemmas; insbesondere ist ein verschwindender Kreuzterm unter einer stärkeren Realitätsannahme kein allgemeiner komplexer Satz. Für den vollen komplexen Fall siehe HplusFull derselben Forschungsfamilie.

## Einzelaussagen

### `H11_entry` · theorem

[Original, Zeile 26](../../eigen/riemann/math-verify/Mathverify/LyapunovEntries.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem H11_entry (q φ' β q' J11 dJ11 A11 : ℝ)
    (hJ : J11 = -q) (hdJ : dJ11 = -q')
    (hq' : q' = 2 * (φ' - β) * q) (hA : A11 = -φ') :
    dJ11 + A11 * J11 + J11 * A11 = 2 * β * q
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `H22_cross` · theorem

[Original, Zeile 35](../../eigen/riemann/math-verify/Mathverify/LyapunovEntries.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem H22_cross (q P α : ℂ) :
    (Complex.I * α) * (q / P) + (q / P) * (-(Complex.I * α)) = 0
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `H22_entry` · theorem

[Original, Zeile 43](../../eigen/riemann/math-verify/Mathverify/LyapunovEntries.lean#L43). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem H22_entry (q φ' β P Φ3 q' J22 dJ22 : ℝ)
    (hJ : J22 = q / P) (hdJ : dJ22 = q' / P - q * Φ3 / P ^ 2)
    (hq' : q' = 2 * (φ' - β) * q) :
    dJ22 = q * (2 * φ' * P - 2 * β * P - Φ3) / P ^ 2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
