# LyapunovEntriesHminus.lean

- Quelle: [eigen/riemann/lean-bridge/LyapunovEntriesHminus.lean](../../eigen/riemann/lean-bridge/LyapunovEntriesHminus.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/LyapunovEntriesHminus.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `1e522e9087730e3661740a7c271f56e9d4aa68b51a2d3a62853a020b15639472`; Arbeitsstand (mtime, UTC): `2026-11-23T14:33:09+00:00`.
- Git-Metadaten für die exakten Bytes: `a65dbd5e7dbe9d71fa746242c737553bdf483952`; `root` am `2026-11-23T15:33:09+01:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.
- [Quellblob am identischen Git-Commit](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/a65dbd5e7dbe9d71fa746242c737553bdf483952/docs/LEAN_BRIDGE/LyapunovEntriesHminus.lean)

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`Mathverify.LyapunovEntriesHminus`](../../projekte/mathverify/Mathverify/LyapunovEntriesHminus.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_LyapunovEntriesHminus.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_LyapunovEntriesHminus.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 2 Theorem-Einträge | [`Mathverify.LyapunovEntriesHminus`](../../projekte/mathverify/Mathverify/LyapunovEntriesHminus.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.LyapunovEntriesHminus.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.LyapunovEntriesHminus.json) |

## Fachliche Einordnung

Historische Eintrags- und Schur-Konstruktion. Das vorgelegte Produkt in der Signatur bindet die Faktoren nur unter der Konvention dieses konkreten Modells; spätere Dateien korrigieren den T-Koeffizienten in ihrer eigenen Normalisierung.

## Einzelaussagen

### `Hm22_entry` · theorem

[Original, Zeile 21](../../eigen/riemann/lean-bridge/LyapunovEntriesHminus.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Hm22_entry (q φ' β P Φ3 T kk kk' q' dJ22 : ℝ)
    (hT : T = 2 * φ' - Φ3 / P)
    (hdJ : dJ22 = q' * (1 + kk) / P + q * kk' / P - q * (1 + kk) * Φ3 / P ^ 2)
    (hq' : q' = 2 * (φ' - β) * q) :
    dJ22 = q * ((T - 2 * β) * (1 + kk) + kk') / P
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `schur_structure` · theorem

[Original, Zeile 32](../../eigen/riemann/lean-bridge/LyapunovEntriesHminus.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem schur_structure (q kk0 : ℂ) :
    (Complex.I * q * kk0) * (-(Complex.I * q * kk0)) = q * kk0 * (q * kk0)
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
